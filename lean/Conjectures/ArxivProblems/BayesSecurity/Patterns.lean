import Conjectures.ArxivProblems.BayesSecurity.Reduction
import Conjectures.ArxivProblems.BayesSecurity.Rationals

/- Adapted for Goldbach from Open Math Agents PR 35697 by @paynebrowning.
   Apache License 2.0, see LICENSE. -/

namespace KintaliPatternDefs

open Arxiv.BayesGames BigOperators BitstringEncoding

/-- Exact-recovery tolerance `eta(g) = 1 / 2^((|bitEncode g| + 1)^6)`. -/
def etaDef (g : GameInput) : ℚ :=
  ((1 : ℤ) : ℚ) / ((2 ^ (((BitstringEncoding.bitEncode g).length + 1) ^ 6) : ℕ) : ℚ)

lemma etaDef_pos (g : GameInput) : 0 < etaDef g := by
  unfold etaDef
  have hden : (0 : ℚ) < ((2 ^ (((BitstringEncoding.bitEncode g).length + 1) ^ 6) : ℕ) : ℚ) := by
    exact_mod_cast Nat.two_pow_pos _
  exact div_pos one_pos hden

lemma etaDef_le_one (g : GameInput) : etaDef g ≤ 1 := by
  unfold etaDef
  have h1 : (1 : ℚ) ≤ ((2 ^ (((BitstringEncoding.bitEncode g).length + 1) ^ 6) : ℕ) : ℚ) := by
    exact_mod_cast Nat.one_le_two_pow
  exact div_le_one_of_le₀ h1 (by linarith)

/-- Attacker utility of type `θ` at target `t` under coverage list `x`. -/
def atkUtil (g : GameInput) (x : List ℚ) (θ t : ℕ) : ℚ :=
  let c := x[t]?.getD 0
  let p := ((g.2.2[θ]?.getD ((0 : ℚ), [])).2)[t]?.getD ((0 : ℚ), (0 : ℚ))
  ((1 : ℚ) - c) * p.1 + c * p.2

/-- Index `j_θ ∈ {0, ..., m - 1}` maximizing `atkUtil g x θ t`. -/
def bestTarget (g : GameInput) (x : List ℚ) (θ : ℕ) : ℕ :=
  (List.range g.2.1.length).foldl
    (fun best t => if decide (atkUtil g x θ t ≤ atkUtil g x θ best) then best else t) 0

/-- Marked pair indicator `E_η(x)` for `(θ, t)` using tolerance `e`. -/
def isMarked (g : GameInput) (x : List ℚ) (e : ℚ) (θ t : ℕ) : Bool :=
  decide (atkUtil g x θ (bestTarget g x θ) ≤ atkUtil g x θ t + e)

def basisVec (idcs : List ℕ) (idx : ℕ) (c : ℚ) : List ℚ :=
  idcs.map fun j => if decide (j = idx) then c else 0

def twoPointVec (idcs : List ℕ) (idx1 idx2 : ℕ) (c1 c2 : ℚ) : List ℚ :=
  idcs.map fun j =>
    if decide (j = idx1) then (if decide (j = idx2) then (0 : ℚ) else c1)
    else (if decide (j = idx2) then c2 else 0)

def basisNM (idcsN idcsM : List ℕ) (θ t : ℕ) (c : ℚ) : List ℚ :=
  idcsN.flatMap fun θ' => idcsM.map fun t' =>
    if decide (θ' = θ) && decide (t' = t) then c else 0

def mkRow (vC vS : List ℚ) (vL rhs : ℚ) : List ℚ × ℚ :=
  ((vC ++ vS) ++ [vL], rhs)

/-- Exact pattern linear system `patLPDef (g, x)` on variables `(c_0..c_{m-1}, σ_{0,0}..σ_{n-1,m-1}, lam)`. -/
def patLPDef (inp : GameInput × List ℚ) : ℕ × List (List ℚ × ℚ) :=
  let g := inp.1
  let x := inp.2
  let e := etaDef g
  let m := g.2.1.length
  let n := g.2.2.length
  let idcsM := List.range m
  let idcsN := List.range n
  let zeroM : List ℚ := idcsM.map fun _ => (0 : ℚ)
  let zeroNM : List ℚ := idcsN.flatMap fun _ => idcsM.map fun _ => (0 : ℚ)
  let cRows : List (List ℚ × ℚ) :=
    idcsM.flatMap fun t =>
      let xt := x[t]?.getD 0
      [mkRow (basisVec idcsM t (-1)) zeroNM 0 0,
       mkRow (basisVec idcsM t 1) zeroNM 0 1] ++
      (if decide (xt = 0) then [mkRow (basisVec idcsM t 1) zeroNM 0 0] else []) ++
      (if decide (xt = 1) then [mkRow (basisVec idcsM t (-1)) zeroNM 0 (-1)] else [])
  let sumRows : List (List ℚ × ℚ) :=
    [mkRow (idcsM.map fun _ => (1 : ℚ)) zeroNM 0 (g.1 : ℚ),
     mkRow (idcsM.map fun _ => (-1 : ℚ)) zeroNM 0 (-((g.1 : ℚ)))]
  let lamRows : List (List ℚ × ℚ) :=
    [mkRow zeroM zeroNM (-1) 0]
  let sBounds : List (List ℚ × ℚ) :=
    idcsN.flatMap fun θ =>
      idcsM.flatMap fun t =>
        [mkRow zeroM (basisNM idcsN idcsM θ t (-1)) 0 0] ++
        (if !(isMarked g x e θ t) then [mkRow zeroM (basisNM idcsN idcsM θ t 1) 0 0] else [])
  let sSum : List (List ℚ × ℚ) :=
    idcsN.flatMap fun θ =>
      let posS := idcsN.flatMap fun θ' => idcsM.map fun _ => if decide (θ' = θ) then (1 : ℚ) else 0
      let negS := idcsN.flatMap fun θ' => idcsM.map fun _ => if decide (θ' = θ) then (-1 : ℚ) else 0
      [mkRow zeroM posS 0 1, mkRow zeroM negS 0 (-1)]
  let costRows : List (List ℚ × ℚ) :=
    idcsN.flatMap fun θ =>
      let j := bestTarget g x θ
      let payRow := (g.2.2[θ]?.getD ((0 : ℚ), [])).2
      let pj := payRow[j]?.getD ((0 : ℚ), (0 : ℚ))
      let refRows := idcsM.map fun s =>
        let ps := payRow[s]?.getD ((0 : ℚ), (0 : ℚ))
        mkRow (twoPointVec idcsM s j (ps.2 - ps.1) (-(pj.2 - pj.1))) zeroNM 0 (pj.1 - ps.1)
      let markRows := idcsM.flatMap fun t =>
        if isMarked g x e θ t then
          let pt := payRow[t]?.getD ((0 : ℚ), (0 : ℚ))
          [mkRow (twoPointVec idcsM j t (pj.2 - pj.1) (-(pt.2 - pt.1))) zeroNM 0 (pt.1 - pj.1)]
        else []
      refRows ++ markRows
  let pressRows : List (List ℚ × ℚ) :=
    idcsM.flatMap fun t =>
      let xt := x[t]?.getD 0
      let pt := g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))
      let dt := pt.2 - pt.1
      let pPos := idcsN.flatMap fun θ =>
        let pr := (g.2.2[θ]?.getD ((0 : ℚ), [])).1
        idcsM.map fun j => if decide (j = t) then pr * dt else 0
      let pNeg := idcsN.flatMap fun θ =>
        let pr := (g.2.2[θ]?.getD ((0 : ℚ), [])).1
        idcsM.map fun j => if decide (j = t) then -(pr * dt) else 0
      (if !(decide (xt = 1)) then [mkRow zeroM pPos (-1) 0] else []) ++
      (if !(decide (xt = 0)) then [mkRow zeroM pNeg 1 0] else [])
  (m + n * m + 1,
    cRows ++ sumRows ++ lamRows ++ sBounds ++ sSum ++ costRows ++ pressRows)

/-- Equilibrium decoder extracting coverage `c` and attacker strategies `σ` from LP vector `y`. -/
def decodeDef (inp : GameInput × List ℚ) : EquilibriumOutput :=
  let g := inp.1
  let y := inp.2
  let m := g.2.1.length
  let n := g.2.2.length
  let cov := (List.range m).map fun t => y[t]?.getD 0
  let atk := (List.range n).map fun θ =>
    (List.range m).map fun t => y[m + θ * m + t]?.getD 0
  (cov, atk)

/- ### Helper Lemmas on Indexing, `bestTarget`, Block Rows, Well-Formedness, and Soundness -/

lemma getElem?_map_range {α : Type*} (len : ℕ) (f : ℕ → α) (j : ℕ) (hj : j < len) :
    ((List.range len).map f)[j]? = some (f j) := by
  rw [List.getElem?_map, List.getElem?_range hj]; rfl

lemma flatMap_map_range_length {α : Type*} (n m : ℕ) (f : ℕ → ℕ → α) :
    ((List.range n).flatMap fun θ' => (List.range m).map fun t' => f θ' t').length = n * m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      List.length_map, List.length_range, Nat.succ_mul]

lemma getElem?_flatMap_map_range {α : Type*} (n m : ℕ) (f : ℕ → ℕ → α)
    {θ t : ℕ} (hθ : θ < n) (ht : t < m) :
    ((List.range n).flatMap fun θ' => (List.range m).map fun t' => f θ' t')[θ * m + t]? =
      some (f θ t) := by
  induction n generalizing θ with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hθ) with hlt | hkeq
    · have hbound : θ * m + t < k * m := by nlinarith
      rw [List.getElem?_append_left (by rw [flatMap_map_range_length]; exact hbound)]
      exact ih hlt
    · subst hkeq
      have hbound : θ * m ≤ θ * m + t := Nat.le_add_right _ _
      rw [List.getElem?_append_right (by rw [flatMap_map_range_length]; exact hbound),
        flatMap_map_range_length, Nat.add_sub_cancel_left]
      exact getElem?_map_range m (f θ) t ht

lemma sum_fin_ite_val {len : ℕ} (idx : ℕ) (hidx : idx < len) (c : ℚ) :
    (∑ j : Fin len, if j.val = idx then c else 0) = c := by
  have h1 : ∀ j : Fin len, (if j.val = idx then c else 0) =
      (if j = ⟨idx, hidx⟩ then c else 0) := fun j => by simp [Fin.ext_iff]
  simp_rw [h1]; simp

lemma sum_basisVec {len : ℕ} (idx : ℕ) (hidx : idx < len) (c : ℚ) (v : List ℚ) :
    (∑ j : Fin len, (basisVec (List.range len) idx c)[j.val]?.getD 0 * v[j.val]?.getD 0) =
      c * v[idx]?.getD 0 := by
  have hterm : ∀ j : Fin len,
      (basisVec (List.range len) idx c)[j.val]?.getD 0 * v[j.val]?.getD 0 =
        if j.val = idx then c * v[idx]?.getD 0 else 0 := by
    intro j
    rw [basisVec, getElem?_map_range len _ j.val j.isLt]
    dsimp only [Option.getD_some]
    by_cases h : j.val = idx
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  exact sum_fin_ite_val idx hidx (c * v[idx]?.getD 0)

lemma sum_twoPointVec {len : ℕ} (idx1 idx2 : ℕ) (h1 : idx1 < len) (h2 : idx2 < len)
    (c1 c2 : ℚ) (v : List ℚ) :
    (∑ j : Fin len,
      (twoPointVec (List.range len) idx1 idx2 c1 c2)[j.val]?.getD 0 * v[j.val]?.getD 0) =
      if idx1 = idx2 then 0 else c1 * v[idx1]?.getD 0 + c2 * v[idx2]?.getD 0 := by
  by_cases heq : idx1 = idx2
  · subst heq
    rw [ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro j _
    rw [twoPointVec, getElem?_map_range len _ j.val j.isLt]
    dsimp only [Option.getD_some]
    by_cases h : j.val = idx1 <;> simp [h]
  · rw [ite_eq_right heq]
    have hterm : ∀ j : Fin len,
        (twoPointVec (List.range len) idx1 idx2 c1 c2)[j.val]?.getD 0 * v[j.val]?.getD 0 =
          (if j.val = idx1 then c1 * v[idx1]?.getD 0 else 0) +
          (if j.val = idx2 then c2 * v[idx2]?.getD 0 else 0) := by
      intro j
      rw [twoPointVec, getElem?_map_range len _ j.val j.isLt]
      dsimp only [Option.getD_some]
      by_cases hj1 : j.val = idx1 <;> by_cases hj2 : j.val = idx2
      · exfalso; exact heq (hj1.symm.trans hj2)
      · subst hj1; simp [hj2]
      · subst hj2; simp [hj1]
      · simp [hj1, hj2]
    simp_rw [hterm, Finset.sum_add_distrib, sum_fin_ite_val idx1 h1, sum_fin_ite_val idx2 h2]

lemma sum_fin_mul (n m : ℕ) (f : ℕ → ℚ) :
    (∑ j : Fin (n * m), f j.val) = ∑ θ : Fin n, ∑ t : Fin m, f (θ.val * m + t.val) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

lemma sum_block_row (m n : ℕ) (vC vS : List ℚ) (vL : ℚ) (y : List ℚ)
    (hC : vC.length = m) (hS : vS.length = n * m) :
    (∑ j : Fin (m + n * m + 1),
      ((vC ++ vS) ++ [vL])[j.val]?.getD 0 * y[j.val]?.getD 0) =
      (∑ t : Fin m, vC[t.val]?.getD 0 * y[t.val]?.getD 0) +
      (∑ θ : Fin n, ∑ t : Fin m, vS[θ.val * m + t.val]?.getD 0 * y[m + θ.val * m + t.val]?.getD 0) +
      vL * y[m + n * m]?.getD 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ((vC ++ vS) ++ [vL])[m + n * m]?.getD 0 = vL := by
    rw [List.getElem?_append_right (by simp [hC, hS]), List.length_append, hC, hS,
      Nat.sub_self]; rfl
  rw [Fin.val_last, hlast]
  congr 1
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hlt : t.val < (vC ++ vS).length := by simp [hC, hS]; omega
    rw [Fin.val_castSucc, Fin.val_castAdd, List.getElem?_append_left hlt,
      List.getElem?_append_left (by omega)]
  · simp only [Fin.val_castSucc, Fin.val_natAdd]
    rw [sum_fin_mul n m (fun k =>
      ((vC ++ vS) ++ [vL])[m + k]?.getD 0 * y[m + k]?.getD 0)]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun t _ => ?_
    have hlt1 : m + (θ.val * m + t.val) < (vC ++ vS).length := by
      rw [List.length_append, hC, hS]
      have : θ.val * m + t.val < n * m := by
        have h1 : (θ.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m θ.isLt
        nlinarith [t.isLt]
      omega
    rw [List.getElem?_append_left hlt1,
      List.getElem?_append_right (by rw [hC]; exact Nat.le_add_right _ _),
      hC, Nat.add_sub_cancel_left, Nat.add_assoc]

lemma sum_zero_map (m : ℕ) (y : List ℚ) :
    (∑ t : Fin m, ((List.range m).map fun _ => (0 : ℚ))[t.val]?.getD 0 * y[t.val]?.getD 0) = 0 := by
  apply Finset.sum_eq_zero; intro t _
  rw [getElem?_map_range m _ t.val t.isLt]; simp

lemma sum_zeroNM (n m : ℕ) (y : List ℚ) :
    (∑ θ : Fin n, ∑ t : Fin m,
      ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ))[θ.val * m + t.val]?.getD 0 *
        y[m + θ.val * m + t.val]?.getD 0) = 0 := by
  apply Finset.sum_eq_zero; intro θ _
  apply Finset.sum_eq_zero; intro t _
  rw [getElem?_flatMap_map_range n m _ θ.isLt t.isLt]; simp

lemma sum_basisNM (n m : ℕ) {θ₀ t₀ : ℕ} (hθ₀ : θ₀ < n) (ht₀ : t₀ < m) (c : ℚ) (y : List ℚ) :
    (∑ θ : Fin n, ∑ t : Fin m,
      (basisNM (List.range n) (List.range m) θ₀ t₀ c)[θ.val * m + t.val]?.getD 0 *
        y[m + θ.val * m + t.val]?.getD 0) =
      c * y[m + θ₀ * m + t₀]?.getD 0 := by
  rw [Finset.sum_eq_single ⟨θ₀, hθ₀⟩]
  · rw [Finset.sum_eq_single ⟨t₀, ht₀⟩]
    · rw [basisNM, getElem?_flatMap_map_range n m _ hθ₀ ht₀]; simp
    · intro t _ hne
      rw [basisNM, getElem?_flatMap_map_range n m _ hθ₀ t.isLt]
      have hne' : t.val ≠ t₀ := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro θ _ hne
    apply Finset.sum_eq_zero; intro t _
    rw [basisNM, getElem?_flatMap_map_range n m _ θ.isLt t.isLt]
    have hne' : θ.val ≠ θ₀ := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma attackerPayoff_eq (g : GameInput) (θ : Fin g.numTypes) (t : Fin g.numTargets) :
    g.attackerPayoff θ t =
      ((g.2.2[θ.val]?.getD ((0 : ℚ), [])).2)[t.val]?.getD ((0 : ℚ), (0 : ℚ)) := by
  simp only [GameInput.attackerPayoff, GameInput.attackerPayoffs, List.getElem?_eq_getElem θ.isLt,
    Option.getD_some]; rfl

lemma defenderPayoff_eq (g : GameInput) (t : Fin g.numTargets) :
    g.defenderPayoff t = g.2.1[t.val]?.getD ((0 : ℚ), (0 : ℚ)) := by
  simp only [GameInput.defenderPayoff, List.getElem?_eq_getElem t.isLt, Option.getD_some]; rfl

lemma prior_eq (g : GameInput) (θ : Fin g.numTypes) :
    g.prior θ = (g.2.2[θ.val]?.getD ((0 : ℚ), [])).1 := by
  simp only [GameInput.prior, List.getElem?_eq_getElem θ.isLt, Option.getD_some]; rfl

lemma atkUtil_eq (g : GameInput) (x : List ℚ) (θ : Fin g.numTypes) (t : Fin g.numTargets) :
    atkUtil g x θ.val t.val =
      (1 - x[t.val]?.getD 0) * (g.attackerPayoff θ t).1 +
        x[t.val]?.getD 0 * (g.attackerPayoff θ t).2 := by
  simp only [atkUtil, attackerPayoff_eq]

private lemma bestTarget_fold_spec (f : ℕ → ℚ) :
    ∀ k : ℕ, 0 < k →
      let b := (List.range k).foldl (fun best t => if decide (f t ≤ f best) then best else t) 0
      b < k ∧ ∀ t < k, f t ≤ f b
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => by
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, le_refl, decide_true, ↓reduceIte]
    exact ⟨Nat.zero_lt_one, fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; exact le_rfl⟩
  | k + 2, _ => by
    obtain ⟨hb_lt, hb_max⟩ := bestTarget_fold_spec f (k + 1) (Nat.succ_pos k)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set b := (List.range (k + 1)).foldl (fun best t => if decide (f t ≤ f best) then best else t) 0
    by_cases h : f (k + 1) ≤ f b
    · simp only [h, decide_true, ↓reduceIte]
      refine ⟨by omega, fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact hb_max t hlt
      · exact h
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgt : f b < f (k + 1) := lt_of_not_ge h
      refine ⟨Nat.lt_succ_self (k + 1), fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact le_trans (hb_max t hlt) (le_of_lt hgt)
      · exact le_rfl

lemma bestTarget_spec (g : GameInput) (hg : g.Valid) (x : List ℚ) (θ : ℕ) :
    bestTarget g x θ < g.numTargets ∧
      ∀ t < g.numTargets, atkUtil g x θ t ≤ atkUtil g x θ (bestTarget g x θ) :=
  bestTarget_fold_spec (atkUtil g x θ) g.numTargets hg.1

lemma patLP_wf (g : GameInput) (x : List ℚ) :
    let L := patLPDef (g, x)
    (∀ r ∈ L.2, r.1.length = L.1) ∧ (L.1 = 0 ∨ L.2 ≠ []) := by
  set m := g.2.1.length
  set n := g.2.2.length
  dsimp only [patLPDef]
  have hmk : ∀ vC vS vL rhs, vC.length = m → vS.length = n * m →
      (mkRow vC vS vL rhs).1.length = m + n * m + 1 := by
    intro vC vS vL rhs h1 h2; simp [mkRow, h1, h2]; omega
  have hzM : ((List.range m).map fun _ => (0 : ℚ)).length = m := by simp
  have hzNM : ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)).length = n * m :=
    flatMap_map_range_length n m _
  have hbv : ∀ idx c, (basisVec (List.range m) idx c).length = m := fun _ _ => by simp [basisVec]
  have htp : ∀ i1 i2 c1 c2, (twoPointVec (List.range m) i1 i2 c1 c2).length = m :=
    fun _ _ _ _ => by simp [twoPointVec]
  have hbnm : ∀ θ t c, (basisNM (List.range n) (List.range m) θ t c).length = n * m :=
    fun _ _ _ => flatMap_map_range_length n m _
  constructor
  · intro r hr
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ((((((⟨t, _, hr1⟩ | (rfl | rfl)) | rfl) | ⟨θ, _, t, _, hr4⟩) | ⟨θ, _, rfl | rfl⟩) | ⟨θ, _, hr6⟩) | ⟨t, _, hr7⟩)
    · rcases hr1 with ((rfl | rfl) | h1) | h2
      · exact hmk _ _ _ _ (hbv _ _) hzNM
      · exact hmk _ _ _ _ (hbv _ _) hzNM
      · split_ifs at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact hmk _ _ _ _ (hbv _ _) hzNM
        · simp at h1
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; subst h2; exact hmk _ _ _ _ (hbv _ _) hzNM
        · simp at h2
    · exact hmk _ _ _ _ (by simp [m]) hzNM
    · exact hmk _ _ _ _ (by simp [m]) hzNM
    · exact hmk _ _ _ _ hzM hzNM
    · rcases hr4 with rfl | h4
      · exact hmk _ _ _ _ hzM (hbnm _ _ _)
      · split_ifs at h4
        · simp only [List.mem_singleton] at h4; subst h4; exact hmk _ _ _ _ hzM (hbnm _ _ _)
        · simp at h4
    · exact hmk _ _ _ _ hzM (flatMap_map_range_length n m _)
    · exact hmk _ _ _ _ hzM (flatMap_map_range_length n m _)
    · rcases hr6 with hr6a | hr6b
      · rcases List.mem_map.mp hr6a with ⟨s, _, rfl⟩
        exact hmk _ _ _ _ (htp _ _ _ _) hzNM
      · rcases hr6b with ⟨t, _, h6b⟩
        split_ifs at h6b
        · simp only [List.mem_singleton] at h6b; subst h6b; exact hmk _ _ _ _ (htp _ _ _ _) hzNM
        · simp at h6b
    · rcases hr7 with h7a | h7b
      · split_ifs at h7a
        · simp only [List.mem_singleton] at h7a; subst h7a
          exact hmk _ _ _ _ hzM (flatMap_map_range_length n m _)
        · simp at h7a
      · split_ifs at h7b
        · simp only [List.mem_singleton] at h7b; subst h7b
          exact hmk _ _ _ _ hzM (flatMap_map_range_length n m _)
        · simp at h7b
  · right
    intro hnil
    have hmem : mkRow ((List.range m).map fun _ => (0 : ℚ))
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) (-1) 0 ∈
        ([] : List (List ℚ × ℚ)) := by
      rw [← hnil]
      simp [m, n]
    simp at hmem

lemma patLP_sound (g : GameInput) (hg : g.Valid) (x y : List ℚ)
    (_hy_len : y.length = (patLPDef (g, x)).1)
    (hy : ∀ r ∈ (patLPDef (g, x)).2,
      (∑ j : Fin (patLPDef (g, x)).1, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2) :
    g.IsBayesNash (decodeDef (g, y)) := by
  set m := g.numTargets
  set n := g.numTypes
  have hm : g.2.1.length = m := rfl
  have hn : g.2.2.length = n := rfl
  set c : Fin m → ℚ := fun t => y[t.val]?.getD 0
  set σ : Fin n → Fin m → ℚ := fun θ t => y[m + θ.val * m + t.val]?.getD 0
  set lam : ℚ := y[m + n * m]?.getD 0
  have hcov_eq : ∀ t : Fin m, (decodeDef (g, y)).1[t.val]?.getD 0 = c t := by
    intro t; simp only [decodeDef, hm, getElem?_map_range m _ t.val t.isLt, Option.getD_some, c]
  have hatk_eq : ∀ (θ : Fin n) (t : Fin m),
      ((decodeDef (g, y)).2[θ.val]?.getD [])[t.val]?.getD 0 = σ θ t := by
    intro θ t
    simp only [decodeDef, hm, hn, getElem?_map_range n _ θ.val θ.isLt, Option.getD_some,
      getElem?_map_range m _ t.val t.isLt, σ]
  have hzM : ((List.range m).map fun _ => (0 : ℚ)).length = m := by simp
  have hzNM : ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)).length = n * m :=
    flatMap_map_range_length n m _
  -- Helper to extract any row in `patLPDef (g, x).2`
  have hrow : ∀ r ∈ (patLPDef (g, x)).2,
      (∑ j : Fin (m + n * m + 1), r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2 := hy
  -- 1. Coverage bounds `0 ≤ c t ≤ 1`, and status pinning `xt = 0 → c t = 0`, `xt = 1 → c t = 1`
  have hc_ge0 : ∀ t : Fin m, 0 ≤ c t := by
    intro t
    have hmem : mkRow (basisVec (List.range m) t.val (-1))
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0 0 ∈
        (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; left; left; left; exact ⟨t.val, t.isLt, Or.inl (Or.inl (Or.inl rfl))⟩
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t.val t.isLt (-1) y,
      sum_zeroNM, zero_mul, add_zero, add_zero] at h
    linarith
  have hc_le1 : ∀ t : Fin m, c t ≤ 1 := by
    intro t
    have hmem : mkRow (basisVec (List.range m) t.val 1)
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0 1 ∈
        (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; left; left; left; exact ⟨t.val, t.isLt, Or.inl (Or.inl (Or.inr rfl))⟩
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t.val t.isLt 1 y,
      sum_zeroNM, zero_mul, add_zero, add_zero] at h
    linarith
  have hc_pin0 : ∀ t : Fin m, x[t.val]?.getD 0 = 0 → c t ≤ 0 := by
    intro t hxt
    have hmem : mkRow (basisVec (List.range m) t.val 1)
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0 0 ∈
        (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; left; left; left
      refine ⟨t.val, t.isLt, Or.inl (Or.inr ?_)⟩
      simp [hxt]
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t.val t.isLt 1 y,
      sum_zeroNM, zero_mul, add_zero, add_zero] at h
    linarith
  have hc_pin1 : ∀ t : Fin m, x[t.val]?.getD 0 = 1 → 1 ≤ c t := by
    intro t hxt
    have hmem : mkRow (basisVec (List.range m) t.val (-1))
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0 (-1) ∈
        (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; left; left; left
      refine ⟨t.val, t.isLt, Or.inr ?_⟩
      simp [hxt]
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t.val t.isLt (-1) y,
      sum_zeroNM, zero_mul, add_zero, add_zero] at h
    linarith
  -- 2. Coverage budget `∑ c t = g.1`
  have hc_sum : (∑ t : Fin m, c t) = (g.1 : ℚ) := by
    have hmem1 : mkRow ((List.range m).map fun _ => (1 : ℚ))
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0 (g.1 : ℚ) ∈
        (patLPDef (g, x)).2 := by
      simp [patLPDef, hm, hn]
    have hmem2 : mkRow ((List.range m).map fun _ => (-1 : ℚ))
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0 (-((g.1 : ℚ))) ∈
        (patLPDef (g, x)).2 := by
      simp [patLPDef, hm, hn]
    have h1 := hrow _ hmem1
    have h2 := hrow _ hmem2
    dsimp only [mkRow] at h1 h2
    rw [sum_block_row m n _ _ _ y (by simp) hzNM, sum_zeroNM, zero_mul, add_zero, add_zero] at h1 h2
    have hs1 : (∑ t : Fin m, ((List.range m).map fun _ => (1 : ℚ))[t.val]?.getD 0 * y[t.val]?.getD 0) =
        ∑ t : Fin m, c t := Finset.sum_congr rfl fun t _ => by
      rw [getElem?_map_range m _ t.val t.isLt]; simp [c]
    have hs2 : (∑ t : Fin m, ((List.range m).map fun _ => (-1 : ℚ))[t.val]?.getD 0 * y[t.val]?.getD 0) =
        -(∑ t : Fin m, c t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [getElem?_map_range m _ t.val t.isLt]; simp [c]
    rw [hs1] at h1; rw [hs2] at h2; linarith
  -- 3. Attacker strategy bounds, support, and simplex sum
  have hσ_ge0 : ∀ (θ : Fin n) (t : Fin m), 0 ≤ σ θ t := by
    intro θ t
    have hmem : mkRow ((List.range m).map fun _ => (0 : ℚ))
        (basisNM (List.range n) (List.range m) θ.val t.val (-1)) 0 0 ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; right
      exact ⟨θ.val, θ.isLt, t.val, t.isLt, Or.inl rfl⟩
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y hzM (by simp [basisNM]), sum_zero_map,
      sum_basisNM n m θ.isLt t.isLt (-1) y, zero_mul, zero_add, add_zero] at h
    linarith
  have hσ_marked : ∀ (θ : Fin n) (t : Fin m), 0 < σ θ t → isMarked g x (etaDef g) θ.val t.val = true := by
    intro θ t hpos
    by_contra hnm
    have hbf : isMarked g x (etaDef g) θ.val t.val = false := by cases hb : isMarked g x (etaDef g) θ.val t.val <;> simp_all
    have hmem : mkRow ((List.range m).map fun _ => (0 : ℚ))
        (basisNM (List.range n) (List.range m) θ.val t.val 1) 0 0 ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; right
      refine ⟨θ.val, θ.isLt, t.val, t.isLt, Or.inr ?_⟩
      simp [hbf]
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y hzM (by simp [basisNM]), sum_zero_map,
      sum_basisNM n m θ.isLt t.isLt 1 y, zero_mul, zero_add, add_zero] at h
    linarith
  have hσ_sum : ∀ θ : Fin n, (∑ t : Fin m, σ θ t) = 1 := by
    intro θ
    let posS := (List.range n).flatMap fun θ' => (List.range m).map fun _ => if decide (θ' = θ.val) then (1 : ℚ) else 0
    let negS := (List.range n).flatMap fun θ' => (List.range m).map fun _ => if decide (θ' = θ.val) then (-1 : ℚ) else 0
    have hmem1 : mkRow ((List.range m).map fun _ => (0 : ℚ)) posS 0 1 ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; exact ⟨θ.val, θ.isLt, Or.inl rfl⟩
    have hmem2 : mkRow ((List.range m).map fun _ => (0 : ℚ)) negS 0 (-1) ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; exact ⟨θ.val, θ.isLt, Or.inr rfl⟩
    have h1 := hrow _ hmem1
    have h2 := hrow _ hmem2
    dsimp only [mkRow] at h1 h2
    rw [sum_block_row m n _ _ _ y hzM (flatMap_map_range_length n m _), sum_zero_map,
      zero_mul, zero_add, add_zero] at h1 h2
    have hs1 : (∑ θ' : Fin n, ∑ t : Fin m, posS[θ'.val * m + t.val]?.getD 0 * σ θ' t) =
        ∑ t : Fin m, σ θ t := by
      rw [Finset.sum_eq_single θ]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [posS, getElem?_flatMap_map_range n m _ θ.isLt t.isLt]; simp
      · intro θ' _ hne; apply Finset.sum_eq_zero; intro t _
        have hne' : θ'.val ≠ θ.val := fun h => hne (Fin.ext h)
        simp only [posS, getElem?_flatMap_map_range n m _ θ'.isLt t.isLt]; simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ θ' : Fin n, ∑ t : Fin m, negS[θ'.val * m + t.val]?.getD 0 * σ θ' t) =
        -(∑ t : Fin m, σ θ t) := by
      rw [Finset.sum_eq_single θ]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [negS, getElem?_flatMap_map_range n m _ θ.isLt t.isLt]; simp
      · intro θ' _ hne; apply Finset.sum_eq_zero; intro t _
        have hne' : θ'.val ≠ θ.val := fun h => hne (Fin.ext h)
        simp only [negS, getElem?_flatMap_map_range n m _ θ'.isLt t.isLt]; simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ θ' : Fin n, ∑ t : Fin m, posS[θ'.val * m + t.val]?.getD 0 * σ θ' t) ≤ 1 at h1
    change (∑ θ' : Fin n, ∑ t : Fin m, negS[θ'.val * m + t.val]?.getD 0 * σ θ' t) ≤ -1 at h2
    rw [hs1] at h1; rw [hs2] at h2; linarith
  -- 4. Attacker best-response from costRows
  let uC (θ : Fin n) (t : Fin m) : ℚ :=
    (1 - c t) * (g.attackerPayoff θ t).1 + c t * (g.attackerPayoff θ t).2
  have htwo_u : ∀ (θ : Fin n) (a b : Fin m),
      (∑ k : Fin m, (twoPointVec (List.range m) a.val b.val
        ((g.attackerPayoff θ a).2 - (g.attackerPayoff θ a).1)
        (-((g.attackerPayoff θ b).2 - (g.attackerPayoff θ b).1)))[k.val]?.getD 0 * y[k.val]?.getD 0) ≤
        (g.attackerPayoff θ b).1 - (g.attackerPayoff θ a).1 →
      uC θ a ≤ uC θ b := by
    intro θ a b h
    rw [sum_twoPointVec a.val b.val a.isLt b.isLt _ _ y] at h
    by_cases hab : a.val = b.val
    · have : a = b := Fin.ext hab; subst this; exact le_rfl
    · rw [ite_eq_right hab] at h
      change ((g.attackerPayoff θ a).2 - (g.attackerPayoff θ a).1) * c a +
        (-((g.attackerPayoff θ b).2 - (g.attackerPayoff θ b).1)) * c b ≤
        (g.attackerPayoff θ b).1 - (g.attackerPayoff θ a).1 at h
      dsimp only [uC]; linarith
  have hatk_br : ∀ (θ : Fin n) (t s : Fin m), 0 < σ θ t → uC θ s ≤ uC θ t := by
    intro θ t s hpos
    have hmk_t := hσ_marked θ t hpos
    have hj_lt : bestTarget g x θ.val < m := (bestTarget_spec g hg x θ.val).1
    let j : Fin m := ⟨bestTarget g x θ.val, hj_lt⟩
    have hmem_s : mkRow (twoPointVec (List.range m) s.val j.val
        ((g.attackerPayoff θ s).2 - (g.attackerPayoff θ s).1)
        (-((g.attackerPayoff θ j).2 - (g.attackerPayoff θ j).1)))
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0
        ((g.attackerPayoff θ j).1 - (g.attackerPayoff θ s).1) ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range]
      left; right
      refine ⟨θ.val, θ.isLt, Or.inl ?_⟩
      refine List.mem_map.mpr ⟨s.val, List.mem_range.mpr s.isLt, ?_⟩
      simp only [j, attackerPayoff_eq]
    have hmem_t : mkRow (twoPointVec (List.range m) j.val t.val
        ((g.attackerPayoff θ j).2 - (g.attackerPayoff θ j).1)
        (-((g.attackerPayoff θ t).2 - (g.attackerPayoff θ t).1)))
        ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)) 0
        ((g.attackerPayoff θ t).1 - (g.attackerPayoff θ j).1) ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range]
      left; right
      refine ⟨θ.val, θ.isLt, Or.inr ⟨t.val, t.isLt, ?_⟩⟩
      simp only [hmk_t, ↓reduceIte, List.mem_singleton, j, attackerPayoff_eq]
    have hs := hrow _ hmem_s
    have ht := hrow _ hmem_t
    dsimp only [mkRow] at hs ht
    rw [sum_block_row m n _ _ _ y (by simp [twoPointVec]) hzNM, sum_zeroNM, zero_mul, add_zero, add_zero] at hs ht
    exact le_trans (htwo_u θ s j hs) (htwo_u θ j t ht)
  -- 5. Defender pressure inequalities from pressRows
  let gain (t : Fin m) : ℚ :=
    (∑ θ : Fin n, g.prior θ * σ θ t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
  have hpress_le : ∀ s : Fin m, c s < 1 → gain s ≤ lam := by
    intro s hlt
    have hne1 : x[s.val]?.getD 0 ≠ 1 := fun h => by linarith [hc_pin1 s h]
    let pPos := (List.range n).flatMap fun θ =>
      let pr := (g.2.2[θ]?.getD ((0 : ℚ), [])).1
      (List.range m).map fun j =>
        if decide (j = s.val) then pr * ((g.defenderPayoff s).2 - (g.defenderPayoff s).1) else 0
    have hmem : mkRow ((List.range m).map fun _ => (0 : ℚ)) pPos (-1) 0 ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range]
      right
      refine ⟨s.val, s.isLt, Or.inl ?_⟩
      simp only [hne1, decide_false, Bool.not_false, ↓reduceIte, List.mem_singleton, pPos, defenderPayoff_eq]
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y hzM (flatMap_map_range_length n m _), sum_zero_map, zero_add] at h
    have hsum : (∑ θ : Fin n, ∑ t : Fin m, pPos[θ.val * m + t.val]?.getD 0 * σ θ t) = gain s := by
      have h1 : ∀ θ : Fin n,
          (∑ t : Fin m, pPos[θ.val * m + t.val]?.getD 0 * σ θ t) =
            g.prior θ * σ θ s * ((g.defenderPayoff s).2 - (g.defenderPayoff s).1) := by
        intro θ
        rw [Finset.sum_eq_single s]
        · simp only [pPos, getElem?_flatMap_map_range n m _ θ.isLt s.isLt, Option.getD_some,
            decide_true, ↓reduceIte, prior_eq]; ring
        · intro t _ hne
          have hne' : t.val ≠ s.val := fun h => hne (Fin.ext h)
          simp only [pPos, getElem?_flatMap_map_range n m _ θ.isLt t.isLt, Option.getD_some,
            hne', decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h1, ← Finset.sum_mul, gain]
    change (∑ θ : Fin n, ∑ t : Fin m, pPos[θ.val * m + t.val]?.getD 0 * σ θ t) + (-1) * lam ≤ 0 at h
    rw [hsum] at h; linarith
  have hpress_ge : ∀ t : Fin m, 0 < c t → lam ≤ gain t := by
    intro t hpos
    have hne0 : x[t.val]?.getD 0 ≠ 0 := fun h => by linarith [hc_pin0 t h]
    let pNeg := (List.range n).flatMap fun θ =>
      let pr := (g.2.2[θ]?.getD ((0 : ℚ), [])).1
      (List.range m).map fun j =>
        if decide (j = t.val) then -(pr * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)) else 0
    have hmem : mkRow ((List.range m).map fun _ => (0 : ℚ)) pNeg 1 0 ∈ (patLPDef (g, x)).2 := by
      simp only [patLPDef, hm, hn, List.mem_append, List.mem_flatMap, List.mem_range]
      right
      refine ⟨t.val, t.isLt, Or.inr ?_⟩
      simp only [hne0, decide_false, Bool.not_false, ↓reduceIte, List.mem_singleton, pNeg, defenderPayoff_eq]
    have h := hrow _ hmem
    dsimp only [mkRow] at h
    rw [sum_block_row m n _ _ _ y hzM (flatMap_map_range_length n m _), sum_zero_map, zero_add] at h
    have hsum : (∑ θ : Fin n, ∑ j : Fin m, pNeg[θ.val * m + j.val]?.getD 0 * σ θ j) = -gain t := by
      have h1 : ∀ θ : Fin n,
          (∑ j : Fin m, pNeg[θ.val * m + j.val]?.getD 0 * σ θ j) =
            -(g.prior θ * σ θ t * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)) := by
        intro θ
        rw [Finset.sum_eq_single t]
        · simp only [pNeg, getElem?_flatMap_map_range n m _ θ.isLt t.isLt, Option.getD_some,
            decide_true, ↓reduceIte, prior_eq]; ring
        · intro j _ hne
          have hne' : j.val ≠ t.val := fun h => hne (Fin.ext h)
          simp only [pNeg, getElem?_flatMap_map_range n m _ θ.isLt j.isLt, Option.getD_some,
            hne', decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h1, Finset.sum_neg_distrib, ← Finset.sum_mul, gain]
    change (∑ θ : Fin n, ∑ j : Fin m, pNeg[θ.val * m + j.val]?.getD 0 * σ θ j) + 1 * lam ≤ 0 at h
    rw [hsum] at h; linarith
  -- Assemble `g.IsBayesNash (decodeDef (g, y))`
  refine ⟨by simp [decodeDef, hm, m], by simp [decodeDef, hn, n], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hcov_eq]; exact hc_sum
  · intro t; simp only [hcov_eq]; exact ⟨hc_ge0 t, hc_le1 t⟩
  · intro θ
    refine ⟨?_, ?_, ?_⟩
    · simp only [decodeDef, hm, hn, getElem?_map_range n _ θ.val θ.isLt, Option.getD_some,
        List.length_map, List.length_range, m]
    · simp only [hatk_eq]; exact hσ_sum θ
    · intro t; simp only [hatk_eq]; exact hσ_ge0 θ t
  · intro θ t s hpos
    simp only [hcov_eq, hatk_eq] at hpos ⊢
    exact hatk_br θ t s hpos
  · intro t s ht hs
    simp only [hcov_eq, hatk_eq] at ht hs ⊢
    exact le_trans (hpress_le s hs) (hpress_ge t ht)

end KintaliPatternDefs
