import Mathlib
import Conjectures.LogRank.TangentProtocol

namespace Conjectures.LogRank.SrrBaselineAux

private lemma rank_rect_le_one {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) (neg : Bool) :
    (Matrix.of (fun (i : Fin m) (j : Fin n) =>
      if i ∈ A ∧ j ∈ B then (if neg then (-1 : ℝ) else 1) else 0)).rank ≤ 1 := by
  let r : Fin m → ℝ := fun i => if i ∈ A then (if neg then (-1 : ℝ) else 1) else 0
  let c : Fin n → ℝ := fun j => if j ∈ B then 1 else 0
  have heq : Matrix.of (fun (i : Fin m) (j : Fin n) =>
      if i ∈ A ∧ j ∈ B then (if neg then (-1 : ℝ) else 1) else 0) =
      Matrix.of (fun i j => r i * c j) := by
    ext i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ B <;> simp [r, c, hi, hj]
  rw [heq]
  have hsub : LinearMap.range (Matrix.mulVecLin (Matrix.of (fun i j => r i * c j))) ≤
      Submodule.span ℝ {r} := by
    rintro _ ⟨v, rfl⟩
    have hmv : Matrix.mulVecLin (Matrix.of (fun i j => r i * c j)) v =
        (∑ j : Fin n, c j * v j) • r := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hmv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton r))
  have hfin : Module.finrank ℝ (Submodule.span ℝ ({r} : Set (Fin m → ℝ))) ≤ 1 := by
    have hcard := finrank_span_le_card (R := ℝ) ({r} : Set (Fin m → ℝ))
    simpa using hcard
  exact le_trans (Submodule.finrank_mono hsub) hfin

private lemma rank_add_le_aux {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (Matrix.mulVecLin (A + B)) ≤
      LinearMap.range (Matrix.mulVecLin A) ⊔ LinearMap.range (Matrix.mulVecLin B) := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ v)
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Matrix.mulVecLin A)) (LinearMap.range (Matrix.mulVecLin B))
  dsimp only [Matrix.rank]
  omega

private lemma rank_sum_le {m n ι : ℕ} (f : Fin ι → Matrix (Fin m) (Fin n) ℝ)
    (h1 : ∀ k, (f k).rank ≤ 1) :
    (∑ k : Fin ι, f k).rank ≤ ι := by
  have hgen : ∀ s : Finset (Fin ι), (∑ k ∈ s, f k).rank ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : Matrix.mulVecLin (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
        ext v i
        simp
      rw [Finset.sum_empty, Finset.card_empty, Matrix.rank, h0, LinearMap.range_zero, finrank_bot]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hadd := rank_add_le_aux (f a) (∑ k ∈ s, f k)
      have hfa := h1 a
      omega
  simpa using hgen Finset.univ

-- Node index at step d along path encoded by bits of k : ℕ (LSB first)
private def pathNode (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * pathNode k d + (k / 2 ^ d) % 2

private lemma pathNode_eq_step {m n : ℕ}
    (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool)
    (i : Fin m) (j : Fin n) (k : ℕ) (b : ℕ)
    (hmatch : ∀ d < b,
      (if (if owner (pathNode k d) then row (pathNode k d) i else col (pathNode k d) j) then 1 else 0) =
        (k / 2 ^ d) % 2) :
    ∀ d ≤ b,
      let step := fun v : ℕ => 2 * v + (if (if owner v then row v i else col v j) then 1 else 0)
      (step^[d]) 1 = pathNode k d := by
  intro d hd
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', ih (by omega), pathNode, hmatch d (by omega)]

private def encodePath {m n : ℕ}
    (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool)
    (i : Fin m) (j : Fin n) (b : ℕ) : ℕ :=
  let step := fun v : ℕ => 2 * v + (if (if owner v then row v i else col v j) then 1 else 0)
  ∑ d ∈ Finset.range b,
    (if (if owner ((step^[d]) 1) then row ((step^[d]) 1) i else col ((step^[d]) 1) j) then 1 else 0) * 2 ^ d

private lemma encodePath_lt {m n : ℕ}
    (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool)
    (i : Fin m) (j : Fin n) (b : ℕ) :
    encodePath owner row col i j b < 2 ^ b := by
  unfold encodePath
  dsimp only
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

private lemma eq_of_bits_eq : ∀ {b a c : ℕ}, a < 2 ^ b → c < 2 ^ b →
    (∀ d < b, (a / 2 ^ d) % 2 = (c / 2 ^ d) % 2) → a = c := by
  intro b
  induction b with
  | zero =>
    intro a c ha hc _
    simp at ha hc
    omega
  | succ b ih =>
    intro a c ha hc hbits
    have ha' : a / 2 < 2 ^ b := by rw [pow_succ'] at ha; omega
    have hc' : c / 2 < 2 ^ b := by rw [pow_succ'] at hc; omega
    have h0 := hbits 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hdiv : a / 2 = c / 2 := by
      apply ih ha' hc'
      intro d hd
      have h1 := hbits (d + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
      exact h1
    omega

private lemma sum_bits_div_mod (f : ℕ → ℕ) (hf : ∀ d, f d ≤ 1) (b : ℕ) :
    ∀ d < b, ((∑ t ∈ Finset.range b, f t * 2 ^ t) / 2 ^ d) % 2 = f d := by
  induction b with
  | zero => intro d hd; omega
  | succ b ih =>
    intro d hd
    rw [Finset.sum_range_succ]
    by_cases hdb : d < b
    · have hpow : 2 ^ b = 2 ^ d * 2 ^ (b - d) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdb)]
      have hdiv : (∑ t ∈ Finset.range b, f t * 2 ^ t + f b * 2 ^ b) / 2 ^ d =
          (∑ t ∈ Finset.range b, f t * 2 ^ t) / 2 ^ d + f b * 2 ^ (b - d) := by
        rw [hpow, ← mul_assoc, mul_comm (f b) (2 ^ d), mul_assoc,
            Nat.add_mul_div_left _ _ (pow_pos (by decide) d)]
      rw [hdiv]
      have heven : 2 ∣ f b * 2 ^ (b - d) := by
        have hpos : 1 ≤ b - d := by omega
        have : 2 ∣ 2 ^ (b - d) := dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_right this (f b)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, add_zero, Nat.mod_mod]
      exact ih d hdb
    · have hdeq : d = b := by omega
      subst hdeq
      have hsum_lt : ∑ t ∈ Finset.range d, f t * 2 ^ t < 2 ^ d := by
        clear ih
        induction d with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, pow_succ]
          have hprev := ihk (by omega) (by omega)
          have hfk : f k * 2 ^ k ≤ 2 ^ k := by
            simpa using Nat.mul_le_mul_right (2 ^ k) (hf k)
          omega
      rw [add_comm, mul_comm (f d) (2 ^ d), Nat.mul_add_div (pow_pos (by decide : 0 < 2) d),
          Nat.div_eq_of_lt hsum_lt, add_zero]
      have := hf d
      exact Nat.mod_eq_of_lt (by omega)

end Conjectures.LogRank.SrrBaselineAux

open Conjectures.LogRank.SrrBaselineAux in
theorem Conjectures.LogRank.SrrBaseline : (by
  classical
  exact
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∀ t : ℕ, (∃ (A : Fin t → Finset (Fin m)) (B : Fin t → Finset (Fin n)) (neg : Fin t → Bool),
    ∀ i j, M i j = ∑ k : Fin t, if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0) → ∃ u : ℕ, (u : ℝ) ≤ Real.exp (Real.exp (C * Real.rpow (Real.log (2+(t:ℝ))) (1-c))) ∧ ∃ (X : Fin u → Finset (Fin m)) (Y : Fin u → Finset (Fin n)) (color : Fin u → ℝ),
    (∀ i j, ∃! k, i ∈ X k ∧ j ∈ Y k) ∧
    ∀ k, ∀ i ∈ X k, ∀ j ∈ Y k, M i j = color k) := by
  classical
  obtain ⟨C, c, hC, hc, hclt, hTP⟩ := Conjectures.LogRank.TangentProtocol
  refine ⟨C, c, hC, hc, hclt, ?_⟩
  intro m n M hm hn hM t ⟨A, B, neg, hrepr⟩
  -- Step 1: M.rank ≤ t
  have hrank_le : M.rank ≤ t := by
    let f : Fin t → Matrix (Fin m) (Fin n) ℝ := fun k =>
      Matrix.of (fun i j => if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0)
    have hMeq : M = ∑ k : Fin t, f k := by
      ext i j
      rw [hrepr i j, Matrix.sum_apply]
      rfl
    rw [hMeq]
    exact rank_sum_le f (fun k => rank_rect_le_one (A k) (B k) (neg k))
  -- Step 2: Apply TangentProtocol
  obtain ⟨b, hb_le, owner, row, col, out, hout⟩ := hTP m n M hm hn hM
  -- Step 3: Set u = 2 ^ b and verify exponential bound
  refine ⟨2 ^ b, ?_, ?_⟩
  · have h2b : ((2 ^ b : ℕ) : ℝ) = Real.exp ((b : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [h2b]
    apply Real.exp_le_exp.mpr
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have h1 : (b : ℝ) * Real.log 2 ≤ (b : ℝ) := by nlinarith
    have hmono_log : Real.log (2 + (M.rank : ℝ)) ≤ Real.log (2 + (t : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have : (M.rank : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrank_le
      linarith
    have hlog_nonneg : 0 ≤ Real.log (2 + (M.rank : ℝ)) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (M.rank : ℝ) := Nat.cast_nonneg _; linarith)
    have hrpow_le : Real.rpow (Real.log (2 + (M.rank : ℝ))) (1 - c) ≤
        Real.rpow (Real.log (2 + (t : ℝ))) (1 - c) :=
      Real.rpow_le_rpow hlog_nonneg hmono_log (by linarith)
    have hexp_le : Real.exp (C * Real.rpow (Real.log (2 + (M.rank : ℝ))) (1 - c)) ≤
        Real.exp (C * Real.rpow (Real.log (2 + (t : ℝ))) (1 - c)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hC))
    exact le_trans h1 (le_trans hb_le hexp_le)
  -- Step 4: Construct 2^b disjoint monochromatic rectangles from leaf paths
  let bit : Fin (2 ^ b) → ℕ → Bool := fun k d => decide ((k.1 / 2 ^ d) % 2 = 1)
  let X : Fin (2 ^ b) → Finset (Fin m) := fun k =>
    Finset.univ.filter (fun i => ∀ d : Fin b, owner (pathNode k.1 d.1) = true → row (pathNode k.1 d.1) i = bit k d.1)
  let Y : Fin (2 ^ b) → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun j => ∀ d : Fin b, owner (pathNode k.1 d.1) = false → col (pathNode k.1 d.1) j = bit k d.1)
  let color : Fin (2 ^ b) → ℝ := fun k => out (pathNode k.1 b)
  refine ⟨X, Y, color, ?_, ?_⟩
  · intro i j
    let k₀ : Fin (2 ^ b) := ⟨encodePath owner row col i j b, encodePath_lt owner row col i j b⟩
    let step : ℕ → ℕ := fun v => 2 * v + (if (if owner v then row v i else col v j) then 1 else 0)
    have hbits_k₀ : ∀ d < b,
        (k₀.1 / 2 ^ d) % 2 =
          if (if owner ((step^[d]) 1) then row ((step^[d]) 1) i else col ((step^[d]) 1) j) then 1 else 0 := by
      intro d hd
      exact sum_bits_div_mod
        (fun t => if (if owner ((step^[t]) 1) then row ((step^[t]) 1) i else col ((step^[t]) 1) j) then 1 else 0)
        (fun t => by split_ifs <;> omega) b d hd
    have hnode_k₀ : ∀ d ≤ b, pathNode k₀.1 d = (step^[d]) 1 := by
      intro d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [pathNode, ih (by omega), Function.iterate_succ_apply', hbits_k₀ d (by omega)]
    have hk₀_mem : i ∈ X k₀ ∧ j ∈ Y k₀ := by
      constructor
      · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
        intro d hown
        have hb := hbits_k₀ d.1 d.2
        rw [← hnode_k₀ d.1 (le_of_lt d.2), hown] at hb
        simp only [ite_true] at hb
        dsimp only [bit]
        rw [hb]
        cases row (pathNode k₀.1 d.1) i <;> decide
      · simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        intro d hown
        have hb := hbits_k₀ d.1 d.2
        rw [← hnode_k₀ d.1 (le_of_lt d.2), hown] at hb
        simp only [Bool.false_eq_true, ite_false] at hb
        dsimp only [bit]
        rw [hb]
        cases col (pathNode k₀.1 d.1) j <;> decide
    refine ⟨k₀, hk₀_mem, ?_⟩
    rintro k ⟨hiX, hjY⟩
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hiX hjY
    have hmatch_k : ∀ d < b,
        (if (if owner (pathNode k.1 d) then row (pathNode k.1 d) i else col (pathNode k.1 d) j) then 1 else 0) =
          (k.1 / 2 ^ d) % 2 := by
      intro d hd
      have hmod2 : (k.1 / 2 ^ d) % 2 = 0 ∨ (k.1 / 2 ^ d) % 2 = 1 := by omega
      cases hown : owner (pathNode k.1 d)
      · have hcol := hjY ⟨d, hd⟩ hown
        simp only [Bool.false_eq_true, ite_false, hcol, bit]
        rcases hmod2 with h0 | h1
        · simp [h0]
        · simp [h1]
      · have hrow := hiX ⟨d, hd⟩ hown
        simp only [ite_true, hrow, bit]
        rcases hmod2 with h0 | h1
        · simp [h0]
        · simp [h1]
    have hnode_k : ∀ d ≤ b, (step^[d]) 1 = pathNode k.1 d :=
      pathNode_eq_step owner row col i j k.1 b hmatch_k
    have hbits_eq : ∀ d < b, (k.1 / 2 ^ d) % 2 = (k₀.1 / 2 ^ d) % 2 := by
      intro d hd
      rw [← hmatch_k d hd, ← hnode_k d (le_of_lt hd), hbits_k₀ d hd]
    apply Fin.ext
    exact eq_of_bits_eq k.2 k₀.2 hbits_eq
  · intro k i hiX j hjY
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hiX hjY
    have hmatch_k : ∀ d < b,
        (if (if owner (pathNode k.1 d) then row (pathNode k.1 d) i else col (pathNode k.1 d) j) then 1 else 0) =
          (k.1 / 2 ^ d) % 2 := by
      intro d hd
      have hmod2 : (k.1 / 2 ^ d) % 2 = 0 ∨ (k.1 / 2 ^ d) % 2 = 1 := by omega
      cases hown : owner (pathNode k.1 d)
      · have hcol := hjY ⟨d, hd⟩ hown
        simp only [Bool.false_eq_true, ite_false, hcol, bit]
        rcases hmod2 with h0 | h1
        · simp [h0]
        · simp [h1]
      · have hrow := hiX ⟨d, hd⟩ hown
        simp only [ite_true, hrow, bit]
        rcases hmod2 with h0 | h1
        · simp [h0]
        · simp [h1]
    have hnode_k := pathNode_eq_step owner row col i j k.1 b hmatch_k b le_rfl
    have hout_ij := hout i j
    dsimp only at hout_ij hnode_k
    rw [hout_ij, hnode_k]
