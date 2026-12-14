import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.RingTheory.Int.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- The closed subgrid count below is our earlier proof, commit 799dd9a54.
namespace SubgridDetails
open scoped Classical
noncomputable section

open Finset

private noncomputable def lrGrid (d : ℕ) (a : ℝ) (j : Fin d) : ℝ :=
  Int.fract (a + (j.val : ℝ) / (d : ℝ))

private lemma lr_unique {d : ℕ} (i j : Fin d)
    (h : (d : ℤ) ∣ (i.val : ℤ) - j.val) : i = j := by
  apply Fin.ext
  by_contra hn
  have hpos : 0 < ((i.val : ℤ) - j.val).natAbs := by omega
  have := Nat.le_of_dvd hpos (Int.natCast_dvd.mp h)
  omega

private lemma lr_grid_inj {d : ℕ} (hd : 0 < d) (a : ℝ) :
    Function.Injective (lrGrid d a) := by
  intro i j hij
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp hij
  apply lr_unique
  refine ⟨z, ?_⟩
  have h : (i.val : ℝ) - j.val = (d : ℝ) * z := by
    field_simp at hz
    linarith
  exact_mod_cast h

-- A signed numerator is reduced using Euclidean division, also for negative speeds.
private def lrResidue {d : ℕ} (hd : 0 < d) (x : ℤ) : Fin d :=
  ⟨(x % (d : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (show 0 < (d : ℤ) by exact_mod_cast hd)
    omega⟩

private lemma lr_residue_dvd {d : ℕ} (hd : 0 < d) (x : ℤ) :
    (d : ℤ) ∣ x - ((lrResidue hd x).val : ℤ) := by
  refine ⟨x / (d : ℤ), ?_⟩
  dsimp [lrResidue]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (d : ℤ) ≠ 0))]
  linarith only [Int.emod_add_mul_ediv x (d : ℤ)]

private lemma lr_permute {d : ℕ} (hd : 0 < d) (u : ℤ) (hu : IsCoprime (d : ℤ) u) :
    Function.Bijective (fun j : Fin d => lrResidue hd (u * (j.val : ℤ))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro i j hij
  have hi := lr_residue_dvd hd (u * (i.val : ℤ))
  have hj := lr_residue_dvd hd (u * (j.val : ℤ))
  dsimp only at hij
  rw [hij] at hi
  apply lr_unique
  apply hu.dvd_of_dvd_mul_left
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hi hj

-- Write the full time index as d times a block number plus its residue.
private lemma lr_count {h c d : ℕ} (hd : 0 < d) (hcd : h = c * d)
    (a : ℝ) (u : ℤ) (hu : IsCoprime (d : ℤ) u)
    (W : ℝ → Prop) [DecidablePred W] :
    (univ.filter (fun k : Fin h =>
        W (Int.fract (a + (u : ℝ) * k.val / (d : ℝ))))).card =
      c * (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
  subst h
  let e : Fin d ≃ Fin d := Equiv.ofBijective _ (lr_permute hd u hu)
  have step (i : Fin c) (j : Fin d) :
      Int.fract (a + (u : ℝ) * (finProdFinEquiv (i, j)).val / (d : ℝ)) =
        lrGrid d a (e j) := by
    have hz : (d : ℤ) ∣ u * (j.val : ℤ) - ((e j).val : ℤ) := lr_residue_dvd hd _
    obtain ⟨n, hn⟩ := hz
    have hreal : (u : ℝ) * j.val - (e j).val = (d : ℝ) * n := by exact_mod_cast hn
    apply Int.fract_eq_fract.mpr
    refine ⟨n + u * i.val, ?_⟩
    rw [finProdFinEquiv_apply_val]
    push_cast
    field_simp
    linarith only [hreal]
  rw [Finset.card_filter, ← Equiv.sum_comp (finProdFinEquiv (m := c) (n := d)),
    Fintype.sum_prod_type]
  calc
    _ = ∑ _i : Fin c, (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.card_filter]
      apply Fintype.sum_equiv e
      intro j
      rw [step]
    _ = _ := by simp

-- Lift the closed arc across zero to one interval of length d/10 on the integer line.
private lemma lr_arc {d : ℕ} (hd : 0 < d) (a : ℝ) :
    (univ.filter (fun j : Fin d =>
      lrGrid d a j ≤ 1 / 20 ∨ 19 / 20 ≤ lrGrid d a j)).card ≤ d / 10 + 1 := by
  let x : Fin d → ℝ := fun j => a + (j.val : ℝ) / (d : ℝ)
  let z : Fin d → ℤ := fun j =>
    if Int.fract (x j) ≤ 1 / 20 then ⌊x j⌋ else ⌊x j⌋ + 1
  let J : Fin d → ℤ := fun j => (j.val : ℤ) - (d : ℤ) * z j
  let lo : ℝ := (-1 / 20 - a) * (d : ℝ)
  let hi : ℝ := (1 / 20 - a) * (d : ℝ)
  have bound : (Finset.Icc ⌈lo⌉ ⌊hi⌋).card ≤ d / 10 + 1 := by
    have hreal : 10 * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ (d : ℝ) := by
      have heq : 10 * (hi - lo) = (d : ℝ) := by dsimp [hi, lo]; ring
      linarith only [Int.floor_le hi, Int.le_ceil lo, heq]
    have hz : 10 * (⌊hi⌋ - ⌈lo⌉) ≤ (d : ℤ) := by exact_mod_cast hreal
    rw [Int.card_Icc]
    omega
  refine le_trans (Finset.card_le_card_of_injOn J ?_ ?_) bound
  · intro j hj
    have hj' : Int.fract (x j) ≤ 1 / 20 ∨ 19 / 20 ≤ Int.fract (x j) :=
      (Finset.mem_filter.mp hj).2
    have hcent : -1 / 20 ≤ x j - (z j : ℝ) ∧ x j - (z j : ℝ) ≤ 1 / 20 := by
      dsimp only [z]
      split
      · rename_i h
        change -1 / 20 ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ 1 / 20
        exact ⟨le_trans (by norm_num) (Int.fract_nonneg _), h⟩
      · rename_i h
        have h1 := hj'.resolve_left h
        have h2 := Int.fract_lt_one (x j)
        unfold Int.fract at h1 h2
        push_cast
        constructor <;> linarith only [h1, h2]
    have hx : (x j - (z j : ℝ)) * d = a * d + (J j : ℝ) := by
      dsimp [x, J]
      push_cast
      field_simp
      ring
    have hp : 0 ≤ (d : ℝ) := by positivity
    apply Finset.mem_Icc.mpr
    refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · dsimp [lo]
      linarith only [hx, mul_le_mul_of_nonneg_right hcent.1 hp]
    · dsimp [hi]
      linarith only [hx, mul_le_mul_of_nonneg_right hcent.2 hp]
  · intro i _ j _ he
    apply lr_unique
    exact ⟨z i - z j, by dsimp only [J] at he; rw [mul_sub]; linarith only [he]⟩


private theorem localFace : (by
  classical
  exact ∀ (g L : ℕ) (v : ℤ) (a : ℝ), 0 < g → 0 < L → L ∣ g →
    let h := g / L
    let d := g / Nat.gcd g ((L : ℤ) * v).natAbs
    let phase : Fin h → ℝ := fun k =>
      Int.fract (a + (L : ℝ) * (v : ℝ) * (k.val : ℝ) / (g : ℝ))
    let bad := Finset.univ.filter (fun k : Fin h =>
      phase k ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ phase k)
    0 < d ∧ d ∣ h ∧
    (∀ y : ℝ, (Finset.univ.filter (fun k : Fin h => phase k = y)).card =
      if ∃ j : Fin d, Int.fract (a + (j.val : ℝ) / (d : ℝ)) = y
      then h / d else 0) ∧
    bad.card ≤ (h / d) * (d / 10 + 1) ∧
    (bad.card : ℝ) / (h : ℝ) ≤ (1 : ℝ) / 10 + 1 / (d : ℝ)) := by
  classical
  intro g L v a hg hL hdiv h d phase bad
  let c := Nat.gcd h v.natAbs
  let u := v / (c : ℤ)
  have hgL : g = L * h := (Nat.mul_div_cancel' hdiv).symm
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hg hdiv) hL
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hh
  have hcv : (c : ℤ) ∣ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hch : c ∣ h := Nat.gcd_dvd_left _ _
  have hred : d = h / c := by
    change g / Nat.gcd g ((L : ℤ) * v).natAbs = h / Nat.gcd h v.natAbs
    rw [Int.natAbs_mul, Int.natAbs_natCast, hgL, Nat.gcd_mul_left,
      Nat.mul_div_mul_left _ _ hL]
  have hd : 0 < d := hred.symm ▸ Nat.div_pos (Nat.le_of_dvd hh hch) hc
  have hcd : h = c * d := by rw [hred, Nat.mul_div_cancel' hch]
  have hdh : d ∣ h := ⟨c, by rw [mul_comm, ← hcd]⟩
  have hquot : h / d = c := by rw [hcd, Nat.mul_div_cancel _ hd]
  have hu : IsCoprime (d : ℤ) u := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hred]
    dsimp only [u]
    rw [Int.natAbs_ediv_of_dvd hcv, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hc
  have hr (k : Fin h) : (L : ℝ) * (v : ℝ) * k.val / (g : ℝ) =
      (u : ℝ) * k.val / (d : ℝ) := by
    have hv : (v : ℝ) = (u : ℝ) * c := by
      exact_mod_cast (Int.ediv_mul_cancel hcv).symm
    have he : (g : ℝ) = (L : ℝ) * (c * (d : ℝ)) := by
      exact_mod_cast (hgL.trans (congrArg (L * ·) hcd))
    rw [hv, he]
    field_simp
  have counts (W : ℝ → Prop) [DecidablePred W] :
      (univ.filter (fun k : Fin h => W (phase k))).card =
        c * (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
    simp only [phase, hr]
    exact lr_count hd hcd a u hu W
  have hb : bad.card ≤ c * (d / 10 + 1) := by
    unfold bad
    rw [counts (fun y => y ≤ 1 / 20 ∨ 19 / 20 ≤ y)]
    exact Nat.mul_le_mul_left _ (lr_arc hd a)
  refine ⟨hd, hdh, ?_, hquot.symm ▸ hb, ?_⟩
  · intro y
    rw [counts (fun x => x = y), hquot]
    split
    · rename_i hmem
      obtain ⟨j, hj⟩ := hmem
      change lrGrid d a j = y at hj
      have heq : (univ.filter (fun i : Fin d => lrGrid d a i = y)) = {j} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hj]
        exact (lr_grid_inj hd a).eq_iff
      rw [heq, card_singleton, mul_one]
    · rename_i hmem
      have heq : (univ.filter (fun i : Fin d => lrGrid d a i = y)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hmem ⟨i, (mem_filter.mp hi).2⟩
      rw [heq, card_empty, mul_zero]
  · have hdb : ((d / 10 : ℕ) : ℝ) * 10 ≤ (d : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self d 10
    have hreal : (bad.card : ℝ) ≤ (c : ℝ) * (((d / 10 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hb
    have hval : (h : ℝ) = (c : ℝ) * d := by exact_mod_cast hcd
    apply (div_le_iff₀ (by positivity : 0 < (h : ℝ))).mpr
    rw [hval]
    refine hreal.trans ?_
    calc
      _ ≤ (c : ℝ) * ((d : ℝ) / 10 + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = _ := by field_simp

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from yuukiyuri-code, goldbach-proofs c17d9a413b4b59ad0eb52eae98843a8b181da68a.
-- The bisection and counting helpers are from LargePeriodBinaryWitness.lean.
-- We retain the search conclusion only and supply our own grid count above.
private def perS (n : ℕ) (m a b : ℤ) : ℤ :=
  ∑ k ∈ Finset.range n, (a * (k : ℤ) + b) / m

private theorem budgetBisect (h : ℕ) (P : ℕ → ℤ) (hh : 0 < h)
    (hP : P h - P 0 < (h : ℤ)) :
    ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
      lo 0 = 0 ∧ hi 0 = h ∧ 2 ^ depth < 2 * h ∧
      (∀ j ≤ depth, lo j < hi j ∧ hi j ≤ h ∧
        P (hi j) - P (lo j) < (hi j : ℤ) - (lo j : ℤ)) ∧
      (∀ j < depth,
        let mid := (lo j + hi j) / 2
        ((lo (j+1) = lo j ∧ hi (j+1) = mid) ∨
          (lo (j+1) = mid ∧ hi (j+1) = hi j))) ∧
      hi depth = lo depth + 1 := by
  let prepend (a : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
    Nat.casesOn (motive := fun _ => ℕ) j a f
  have go : ∀ (n l u : ℕ), u - l = n → l < u → u ≤ h →
      P u - P l < (u : ℤ) - (l : ℤ) →
      ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
        lo 0 = l ∧ hi 0 = u ∧ 2 ^ depth < 2 * n ∧
        (∀ j ≤ depth, lo j < hi j ∧ hi j ≤ h ∧
          P (hi j) - P (lo j) < (hi j : ℤ) - (lo j : ℤ)) ∧
        (∀ j < depth,
          let mid := (lo j + hi j) / 2
          ((lo (j+1) = lo j ∧ hi (j+1) = mid) ∨
            (lo (j+1) = mid ∧ hi (j+1) = hi j))) ∧
        hi depth = lo depth + 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l u hlen hlu huh hbudget
      by_cases hone : u = l + 1
      · refine ⟨0, fun _ => l, fun _ => u, rfl, rfl, ?_, ?_, ?_, hone⟩
        · rw [pow_zero]
          omega
        · exact fun _ _ => ⟨hlu, huh, hbudget⟩
        · intro j hj
          omega
      let m := (l + u) / 2
      obtain ⟨a, b, hside, hcost⟩ :
          ∃ a b : ℕ, ((a = l ∧ b = m) ∨ (a = m ∧ b = u)) ∧
            P b - P a < (b : ℤ) - (a : ℤ) := by
        by_cases hleft : P m - P l < (m : ℤ) - (l : ℤ)
        · exact ⟨l, m, Or.inl ⟨rfl, rfl⟩, hleft⟩
        · exact ⟨m, u, Or.inr ⟨rfl, rfl⟩, by omega⟩
      have hs : a < b ∧ b ≤ h ∧ b - a < n ∧ 2 * (b - a) ≤ n + 1 := by
        rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [m] <;> omega
      obtain ⟨d, lo, hi, hlo, hhi, hpow, hvalid, hstep, hend⟩ :=
        ih (b - a) hs.2.2.1 a b rfl hs.1 hs.2.1 hcost
      refine ⟨d + 1, prepend l lo, prepend u hi, rfl, rfl, ?_, ?_, ?_, hend⟩
      · have hlt : 2 ^ d < n := by
          cases d with
          | zero =>
            rw [pow_zero]
            omega
          | succ k =>
            rw [pow_succ] at hpow ⊢
            omega
        rw [pow_succ]
        omega
      · intro j hj
        cases j with
        | zero => exact ⟨hlu, huh, hbudget⟩
        | succ k => exact hvalid k (Nat.le_of_succ_le_succ hj)
      · intro j hj
        cases j with
        | zero =>
          change (lo 0 = l ∧ hi 0 = m) ∨ (lo 0 = m ∧ hi 0 = u)
          rw [hlo, hhi]
          exact hside
        | succ k => exact hstep k (Nat.lt_of_succ_lt_succ hj)
  exact go h 0 h (Nat.sub_zero h) hh le_rfl (by simpa using hP)

private theorem perDivIn (x m q : ℤ) (hm : 0 < m)
    (hl : q * m ≤ x) (hu : x < (q + 1) * m) : x / m = q := by
  have ha := (Int.le_ediv_iff_mul_le hm).mpr hl
  have hb : ¬ q + 1 ≤ x / m := fun he =>
    (not_le_of_gt hu) ((Int.le_ediv_iff_mul_le hm).mp he)
  omega

private theorem perTail (x g : ℤ) (hg : 0 < g) :
    (x + g) / (20 * g) - (x - g - 1) / (20 * g) =
      if x % (20 * g) ≤ g ∨ 19 * g ≤ x % (20 * g) then 1 else 0 := by
  have hm : 0 < 20 * g := by omega
  have hl := Int.emod_nonneg x hm.ne'
  have hu := Int.emod_lt_of_pos x hm
  have he := Int.ediv_mul_add_emod x (20 * g)
  have hp : (x + g) / (20 * g) =
      if 19 * g ≤ x % (20 * g) then x / (20 * g) + 1 else x / (20 * g) := by
    split <;> apply perDivIn _ _ _ hm <;> linarith
  have hn : (x - g - 1) / (20 * g) =
      if x % (20 * g) ≤ g then x / (20 * g) - 1 else x / (20 * g) := by
    split <;> apply perDivIn _ _ _ hm <;> linarith
  rw [hp, hn]
  split_ifs <;> omega

private theorem perCount (n g : ℕ) (s a : ℤ) (hg : 0 < g) :
    perS n (20 * (g : ℤ)) s (a + g) - perS n (20 * (g : ℤ)) s (a - g - 1) =
      (((Finset.range n).filter (fun k : ℕ =>
        (a + s * (k : ℤ)) % (20 * (g : ℤ)) ≤ g ∨
        19 * (g : ℤ) ≤ (a + s * (k : ℤ)) % (20 * (g : ℤ)))).card : ℤ) := by
  unfold perS
  rw [← Finset.sum_sub_distrib, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [show s * (k : ℤ) + (a + g) = a + s * k + g by ring,
      show s * (k : ℤ) + (a - g - 1) = a + s * k - g - 1 by ring]
  exact perTail _ _ (by exact_mod_cast hg)

private theorem perPhase (g L k : ℕ) (v a : ℤ) (hg : 0 < g) :
    let z := a + 20 * (L : ℤ) * v * (k : ℤ)
    let t := Int.fract ((a : ℝ) / (20 * (g : ℝ)) + (L : ℝ) * (v : ℝ) * (k : ℝ) / (g : ℝ))
    (z % (20 * (g : ℤ)) ≤ g ∨ 19 * (g : ℤ) ≤ z % (20 * (g : ℤ))) ↔
      (t ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ t) := by
  intro z t
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hm : 0 < 20 * (g : ℝ) := by positivity
  have hf := Int.fract_div_intCast_eq_div_intCast_mod (k := ℝ) (m := z) (n := 20 * g)
  push_cast at hf
  have ht : t = (↑(z % (20 * (g : ℤ))) : ℝ) / (20 * (g : ℝ)) := by
    rw [← hf]
    unfold t
    congr 1
    unfold z
    push_cast
    field_simp
  rw [ht, div_le_iff₀ hm, le_div_iff₀ hm,
      show (1 : ℝ) / 20 * (20 * (g : ℝ)) = g by ring,
      show (19 : ℝ) / 20 * (20 * (g : ℝ)) = 19 * (g : ℝ) by ring]
  norm_cast

private theorem perCard (n : ℕ) (p : ℕ → Prop) (q : Fin n → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ k : Fin n, p k.val ↔ q k) :
    ((Finset.range n).filter p).card = (Finset.univ.filter q).card := by
  symm
  refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt,
      (h k).mpr (Finset.mem_filter.mp hk).2⟩
  · intro i _ j _ he
    exact Fin.ext he
  · intro k hk
    obtain ⟨hk', hpk⟩ := Finset.mem_filter.mp hk
    let j : Fin n := ⟨k, Finset.mem_range.mp hk'⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (h j).mp hpk⟩, rfl⟩

private theorem perSmall (r d h c : ℕ) (hr : r ≤ 9) (hh : 0 < h)
    (hd : 0 < d) (hdh : d ∣ h) (ht : 10 * r / (10 - r) < d)
    (hc : c ≤ h / d * (d / 10 + 1)) : r * c < h := by
  have ht' := (Nat.div_lt_iff_lt_mul (by omega : 0 < 10 - r)).mp ht
  rw [Nat.mul_sub] at ht'
  have hq : r * (d / 10 + 1) < d := by
    have hu := Nat.mul_le_mul_left r (Nat.div_mul_le_self d 10)
    have hv : 10 * r + d * r < d * 10 := by omega
    nlinarith
  have hp := Nat.div_pos (Nat.le_of_dvd hh hdh) hd
  calc
    r * c ≤ r * (h / d * (d / 10 + 1)) := Nat.mul_le_mul_left _ hc
    _ = h / d * (r * (d / 10 + 1)) := by ring
    _ < h / d * d := Nat.mul_lt_mul_of_pos_left hq hp
    _ = h := Nat.div_mul_cancel hdh

theorem binaryGrid : (by
  classical
  exact
    let S : ℕ → ℤ → ℤ → ℤ → ℤ := fun n m a b =>
      ∑ k ∈ Finset.range n, (a * (k : ℤ) + b) / m
    (∀ (r g L : ℕ) (v a : Fin r → ℤ), 1 ≤ r → r ≤ 9 →
      0 < g → 0 < L → L ∣ g →
      let h := g / L
      let d : Fin r → ℕ := fun i => g / Nat.gcd g ((L : ℤ) * v i).natAbs
      let m : ℤ := 20 * (g : ℤ)
      let step : Fin r → ℤ := fun i => 20 * (L : ℤ) * v i
      let residue : Fin r → ℕ → ℤ := fun i k => (a i + step i * (k : ℤ)) % m
      let bad : Fin r → ℕ → Prop := fun i k =>
        residue i k ≤ (g : ℤ) ∨ 19 * (g : ℤ) ≤ residue i k
      let B : Fin r → ℕ → ℤ := fun i n =>
        S n m (step i) (a i + (g : ℤ)) - S n m (step i) (a i - (g : ℤ) - 1)
      let budget : ℕ → ℕ → ℤ := fun l u => ∑ i, (B i u - B i l)
      (∀ i, 10 * r / (10 - r) < d i) →
      (∀ (i : Fin r) (n : ℕ), n ≤ h →
        B i n = ((Finset.range n).filter (bad i)).card) ∧
      ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
        lo 0 = 0 ∧ hi 0 = h ∧ 2 ^ depth < 2 * h ∧
        (∀ j ≤ depth, lo j < hi j ∧ hi j ≤ h ∧
          budget (lo j) (hi j) < (hi j : ℤ) - (lo j : ℤ)) ∧
        (∀ j < depth,
          let mid := (lo j + hi j) / 2
          ((lo (j+1) = lo j ∧ hi (j+1) = mid) ∨
            (lo (j+1) = mid ∧ hi (j+1) = hi j))) ∧
        hi depth = lo depth + 1 ∧ (∀ i, ¬ bad i (lo depth)))) := by
  classical
  intro S r g L v a hr hr9 hg hL hLg h d m step residue bad B budget hd
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hg hLg) hL
  have hcount : ∀ (i : Fin r) (n : ℕ),
      B i n = ((Finset.range n).filter (bad i)).card := by
    intro i n
    exact perCount n g (step i) (a i) hg
  refine ⟨fun i n _ => hcount i n, ?_⟩
  have hsingle : ∀ i, r * ((Finset.range h).filter (bad i)).card < h := by
    intro i
    have hf := localFace g L (v i) ((a i : ℝ) / (20 * (g : ℝ))) hg hL hLg
    refine perSmall r (d i) h _ hr9 hh hf.1 hf.2.1 (hd i) ?_
    refine le_trans (le_of_eq ?_) hf.2.2.2.1
    apply perCard
    intro k
    exact perPhase g L k.val (v i) (a i) hg
  let P : ℕ → ℤ := fun n => ∑ i, B i n
  have hP0 : P 0 = 0 := by
    unfold P
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [hcount]
    simp
  have hP : P h - P 0 < (h : ℤ) := by
    rw [hP0, sub_zero]
    have hsum : (∑ i, (r : ℤ) * B i h) < ∑ _i : Fin r, (h : ℤ) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ?_
      intro i _
      rw [hcount]
      exact_mod_cast hsingle i
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    exact lt_of_mul_lt_mul_left hsum (by positivity)
  obtain ⟨depth, lo, hi, hlo, hhi, hpow, htrace, hcut, hlast⟩ := budgetBisect h P hh hP
  refine ⟨depth, lo, hi, hlo, hhi, hpow, ?_, hcut, hlast, ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂, h₃⟩ := htrace j hj
    refine ⟨h₁, h₂, ?_⟩
    unfold budget
    rw [Finset.sum_sub_distrib]
    exact h₃
  · intro i hbad
    have hk := (htrace depth le_rfl).2.2
    rw [hlast] at hk
    unfold P at hk
    rw [← Finset.sum_sub_distrib] at hk
    have hs : ∀ j n, B j (n + 1) - B j n = if bad j n then (1 : ℤ) else 0 := by
      intro j n
      rw [hcount, hcount, Finset.natCast_card_filter, Finset.natCast_card_filter,
        Finset.sum_range_succ, add_sub_cancel_left]
    have hb : B i (lo depth + 1) - B i (lo depth) ≤
        ∑ j, (B j (lo depth + 1) - B j (lo depth)) := by
      refine Finset.single_le_sum (f := fun j => B j (lo depth + 1) - B j (lo depth))
        ?_ (Finset.mem_univ i)
      intro j _
      rw [hs]
      split <;> omega
    have hc := lt_of_le_of_lt hb hk
    rw [hs] at hc
    split at hc <;> omega

end
end SubgridDetails

namespace PinnedBranch
open Finset
open scoped Classical
noncomputable section

abbrev I := Fin 19

def free (f : I → Fin 3) := univ.filter (fun i => f i = 0)
def edge (f : I → Fin 3) (i : I) : ℕ := if f i = 1 then 1 else 19
def pins (v : I → ℕ) (f : I → Fin 3) :=
  List.ofFn (fun i => if f i = 0 then 0 else v i)
def divisor (v : I → ℕ) (f : I → Fin 3) := (pins v f).foldl Nat.gcd 0
def compat (v : I → ℕ) (f : I → Fin 3) (g c : ℕ) : Prop :=
  c < 20 ∧ ∀ i, f i ≠ 0 → (c * (v i / g)) % 20 = edge f i
abbrev good (v : I → ℕ) (g c : ℕ) (i : I) (j : ℕ) : Prop :=
  g < ((c + 20 * j) * v i) % (20 * g) ∧ ((c + 20 * j) * v i) % (20 * g) < 19 * g
def time (g c j : ℕ) : ℝ := ((c + 20 * j : ℕ) : ℝ) / (20 * (g : ℝ))
def hit (v : I → ℕ) (f : I → Fin 3) (t : ℝ) : Prop :=
  0 < t ∧ ∀ i,
    let z := Int.fract ((v i : ℝ) * t)
    if f i = 0 then 1 / 20 < z ∧ z < 19 / 20 else z = (edge f i : ℝ) / 20

lemma gcd_dvd (l : List ℕ) (x a : ℕ) (ha : a = x ∨ a ∈ l) :
    l.foldl Nat.gcd x ∣ a := by
  induction l generalizing x a with
  | nil => simp at ha; simp [ha]
  | cons b l ih =>
    rw [List.foldl_cons]
    have h := ih (x.gcd b) (x.gcd b) (Or.inl rfl)
    rcases ha with rfl | ha
    · exact h.trans (Nat.gcd_dvd_left _ _)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact h.trans (Nat.gcd_dvd_right _ _)
      · exact ih _ _ (Or.inr ha)

lemma gcd_closed (P : ℕ → Prop) (step : ∀ a b, P a → P b → P (a.gcd b))
    (l : List ℕ) (x : ℕ) (hx : P x) (hl : ∀ a ∈ l, P a) : P (l.foldl Nat.gcd x) := by
  induction l generalizing x with
  | nil => exact hx
  | cons b l ih =>
    exact ih _ (step _ _ hx (hl _ (List.mem_cons_self ..)))
      (fun a ha => hl a (List.mem_cons_of_mem _ ha))

variable {v : I → ℕ} {f : I → Fin 3} {g c : ℕ}

lemma pinned (h : (free f).card ≤ 9) : ∃ i, f i ≠ 0 := by
  by_contra! hx
  simp [free,hx,I] at h

lemma divides (i : I) (hi : f i ≠ 0) : divisor v f ∣ v i := by
  apply gcd_dvd _ _ _ (Or.inr ?_)
  exact List.mem_ofFn.mpr ⟨i,ite_eq_right hi⟩

lemma gpos (hv : ∀ i, 0 < v i) (h : (free f).card ≤ 9) : 0 < divisor v f := by
  obtain ⟨i,hi⟩ := pinned h
  exact Nat.pos_of_dvd_of_pos (divides i hi) (hv i)

lemma gcd_pins (P : ℕ → Prop) (h0 : P 0)
    (step : ∀ a b, P a → P b → P (a.gcd b))
    (hp : ∀ i, f i ≠ 0 → P (v i)) : P (divisor v f) := by
  refine gcd_closed P step _ 0 h0 ?_
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  split
  · exact h0
  · exact hp i (by assumption)

lemma unique_aux (hg : 0 < divisor v f) {b : ℕ} (hle : c ≤ b)
    (hc : compat v f (divisor v f) c) (hb : compat v f (divisor v f) b) : c = b := by
  let g := divisor v f
  have hmul : 20*g ∣ (b-c)*g := by
    refine gcd_pins (v := v) (f := f) (fun a => 20*g ∣ (b-c)*a) (by simp) ?_ ?_
    · intro a d ha hd
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd ha hd
    · intro i hi
      have he : c * (v i / g) ≡ b * (v i / g) [MOD 20] :=
        (hc.2 i hi).trans (hb.2 i hi).symm
      have hu := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right (v i / g) hle)).mp he
      rw [← Nat.sub_mul] at hu
      have hh := mul_dvd_mul hu (dvd_refl g)
      rw [mul_assoc (b-c),Nat.div_mul_cancel (show g ∣ v i from divides i hi)] at hh
      exact hh
  have h20 := Nat.dvd_of_mul_dvd_mul_right hg hmul
  by_contra he
  have := Nat.le_of_dvd (by omega : 0 < b-c) h20
  have := hb.1
  omega

lemma compat_unique (hg : 0 < divisor v f) (c b : ℕ)
    (hc : compat v f (divisor v f) c) (hb : compat v f (divisor v f) b) : c = b := by
  rcases le_total c b with h | h
  · exact unique_aux hg h hc hb
  · exact (unique_aux hg h hb hc).symm

-- The pinned speeds force the time onto a single rational grid.
lemma time_num {t : ℝ} (hh : hit v f t) :
    ∃ K : ℕ, (20 * (divisor v f : ℝ)) * t = (K : ℝ) := by
  let P (a : ℕ) := ∃ z : ℤ, (20 * (a : ℝ)) * t = (z : ℝ)
  have h : P (divisor v f) := by
    refine gcd_pins P ⟨0,by simp⟩ ?_ ?_
    · rintro a b ⟨z,hz⟩ ⟨y,hy⟩
      refine ⟨z * Nat.gcdA a b + y * Nat.gcdB a b, ?_⟩
      have he : ((a.gcd b : ℕ) : ℝ) =
          a * (Nat.gcdA a b : ℝ) + b * (Nat.gcdB a b : ℝ) := by
        exact_mod_cast Nat.gcd_eq_gcd_ab a b
      rw [he]
      push_cast
      rw [← hz,← hy]
      ring
    · intro i hi
      have hi' : Int.fract ((v i : ℝ) * t) = (edge f i : ℝ)/20 := by
        simpa only [ite_eq_right hi] using hh.2 i
      refine ⟨(edge f i : ℤ) + 20 * ⌊(v i : ℝ) * t⌋, ?_⟩
      unfold Int.fract at hi'
      push_cast
      linarith
  obtain ⟨z,hz⟩ := h
  have ht := hh.1
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by rw [← hz]; positivity
  exact ⟨z.toNat,by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hz0 : 0 ≤ z)]⟩

lemma grid_open {r : ℕ} (hg : 0 < g) :
    (1 / 20 < (r : ℝ) / (20 * g) ∧ (r : ℝ) / (20 * g) < 19 / 20) ↔
      (g < r ∧ r < 19 * g) := by
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · rintro ⟨h1,h2⟩
    have h : (g : ℝ) < r ∧ (r : ℝ) < 19 * g := by constructor <;> linarith
    exact_mod_cast h
  · rintro ⟨h1,h2⟩
    have hx : (g : ℝ) < r := by exact_mod_cast h1
    have hy : (r : ℝ) < 19 * g := by exact_mod_cast h2
    constructor <;> linarith

lemma grid_fixed {w j b : ℕ} (hg : 0 < g) (hd : g ∣ w) :
    (((((c + 20*j)*w) % (20*g) : ℕ) : ℝ) / (20 * g) = (b : ℝ)/20) ↔
      (c * (w/g)) % 20 = b := by
  have he : ((c + 20*j) * w) % (20*g) = (c * (w/g)) % 20 * g := by
    conv_lhs => rw [← Nat.div_mul_cancel hd, ← mul_assoc, Nat.mul_mod_mul_right,
      Nat.add_mul, mul_assoc 20, Nat.add_mul_mod_self_left]
  rw [he]
  push_cast
  have hx : (g : ℝ) ≠ 0 := by positivity
  rw [mul_comm 20 (g : ℝ),mul_comm _ (g : ℝ),mul_div_mul_left _ _ hx]
  norm_cast
  simp

lemma grid_equiv (hg : 0 < divisor v f) {t : ℝ} {j : ℕ}
    (he : ∀ i, Int.fract ((v i : ℝ) * t) =
      (((((c+20*j)*v i) % (20 * divisor v f) : ℕ) : ℝ) / (20 * divisor v f)))
    (ht : 0 < t) (hc : c < 20) :
    hit v f t ↔ compat v f (divisor v f) c ∧
      ∀ i ∈ free f, good v (divisor v f) c i j := by
  constructor
  · intro hh
    refine ⟨⟨hc,?_⟩,?_⟩
    · intro i hi
      apply (grid_fixed (j := j) hg (divides i hi)).mp
      rw [← he]
      simpa only [ite_eq_right hi] using hh.2 i
    · intro i hi
      have h := hh.2 i
      have hi' := (mem_filter.mp hi).2
      simp only [ite_eq_left hi', he, grid_open hg] at h
      exact h
  · rintro ⟨h,hgds⟩
    refine ⟨ht,fun i => ?_⟩
    dsimp only
    rw [he]
    split
    · rename_i hi
      exact (grid_open hg).mpr (hgds i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · rename_i hi
      exact (grid_fixed hg (divides i hi)).mpr (h.2 i hi)

lemma hit_of_grid (hg : 0 < divisor v f) (hs : (free f).card ≤ 9)
    (hc : compat v f (divisor v f) c) (j : ℕ)
    (hj : ∀ i ∈ free f, good v (divisor v f) c i j) :
    hit v f (time (divisor v f) c j) := by
  obtain ⟨i,hi⟩ := pinned hs
  have cp : 0 < c := by
    by_contra! hh
    have he := hc.2 i hi
    simp [show c = 0 by omega, edge] at he
    split at he <;> omega
  apply (grid_equiv (v := v) (f := f) (j := j) hg _ _ hc.1).mpr ⟨hc,hj⟩
  · intro l
    have he : (v l : ℝ) * time (divisor v f) c j =
        (((c + 20*j)*v l : ℕ) : ℝ) / ((20 * divisor v f : ℕ) : ℝ) := by
      unfold time
      push_cast
      ring
    rw [he,Int.fract_div_natCast_eq_div_natCast_mod]
    simp
  · unfold time
    positivity

lemma iff_grid (hg : 0 < divisor v f) (hs : (free f).card ≤ 9) :
    (∃ t, hit v f t) ↔ ∃ c j, compat v f (divisor v f) c ∧ j < divisor v f ∧
      ∀ i ∈ free f, good v (divisor v f) c i j := by
  constructor
  · rintro ⟨t,ht⟩
    let g := divisor v f
    obtain ⟨K,hK⟩ := time_num ht
    let l := K % (20 * g)
    have hl : l < 20 * g := Nat.mod_lt K (by unfold g; positivity)
    have he (i : I) : Int.fract ((v i : ℝ)*t) =
        (((((l % 20+20*(l/20))*v i) % (20*g) : ℕ) : ℝ) / (20 * g)) := by
      have hx : (v i : ℝ) * t = ((K*v i : ℕ) : ℝ) / ((20*g : ℕ) : ℝ) := by
        apply (eq_div_iff (by unfold g; positivity)).mpr
        push_cast
        rw [← hK]
        unfold g
        ring
      have hm : l * v i ≡ K * v i [MOD 20*g] := Nat.ModEq.mul_right _ (Nat.mod_mod K _)
      rw [hx,Int.fract_div_natCast_eq_div_natCast_mod,Nat.mod_add_div,
        show (l*v i) % (20*g) = (K*v i) % (20*g) from hm]
      simp
    obtain ⟨hc,hj⟩ := (grid_equiv (c := l % 20) (j := l/20) hg he ht.1
      (Nat.mod_lt l (by decide))).mp ht
    exact ⟨_,_,hc,show l / 20 < g by omega,hj⟩
  · rintro ⟨c,j,hc,_,hj⟩
    exact ⟨_,hit_of_grid hg hs hc j hj⟩

def period (v : I → ℕ) (g L : ℕ) (i : I) := g / Nat.gcd g (L * v i)
def cap (r : ℕ) := 10 * r / (10-r)
def limit (r : ℕ) := ∏ i ∈ range r, (10 * (i + 1)) / (9 - i)
def count (v : I → ℕ) (g c L j0 : ℕ) (i : I) (n : ℕ) : ℤ :=
  ∑ k ∈ range n,
    let a : ℤ := ((c + 20 * (j0 + L * k)) * v i : ℕ)
    (a + (g : ℤ)) / (20 * (g : ℤ)) - (a - (g : ℤ) - 1) / (20 * (g : ℤ))
def fee (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (l u : ℕ) :=
  ∑ i ∈ S, (count v g c L j0 i u - count v g c L j0 i l)

variable {L j0 : ℕ} {S : Finset I}

lemma period_facts (hg : 0 < g) (hl : 0 < L) (hd : L ∣ g) (i : I) :
    0 < period v g L i ∧ period v g L i ∣ g/L ∧ g ∣ L * period v g L i * v i := by
  let a := Nat.gcd g (L * v i)
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ hg
  have hag : a ∣ g := Nat.gcd_dvd_left _ _
  have hp : 0 < period v g L i := Nat.div_pos (Nat.le_of_dvd hg hag) ha
  have he : period v g L i * a = g := Nat.div_mul_cancel hag
  refine ⟨hp,?_,?_⟩
  · obtain ⟨q,hq⟩ := (show L ∣ a from Nat.dvd_gcd hd (dvd_mul_right _ _))
    refine ⟨q,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hl
    rw [Nat.mul_div_cancel' hd]
    exact he.symm.trans (by rw [hq]; ring)
  · obtain ⟨q,hq⟩ := (show a ∣ L*v i from Nat.gcd_dvd_right _ _)
    refine ⟨q,?_⟩
    calc
      _ = period v g L i * (L*v i) := by ring
      _ = g * q := by rw [hq,← mul_assoc,he]

lemma periodic (i : I) {d : ℕ} (hp : g ∣ L*d*v i) (z k : ℕ) :
    good v g c i (j0 + L * (z + d*k)) ↔ good v g c i (j0+L*z) := by
  obtain ⟨m,hm⟩ := hp
  have he : (c+20*(j0+L*(z+d*k))) * v i =
      (c+20*(j0+L*z)) * v i + 20*g*(m*k) := by
    calc
      _ = (c+20*(j0+L*z)) * v i + 20*(L*d*v i)*k := by ring
      _ = _ := by rw [hm];ring
  unfold good
  rw [he,Nat.add_mul_mod_self_left]

lemma bound_succ (r : ℕ) : limit (r+1) = limit r * cap (r+1) := by
  unfold limit cap
  rw [prod_range_succ,show 10 - (r+1) = 9-r by omega]

lemma bound_pos (r : ℕ) (hr : r ≤ 9) : 1 ≤ limit r := by
  induction r with
  | zero => simp [limit]
  | succ r ih =>
    rw [bound_succ]
    have hp : 1 ≤ cap (r+1) := by
      unfold cap
      exact Nat.div_pos (by omega) (by omega)
    exact Nat.mul_pos (ih (by omega)) hp

def large (v : I → ℕ) (g L : ℕ) (S : Finset I) :=
  ∀ i ∈ S, cap S.card < period v g L i

def traceOK (h : ℕ) (cost : ℕ → ℕ → ℤ) (k : ℕ) : Prop :=
  ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
    lo 0 = 0 ∧ hi 0 = h ∧ 2 ^ depth < 2 * h ∧
    (∀ a ≤ depth, lo a < hi a ∧ hi a ≤ h ∧
      cost (lo a) (hi a) < (hi a : ℤ) - (lo a : ℤ)) ∧
    (∀ a < depth, let mid := (lo a + hi a) / 2
      ((lo (a+1) = lo a ∧ hi (a+1) = mid) ∨
      (lo (a+1) = mid ∧ hi (a+1) = hi a))) ∧
    hi depth = lo depth + 1 ∧ k = lo depth

def valid (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (k : ℕ) : Prop :=
  k < g / L ∧ ∀ i ∈ S, good v g c i (j0 + L*k)
def searchOK (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (k : ℕ) : Prop :=
  valid v g c L j0 S k ∧ traceOK (g/L) (fee v g c L j0 S) k

def start (v : I → ℕ) (c j0 : ℕ) (i : I) : ℤ := ((c+20*j0) * v i : ℕ)
def stride (v : I → ℕ) (L : ℕ) (i : I) : ℤ := 20 * (L : ℤ) * v i

lemma start_step (v : I → ℕ) (c j0 L : ℕ) (i : I) (k : ℕ) :
    start v c j0 i + stride v L i * (k : ℤ) =
    (((c + 20*(j0+L*k)) * v i : ℕ) : ℤ) := by
  unfold start stride
  push_cast
  ring

def floors (m p s : ℤ) (n : ℕ) : ℤ := ∑ k ∈ range n, (p * k + s) / m

lemma fee_count (v : I → ℕ) (c j0 L g : ℕ) (i : I) (n : ℕ) :
    floors (20*g) (stride v L i) (start v c j0 i + g) n -
    floors (20*g) (stride v L i) (start v c j0 i - g - 1) n =
    count v g c L j0 i n := by
  unfold floors count
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro k _
  dsimp only
  rw [← start_step]
  ring_nf

lemma fee_enum (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (l u : ℕ) :
    let e := S.equivFin.symm
    let B := fun (i : Fin S.card) (n : ℕ) =>
      floors (20*g) (stride v L (e i)) (start v c j0 (e i) + g) n -
      floors (20*g) (stride v L (e i)) (start v c j0 (e i) - g - 1) n
    (∑ i, (B i u - B i l)) = fee v g c L j0 S l u := by
  dsimp only
  simp only [fee_count]
  let F := fun i => count v g c L j0 i u - count v g c L j0 i l
  exact (S.equivFin.symm.sum_comp (fun i : S => F i)).trans (sum_coe_sort S F)

structure Result where
  ans : Option ℕ
  leaves : ℕ

abbrev Family := ℕ → ℕ → Finset I → Result

def Success (d : ℕ) (b : ℕ → Result) (j : ℕ) := ∃ z < d, (b z).ans = some j
def merge (d : ℕ) (b : ℕ → Result) : Result :=
  ⟨if h : ∃ j, Success d b j then some h.choose else none,
    ∑ z ∈ range d, (b z).leaves⟩

lemma merge_some {d : ℕ} {b : ℕ → Result} {j : ℕ}
    (h : (merge d b).ans = some j) : Success d b j := by
  unfold merge at h
  dsimp only at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he.choose_spec
  · contradiction

lemma merge_none (d : ℕ) (b : ℕ → Result) :
    (merge d b).ans = none ↔ ∀ z < d, (b z).ans = none := by
  constructor
  · intro h z hz
    cases he : (b z).ans with
    | none => rfl
    | some j =>
      have hs : ∃ j, Success d b j := ⟨j,z,hz,he⟩
      simp [merge,hs] at h
  · intro h
    cases he : (merge d b).ans with
    | none => rfl
    | some j =>
      obtain ⟨z,hz,hj⟩ := merge_some he
      rw [h z hz] at hj
      contradiction

def follow (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (i : I)
    (sub : Family) (z : ℕ) : Result :=
  if good v g c i (j0+L*z) then sub (L * period v g L i) (j0+L*z) (S.erase i)
  else ⟨none,1⟩

lemma small_of_not {v : I → ℕ} {g L : ℕ} {S : Finset I} (h : ¬ large v g L S) :
    ∃ i ∈ S, period v g L i ≤ cap S.card := by
  unfold large at h
  push Not at h
  exact h

def terminal (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) : Result :=
  if h : ∃ k, searchOK v g c L j0 S k then ⟨some (j0+L*h.choose),1⟩ else ⟨none,1⟩

def node (v : I → ℕ) (g c : ℕ) (sub : Family) (L j0 : ℕ) (S : Finset I) : Result :=
  if S = ∅ then ⟨some j0,1⟩
  else if h : large v g L S then terminal v g c L j0 S
  else
    let i := (small_of_not h).choose
    merge (period v g L i) (follow v g c L j0 S i sub)

def layers (v : I → ℕ) (g c : ℕ) : ℕ → Family
  | 0 => fun _ j0 _ => ⟨some j0,1⟩
  | n+1 => node v g c (layers v g c n)

def solve (v : I → ℕ) (g c : ℕ) (L j0 : ℕ) (S : Finset I) :=
  layers v g c S.card L j0 S

lemma empty_eq : solve v g c L j0 ∅ = ⟨some j0,1⟩ := rfl

lemma large_eq (hs : S ≠ ∅) (h : large v g L S) :
    solve v g c L j0 S = terminal v g c L j0 S := by
  have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  unfold solve
  rw [show S.card = (S.card-1)+1 by omega, layers]
  simp [node,hs,h]

lemma small_eq (hs : S ≠ ∅) (h : ¬ large v g L S) (c j0 : ℕ) :
    ∃ i ∈ S, period v g L i ≤ cap S.card ∧
      solve v g c L j0 S =
        merge (period v g L i) (follow v g c L j0 S i (solve v g c)) := by
  let i := (small_of_not h).choose
  have hi : i ∈ S := (small_of_not h).choose_spec.1
  refine ⟨i,hi,(small_of_not h).choose_spec.2,?_⟩
  have hp : 0 < S.card := card_pos.mpr ⟨_,hi⟩
  unfold solve
  rw [show S.card = (S.card-1)+1 by omega,layers]
  unfold node
  rw [ite_eq_right hs,dite_eq_right h]
  change merge _ (follow v g c L j0 S i (layers v g c (S.card-1))) = _
  congr 1
  funext z
  simp only [follow,card_erase_of_mem hi]

def correct (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (o : Result) :=
  (o.ans = none → ¬ ∃ k, valid v g c L j0 S k) ∧
  (∀ j, o.ans = some j → ∃ k, valid v g c L j0 S k ∧ j = j0 + L*k) ∧
  o.leaves ≤ limit S.card

-- Each block in the Euclidean division of k by d is a full child grid.
lemma split_size {d : ℕ} (hp : d ∣ g/L) :
    g/L = d * (g/(L*d)) := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hp]

lemma lift_lt {d z k h : ℕ} (hz : z < d) (hk : k < h) : z + d*k < d*h := by
  calc
    _ < d + d*k := by omega
    _ = d * (k+1) := by ring
    _ ≤ d * h := Nat.mul_le_mul_left _ hk

lemma small_correct {i : I} (hg : 0 < g) (hl : 0 < L) (hd : L ∣ g)
    (hi : i ∈ S) (hcap : period v g L i ≤ cap S.card) (hr : S.card ≤ 9)
    (sub : Family)
    (ih : ∀ z < period v g L i, correct v g c (L*period v g L i) (j0+L*z)
      (S.erase i) (sub (L*period v g L i) (j0+L*z) (S.erase i))) :
    correct v g c L j0 S
      (merge (period v g L i) (follow v g c L j0 S i sub)) := by
  let d := period v g L i
  let kids := follow v g c L j0 S i sub
  obtain ⟨hp,hdv,hper⟩ := period_facts (v := v) hg hl hd i
  have hsz : g/L = d * (g/(L*d)) := split_size hdv
  have hcard := card_erase_of_mem hi
  refine ⟨?_,?_,?_⟩
  · intro hnone
    rintro ⟨k,hk,hall⟩
    let z := k % d
    let m := k / d
    have hz : z < d := Nat.mod_lt _ hp
    have he : z + d*m = k := Nat.mod_add_div k d
    have hm : m < g/(L*d) := by
      rw [hsz] at hk
      exact lt_of_not_ge (fun h => by have := Nat.mul_le_mul_left d h; omega)
    have hgood : good v g c i (j0 + L*z) :=
      (periodic i hper z m).mp (by rw [he]; exact hall i hi)
    have hno := (merge_none _ _).mp hnone z hz
    simp only [follow,ite_eq_left hgood] at hno
    apply (ih z hz).1 hno
    refine ⟨m,hm,fun l hmem => ?_⟩
    rw [show j0 + L*z + L*d*m = j0 + L*k by rw [← he];ring]
    exact hall l (mem_of_mem_erase hmem)
  · intro j hj
    obtain ⟨z,hz,hj'⟩ := merge_some hj
    by_cases ho : good v g c i (j0 + L*z)
    · simp only [follow,ite_eq_left ho] at hj'
      obtain ⟨m,⟨hm,hall⟩,he⟩ := (ih z hz).2.1 j hj'
      have hid : j0 + L*z + L*d*m = j0 + L*(z+d*m) := by ring
      refine ⟨z+d*m,⟨?_,?_⟩,he.trans hid⟩
      · rw [hsz]
        exact lift_lt hz hm
      · intro l hmem
        by_cases hli : l = i
        · subst l
          exact (periodic i hper z m).mpr ho
        · rw [← hid]
          exact hall l (mem_erase.mpr ⟨hli,hmem⟩)
    · simp [follow,ho] at hj'
  · have hpos : 0 < S.card := card_pos.mpr ⟨_,hi⟩
    have hsize : limit S.card = limit (S.erase i).card * cap S.card := by
      have hc : S.card = (S.erase i).card + 1 := by omega
      rw [hc,bound_succ]
    change ∑ z ∈ range d, (kids z).leaves ≤ limit S.card
    rw [hsize]
    calc
      _ ≤ ∑ _z ∈ range d, limit (S.erase i).card := by
        apply sum_le_sum
        intro z hz
        dsimp only [kids,follow]
        split
        · exact (ih z (mem_range.mp hz)).2.2
        · exact bound_pos _ (by omega)
      _ = limit (S.erase i).card * d := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hcap

-- Apply the verified bisection theorem after enumerating the unresolved indices.
lemma bisect (hg : 0 < g) (hl : 0 < L) (hd : L ∣ g) (hs : S ≠ ∅)
    (hr : S.card ≤ 9) (hb : large v g L S) (j0 c : ℕ) :
    ∃ k, searchOK v g c L j0 S k := by
  let e := S.equivFin.symm
  let w := fun i => (v (e i) : ℤ)
  let a := fun i => start v c j0 (e i)
  have hper : ∀ i, 10 * S.card / (10 - S.card) <
      g / Nat.gcd g ((L : ℤ) * w i).natAbs := by
    intro i
    simpa only [cap,period,w,Int.natAbs_mul,Int.natAbs_natCast] using hb (e i) (e i).property
  have hp : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  obtain ⟨depth,lo,hi,h0,h1,hdp,hcost,hstep,hend,hgood⟩ :=
    (SubgridDetails.binaryGrid S.card g L w a hp hr hg hl hd hper).2
  refine ⟨lo depth, ⟨lt_of_lt_of_le (hcost depth le_rfl).1 (hcost depth le_rfl).2.1,?_⟩,
    depth,lo,hi,h0,h1,hdp,?_,hstep,hend,rfl⟩
  · intro i hi
    obtain ⟨l, he⟩ := e.surjective ⟨i,hi⟩
    have h := hgood l
    change ¬ ((start v c j0 (e l) + stride v L (e l) * (lo depth : ℤ)) % (20 * (g : ℤ)) ≤ g ∨
      19 * (g : ℤ) ≤ (start v c j0 (e l) + stride v L (e l) * (lo depth : ℤ)) % (20 * (g : ℤ))) at h
    rw [he, start_step, ← show ((20 * g : ℕ) : ℤ) = 20 * (g : ℤ) by simp,
        ← Int.natCast_emod] at h
    dsimp only at h
    unfold good
    omega
  · intro l hle
    refine ⟨(hcost l hle).1, (hcost l hle).2.1, ?_⟩
    rw [← fee_enum]
    exact (hcost l hle).2.2

lemma solve_correct (hg : 0 < g) (hl : 0 < L) (hd : L ∣ g)
    (hr : S.card ≤ 9) (j0 c : ℕ) :
    correct v g c L j0 S (solve v g c L j0 S) := by
  induction S using Finset.strongInductionOn generalizing L j0 with
  | _ S ih =>
    by_cases hs : S = ∅
    · subst S
      rw [empty_eq]
      refine ⟨by simp, ?_,by simp [limit]⟩
      intro j hj
      exact ⟨0,⟨Nat.div_pos (Nat.le_of_dvd hg hd) hl, by simp⟩,
        by simpa using (Option.some.inj hj).symm⟩
    by_cases hb : large v g L S
    · rw [large_eq hs hb]
      have he := bisect hg hl hd hs hr hb j0 c
      unfold terminal
      rw [dite_eq_left he]
      refine ⟨by simp, ?_,bound_pos S.card hr⟩
      intro j hj
      exact ⟨he.choose,he.choose_spec.1,(Option.some.inj hj).symm⟩
    · obtain ⟨i,hi,hcap,he⟩ := small_eq hs hb c j0
      rw [he]
      apply small_correct hg hl hd hi hcap hr
      intro z _
      obtain ⟨hpos,hdiv,_⟩ := period_facts (v := v) hg hl hd i
      have hmul : L * period v g L i ∣ g := by
        have h0 := Nat.mul_dvd_mul_left L hdiv
        rwa [Nat.mul_div_cancel' hd] at h0
      exact ih (S.erase i) (erase_ssubset hi) (Nat.mul_pos hl hpos) hmul
        (by rw [card_erase_of_mem hi]; omega) _

lemma follow_ans (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (i : I) (z : ℕ) :
    (follow v g c L j0 S i (solve v g c) z).ans =
      if good v g c i (j0+L*z) then
        (solve v g c (L*period v g L i) (j0+L*z) (S.erase i)).ans else none := by
  unfold follow
  split <;> rfl

lemma follow_size (v : I → ℕ) (g c L j0 : ℕ) (S : Finset I) (i : I) (z : ℕ) :
    (follow v g c L j0 S i (solve v g c) z).leaves =
      if good v g c i (j0+L*z) then
        (solve v g c (L*period v g L i) (j0+L*z) (S.erase i)).leaves else 1 := by
  unfold follow
  split <;> rfl

end
end PinnedBranch

open PinnedBranch

theorem Conjectures.LonelyRunner.PinnedFaceBranchCertificate : (by
  classical
  exact ∀ (v : Fin 19 → ℕ) (face : Fin 19 → Fin 3),
    (∀ i, 0 < v i) →
    let openSet := Finset.univ.filter (fun i : Fin 19 => face i = 0)
    openSet.card ≤ 9 →
    let g := (List.ofFn (fun i : Fin 19 => if face i = 0 then 0 else v i)).foldl Nat.gcd 0
    let endpt : Fin 19 → ℕ := fun i => if face i = 1 then 1 else 19
    let compat : ℕ → Prop := fun c => c < 20 ∧
      ∀ i, face i ≠ 0 → (c * (v i / g)) % 20 = endpt i
    let d : ℕ → Fin 19 → ℕ := fun L i => g / Nat.gcd g (L * v i)
    let good : ℕ → Fin 19 → ℕ → Prop := fun c i j =>
      g < ((c + 20 * j) * v i) % (20 * g) ∧
        ((c + 20 * j) * v i) % (20 * g) < 19 * g
    let hit : ℝ → Prop := fun t =>
      0 < t ∧ ∀ i,
        let z := Int.fract ((v i : ℝ) * t)
        if face i = 0 then (1 : ℝ) / 20 < z ∧ z < (19 : ℝ) / 20
        else z = (endpt i : ℝ) / 20
    let B : ℕ → ℕ → ℕ → Fin 19 → ℕ → ℤ := fun c L j0 i n =>
      ∑ k ∈ Finset.range n,
        let a : ℤ := ((c + 20 * (j0 + L * k)) * v i : ℕ)
        (a + (g : ℤ)) / (20 * (g : ℤ)) -
          (a - (g : ℤ) - 1) / (20 * (g : ℤ))
    0 < g ∧ (∀ c c', compat c → compat c' → c = c') ∧
    ((∃ t, hit t) ↔ ∃ c j : ℕ, compat c ∧ j < g ∧ ∀ i ∈ openSet, good c i j) ∧
    (∀ c : ℕ, compat c →
      ∃ (solve : ℕ → ℕ → Finset (Fin 19) → Option ℕ)
        (leaves : ℕ → ℕ → Finset (Fin 19) → ℕ),
      ∀ (L j0 : ℕ) (S : Finset (Fin 19)), 0 < L → L ∣ g → j0 < L →
        S ⊆ openSet →
        (∀ i ∈ openSet, i ∉ S → ∀ k < g / L, good c i (j0 + L * k)) →
        let r := S.card
        let h := g / L
        let cap := 10 * r / (10 - r)
        let budget : ℕ → ℕ → ℤ := fun l u => ∑ i ∈ S, (B c L j0 i u - B c L j0 i l)
        (match solve L j0 S with
          | none => ¬ ∃ k < h, ∀ i ∈ S, good c i (j0 + L * k)
          | some j => (∃ k < h, j = j0 + L * k) ∧
              hit ((c + 20 * j : ℕ) / (20 * (g : ℝ)))) ∧
        leaves L j0 S ≤ ∏ i ∈ Finset.range r, (10 * (i + 1)) / (9 - i) ∧
        (if S = ∅ then solve L j0 S = some j0 ∧ leaves L j0 S = 1
         else if ∀ i ∈ S, cap < d L i then
           leaves L j0 S = 1 ∧
           ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
             lo 0 = 0 ∧ hi 0 = h ∧ 2 ^ depth < 2 * h ∧
             (∀ a ≤ depth, lo a < hi a ∧ hi a ≤ h ∧
               budget (lo a) (hi a) < (hi a : ℤ) - (lo a : ℤ)) ∧
             (∀ a < depth, let mid := (lo a + hi a) / 2
               ((lo (a+1) = lo a ∧ hi (a+1) = mid) ∨
                 (lo (a+1) = mid ∧ hi (a+1) = hi a))) ∧
             hi depth = lo depth + 1 ∧ solve L j0 S = some (j0 + L * lo depth)
         else ∃ i ∈ S, d L i ≤ cap ∧ d L i ∣ h ∧
           let next : ℕ → Option ℕ := fun z =>
             if good c i (j0 + L * z) then solve (L * d L i) (j0 + L * z) (S.erase i)
             else none
           ((solve L j0 S = none) ↔ ∀ z < d L i, next z = none) ∧
           (∀ j, solve L j0 S = some j → ∃ z < d L i, next z = some j) ∧
           leaves L j0 S = ∑ z ∈ Finset.range (d L i),
             (if good c i (j0 + L * z)
              then leaves (L * d L i) (j0 + L * z) (S.erase i) else 1)))) := by
  classical
  intro v face hv openSet hr g endpt comp d gd hhit B
  have hg : 0 < g := gpos hv hr
  refine ⟨hg,compat_unique hg,iff_grid hg hr,?_⟩
  intro c hc
  refine ⟨fun L j0 S => (solve v g c L j0 S).ans,
    fun L j0 S => (solve v g c L j0 S).leaves,?_⟩
  intro L j0 S hl hd _hj hs hext r h cp budget
  have h9 : S.card ≤ 9 := le_trans (Finset.card_le_card hs) hr
  have result := solve_correct (v := v) hg hl hd h9 j0 c
  refine ⟨?_,result.2.2,?_⟩
  · dsimp only
    cases he : (solve v g c L j0 S).ans with
    | none => exact result.1 he
    | some j =>
      obtain ⟨k,⟨hk,hkS⟩,hj⟩ := result.2.1 j he
      refine ⟨⟨k,hk,hj⟩,hit_of_grid hg hr hc j ?_⟩
      intro i hi
      rw [hj]
      by_cases hm : i ∈ S
      · exact hkS i hm
      · exact hext i hi hm k hk
  · dsimp only
    split
    · rename_i hS
      subst S
      rw [empty_eq]
      exact ⟨rfl,rfl⟩
    · rename_i hS
      split
      · rename_i hb
        have hb' : large v g L S := hb
        rw [large_eq hS hb']
        have ex := bisect hg hl hd hS h9 hb' j0 c
        unfold terminal
        rw [dite_eq_left ex]
        obtain ⟨depth,lo,hi,ha,hb0,hdp,hcost,hstep,hend,hk⟩ := ex.choose_spec.2
        exact ⟨rfl,depth,lo,hi,ha,hb0,hdp,hcost,hstep,hend,by rw [hk]⟩
      · rename_i hb
        obtain ⟨i,hi,hcap,he⟩ := small_eq hS (show ¬ large v g L S from hb) c j0
        have hdiv := (period_facts (v := v) hg hl hd i).2.1
        rw [he]
        refine ⟨i,hi,hcap,hdiv,?_,?_,?_⟩
        · exact (merge_none _ _).trans (by
            simp only [follow_ans]
            rfl)
        · intro j hj
          obtain ⟨z,hz,hit⟩ := merge_some hj
          rw [follow_ans] at hit
          exact ⟨z,hz,hit⟩
        · dsimp only [merge]
          refine Finset.sum_congr rfl ?_
          intro z _
          exact follow_size v g c L j0 S i z
