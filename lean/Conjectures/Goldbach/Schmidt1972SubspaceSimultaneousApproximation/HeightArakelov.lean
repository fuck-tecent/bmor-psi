import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Arakelov
section

namespace NumberField

open Finset Function Height Real

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']

noncomputable def arakelovMulHeight (x : ι → K) : ℝ :=
  have : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then 1 else
    (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)

lemma arakelovMulHeight_eq {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight x =
      (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  simp [arakelovMulHeight, hx]

@[simp]
lemma arakelovMulHeight_zero : arakelovMulHeight (0 : ι → K) = 1 := by
  simp [arakelovMulHeight]

noncomputable def arakelovLogHeight (x : ι → K) : ℝ := log (arakelovMulHeight x)

lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : ι → K) :
    arakelovLogHeight x = log (arakelovMulHeight x) :=
  rfl

@[simp]
lemma arakelovLogHeight_zero : arakelovLogHeight (0 : ι → K) = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

private lemma sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (a ^ 2) ^ ((n : ℝ) / 2) = a ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

section Smul

variable {κ : Type*}

omit [NumberField K] in
private lemma iSup_smul_eq {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    [NonnegHomClass F K ℝ] (v : F) (c : K) (x : κ → K) :
    ⨆ i, v ((c • x) i) = v c * ⨆ i, v (x i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (apply_nonneg v c)]

private lemma prod_infinitePlace_mul_finprod_iSup_smul [Finite κ] {x : κ → K} (hx : x ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (∏ v : InfinitePlace K, v c ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v ((c • x) i) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have hA : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact prod_pos fun v _ ↦ pow_pos
      ((v.pos_iff.mpr hi).trans_le (Finite.le_ciSup_of_le i le_rfl)) _
  have h := Height.mulHeight_smul_eq_mulHeight x hc
  rw [NumberField.mulHeight_eq hcx, NumberField.mulHeight_eq hx] at h
  simp only [iSup_smul_eq, mul_pow, prod_mul_distrib] at h ⊢
  exact mul_left_cancel₀ hA.ne' (by linear_combination h)

lemma arakelovMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovMulHeight (c • x) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have harch (v : InfinitePlace K) :
      (∑ i, v ((c • x) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = v c ^ v.mult * (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
    have hsum : ∑ i, v ((c • x) i) ^ 2 = v c ^ 2 * ∑ i, v (x i) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp [mul_pow]
    rw [hsum, Real.mul_rpow (by positivity) (by positivity),
      sq_rpow_div_two (apply_nonneg v c) v.mult]
  rw [arakelovMulHeight_eq hcx, arakelovMulHeight_eq hx]
  simp only [harch, prod_mul_distrib]
  rw [mul_right_comm, prod_infinitePlace_mul_finprod_iSup_smul hx hc, mul_comm]

lemma arakelovLogHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovLogHeight (c • x) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_smul_eq x hc]

lemma arakelovMulHeight_neg (x : ι → K) : arakelovMulHeight (-x) = arakelovMulHeight x := by
  rw [← neg_one_smul K x, arakelovMulHeight_smul_eq x (neg_ne_zero.mpr one_ne_zero)]

lemma arakelovLogHeight_neg (x : ι → K) : arakelovLogHeight (-x) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_neg]

end Smul

lemma one_le_arakelovMulHeight (x : ι → K) : 1 ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have hx' : (x i)⁻¹ • x ≠ 0 := by simp [hi, hx]
  have hi' : ((x i)⁻¹ • x) i = 1 := by simp [hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), arakelovMulHeight_eq hx']
  refine one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun v _ ↦ ?_)
    (one_le_finprod fun v ↦ Finite.le_ciSup_of_le i (by simp [hi']))
  have h1 : (1 : ℝ) ≤ ∑ j, v (((x i)⁻¹ • x) j) ^ 2 :=
    le_trans (le_of_eq (by simp [hi']))
      (single_le_sum (f := fun j ↦ v (((x i)⁻¹ • x) j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i))
  exact Real.one_le_rpow h1 (by positivity)

lemma arakelovMulHeight_pos (x : ι → K) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_ne_zero (x : ι → K) : arakelovMulHeight x ≠ 0 :=
  (arakelovMulHeight_pos x).ne'

lemma arakelovLogHeight_nonneg (x : ι → K) : 0 ≤ arakelovLogHeight x :=
  log_nonneg <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    arakelovMulHeight (x ∘ e) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : x ∘ e ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact ne_iff.mpr ⟨e.symm i, by simpa using hi⟩
  have hsum (v : InfinitePlace K) : ∑ i, v (x (e i)) ^ 2 = ∑ i, v (x i) ^ 2 :=
    e.sum_comp fun i ↦ v (x i) ^ 2
  have hsup (v : FinitePlace K) : ⨆ i, v (x (e i)) = ⨆ i, v (x i) :=
    e.iSup_congr (congrFun rfl)
  rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hx']
  simp only [comp_apply, hsum, hsup]

lemma arakelovLogHeight_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    arakelovLogHeight (x ∘ e) = arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_comp_equiv]

lemma arakelovMulHeight_swap (x y : K) :
    arakelovMulHeight ![x, y] = arakelovMulHeight ![y, x] := by
  rw [show ![x, y] = ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 from List.ofFn_inj.mp rfl]
  exact arakelovMulHeight_comp_equiv (Equiv.swap 0 1) ![y, x]

lemma arakelovLogHeight_swap (x y : K) :
    arakelovLogHeight ![x, y] = arakelovLogHeight ![y, x] := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_swap]

lemma arakelovMulHeight_one [Nonempty ι] :
    arakelovMulHeight (1 : ι → K) = (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) := by
  have hne : (1 : ι → K) ≠ 0 := ne_iff.mpr ⟨Classical.arbitrary ι, by simp⟩
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v ((1 : ι → K) i) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ by simp
  have harch (v : InfinitePlace K) :
      (∑ i, v ((1 : ι → K) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult := by
    have h2 : ∑ i, v ((1 : ι → K) i) ^ 2 = (Fintype.card ι : ℝ) := by simp
    rw [h2, ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [arakelovMulHeight_eq hne, hfin, mul_one, Finset.prod_congr rfl fun v _ ↦ harch v,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) (Module.finrank ℚ K),
    ← Real.rpow_mul (by positivity), totalWeight_eq_finrank]
  congr 1
  ring

@[simp]
lemma arakelovMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovMulHeight x = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hcard : Fintype.card ι = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr ‹_›) Fintype.card_pos
  have h1 : (x i)⁻¹ • x = 1 := funext fun j ↦ by
    rw [Subsingleton.elim j i]
    simp [inv_mul_cancel₀ hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), h1, arakelovMulHeight_one, hcard,
    Nat.cast_one, Real.one_rpow]

@[simp]
lemma arakelovLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovLogHeight x = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

section Comparison

omit [NumberField K] in

private lemma iSup_pow_two_le_sum_pow_two [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ 2 ≤ ∑ i, v (x i) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, v (x i) = ⨆ j, v (x j) := exists_eq_ciSup_of_finite
  rw [← hi]
  exact single_le_sum (f := fun j ↦ v (x j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i)

omit [NumberField K] in

private lemma sum_pow_two_le_card_mul (v : InfinitePlace K) (x : ι → K) :
    ∑ i, v (x i) ^ 2 ≤ (Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  rw [← card_univ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
  gcongr
  exact Finite.le_ciSup_of_le i le_rfl

omit [NumberField K] in
private lemma iSup_pow_mult_le_sum_rpow [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ v.mult ≤ (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  rw [← sq_rpow_div_two h0 v.mult]
  exact Real.rpow_le_rpow (by positivity) (iSup_pow_two_le_sum_pow_two v x) (by positivity)

omit [NumberField K] in
private lemma sum_rpow_le_card_rpow_mul (v : InfinitePlace K) (x : ι → K) :
    (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  have hc : ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult
      = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) := by
    rw [← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  calc (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ((Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_pow_two_le_card_mul v x)
          (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) * ((⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
        rw [hc, sq_rpow_div_two h0 v.mult]

private lemma prod_iSup_pow_mult_le [Nonempty ι] (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult ≤
      ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) :=
  Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
    fun v _ ↦ iSup_pow_mult_le_sum_rpow v x

private lemma prod_sum_rpow_le (x : ι → K) :
    ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
        ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
  calc ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ∏ v : InfinitePlace K,
          ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult :=
        Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ sum_rpow_le_card_rpow_mul v x
    _ = (∏ v : InfinitePlace K, ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := prod_mul_distrib
    _ = (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
        congr 1
        rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) (Module.finrank ℚ K),
          ← Real.rpow_mul (by positivity), totalWeight_eq_finrank]
        congr 1
        ring

omit [Fintype ι] in
private lemma finprod_finitePlace_nonneg (x : ι → K) :
    (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
  finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)

lemma mulHeight_le_arakelovMulHeight (x : ι → K) : Height.mulHeight x ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : Nonempty ι := (ne_iff.mp hx).nonempty
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx]
  exact mul_le_mul_of_nonneg_right (prod_iSup_pow_mult_le x) (finprod_finitePlace_nonneg x)

lemma arakelovMulHeight_le_mulHeight [Nonempty ι] (x : ι → K) :
    arakelovMulHeight x ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [arakelovMulHeight_zero, Height.mulHeight_zero, mul_one]
    exact Real.one_le_rpow (by exact_mod_cast Fintype.card_pos) (by positivity)
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prod_sum_rpow_le x) (finprod_finitePlace_nonneg x)

lemma arakelovMulHeight_eq_mulHeight_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovMulHeight x = Height.mulHeight x := by
  rw [arakelovMulHeight_eq_one_of_subsingleton, Height.mulHeight_eq_one_of_subsingleton]

lemma logHeight_le_arakelovLogHeight (x : ι → K) :
    Height.logHeight x ≤ arakelovLogHeight x := by
  rw [Height.logHeight_eq_log_mulHeight, arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Real.log_le_log (Height.mulHeight_pos x) (mulHeight_le_arakelovMulHeight x)

lemma arakelovLogHeight_le_logHeight [Nonempty ι] (x : ι → K) :
    arakelovLogHeight x ≤
      (totalWeight K : ℝ) / 2 * log (Fintype.card ι) + Height.logHeight x := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, Height.logHeight_eq_log_mulHeight,
    ← Real.log_rpow hcard, ← Real.log_mul (by positivity) (Height.mulHeight_pos x).ne']
  exact Real.log_le_log (arakelovMulHeight_pos x) (arakelovMulHeight_le_mulHeight x)

lemma arakelovLogHeight_eq_logHeight_of_subsingleton [Subsingleton ι] (x : ι → K) :
    arakelovLogHeight x = Height.logHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, Height.logHeight_eq_log_mulHeight,
    arakelovMulHeight_eq_mulHeight_of_subsingleton]

end Comparison

noncomputable def arakelovMulHeight₁ (x : K) : ℝ := arakelovMulHeight ![x, 1]

noncomputable def arakelovLogHeight₁ (x : K) : ℝ := log (arakelovMulHeight₁ x)

lemma arakelovMulHeight₁_eq_arakelovMulHeight (x : K) :
    arakelovMulHeight₁ x = arakelovMulHeight ![x, 1] :=
  rfl

lemma arakelovLogHeight₁_eq_log_arakelovMulHeight₁ (x : K) :
    arakelovLogHeight₁ x = log (arakelovMulHeight₁ x) :=
  rfl

lemma arakelovLogHeight₁_eq_arakelovLogHeight (x : K) :
    arakelovLogHeight₁ x = arakelovLogHeight ![x, 1] :=
  rfl

omit [NumberField K] in
private lemma iSup_cons_one {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    (v : F) (x : K) : ⨆ i, v (![x, 1] i) = max (v x) 1 := by
  have h (i : Fin 2) : v (![x, 1] i) = ![v x, 1] i := by fin_cases i <;> simp
  simp only [h]
  exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
    (max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp)))

lemma arakelovMulHeight₁_eq (x : K) :
    arakelovMulHeight₁ x =
      (∏ v : InfinitePlace K, (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  have hx : ![x, 1] ≠ 0 := by simp
  rw [arakelovMulHeight₁_eq_arakelovMulHeight, arakelovMulHeight_eq hx]
  simp only [iSup_cons_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, one_pow]

@[simp]
lemma arakelovMulHeight₁_zero : arakelovMulHeight₁ (0 : K) = 1 := by
  simp [arakelovMulHeight₁_eq]

@[simp]
lemma arakelovLogHeight₁_zero : arakelovLogHeight₁ (0 : K) = 0 := by
  simp [arakelovLogHeight₁_eq_log_arakelovMulHeight₁]

lemma one_le_arakelovMulHeight₁ (x : K) : 1 ≤ arakelovMulHeight₁ x :=
  one_le_arakelovMulHeight _

lemma arakelovMulHeight₁_pos (x : K) : 0 < arakelovMulHeight₁ x :=
  arakelovMulHeight_pos _

lemma arakelovMulHeight₁_ne_zero (x : K) : arakelovMulHeight₁ x ≠ 0 :=
  arakelovMulHeight_ne_zero _

lemma arakelovLogHeight₁_nonneg (x : K) : 0 ≤ arakelovLogHeight₁ x :=
  arakelovLogHeight_nonneg _

lemma arakelovLogHeight₁_eq (x : K) :
    arakelovLogHeight₁ x =
      (∑ v : InfinitePlace K, (v.mult / 2 : ℝ) * log (v x ^ 2 + 1)) +
        ∑ᶠ v : FinitePlace K, log⁺ (v x) := by
  have harch (v : InfinitePlace K) : (0 : ℝ) < (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ) := by positivity
  have hfin (v : FinitePlace K) : (0 : ℝ) < max (v x) 1 := lt_max_of_lt_right zero_lt_one
  have harchprod : (0 : ℝ) < ∏ v : InfinitePlace K, (v x ^ 2 + 1) ^ (v.mult / 2 : ℝ) :=
    Finset.prod_pos fun v _ ↦ harch v
  have hfinprod : (0 : ℝ) < ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    zero_lt_one.trans_le <| one_le_finprod fun v ↦ le_max_right _ _
  have hlog (v : InfinitePlace K) :
      log ((v x ^ 2 + 1) ^ (v.mult / 2 : ℝ)) = (v.mult / 2 : ℝ) * log (v x ^ 2 + 1) :=
    log_rpow (by positivity) _
  have hposlog : log (∏ᶠ v : FinitePlace K, max (v x) 1) = ∑ᶠ v : FinitePlace K, log⁺ (v x) := by
    rw [Real.log_finprod hfin]
    exact finsum_congr fun v ↦ by simp [max_comm, posLog_eq_log_max_one]
  rw [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_eq,
    log_mul harchprod.ne' hfinprod.ne', Real.log_prod fun v _ ↦ (harch v).ne', hposlog]
  simp_rw [hlog]

lemma arakelovMulHeight₁_one :
    arakelovMulHeight₁ (1 : K) = 2 ^ ((totalWeight K : ℝ) / 2) := by
  rw [arakelovMulHeight₁_eq_arakelovMulHeight,
    show ![(1 : K), 1] = 1 from by ext i; fin_cases i <;> rfl, arakelovMulHeight_one]
  simp

lemma arakelovMulHeight₁_neg (x : K) : arakelovMulHeight₁ (-x) = arakelovMulHeight₁ x := by
  have h1 (v : InfinitePlace K) : v (-x) = v x := AbsoluteValue.map_neg v.1 x
  have h2 (v : FinitePlace K) : v (-x) = v x := AbsoluteValue.map_neg v.1 x
  simp only [arakelovMulHeight₁_eq, h1, h2]

lemma arakelovLogHeight₁_neg (x : K) : arakelovLogHeight₁ (-x) = arakelovLogHeight₁ x := by
  simp only [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_neg]

lemma arakelovMulHeight₁_inv (x : K) : arakelovMulHeight₁ x⁻¹ = arakelovMulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero]
  have h : ![x⁻¹, 1] = x⁻¹ • ![1, x] := by
    ext i
    fin_cases i <;> simp [inv_mul_cancel₀ hx]
  rw [arakelovMulHeight₁_eq_arakelovMulHeight, arakelovMulHeight₁_eq_arakelovMulHeight, h,
    arakelovMulHeight_smul_eq _ (inv_ne_zero hx), arakelovMulHeight_swap]

lemma arakelovLogHeight₁_inv (x : K) : arakelovLogHeight₁ x⁻¹ = arakelovLogHeight₁ x := by
  simp only [arakelovLogHeight₁_eq_log_arakelovMulHeight₁, arakelovMulHeight₁_inv]

lemma mulHeight₁_le_arakelovMulHeight₁ (x : K) : Height.mulHeight₁ x ≤ arakelovMulHeight₁ x := by
  rw [Height.mulHeight₁_eq_mulHeight, arakelovMulHeight₁_eq_arakelovMulHeight]
  exact mulHeight_le_arakelovMulHeight _

lemma arakelovMulHeight₁_le_mulHeight₁ (x : K) :
    arakelovMulHeight₁ x ≤ 2 ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight₁ x := by
  rw [Height.mulHeight₁_eq_mulHeight, arakelovMulHeight₁_eq_arakelovMulHeight]
  simpa using arakelovMulHeight_le_mulHeight ![x, 1]

lemma logHeight₁_le_arakelovLogHeight₁ (x : K) :
    Height.logHeight₁ x ≤ arakelovLogHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight, arakelovLogHeight₁_eq_arakelovLogHeight]
  exact logHeight_le_arakelovLogHeight _

lemma arakelovLogHeight₁_le_logHeight₁ (x : K) :
    arakelovLogHeight₁ x ≤ (totalWeight K : ℝ) / 2 * log 2 + Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight, arakelovLogHeight₁_eq_arakelovLogHeight]
  simpa using arakelovLogHeight_le_logHeight ![x, 1]

end NumberField

namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

private lemma arakelovMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovMulHeight a.val = NumberField.arakelovMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ arakelovMulHeight_smul_eq _ ht

private lemma arakelovLogHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovLogHeight a.val = NumberField.arakelovLogHeight b.val := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_aux a b t h]

noncomputable def arakelovMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovMulHeight r.val) arakelovMulHeight_aux

noncomputable def arakelovLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovLogHeight r.val) arakelovLogHeight_aux

lemma arakelovMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight (mk K x hx) = NumberField.arakelovMulHeight x := by
  rfl

lemma arakelovLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovLogHeight (mk K x hx) = NumberField.arakelovLogHeight x := by
  rfl

lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : Projectivization K (ι → K)) :
    arakelovLogHeight x = log (arakelovMulHeight x) := by
  rw [← x.mk_rep, arakelovMulHeight_mk, arakelovLogHeight_mk,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]

lemma one_le_arakelovMulHeight (x : Projectivization K (ι → K)) : 1 ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.one_le_arakelovMulHeight _

lemma arakelovMulHeight_pos (x : Projectivization K (ι → K)) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x

lemma arakelovMulHeight_ne_zero (x : Projectivization K (ι → K)) : arakelovMulHeight x ≠ 0 :=
  (arakelovMulHeight_pos x).ne'

lemma arakelovLogHeight_nonneg (x : Projectivization K (ι → K)) : 0 ≤ arakelovLogHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight]
  exact log_nonneg x.one_le_arakelovMulHeight

@[simp]
lemma arakelovMulHeight_eq_one_of_subsingleton [Subsingleton ι]
    (x : Projectivization K (ι → K)) : arakelovMulHeight x = 1 := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
lemma arakelovLogHeight_eq_zero_of_subsingleton [Subsingleton ι]
    (x : Projectivization K (ι → K)) : arakelovLogHeight x = 0 := by
  simp [arakelovLogHeight_eq_log_arakelovMulHeight]

lemma mulHeight_le_arakelovMulHeight (x : Projectivization K (ι → K)) :
    mulHeight x ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, mulHeight_mk, arakelovMulHeight_mk]
  exact NumberField.mulHeight_le_arakelovMulHeight _

lemma arakelovMulHeight_le_mulHeight [Nonempty ι] (x : Projectivization K (ι → K)) :
    arakelovMulHeight x ≤
      (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * mulHeight x := by
  rw [← x.mk_rep, mulHeight_mk, arakelovMulHeight_mk]
  exact NumberField.arakelovMulHeight_le_mulHeight _

lemma logHeight_le_arakelovLogHeight (x : Projectivization K (ι → K)) :
    logHeight x ≤ arakelovLogHeight x := by
  rw [← x.mk_rep, logHeight_mk, arakelovLogHeight_mk]
  exact NumberField.logHeight_le_arakelovLogHeight _

lemma arakelovLogHeight_le_logHeight [Nonempty ι] (x : Projectivization K (ι → K)) :
    arakelovLogHeight x ≤ (Height.totalWeight K : ℝ) / 2 * log (Fintype.card ι) + logHeight x := by
  rw [← x.mk_rep, logHeight_mk, arakelovLogHeight_mk]
  exact NumberField.arakelovLogHeight_le_logHeight _

end Projectivization

end
