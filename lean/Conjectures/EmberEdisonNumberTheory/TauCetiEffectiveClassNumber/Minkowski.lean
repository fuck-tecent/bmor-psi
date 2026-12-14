import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitIdealCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Extracted the effective class-number bounds.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/ClassNumber/Basic.lean
-/

open Module
open scoped NumberField

namespace NumberField

private lemma minkowski_factor_sq_mul_two_pow_le_four_pow {n s : ℕ} (h : 2 * s ≤ n) :
    (4 / Real.pi) ^ (2 * s) * ((n.factorial / n ^ n : ℝ)) ^ 2 * 2 ^ n ≤ 4 ^ n := by
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ?_)
    (by positivity)) ?_
  · have h_factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ h_factorial_le_pow (by positivity))
  · have h_pi_le_two : (4 : ℝ) / Real.pi ≤ 2 := by
      rw [div_le_iff₀] <;> linarith [Real.pi_gt_three]
    have h_four : (4 : ℝ) = 2 ^ 2 := by norm_num
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      h_pi_le_two _)
      (by positivity)) ?_
    rw [h_four, ← pow_mul, ← pow_add]
    gcongr <;> norm_num
    linarith


 
theorem classNumber_le_bound (F : Type*) [Field F] [NumberField F] :
    (classNumber F : ℝ) ≤
      |(discr F : ℝ)| * 4 ^ finrank ℚ F := by
  have := @exists_ideal_in_class_of_norm_le F _ _
  choose f hf using this
  have h_card : (Set.ncard (Set.image (fun C => (f C : Ideal (𝓞 F))) Set.univ)) ≤
      (4 / Real.pi) ^ (2 * InfinitePlace.nrComplexPlaces F) *
        ((finrank ℚ F).factorial / (finrank ℚ F) ^ finrank ℚ F) ^ 2 *
        |(discr F : ℝ)| * 2 ^ finrank ℚ F := by
    have h_card : (Set.ncard {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤
        (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces F *
          ((finrank ℚ F).factorial / (finrank ℚ F) ^ finrank ℚ F *
            Real.sqrt |(discr F : ℝ)|)}) ≤
        (4 / Real.pi) ^ (2 * InfinitePlace.nrComplexPlaces F) *
          ((finrank ℚ F).factorial / (finrank ℚ F) ^ finrank ℚ F) ^ 2 *
          |(discr F : ℝ)| * 2 ^ finrank ℚ F := by
      convert card_ideal_absNorm_le F _ |>.2 using 1
      · ring_nf; norm_num [Real.sq_sqrt <| abs_nonneg _]
      · refine le_trans ?_ (hf 1 |>.2)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors _)
    refine le_trans ?_ h_card
    gcongr
    · convert card_ideal_absNorm_le F _ |>.1 using 1
      refine le_trans ?_ (hf 1 |>.2)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors _)
    · simp only [Set.image_univ]
      exact Set.range_subset_iff.mpr fun C =>
        ⟨by intro h; simpa [h] using f C |>.2, hf C |>.2⟩
  refine le_trans ?_ (h_card.trans ?_)
  · rw [Set.ncard_image_of_injective _ fun x y hxy => ?_, Set.ncard_univ]
    · norm_num [classNumber]
    · have := hf x; have := hf y; aesop
  · 
    suffices h_simp : (4 / Real.pi) ^ (2 * InfinitePlace.nrComplexPlaces F) *
        ((finrank ℚ F).factorial / (finrank ℚ F) ^ finrank ℚ F) ^ 2 *
        2 ^ finrank ℚ F ≤ 4 ^ finrank ℚ F by
      convert mul_le_mul_of_nonneg_left h_simp (abs_nonneg (discr F : ℝ)) using 1; ring
    have := InfinitePlace.card_add_two_mul_card_eq_rank F
    exact minkowski_factor_sq_mul_two_pow_le_four_pow (by linarith)





 
theorem classNumber_le_of_abs_discr_le_of_finrank_le (F : Type*) [Field F] [NumberField F]
    {D : ℝ} {n : ℕ} (hD : |(discr F : ℝ)| ≤ D) (hn : finrank ℚ F ≤ n) :
    (classNumber F : ℝ) ≤ D * 4 ^ n := by
  calc
    (classNumber F : ℝ)
        ≤ |(discr F : ℝ)| * 4 ^ finrank ℚ F :=
          classNumber_le_bound F
    _ ≤ D * 4 ^ n := by
      gcongr
      · exact le_trans (abs_nonneg (discr F : ℝ)) hD
      · norm_num






 
theorem classNumber_le_nat_of_abs_discr_le_of_finrank_le (F : Type*) [Field F] [NumberField F]
    {D n : ℕ} (hD : |discr F| ≤ D) (hn : finrank ℚ F ≤ n) :
    classNumber F ≤ D * 4 ^ n := by
  have hD_real : |(discr F : ℝ)| ≤ (D : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hD
  exact_mod_cast classNumber_le_of_abs_discr_le_of_finrank_le F hD_real hn

 
theorem classNumber_le_of_abs_discr_le (F : Type*) [Field F] [NumberField F] {D : ℝ}
    (hD : |(discr F : ℝ)| ≤ D) :
    (classNumber F : ℝ) ≤ D * 4 ^ finrank ℚ F :=
  classNumber_le_of_abs_discr_le_of_finrank_le F hD le_rfl

 
theorem classNumber_le_nat_of_abs_discr_le (F : Type*) [Field F] [NumberField F] {D : ℕ}
    (hD : |discr F| ≤ D) :
    classNumber F ≤ D * 4 ^ finrank ℚ F :=
  classNumber_le_nat_of_abs_discr_le_of_finrank_le F hD le_rfl

 


end NumberField
