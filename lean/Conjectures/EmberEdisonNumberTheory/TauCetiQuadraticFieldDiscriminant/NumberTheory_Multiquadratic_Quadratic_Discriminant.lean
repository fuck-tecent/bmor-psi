import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_Multiquadratic_FundamentalDiscriminant_OfSquarefree
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_NumberField_Quadratic_RingOfIntegers
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_NumberField_IntegralSqrt

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Multiquadratic/Quadratic/Discriminant.lean
-/

section

open Polynomial
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}


 
theorem discr_eq_fundamentalDiscriminant (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) :
    NumberField.discr K = fundamentalDiscriminant d := by
  rw [fundamentalDiscriminant_def]
  split_ifs with h
  · exact NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf h
  · exact NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf h



 
theorem isFundamentalDiscr_discr (hK : Module.finrank ℚ K = 2) :
    Int.IsFundamentalDiscr (NumberField.discr K) := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  rw [discr_eq_fundamentalDiscriminant hmin hgen hsf]
  exact isFundamentalDiscr_fundamentalDiscriminant hsf


 
theorem exists_sq_eq_discr (hK : Module.finrank ℚ K = 2) :
    ∃ δ : K, δ ^ 2 = (NumberField.discr K : K) := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hθ : (θ : K) ^ 2 = d := by simpa using NumberField.coe_gen_sq hmin
  rw [discr_eq_fundamentalDiscriminant hmin hgen hsf, fundamentalDiscriminant_def]
  split_ifs
  · exact ⟨θ, hθ⟩
  · exact ⟨2 * θ, by rw [mul_pow, hθ]; push_cast; ring⟩





 
theorem exists_sq_sub_fundamentalDiscriminant_mul_sq_eq_four_mul_norm
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (z : 𝓞 K) :
    ∃ A B : ℤ, A ^ 2 - fundamentalDiscriminant d * B ^ 2 = 4 * Algebra.norm ℤ z := by
  by_cases hd : d % 4 = 1
  · rw [fundamentalDiscriminant_of_mod_four_eq_one hd]
    exact NumberField.exists_sq_sub_mul_sq_eq_four_mul_norm hmin hgen hsf z
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hd]
    obtain ⟨A, B, hAB⟩ :=
      NumberField.exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one hmin hgen hsf hd z
    exact ⟨2 * A, B, by linear_combination 4 * hAB⟩







 
theorem discr_adjoin_singleton_eq_fundamentalDiscriminant {L : Type*} [Field L] [CharZero L]
    {d : ℤ} (hsf : Squarefree d) {x : L} (hx : x ^ 2 = algebraMap ℤ L d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    let hxint : IsIntegral ℚ x := IsIntegral.of_pow (n := 2) (by norm_num) (by
      rw [hx, IsScalarTower.algebraMap_apply ℤ ℚ L]
      exact isIntegral_algebraMap)
    letI : NumberField (IntermediateField.adjoin ℚ {x}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hxint }
    NumberField.discr (IntermediateField.adjoin ℚ {x}) = fundamentalDiscriminant d := by
  have hxint : IsIntegral ℚ x := IsIntegral.of_pow (n := 2) (by norm_num) (by
    rw [hx, IsScalarTower.algebraMap_apply ℤ ℚ L]
    exact isIntegral_algebraMap)
  let _ : NumberField (IntermediateField.adjoin ℚ {x}) :=
    { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hxint }
  let pb : PowerBasis ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.powerBasis hxint
  have hpbsq : pb.gen ^ 2 = algebraMap ℤ (IntermediateField.adjoin ℚ {x}) d := by
    apply Subtype.ext
    simpa [pb, IntermediateField.adjoin.powerBasis_gen] using hx
  let theta : 𝓞 (IntermediateField.adjoin ℚ {x}) := NumberField.integralSqrt hpbsq
  apply discr_eq_fundamentalDiscriminant (θ := theta) (d := d) _ _ hsf
  · exact NumberField.minpoly_integralSqrt hpbsq hnsq
  · rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.algebraMap_integralSqrt]
    exact pb.adjoin_gen_eq_top

end TauCeti.Multiquadratic
