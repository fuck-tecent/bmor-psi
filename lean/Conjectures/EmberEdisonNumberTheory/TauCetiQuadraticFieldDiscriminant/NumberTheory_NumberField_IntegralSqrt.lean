import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.RingTheory_AdjoinRoot_Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/IntegralSqrt.lean
-/

section

open Polynomial

open scoped NumberField
open NumberField

namespace NumberField

variable {K : Type*} [Field K] {x : K} {d : ℤ}


 
noncomputable def integralSqrt (hx : x ^ 2 = algebraMap ℤ K d) : 𝓞 K :=
  ⟨x, IsIntegral.of_pow two_pos (hx ▸ isIntegral_algebraMap)⟩

 
@[simp] theorem algebraMap_integralSqrt (hx : x ^ 2 = algebraMap ℤ K d) :
    algebraMap (𝓞 K) K (integralSqrt hx) = x :=
  NumberField.RingOfIntegers.map_mk x _

 
@[simp] theorem integralSqrt_sq (hx : x ^ 2 = algebraMap ℤ K d) :
    integralSqrt hx ^ 2 = algebraMap ℤ (𝓞 K) d := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_pow, algebraMap_integralSqrt, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
  exact hx





 
theorem minpoly_integralSqrt [CharZero K] (hx : x ^ 2 = algebraMap ℤ K d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) : minpoly ℤ (integralSqrt hx) = X ^ 2 - C d := by
  have hxQ : x ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := by
    rw [hx, IsScalarTower.algebraMap_apply ℤ ℚ K]
    norm_num
  have hirr : Irreducible (X ^ 2 - C ((d : ℤ) : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime (by decide) fun y hy =>
      hnsq ⟨y, by simpa [pow_two] using hy.symm⟩
  have haeval : aeval x (X ^ 2 - C ((d : ℤ) : ℚ)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, hxQ, sub_self]
  have hminQ : minpoly ℚ x = X ^ 2 - C ((d : ℤ) : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval
      (monic_X_pow_sub_C ((d : ℤ) : ℚ) (by norm_num))).symm
  have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K
    (IsIntegralClosure.isIntegral ℤ K (integralSqrt hx))
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← hfrac, algebraMap_integralSqrt hx, hminQ]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    map_intCast]
  norm_num

end NumberField

namespace TauCeti


 
theorem sq_one_add_div_two_sub_self {K : Type*} [Field K] [CharZero K]
    {x : K} {d : ℤ} (hx : x ^ 2 = algebraMap ℤ K d) (hd : d % 4 = 1) :
    ((1 + x) / 2) ^ 2 - (1 + x) / 2 = algebraMap ℤ K (d / 4) := by
  have he : d = 4 * (d / 4) + 1 := by omega
  have heK : (d : K) = 4 * ((d / 4 : ℤ) : K) + 1 := by exact_mod_cast he
  field_simp
  linear_combination hx + heK


 
theorem isIntegral_one_add_div_two_of_sq_eq {K : Type*} [Field K] [CharZero K]
    {x : K} {d : ℤ} (hx : x ^ 2 = algebraMap ℤ K d) (hd : d % 4 = 1) :
    IsIntegral ℤ ((1 + x) / 2) := by
  refine ⟨X ^ 2 - X - C (d / 4), ?_, ?_⟩
  · monicity!
  · simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using
      sq_one_add_div_two_sub_self hx hd

end TauCeti

namespace TauCeti.NumberField






 
theorem exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_adjoinRoot (d : ℤ) (q : ℚ)
    (hq : (d : ℚ) = q) [Fact (Irreducible (X ^ 2 - C q))] :
    ∃ θ : 𝓞 (AdjoinRoot (X ^ 2 - C q)),
      minpoly ℤ θ = X ^ 2 - C d ∧
        Algebra.adjoin ℚ {(θ : AdjoinRoot (X ^ 2 - C q))} = ⊤ := by
  let K := AdjoinRoot (X ^ 2 - C q)
  let x : K := AdjoinRoot.root (X ^ 2 - C q)
  have hx : x ^ 2 = algebraMap ℤ K d := by
    rw [AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℤ ℚ]
    simp [hq]
  have hnoRoot : ∀ b, b ^ 2 ≠ q :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mp (Fact.out)
  have hnsq : ¬ IsSquare ((d : ℤ) : ℚ) := by
    rintro ⟨s, hs⟩
    exact hnoRoot s (by rw [pow_two, ← hq, hs])
  refine ⟨integralSqrt hx, minpoly_integralSqrt hx hnsq, ?_⟩
  have hθx : ((integralSqrt hx : 𝓞 K) : K) = x := algebraMap_integralSqrt hx
  rw [hθx]
  exact AdjoinRoot.adjoinRoot_eq_top

end TauCeti.NumberField
