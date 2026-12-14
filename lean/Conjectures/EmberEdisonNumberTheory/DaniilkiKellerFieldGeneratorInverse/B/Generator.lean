import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Poles
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Primitive
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.EuclideanDomain

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/B/Generator.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k]

theorem mem_baseField_iff {F : Poly2 k} {z : FunField k} :
    z ∈ baseField F ↔ ∃ a b : k[X], z = algebraMap (Poly2 k) (FunField k) (aeval F a) /
      algebraMap (Poly2 k) (FunField k) (aeval F b) := by
  unfold baseField
  rw [IntermediateField.mem_adjoin_simple_iff]
  simp only [Polynomial.aeval_algebraMap_apply]

theorem adjoin_generator_eq_top {F : Poly2 k} {t : FunField k}
    (ht : IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤) :
    IntermediateField.adjoin (baseField F) {t} = ⊤ := by
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := k), baseField,
    IntermediateField.adjoin_adjoin_left, Set.singleton_union]
  exact ht

theorem transcendental_baseField_of_algebraicIndependent {F G : Poly2 k}
    (hind : AlgebraicIndependent k ![F, G]) :
    Transcendental (baseField F) (algebraMap (Poly2 k) (FunField k) G) := by
  have h1 : AlgebraicIndependent k
      ![algebraMap (Poly2 k) (FunField k) F, algebraMap (Poly2 k) (FunField k) G] := by
    have := hind.map' (f := IsScalarTower.toAlgHom k (Poly2 k) (FunField k))
      (IsFractionRing.injective _ _)
    convert this using 1
    funext i; fin_cases i <;> rfl
  have h2 := h1.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  rw [← IntermediateField.transcendental_adjoin_iff] at h2
  have e : (![algebraMap (Poly2 k) (FunField k) F, algebraMap (Poly2 k) (FunField k) G] '' {0} :
      Set (FunField k)) = {algebraMap (Poly2 k) (FunField k) F} := by simp
  rw [e] at h2
  exact h2

theorem transcendental_generator {F : Poly2 k} {t z : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤)
    (hz : Transcendental (baseField F) z) : Transcendental (baseField F) t := by
  intro halg
  apply hz
  haveI := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hmem : z ∈ IntermediateField.adjoin (baseField F) {t} := by rw [htop]; trivial
  exact (Algebra.IsAlgebraic.isAlgebraic
    (⟨z, hmem⟩ : IntermediateField.adjoin (baseField F) {t})).algHom (IntermediateField.val _)

theorem exists_coprime_ratio {F : Poly2 k} {t : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤)
    (htr : Transcendental (baseField F) t) (z : FunField k) :
    ∃ f g : (baseField F)[X], g ≠ 0 ∧ IsCoprime f g ∧ z * aeval t g = aeval t f := by
  classical
  have hmem : z ∈ IntermediateField.adjoin (baseField F) {t} := by rw [htop]; trivial
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hmem
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr
  by_cases hs : s = 0
  · refine ⟨0, 1, one_ne_zero, isCoprime_zero_left.mpr isUnit_one, ?_⟩
    rw [hrs, hs]; simp
  set d := GCDMonoid.gcd r s
  have hd : d ≠ 0 := fun h => hs ((gcd_eq_zero_iff r s).1 h).2
  refine ⟨r / d, s / d, ?_, isCoprime_div_gcd_div_gcd hs, ?_⟩
  · intro h0
    apply hs
    rw [← EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right r s), h0, mul_zero]
  · have hst : aeval t s ≠ 0 := fun h => hs (hinj (by rw [h, map_zero]))
    have er : r = d * (r / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left r s)).symm
    have es : s = d * (s / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right r s)).symm
    have hdt : aeval t d ≠ 0 := fun h => hd (hinj (by rw [h, map_zero]))
    rw [hrs, div_mul_eq_mul_div, div_eq_iff hst]
    conv_lhs => rw [er]
    conv_rhs => rw [es]
    rw [map_mul, map_mul]
    ring

end RationalFibre
