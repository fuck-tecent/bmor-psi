import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Trace.Basic
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.FieldTheory_Minpoly

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adjusted module headers and imports.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/FieldTheory/Trace.lean
-/

open Module Polynomial

namespace TauCeti

namespace Algebra


 
theorem trace_eq_zero_of_sq_algebraMap_of_not_mem_range {F L : Type*} [Field F] [Field L]
    [Algebra F L] {x : L} {r : F}
    (hx2 : x ^ 2 = algebraMap F L r) (hx : x ∉ (algebraMap F L).range) :
    Algebra.trace F L x = 0 := by
  by_cases hfd : FiniteDimensional F L
  swap
  · rw [Algebra.trace_eq_zero_of_not_exists_basis F ?_, LinearMap.zero_apply]
    · rintro ⟨s, ⟨b⟩⟩
      exact hfd (Module.Finite.of_basis b)
  have haeval : aeval x (X ^ 2 - C r : F[X]) = 0 := by simp [hx2]
  have hdvd : minpoly F x ∣ (X ^ 2 - C r) := minpoly.dvd F x haeval
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hne : (X ^ 2 - C r : F[X]) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) r
  have hdeg2 : (minpoly F x).natDegree = 2 := by
    have hle : (minpoly F x).natDegree ≤ 2 := by
      have := Polynomial.natDegree_le_of_dvd hdvd hne
      simpa [Polynomial.natDegree_X_pow_sub_C] using this
    have hge : 2 ≤ (minpoly F x).natDegree := by
      by_contra h
      rw [not_le] at h
      interval_cases hh : (minpoly F x).natDegree
      · exact (minpoly.natDegree_pos hint).ne' hh
      · exact hx (minpoly.natDegree_eq_one_iff.mp hh)
    omega
  have heq : minpoly F x = X ^ 2 - C r :=
    minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq two_ne_zero hx2 hdeg2
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, heq]
  have hnc : (X ^ 2 - C r : F[X]).nextCoeff = 0 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos
      (by rw [Polynomial.natDegree_X_pow_sub_C]; norm_num)]
    simp [Polynomial.coeff_X_pow]
  rw [hnc]; simp

variable {F L : Type*} [Field F] [Field L] [Algebra F L]


 
theorem discr_one_elem_eq_of_sq_algebraMap {x : L} {a : F} (hfin : finrank F L = 2)
    (hx2 : x ^ 2 = algebraMap F L a) (hx : x ∉ (algebraMap F L).range) :
    Algebra.discr F ![1, x] = 4 * a := by
  have : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hfin
  have htr0 : Algebra.trace F L x = 0 :=
    trace_eq_zero_of_sq_algebraMap_of_not_mem_range hx2 hx
  have hone : (1 : L) = algebraMap F L 1 := (map_one _).symm
  have hxmul : x * x = algebraMap F L a := by
    rw [← pow_two]
    exact hx2
  have e00 : Algebra.traceMatrix F ![1, x] 0 0 = 2 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    simp only [Matrix.cons_val_zero, mul_one]
    rw [hone, Algebra.trace_algebraMap, hfin]
    simp
  have e11 : Algebra.traceMatrix F ![1, x] 1 1 = 2 * a := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hxmul, Algebra.trace_algebraMap, hfin]
    simp [nsmul_eq_mul]
  have e01 : Algebra.traceMatrix F ![1, x] 0 1 = 0 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact htr0
  have e10 : Algebra.traceMatrix F ![1, x] 1 0 = 0 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    exact htr0
  rw [Algebra.discr_def, Matrix.det_fin_two, e00, e11, e01, e10]
  ring

end Algebra

end TauCeti

namespace NumberField

 
theorem trace_eq_zero_of_sq_ratCast {K : Type*} [Field K] [NumberField K]
    {x : K} {r : ℚ} (hx2 : x ^ 2 = algebraMap ℚ K r) (hx : x ∉ (algebraMap ℚ K).range) :
    Algebra.trace ℚ K x = 0 :=
  TauCeti.Algebra.trace_eq_zero_of_sq_algebraMap_of_not_mem_range hx2 hx

end NumberField
