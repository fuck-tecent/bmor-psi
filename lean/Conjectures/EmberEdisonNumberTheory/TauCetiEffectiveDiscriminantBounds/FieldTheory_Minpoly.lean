import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Adjusted module headers and imports.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/FieldTheory/Minpoly.lean
-/

open Polynomial nonZeroDivisors

namespace TauCeti.Algebra





 
theorem minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq {F L : Type*} [Field F] [Ring L]
    [Algebra F L] {x : L} {n : ℕ} {r : F} (hn : n ≠ 0)
    (hxn : x ^ n = algebraMap F L r) (hdegree : (minpoly F x).natDegree = n) :
    minpoly F x = X ^ n - C r := by
  have hxint : IsIntegral F x :=
    minpoly.ne_zero_iff.mp fun hzero ↦ hn <| by simpa [hzero, eq_comm] using hdegree
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxint) (monic_X_pow_sub_C r hn)
    (minpoly.dvd F x (by simp [hxn])) ?_).symm
  rw [hdegree, natDegree_X_pow_sub_C]


 
theorem exists_quadratic_relation_of_natDegree_minpoly_eq_two {K L : Type*} [CommRing K] [Ring L]
    [Algebra K L] {y : L} (hdeg : (minpoly K y).natDegree = 2) :
    ∃ b c : K, y ^ 2 + algebraMap K L b * y + algebraMap K L c = 0 := by
  cases subsingleton_or_nontrivial K
  · simp [natDegree_of_subsingleton] at hdeg
  have hyint : IsIntegral K y := by
    by_contra h
    simp [minpoly.eq_zero h] at hdeg
  obtain ⟨b, c, hpoly⟩ := isMonicOfDegree_two_iff.mp ⟨hdeg, minpoly.monic hyint⟩
  refine ⟨b, c, ?_⟩
  simpa [hpoly] using minpoly.aeval K y

end TauCeti.Algebra



 
theorem minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors {A B : Type*} [CommRing A]
    [Nontrivial A] [Ring B] [Algebra A B] {x : B} (hx : IsIntegral A x) (hx₀ : x ∈ B⁰) :
    (minpoly A x).coeff 0 ≠ 0 := by
  intro h0
  have hm := minpoly.monic hx
  have h : divX (minpoly A x) * X = minpoly A x := by
    simpa [h0] using divX_mul_X_add (minpoly A x)
  have hq : (divX (minpoly A x)).Monic := monic_X.of_mul_monic_right (by rwa [h])
  have hX : Polynomial.aeval x (divX (minpoly A x)) = 0 :=
    (mem_nonZeroDivisors_iff.mp hx₀).2 _ <| by
      have hmx := minpoly.aeval A x
      rwa [← h, map_mul, aeval_X] at hmx
  exact (degree_divX_lt hm.ne_zero).not_ge (minpoly.min A x hq hX)
