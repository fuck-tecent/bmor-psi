import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/TwoPole.lean
-/

namespace RationalFibre

open Polynomial


 
lemma coeff_X_mul_derivative_sub (M : Type*) [Field M] (n : ℕ) (p : M[X]) :
    (X * derivative p - (n : M[X]) * p).coeff n = 0 := by
  rw [coeff_sub, ← C_eq_natCast, coeff_C_mul]
  cases n with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring



 
theorem no_log_primitive {M E : Type*} [Field M] [Field E] [Algebra M E] {t : E}
    (ht : Transcendental M t) (n : ℕ) (p : M[X]) {c : M} (hc : c ≠ 0) :
    aeval t (X * derivative p - (n : M[X]) * p) ≠ algebraMap M E c * t ^ n := by
  intro h
  have hq0 : aeval t (X * derivative p - (n : M[X]) * p - C c * X ^ n) = 0 := by
    rw [map_sub, h, map_mul, aeval_C, map_pow, aeval_X, sub_self]
  have hcoeff : (X * derivative p - (n : M[X]) * p - C c * X ^ n).coeff n = -c := by
    rw [coeff_sub, coeff_X_mul_derivative_sub, coeff_C_mul_X_pow]
    simp
  have hne : X * derivative p - (n : M[X]) * p - C c * X ^ n ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact hc (neg_eq_zero.mp hcoeff.symm)
  exact ht ⟨_, hne, hq0⟩

end RationalFibre
