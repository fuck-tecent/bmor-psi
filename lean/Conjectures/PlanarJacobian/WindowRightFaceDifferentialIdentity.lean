import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Polynomial

theorem Conjectures.PlanarJacobian.WindowRightFaceDifferentialIdentity : (by
  classical
  exact ∀ (k : Type*) [Field k] [CharZero k],
    ∀ P Q : Polynomial (Polynomial k),
    P.natDegree = 8 → Q.natDegree = 12 →
    let dy := fun F : Polynomial (Polynomial k) =>
      Polynomial.sum F (fun i c => Polynomial.monomial i c.derivative)
    P.derivative * dy Q - dy P * Q.derivative = Polynomial.X^2 →
    let A := P.coeff 8
    let B := Q.coeff 12
    (2 : Polynomial k)*A*B.derivative = 3*A.derivative*B) := by
  intro k _ _ P Q hP hQ dy h
  -- Differentiating the coefficients in y does not raise the degree in x.
  have dyCoeff (F : Polynomial (Polynomial k)) (n : ℕ) :
      (dy F).coeff n = (F.coeff n).derivative := by
    dsimp only [dy]
    rw [coeff_sum, Polynomial.sum_def, Finset.sum_eq_single n]
    · exact coeff_monomial_same _ _
    · intro i _ hi
      rw [coeff_monomial_apply, ite_eq_right hi]
    · intro hn
      rw [coeff_monomial_same, notMem_support_iff.mp hn, map_zero]
  have dyDeg (F : Polynomial (Polynomial k)) : (dy F).natDegree ≤ F.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [dyCoeff, coeff_eq_zero_of_natDegree_lt hn, map_zero]
  -- Only one product of coefficients can contribute to each term of degree 19.
  have left : (P.derivative * dy Q).coeff 19 =
      P.derivative.coeff 7 * (dy Q).coeff 12 :=
    coeff_mul_add_eq_of_natDegree_le
      ((natDegree_derivative_le P).trans (by rw [hP])) ((dyDeg Q).trans hQ.le)
  have right : (dy P * Q.derivative).coeff 19 =
      (dy P).coeff 8 * Q.derivative.coeff 11 :=
    coeff_mul_add_eq_of_natDegree_le
      ((dyDeg P).trans hP.le) ((natDegree_derivative_le Q).trans (by rw [hQ]))
  have top := congrArg (fun F : Polynomial (Polynomial k) => F.coeff 19) h
  rw [coeff_sub, left, right, dyCoeff, dyCoeff, coeff_derivative, coeff_derivative,
    coeff_X_pow, ite_eq_right (by decide : 19 ≠ 2)] at top
  norm_num at top
  dsimp only
  apply mul_left_cancel₀ (by norm_num : (4 : Polynomial k) ≠ 0)
  linear_combination top
