import Conjectures.PlanarJacobian.DegreeWindowReduction.Coefficients9

namespace DegreeWindow

open Polynomial
noncomputable section

variable {k : Type*} [Field k] [CharZero k]

def face9 (k : Type*) [Field k] : k[X] := X^8 * (X+1)

private theorem eulerCoeff9 (z : k[X]) (n : ℕ) :
    (X*derivative z).coeff n = z.coeff n * (n : k) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- The indicial equation at zero is 3n = 40, which has no integer solution. -/
private theorem recurrence9 (z : k[X])
    (h : 3*(X*derivative z) - 40*z = X*(45*z - 3*(X*derivative z))) : z = 0 := by
  have step (n : ℕ) (hz : (X*(45*z - 3*(X*derivative z))).coeff n = 0) :
      z.coeff n = 0 := by
    rw [← h, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul, eulerCoeff9] at hz
    have nonzero : 3*(n : k)-40 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (show 3*n ≠ 40 by omega)
    refine (mul_eq_zero.mp ?_).resolve_left nonzero
    linear_combination hz
  ext n
  rw [coeff_zero]
  induction n with
  | zero => exact step 0 (coeff_X_mul_zero _)
  | succ n ih =>
    apply step
    rw [coeff_X_mul, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul, eulerCoeff9, ih]
    simp

private theorem homogeneous9 (z : k[X])
    (h : 3*face9 k*derivative z - 5*derivative (face9 k)*z = 0) : z = 0 := by
  apply recurrence9
  apply mul_left_cancel₀ (pow_ne_zero 7 (X_ne_zero : (X : k[X]) ≠ 0))
  unfold face9 at h
  norm_num [derivative_mul, derivative_X_pow, map_ofNat] at h
  linear_combination h

omit [CharZero k] in
private theorem particular9 (u : k) :
    let v := C u * (X^9 * (X+1)^2 * quartic9 k)
    3*face9 k*derivative v - 5*derivative (face9 k)*v =
      C (-455*u)*(face9 k)^2 := by
  dsimp only
  unfold face9
  norm_num [derivative_mul, derivative_X_pow, derivative_pow, map_ofNat]
  linear_combination -(C u * (X^8*(X+1))^2) * (quarticBezout9 (k := k))

private theorem scale9 {R : Type*} [CommRing R] (x y g u : R) :
    (x^8*y)^20 * (u * (x^9*y^2*g)) = u * ((x^169*y^22)*g) := by
  ring

theorem solveRight9 {w : k[X]} {u : k}
    (h : 3*face9 k*derivative w - 5*derivative (face9 k)*w =
      C (-455*u)*(face9 k)^2) :
    (face9 k)^20 * w = rightDefect9 u := by
  let v := C u * (X^9 * (X+1)^2 * quartic9 k)
  have hv : 3*face9 k*derivative v - 5*derivative (face9 k)*v =
      C (-455*u)*(face9 k)^2 := particular9 u
  have hw : w - v = 0 := by
    apply homogeneous9
    rw [map_sub]
    linear_combination h - hv
  rw [sub_eq_zero.mp hw, rightDefect9, map_zero, sub_zero, map_neg, map_one,
    sub_neg_eq_add, face9]
  exact scale9 X (X+1) (quartic9 k) (C u)

/-- Differentiate just the coefficients in the outer polynomial variable. -/
def dy9 (f : Polynomial (Polynomial k)) : Polynomial (Polynomial k) :=
  f.sum (fun i c => monomial i c.derivative)

omit [CharZero k] in
theorem dyCoeff9 (f : Polynomial (Polynomial k)) (n : ℕ) :
    (dy9 f).coeff n = (f.coeff n).derivative := by
  rw [dy9, coeff_sum, Polynomial.sum_def, Finset.sum_eq_single n]
  · exact coeff_monomial_same _ _
  · intro i _ hi
    rw [coeff_monomial_apply, ite_eq_right hi]
  · intro hn
    rw [coeff_monomial_same, notMem_support_iff.mp hn, map_zero]

omit [CharZero k] in
theorem dyDegree9 (f : Polynomial (Polynomial k)) : (dy9 f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [dyCoeff9, coeff_eq_zero_of_natDegree_lt hn, map_zero]

/-- In the (9,27) chart the Jacobian of P with the reduced defect W has
rightmost coefficient 2μr³. This fixes the coefficient used after centering. -/
theorem rightFromBracket9 (P W : Polynomial (Polynomial k)) {u : k}
    (hp : P.natDegree ≤ 6) (hw : W.natDegree ≤ 5)
    (hc : P.coeff 6 = (face9 k)^2)
    (hj : (P.derivative * dy9 W - dy9 P * W.derivative).coeff 10 =
      2*C (-455*u)*(face9 k)^3) :
    (face9 k)^20 * W.coeff 5 = rightDefect9 u := by
  have hleft : (P.derivative * dy9 W).coeff 10 =
      P.derivative.coeff 5 * (dy9 W).coeff 5 :=
    coeff_mul_add_eq_of_natDegree_le
      ((natDegree_derivative_le P).trans (by omega : P.natDegree - 1 ≤ 5))
      ((dyDegree9 W).trans hw)
  have hright : (dy9 P * W.derivative).coeff 10 =
      (dy9 P).coeff 6 * W.derivative.coeff 4 :=
    coeff_mul_add_eq_of_natDegree_le ((dyDegree9 P).trans hp)
      ((natDegree_derivative_le W).trans (by omega : W.natDegree - 1 ≤ 4))
  rw [coeff_sub, hleft, hright, dyCoeff9, dyCoeff9, coeff_derivative,
    coeff_derivative] at hj
  norm_num [hc, derivative_sq, map_ofNat] at hj
  apply solveRight9
  have hr : face9 k ≠ 0 := by
    unfold face9
    exact mul_ne_zero (pow_ne_zero 8 X_ne_zero)
      (by simpa using X_sub_C_ne_zero (-1 : k))
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : k[X]) ≠ 0) hr)
  have ec : C (-455*u) = -(455 : k[X])*C u := by
    simp only [map_mul, map_neg, map_ofNat]
  rw [ec]
  linear_combination hj

theorem excludeRight9 [IsAlgClosed k] {u : k} (hu : u ≠ 0)
    (P W : Polynomial (Polynomial k))
    (hp : P.natDegree ≤ 6) (hw : W.natDegree ≤ 5)
    (hc : P.coeff 6 = (face9 k)^2)
    (hj : (P.derivative * dy9 W - dy9 P * W.derivative).coeff 10 =
      2*C (-455*u)*(face9 k)^3)
    (a b c d e l : k[X]) (q : Polynomial (Polynomial k))
    (ha : a.natDegree ≤ 35) (hb : b.natDegree ≤ 53) (ha0 : X^26 ∣ a) (hb0 : X^39 ∣ b)
    (h : (q^2 - (sextic9 a b c d e)^3 - C l*sextic9 a b c d e).natDegree ≤ 5)
    (h5 : (q^2 - (sextic9 a b c d e)^3 - C l*sextic9 a b c d e).coeff 5 =
      (face9 k)^20 * W.coeff 5) : False :=
  excludeCentered9 hu a b c d e l q ha hb ha0 hb0 h (h5.trans (rightFromBracket9 P W hp hw hc hj))

end
end DegreeWindow
