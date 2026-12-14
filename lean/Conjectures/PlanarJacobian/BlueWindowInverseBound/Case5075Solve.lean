import Conjectures.PlanarJacobian.BlueWindowInverseBound.Case5075Top
import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem branchB_expand_low (a b e2 e1 e0 r1 r0 : L1 k) :
    let Y : L1 k := single 1 (1 : k)
    let H : (L1 k)[X] := C (Y ^ 2) * X ^ 3 + C a * X + C b
    let E : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
    let D : (L1 k)[X] := C r1 * X + C r0
    (2 : (L1 k)[X]) * L1jac (H ^ 2 + E) (H ^ 3 + C (single 0 ((3 : k) / 2)) * (E * H) + D) =
      C (12 * Y ^ 4 * dY r1 - 8 * Y ^ 3 * r1 - 9 * Y ^ 2 * dY e2 * e2 + 12 * Y * e2 ^ 2) * X ^ 6 +
      C (12 * Y ^ 4 * dY r0 - 9 * Y ^ 2 * dY e1 * e2 - 9 * Y ^ 2 * dY e2 * e1 + 18 * Y * e1 * e2) * X ^ 5 +
      C (16 * Y ^ 2 * a * dY r1 - 4 * Y ^ 2 * dY a * r1 - 9 * Y ^ 2 * dY e0 * e2 -
         9 * Y ^ 2 * dY e1 * e1 - 9 * Y ^ 2 * dY e2 * e0 - 8 * Y * a * r1 + 12 * Y * e0 * e2 +
         6 * Y * e1 ^ 2 - 3 * a * dY e2 * e2 + 6 * dY a * e2 ^ 2) * X ^ 4 +
      C (16 * Y ^ 2 * a * dY r0 + 12 * Y ^ 2 * b * dY r1 - 4 * Y ^ 2 * dY b * r1 -
         9 * Y ^ 2 * dY e0 * e1 - 9 * Y ^ 2 * dY e1 * e0 - 8 * Y * b * r1 + 6 * Y * e0 * e1 -
         3 * a * dY e1 * e2 - 3 * a * dY e2 * e1 + 9 * dY a * e1 * e2 + 6 * dY b * e2 ^ 2) * X ^ 3 +
      C (12 * Y ^ 2 * b * dY r0 - 9 * Y ^ 2 * dY e0 * e0 + 4 * a ^ 2 * dY r1 - 4 * a * dY a * r1 -
         3 * a * dY e0 * e2 - 3 * a * dY e1 * e1 - 3 * a * dY e2 * e0 + 6 * dY a * e0 * e2 +
         3 * dY a * e1 ^ 2 + 9 * dY b * e1 * e2 - 2 * dY e2 * r1 + 4 * dY r1 * e2) * X ^ 2 +
      C (4 * a ^ 2 * dY r0 + 4 * a * b * dY r1 - 4 * a * dY b * r1 - 3 * a * dY e0 * e1 -
         3 * a * dY e1 * e0 - 4 * b * dY a * r1 + 3 * dY a * e0 * e1 + 6 * dY b * e0 * e2 +
         3 * dY b * e1 ^ 2 - 2 * dY e1 * r1 + 4 * dY r0 * e2 + 2 * dY r1 * e1) * X +
      C (4 * a * b * dY r0 - 3 * a * dY e0 * e0 - 4 * b * dY b * r1 + 3 * dY b * e0 * e1 -
         2 * dY e0 * r1 + 2 * dY r0 * e1) := by
  intro Y H E D
  rw [L1jac_H2_E_two]
  have hdY2 : dY (Y ^ 2) = 2 * Y := by
    dsimp only [Y]; rw [L1_single_pow, dY_single, L1_nat 2, L1_single_mul_single]; congr 1 <;> norm_num
  have hHx : H.derivative = C (3 * Y ^ 2) * X ^ 2 + C a := by
    dsimp only [H]; simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  have hHy : dYP H = C (2 * Y) * X ^ 3 + C (dY a) * X + C (dY b) := by
    dsimp only [H]; simp only [map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, add_zero, hdY2]
  have hEx : E.derivative = C (2 * e2) * X + C e1 := by
    dsimp only [E]; simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  have hEy : dYP E = C (dY e2) * X ^ 2 + C (dY e1) * X + C (dY e0) := by
    dsimp only [E]; simp only [map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, add_zero]
  have hDx : D.derivative = C r1 := by
    dsimp only [D]; simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, add_zero, mul_one]
  have hDy : dYP D = C (dY r1) * X + C (dY r0) := by
    dsimp only [D]; simp only [map_add, dYP_mul, dYP_C, dYP_X, mul_zero, add_zero]
  rw [L1jac, L1jac, L1jac, hHx, hHy, hEx, hEy, hDx, hDy]; dsimp only [H, E]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

omit [CharZero k] [IsAlgClosed k] in
theorem branchB_alg_J2 {R : Type*} [CommRing R] (Y a b e2 e1 e0 v da db de2 de1 de0 dv : R)
    (hRv : e2 * v - e0 * e2 - 2 * e1 ^ 2 = 0)
    (hRa : a * e2 ^ 2 - Y ^ 2 * (2 * e2 * v - 3 * e1 ^ 2) = 0)
    (hRb : b * e2 ^ 3 - Y ^ 2 * (2 * e1 ^ 3 - 2 * e1 * e2 * v) = 0)
    (hdRv : de2 * v + e2 * dv - de0 * e2 - e0 * de2 - 4 * e1 * de1 = 0)
    (hdRa : da * e2 ^ 2 + 2 * a * e2 * de2 - 2 * Y * (2 * e2 * v - 3 * e1 ^ 2) - Y ^ 2 * (2 * de2 * v + 2 * e2 * dv - 6 * e1 * de1) = 0)
    (hdRb : db * e2 ^ 3 + 3 * b * e2 ^ 2 * de2 - 2 * Y * (2 * e1 ^ 3 - 2 * e1 * e2 * v) - Y ^ 2 * (6 * e1 ^ 2 * de1 - 2 * de1 * e2 * v - 2 * e1 * de2 * v - 2 * e1 * e2 * dv) = 0) :
    e2 ^ 3 * (3 * (-12 * Y ^ 5 * e0 * de0 - 4 * Y ^ 3 * a * e0 * de2 - 4 * Y ^ 3 * a * e1 * de1 -
      4 * Y ^ 3 * a * e2 * de0 + 12 * Y ^ 3 * b * e1 * de2 + 12 * Y ^ 3 * b * e2 * de1 +
      8 * Y ^ 3 * e0 * e2 * da + 4 * Y ^ 3 * e1 ^ 2 * da + 12 * Y ^ 3 * e1 * e2 * db -
      24 * Y ^ 2 * b * e1 * e2 + 4 * Y * a ^ 2 * e2 * de2 - 2 * Y * a * e2 ^ 2 * da +
      3 * Y * e2 ^ 2 * de2 - 4 * a ^ 2 * e2 ^ 2 - 4 * e2 ^ 3)) =
    e2 ^ 3 * (3 * (-12 * Y ^ 5 * v * dv + 3 * Y * e2 ^ 2 * de2 - 4 * e2 ^ 3)) := by
  linear_combination
    (-6 * Y * e2 * (-4 * Y ^ 2 * e0 * e2 - 2 * Y ^ 2 * e1 ^ 2 + a * e2 ^ 2)) * hdRa +
    (36 * Y ^ 3 * e1 * e2) * hdRb + (12 * Y ^ 3 * e2 ^ 2 * (3 * Y ^ 2 * e0 + a * e2)) * hdRv +
    (-12 * (-6 * Y ^ 3 * de1 * e1 * e2 + 4 * Y ^ 3 * de2 * e0 * e2 + 8 * Y ^ 3 * de2 * e1 ^ 2 -
      2 * Y ^ 3 * de2 * e2 * v + 2 * Y ^ 3 * dv * e2 ^ 2 - 6 * Y ^ 2 * e1 ^ 2 * e2 +
      4 * Y ^ 2 * e2 ^ 2 * v - 2 * Y * a * de2 * e2 ^ 2 + a * e2 ^ 3)) * hRa +
    (-36 * Y ^ 2 * (-Y * de1 * e2 + 2 * Y * de2 * e1 + 2 * e1 * e2)) * hRb +
    (-12 * Y ^ 4 * (3 * Y * de2 * e0 * e2 + 6 * Y * de2 * e1 ^ 2 - 4 * Y * de2 * e2 * v +
      Y * dv * e2 ^ 2 - 12 * e1 ^ 2 * e2 + 8 * e2 ^ 2 * v)) * hRv

omit [CharZero k] [IsAlgClosed k] in
theorem branchB_alg_J1 {R : Type*} [CommRing R] (Y a b e2 e1 e0 v da db de2 de1 de0 dv : R)
    (hRv : e2 * v - e0 * e2 - 2 * e1 ^ 2 = 0)
    (hRa : a * e2 ^ 2 - Y ^ 2 * (2 * e2 * v - 3 * e1 ^ 2) = 0)
    (hRb : b * e2 ^ 3 - Y ^ 2 * (2 * e1 ^ 3 - 2 * e1 * e2 * v) = 0)
    (hdRv : de2 * v + e2 * dv - de0 * e2 - e0 * de2 - 4 * e1 * de1 = 0)
    (hdRa : da * e2 ^ 2 + 2 * a * e2 * de2 - 2 * Y * (2 * e2 * v - 3 * e1 ^ 2) - Y ^ 2 * (2 * de2 * v + 2 * e2 * dv - 6 * e1 * de1) = 0)
    (hdRb : db * e2 ^ 3 + 3 * b * e2 ^ 2 * de2 - 2 * Y * (2 * e1 ^ 3 - 2 * e1 * e2 * v) - Y ^ 2 * (6 * e1 ^ 2 * de1 - 2 * de1 * e2 * v - 2 * e1 * de2 * v - 2 * e1 * e2 * dv) = 0) :
    e2 ^ 4 * (3 * (-4 * Y ^ 3 * a * e0 * de1 - 4 * Y ^ 3 * a * e1 * de0 + 4 * Y ^ 3 * e0 * e1 * da +
      8 * Y ^ 3 * e0 * e2 * db + 4 * Y ^ 3 * e1 ^ 2 * db + 4 * Y * a ^ 2 * e1 * de2 +
      4 * Y * a ^ 2 * e2 * de1 + 4 * Y * a * b * e2 * de2 - 2 * Y * a * e2 ^ 2 * db -
      2 * Y * b * e2 ^ 2 * da + 6 * Y * e1 * e2 * de2 + 3 * Y * e2 ^ 2 * de1 -
      8 * a ^ 2 * e1 * e2 - 4 * a * b * e2 ^ 2 - 10 * e1 * e2 ^ 2)) =
    e2 ^ 4 * (3 * (6 * Y * e1 * de2 + 3 * Y * e2 * de1 - 10 * e1 * e2) * e2) := by
  linear_combination
    (-6 * Y * e2 ^ 2 * (-2 * Y ^ 2 * e0 * e1 + b * e2 ^ 2)) * hdRa +
    (-6 * Y * e2 * (-4 * Y ^ 2 * e0 * e2 - 2 * Y ^ 2 * e1 ^ 2 + a * e2 ^ 2)) * hdRb +
    (12 * Y ^ 3 * a * e1 * e2 ^ 3) * hdRv +
    (-12 * (Y ^ 3 * de1 * e0 * e2 ^ 2 + 2 * Y ^ 3 * de1 * e1 ^ 2 * e2 - 3 * Y ^ 3 * de1 * e2 ^ 2 * v +
      Y ^ 3 * de2 * e0 * e1 * e2 - 4 * Y ^ 3 * de2 * e1 ^ 3 + 5 * Y ^ 3 * de2 * e1 * e2 * v -
      2 * Y ^ 2 * e1 ^ 3 * e2 - Y * a * de1 * e2 ^ 3 - Y * a * de2 * e1 * e2 ^ 2 + 2 * a * e1 * e2 ^ 3)) * hRa +
    (-6 * (-6 * Y ^ 3 * de1 * e1 * e2 + 12 * Y ^ 3 * de2 * e0 * e2 + 6 * Y ^ 3 * de2 * e1 ^ 2 +
      2 * Y ^ 3 * de2 * e2 * v + 2 * Y ^ 3 * dv * e2 ^ 2 - 6 * Y ^ 2 * e1 ^ 2 * e2 +
      4 * Y ^ 2 * e2 ^ 2 * v - 7 * Y * a * de2 * e2 ^ 2 + 2 * a * e2 ^ 3)) * hRb +
    (12 * Y ^ 4 * (-9 * Y * de1 * e1 ^ 2 * e2 + 6 * Y * de1 * e2 ^ 2 * v + 9 * Y * de2 * e1 ^ 3 -
      8 * Y * de2 * e1 * e2 * v + 2 * Y * dv * e1 * e2 ^ 2 - 2 * e1 ^ 3 * e2 + 4 * e1 * e2 ^ 2 * v)) * hRv

omit [CharZero k] [IsAlgClosed k] in
theorem branchB_alg_J0 {R : Type*} [CommRing R] (Y a b e2 e1 e0 v db de2 de1 de0 dv : R)
    (hRv : e2 * v - e0 * e2 - 2 * e1 ^ 2 = 0)
    (hRa : a * e2 ^ 2 - Y ^ 2 * (2 * e2 * v - 3 * e1 ^ 2) = 0)
    (hRb : b * e2 ^ 3 - Y ^ 2 * (2 * e1 ^ 3 - 2 * e1 * e2 * v) = 0)
    (hdRv : de2 * v + e2 * dv - de0 * e2 - e0 * de2 - 4 * e1 * de1 = 0)
    (hdRb : db * e2 ^ 3 + 3 * b * e2 ^ 2 * de2 - 2 * Y * (2 * e1 ^ 3 - 2 * e1 * e2 * v) - Y ^ 2 * (6 * e1 ^ 2 * de1 - 2 * de1 * e2 * v - 2 * e1 * de2 * v - 2 * e1 * e2 * dv) = 0) :
    e2 ^ 3 * (e2 ^ 2 * (3 * (-4 * Y ^ 3 * a * e0 * de0 + 4 * Y ^ 3 * e0 * e1 * db +
      4 * Y * a * b * e1 * de2 + 4 * Y * a * b * e2 * de1 - 2 * Y * b * e2 ^ 2 * db +
      2 * Y * e1 ^ 2 * de2 + 2 * Y * e1 * e2 * de1 - Y * e2 ^ 2 * de0 - 8 * a * b * e1 * e2 - 4 * e1 ^ 2 * e2))) =
    e2 ^ 3 * (3 * (12 * Y ^ 5 * e1 ^ 2 * v * dv - 8 * Y ^ 5 * e2 * v ^ 2 * dv +
      6 * Y * e1 * e2 ^ 3 * de1 - Y * e2 ^ 4 * dv - 4 * e1 ^ 2 * e2 ^ 3)) := by
  linear_combination
    (-6 * Y * e2 ^ 2 * (-2 * Y ^ 2 * e0 * e1 + b * e2 ^ 2)) * hdRb +
    (3 * Y * e2 ^ 4 * (4 * Y ^ 2 * a * e0 + e2 ^ 2)) * hdRv +
    (-12 * Y ^ 2 * (-4 * Y * de1 * e0 * e1 * e2 ^ 2 - 2 * Y * de1 * e1 ^ 3 * e2 + 2 * Y * de1 * e1 * e2 ^ 2 * v -
      Y * de2 * e0 ^ 2 * e2 ^ 2 + Y * de2 * e0 * e2 ^ 2 * v - 2 * Y * de2 * e1 ^ 4 + 2 * Y * de2 * e1 ^ 2 * e2 * v +
      Y * dv * e0 * e2 ^ 3 + 4 * e1 ^ 4 * e2 - 4 * e1 ^ 2 * e2 ^ 2 * v)) * hRa +
    (6 * (-6 * Y ^ 3 * de1 * e1 ^ 2 * e2 + 2 * Y ^ 3 * de1 * e2 ^ 2 * v - 6 * Y ^ 3 * de2 * e0 * e1 * e2 +
      6 * Y ^ 3 * de2 * e1 ^ 3 - 4 * Y ^ 3 * de2 * e1 * e2 * v + 2 * Y ^ 3 * dv * e1 * e2 ^ 2 -
      4 * Y ^ 2 * e1 ^ 3 * e2 + 4 * Y ^ 2 * e1 * e2 ^ 2 * v + 2 * Y * a * de1 * e2 ^ 3 +
      2 * Y * a * de2 * e1 * e2 ^ 2 + 3 * Y * b * de2 * e2 ^ 3 - 4 * a * e1 * e2 ^ 3)) * hRb +
    (-3 * Y * e2 * (-24 * Y ^ 4 * de1 * e1 ^ 3 + 24 * Y ^ 4 * de1 * e1 * e2 * v - 12 * Y ^ 4 * de2 * e0 * e1 ^ 2 +
      8 * Y ^ 4 * de2 * e0 * e2 * v + 4 * Y ^ 4 * dv * e1 ^ 2 * e2 - 8 * Y ^ 4 * dv * e2 ^ 2 * v +
      16 * Y ^ 3 * e1 ^ 4 - 16 * Y ^ 3 * e1 ^ 2 * e2 * v + de2 * e2 ^ 4)) * hRv

set_option maxHeartbeats 2500000 in
theorem branchB_solve_low {a b e2 e1 e0 r1 r0 s : L1 k} {c' : k} (hc' : c' ≠ 0)
    (hJ : L1jac ((C (single 2 (1 : k)) * X ^ 3 + C a * X + C b) ^ 2 + (C e2 * X ^ 2 + C e1 * X + C e0))
      ((C (single 2 (1 : k)) * X ^ 3 + C a * X + C b) ^ 3 +
        C (single 0 ((3 : k) / 2)) * ((C e2 * X ^ 2 + C e1 * X + C e0) *
          (C (single 2 (1 : k)) * X ^ 3 + C a * X + C b)) + (C r1 * X + C r0)) =
      C (single 0 c') * (X - C s) ^ 2) :
    e2 ≠ 0 ∧ ∃ (v : L1 k) (C1 : k),
      a * e2 ^ 2 = single 2 (1 : k) * ((2 : k) • (e2 * v) - (3 : k) • (e1 ^ 2)) ∧
      b * e2 ^ 3 = single 2 (1 : k) * ((2 : k) • (e1 ^ 3) - (2 : k) • (e1 * e2 * v)) ∧
      e2 ^ 3 - single 4 (6 : k) * (v ^ 2) = single 3 (-(8 : k) / 3 * c') + single 4 C1 ∧
      single 1 (3 : k) * dY (e1 * e2 ^ 2) - single 0 (10 : k) * (e1 * e2 ^ 2) = single 3 (-(16 : k) / 3 * c') * s ∧
      single 3 (8 : k) * (e2 ^ 2 * (single 0 c' * (s ^ 2))) =
        (3 : k) • (single 5 (12 : k) * (e1 ^ 2 * v * dY v) - single 5 (8 : k) * (e2 * v ^ 2 * dY v) +
          single 1 (6 : k) * (e1 * e2 ^ 3 * dY e1) - single 1 (1 : k) * (e2 ^ 4 * dY v) -
          single 0 (4 : k) * (e1 ^ 2 * e2 ^ 3)) := by
  set Y : L1 k := single 1 (1 : k)
  have hY_pow : ∀ n : ℕ, Y ^ n = single (n : ℤ) (1 : k) := fun n => by dsimp only [Y]; rw [L1_single_pow]; simp
  have hY_ne : Y ≠ 0 := L1_single_ne one_ne_zero
  have hY2_eq : Y ^ 2 = single 2 (1 : k) := hY_pow 2
  have h2J := congrArg ((2 : (L1 k)[X]) * ·) hJ
  rw [← hY2_eq, branchB_expand_low a b e2 e1 e0 r1 r0] at h2J
  have hRHS_exp : (2 : (L1 k)[X]) * (C (single 0 c') * (X - C s) ^ 2) =
      C (single 0 (2 * c')) * X ^ 2 + C (single 0 (-4 * c') * s) * X + C (single 0 (2 * c') * s ^ 2) := by
    rw [show (2 : (L1 k)[X]) = C (single 0 (2 : k)) by rw [← L1_nat 2, map_ofNat],
      ← mul_assoc, ← C_mul, L1_single_mul_single, zero_add]
    have hneg : -(2 : L1 k) * single 0 (2 * c') = single 0 (-4 * c') := by
      rw [L1_nat 2, L1_single_neg, L1_single_mul_single]; congr 1 <;> ring
    have hex : C (single 0 (2 * c')) * (X - C s) ^ 2 =
        C (single 0 (2 * c')) * X ^ 2 + C ((-(2 : L1 k) * single 0 (2 * c')) * s) * X + C (single 0 (2 * c') * s ^ 2) := by
      simp only [map_pow, map_mul, map_neg, map_ofNat]; ring
    rw [hex, hneg]
  rw [hRHS_exp] at h2J
  have hU6 : 12 * Y ^ 4 * dY r1 - 8 * Y ^ 3 * r1 - 9 * Y ^ 2 * dY e2 * e2 + 12 * Y * e2 ^ 2 = 0 := by
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff 6) h2J
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hc; exact hc
  have hU5 : 12 * Y ^ 4 * dY r0 - 9 * Y ^ 2 * dY e1 * e2 - 9 * Y ^ 2 * dY e2 * e1 + 18 * Y * e1 * e2 = 0 := by
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff 5) h2J
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc; exact hc
  have hU4 : 16 * Y ^ 2 * a * dY r1 - 4 * Y ^ 2 * dY a * r1 - 9 * Y ^ 2 * dY e0 * e2 -
      9 * Y ^ 2 * dY e1 * e1 - 9 * Y ^ 2 * dY e2 * e0 - 8 * Y * a * r1 + 12 * Y * e0 * e2 +
      6 * Y * e1 ^ 2 - 3 * a * dY e2 * e2 + 6 * dY a * e2 ^ 2 = 0 := by
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff 4) h2J
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc; exact hc
  have hU3 : 16 * Y ^ 2 * a * dY r0 + 12 * Y ^ 2 * b * dY r1 - 4 * Y ^ 2 * dY b * r1 -
      9 * Y ^ 2 * dY e0 * e1 - 9 * Y ^ 2 * dY e1 * e0 - 8 * Y * b * r1 + 6 * Y * e0 * e1 -
      3 * a * dY e1 * e2 - 3 * a * dY e2 * e1 + 9 * dY a * e1 * e2 + 6 * dY b * e2 ^ 2 = 0 := by
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff 3) h2J
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc; exact hc
  have hU2 : 12 * Y ^ 2 * b * dY r0 - 9 * Y ^ 2 * dY e0 * e0 + 4 * a ^ 2 * dY r1 - 4 * a * dY a * r1 -
      3 * a * dY e0 * e2 - 3 * a * dY e1 * e1 - 3 * a * dY e2 * e0 + 6 * dY a * e0 * e2 +
      3 * dY a * e1 ^ 2 + 9 * dY b * e1 * e2 - 2 * dY e2 * r1 + 4 * dY r1 * e2 = single 0 (2 * c') := by
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff 2) h2J
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc; exact hc
  have hU1 : 4 * a ^ 2 * dY r0 + 4 * a * b * dY r1 - 4 * a * dY b * r1 - 3 * a * dY e0 * e1 -
      3 * a * dY e1 * e0 - 4 * b * dY a * r1 + 3 * dY a * e0 * e1 + 6 * dY b * e0 * e2 +
      3 * dY b * e1 ^ 2 - 2 * dY e1 * r1 + 4 * dY r0 * e2 + 2 * dY r1 * e1 = single 0 (-4 * c') * s := by
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff 1) h2J
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc; exact hc
  have hU0 : 4 * a * b * dY r0 - 3 * a * dY e0 * e0 - 4 * b * dY b * r1 + 3 * dY b * e0 * e1 -
      2 * dY e0 * r1 + 2 * dY r0 * e1 = single 0 (2 * c') * s ^ 2 := by
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff 0) h2J
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc; exact hc
  have hsingle_13 : single 1 (3 : k) = (3 : L1 k) * Y := by rw [L1_nat 3]; dsimp only [Y]; rw [L1_single_mul_single]; simp
  have hmul_ne : ∀ (n m : ℕ), 0 < n → (n : L1 k) * Y ^ m ≠ 0 := fun n m hn => by
    rw [← L1_single_zero_nat n, hY_pow m, L1_single_mul_single]; exact L1_single_ne (by simp [Nat.cast_ne_zero.mpr hn.ne'])
  have hr1 : r1 = single (-2) ((3 : k) / 8) * e2 ^ 2 := by
    refine sub_eq_zero.mp (L1_ode_3n_zero (m := 2) (by decide) ?_)
    have hd_sub : dY (r1 - single (-2) ((3 : k) / 8) * e2 ^ 2) =
        dY r1 - single (-3) (-(3 : k) / 4) * e2 ^ 2 - single (-2) ((3 : k) / 4) * (e2 * dY e2) := by
      rw [map_sub, dY_mul, dY_single, pow_two, dY_mul]
      have h1 : single (-2 - 1) (((-2 : ℤ) : k) * ((3 : k) / 8)) = (single (-3) (-(3 : k) / 4) : L1 k) := by
        congr 1 <;> norm_num <;> ring
      have h2 : single (-2) ((3 : k) / 8) * (dY e2 * e2 + e2 * dY e2) = single (-2) ((3 : k) / 4) * (e2 * dY e2) := by
        rw [show dY e2 * e2 + e2 * dY e2 = single 0 (2 : k) * (e2 * dY e2) by rw [← L1_nat 2]; ring,
          ← mul_assoc, L1_single_mul_single]; congr 1 <;> norm_num <;> ring
      rw [h1, h2]; ring
    apply L1_mul_left_cancel (hmul_ne 4 3 (by decide)); rw [mul_zero, hd_sub, hsingle_13]
    have hc1 : (4 : L1 k) * Y ^ 3 * (3 * Y) * single (-3) (-(3 : k) / 4) = -(9 : L1 k) * Y := by
      rw [L1_nat 4, L1_nat 3, L1_nat 9, hY_pow 3]; dsimp only [Y]; simp only [L1_single_mul_single, L1_single_neg]; congr 1 <;> norm_num
    have hc2 : (4 : L1 k) * Y ^ 3 * (3 * Y) * single (-2) ((3 : k) / 4) = (9 : L1 k) * Y ^ 2 := by
      rw [L1_nat 4, L1_nat 3, L1_nat 9, hY_pow 3, hY_pow 2]; dsimp only [Y]; simp only [L1_single_mul_single]; congr 1 <;> norm_num
    have hc3 : (4 : L1 k) * Y ^ 3 * (2 : L1 k) * single (-2) ((3 : k) / 8) = (3 : L1 k) * Y := by
      rw [L1_nat 4, L1_nat 2, L1_nat 3, hY_pow 3]; dsimp only [Y]; simp only [L1_single_mul_single]; congr 1 <;> norm_num
    rw [show (single 0 ((2 : ℤ) : k) : L1 k) = (2 : L1 k) by rw [L1_nat 2]; congr 1 <;> norm_num]
    linear_combination hU6 - (e2 ^ 2) * hc1 - (e2 * dY e2) * hc2 + (e2 ^ 2) * hc3
  have hdr1 : dY r1 = single (-3) (-(3 : k) / 4) * e2 ^ 2 + single (-2) ((3 : k) / 4) * (e2 * dY e2) := by
    rw [hr1, dY_mul, dY_single, pow_two, dY_mul]
    have h1 : single (-2 - 1) (((-2 : ℤ) : k) * ((3 : k) / 8)) = (single (-3) (-(3 : k) / 4) : L1 k) := by
      congr 1 <;> norm_num <;> ring
    have h2 : single (-2) ((3 : k) / 8) * (dY e2 * e2 + e2 * dY e2) = single (-2) ((3 : k) / 4) * (e2 * dY e2) := by
      rw [show dY e2 * e2 + e2 * dY e2 = single 0 (2 : k) * (e2 * dY e2) by rw [← L1_nat 2]; ring,
        ← mul_assoc, L1_single_mul_single]; congr 1 <;> norm_num <;> ring
    rw [h1, h2]
  have hdr0 : dY r0 = single (-3) (-(3 : k) / 2) * (e1 * e2) + single (-2) ((3 : k) / 4) * (dY e1 * e2 + e1 * dY e2) := by
    apply L1_mul_left_cancel (hmul_ne 12 4 (by decide))
    have hc1 : (12 : L1 k) * Y ^ 4 * single (-3) (-(3 : k) / 2) = -(18 : L1 k) * Y := by
      rw [L1_nat 12, L1_nat 18, hY_pow 4]; dsimp only [Y]; simp only [L1_single_mul_single, L1_single_neg]; congr 1 <;> norm_num
    have hc2 : (12 : L1 k) * Y ^ 4 * single (-2) ((3 : k) / 4) = (9 : L1 k) * Y ^ 2 := by
      rw [L1_nat 12, L1_nat 9, hY_pow 4, hY_pow 2]; simp only [L1_single_mul_single]; congr 1 <;> norm_num
    linear_combination hU5 - (e1 * e2) * hc1 - (dY e1 * e2 + e1 * dY e2) * hc2
  have h8r1 : 8 * Y ^ 3 * r1 = 3 * Y * e2 ^ 2 := by
    rw [hr1, ← mul_assoc, L1_nat 8, L1_nat 3, hY_pow 3]; dsimp only [Y]; simp only [L1_single_mul_single]; congr 2 <;> norm_num
  have h8dr1 : 8 * Y ^ 3 * dY r1 = -6 * e2 ^ 2 + 6 * Y * (e2 * dY e2) := by
    rw [hdr1, mul_add, ← mul_assoc _ (single (-3) _) _, ← mul_assoc _ (single (-2) _) _]
    have hc1 : 8 * Y ^ 3 * single (-3) (-(3 : k) / 4) = -(6 : L1 k) := by
      rw [L1_nat 8, L1_nat 6, hY_pow 3, L1_single_mul_single, L1_single_mul_single, L1_single_neg]; congr 1 <;> norm_num
    have hc2 : 8 * Y ^ 3 * single (-2) ((3 : k) / 4) = 6 * Y := by
      rw [L1_nat 8, L1_nat 6, hY_pow 3]; dsimp only [Y]; simp only [L1_single_mul_single]; congr 1 <;> norm_num
    rw [hc1, hc2]
  have h8dr0 : 8 * Y ^ 3 * dY r0 = -12 * (e1 * e2) + 6 * Y * (dY e1 * e2 + e1 * dY e2) := by
    rw [hdr0, mul_add, ← mul_assoc _ (single (-3) _) _, ← mul_assoc _ (single (-2) _) _]
    have hc1 : 8 * Y ^ 3 * single (-3) (-(3 : k) / 2) = -(12 : L1 k) := by
      rw [L1_nat 8, L1_nat 12, hY_pow 3, L1_single_mul_single, L1_single_mul_single, L1_single_neg]; congr 1 <;> norm_num
    have hc2 : 8 * Y ^ 3 * single (-2) ((3 : k) / 4) = 6 * Y := by
      rw [L1_nat 8, L1_nat 6, hY_pow 3]; dsimp only [Y]; simp only [L1_single_mul_single]; congr 1 <;> norm_num
    rw [hc1, hc2]
  have hdY2 : dY (Y ^ 2) = 2 * Y := by
    dsimp only [Y]; rw [L1_single_pow, dY_single, L1_nat 2, L1_single_mul_single]; congr 1 <;> norm_num
  have hd2 : dY (2 : L1 k) = 0 := by rw [L1_nat 2, dY_single_zero]
  have hA_eq : Y ^ 2 * (2 * e0 * e2 + e1 ^ 2) - a * e2 ^ 2 = 0 := by
    apply L1_ode_3n_zero (m := 10) (by decide)
    apply L1_mul_left_cancel (hmul_ne 6 2 (by decide)); rw [mul_zero]
    have hdA : dY (Y ^ 2 * (2 * e0 * e2 + e1 ^ 2) - a * e2 ^ 2) =
        2 * Y * (2 * e0 * e2 + e1 ^ 2) + Y ^ 2 * (2 * dY e0 * e2 + 2 * e0 * dY e2 + 2 * e1 * dY e1) -
        dY a * e2 ^ 2 - 2 * a * e2 * dY e2 := by simp only [map_sub, map_add, dY_mul, pow_two, show dY Y = 1 by dsimp only [Y]; rw [dY_single]; norm_num, hdY2, hd2]; ring
    rw [hdA, hsingle_13, show (single 0 ((10 : ℤ) : k) : L1 k) = (10 : L1 k) by rw [L1_nat 10]; congr 1 <;> norm_num]
    linear_combination -(4 * Y ^ 3) * hU4 + (8 * a * Y ^ 2) * h8dr1 - (2 * Y ^ 2 * dY a + 4 * Y * a) * h8r1
  have hB_eq : Y ^ 2 * (2 * e0 * e1) - 2 * a * e1 * e2 - b * e2 ^ 2 = 0 := by
    apply L1_ode_3n_zero (m := 8) (by decide)
    apply L1_mul_left_cancel (hmul_ne 6 2 (by decide)); rw [mul_zero]
    have hdB : dY (Y ^ 2 * (2 * e0 * e1) - 2 * a * e1 * e2 - b * e2 ^ 2) =
        2 * Y * (2 * e0 * e1) + Y ^ 2 * (2 * dY e0 * e1 + 2 * e0 * dY e1) -
        2 * dY a * e1 * e2 - 2 * a * dY e1 * e2 - 2 * a * e1 * dY e2 -
        dY b * e2 ^ 2 - 2 * b * e2 * dY e2 := by simp only [map_sub, dY_mul, pow_two, show dY Y = 1 by dsimp only [Y]; rw [dY_single]; norm_num, hdY2, hd2]; ring
    rw [hdB, hsingle_13, show (single 0 ((8 : ℤ) : k) : L1 k) = (8 : L1 k) by rw [L1_nat 8]; congr 1 <;> norm_num]
    linear_combination -(4 * Y ^ 3) * hU3 + (8 * a * Y ^ 2) * h8dr0 + (6 * b * Y ^ 2) * h8dr1 -
      (2 * Y ^ 2 * dY b + 4 * Y * b) * h8r1
  have he2_ne : e2 ≠ 0 := by
    intro he2_0
    rw [he2_0] at hA_eq hr1 hdr1 hdr0 hU2
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero, map_zero, add_zero] at hA_eq hr1 hdr1 hdr0 hU2
    have he1_sq : e1 ^ 2 = 0 := L1_mul_left_cancel (L1_mul_ne_zero hY_ne hY_ne) (by simpa [pow_two] using hA_eq)
    have he1_0 : e1 = 0 := by by_contra hne; exact L1_mul_ne_zero hne hne (by simpa [pow_two] using he1_sq)
    rw [hdr0, hdr1, hr1, he1_0] at hU2; simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, map_zero, sub_zero, add_zero, zero_sub, zero_add] at hU2
    have hdY_e0sq : dY (e0 ^ 2) = single (-2) (-(4 : k) / 9 * c') := by
      rw [pow_two, dY_mul, show dY e0 * e0 + e0 * dY e0 = 2 * (dY e0 * e0) by ring]
      apply L1_mul_left_cancel (neg_ne_zero.mpr (hmul_ne 9 2 (by decide)))
      rw [Nat.cast_ofNat]
      rw [show -(9 * Y ^ 2) * (2 * (dY e0 * e0)) = 2 * (-(9 * Y ^ 2 * dY e0 * e0)) by ring, hU2,
        L1_nat 2, L1_nat 9, hY_pow 2, L1_single_mul_single, L1_single_mul_single, L1_single_neg, L1_single_mul_single]
      congr 1 <;> ring
    obtain ⟨C0, hC0⟩ := dY_eq_single_neg (m := 1) (by decide) hdY_e0sq
    have hcoeff_ne : -(-(4 : k) / 9 * c') / ((1 : ℕ) : k) ≠ 0 := by
      rw [show -(-(4 : k) / 9 * c') / ((1 : ℕ) : k) = 4 / 9 * c' by push_cast; ring]; exact mul_ne_zero (by norm_num) hc'
    have he0_ne : e0 ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hC0
      have hc := congrArg (fun x : L1 k => x.coeff (-1)) hC0
      rw [L1_coeff_zero, L1_coeff_add, L1_coeff_single, L1_coeff_single] at hc; simp at hc; exact hc' hc
    obtain ⟨oe, _, _, hoe_nz, _, hoe_lo, _⟩ := L1_min_max_supp he0_ne
    have hbot : (e0 ^ 2).coeff (oe + oe) = e0.coeff oe * e0.coeff oe := by rw [pow_two]; exact L1_bot_coeff_mul hoe_lo hoe_lo
    have hlo2 : ∀ n < oe + oe, (e0 ^ 2).coeff n = 0 := by rw [pow_two]; exact L1_supp_ge_mul hoe_lo hoe_lo
    have hge_m1 : oe + oe ≤ -1 := by
      by_contra hgt; have hm1 := hlo2 (-1) (by omega)
      rw [hC0, L1_coeff_add, L1_coeff_single, L1_coeff_single] at hm1; simp at hm1; exact hc' hm1
    have hle_m1 : -1 ≤ oe + oe := by
      by_contra hlt; have hc := congrArg (fun x : L1 k => x.coeff (oe + oe)) hC0
      rw [hbot, L1_coeff_add, L1_coeff_single, L1_coeff_single, ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
      exact mul_ne_zero hoe_nz hoe_nz hc
    omega
  let v : L1 k := single (-2) (2 : k) * a * e2 - (3 : k) • e0
  have hY2_m2 : Y ^ 2 * single (-2) (2 : k) = (2 : L1 k) := by rw [hY_pow 2, L1_single_mul_single, L1_nat 2]; simp
  have hRv : e2 * v - e0 * e2 - 2 * e1 ^ 2 = 0 := by
    apply L1_mul_left_cancel (L1_mul_ne_zero hY_ne hY_ne)
    rw [mul_zero, ← pow_two]; dsimp only [v]; rw [L1_smul_eq_single_mul, ← L1_nat 3]
    linear_combination -2 * hA_eq + (a * e2 ^ 2) * hY2_m2
  have hRa : a * e2 ^ 2 - Y ^ 2 * (2 * e2 * v - 3 * e1 ^ 2) = 0 := by linear_combination -hA_eq - (2 * Y ^ 2) * hRv
  have hRb : b * e2 ^ 3 - Y ^ 2 * (2 * e1 ^ 3 - 2 * e1 * e2 * v) = 0 := by
    linear_combination -e2 * hB_eq - (2 * e1) * hRa - (2 * Y ^ 2 * e1) * hRv
  have hdRv : dY e2 * v + e2 * dY v - dY e0 * e2 - e0 * dY e2 - 4 * e1 * dY e1 = 0 := by
    have h0 := congrArg dY hRv; simp only [map_sub, dY_mul, pow_two, map_zero, hd2] at h0; linear_combination h0
  have hdRa : dY a * e2 ^ 2 + 2 * a * e2 * dY e2 - 2 * Y * (2 * e2 * v - 3 * e1 ^ 2) -
      Y ^ 2 * (2 * dY e2 * v + 2 * e2 * dY v - 6 * e1 * dY e1) = 0 := by
    have h0 := congrArg dY hRa; have hd3 : dY (3 : L1 k) = 0 := by rw [L1_nat 3, dY_single_zero]
    simp only [map_sub, dY_mul, pow_two, show dY Y = 1 by dsimp only [Y]; rw [dY_single]; norm_num, map_zero, hdY2, hd2, hd3] at h0; linear_combination h0
  have hdRb : dY b * e2 ^ 3 + 3 * b * e2 ^ 2 * dY e2 - 2 * Y * (2 * e1 ^ 3 - 2 * e1 * e2 * v) -
      Y ^ 2 * (6 * e1 ^ 2 * dY e1 - 2 * dY e1 * e2 * v - 2 * e1 * dY e2 * v - 2 * e1 * e2 * dY v) = 0 := by
    have h0 := congrArg dY hRb
    rw [show e1 ^ 3 = e1 * (e1 * e1) by ring, show e2 ^ 3 = e2 * (e2 * e2) by ring] at h0
    simp only [map_sub, dY_mul, map_zero, hdY2, hd2] at h0; linear_combination h0
  have hN2 : 3 * (-12 * Y ^ 5 * e0 * dY e0 - 4 * Y ^ 3 * a * e0 * dY e2 - 4 * Y ^ 3 * a * e1 * dY e1 -
      4 * Y ^ 3 * a * e2 * dY e0 + 12 * Y ^ 3 * b * e1 * dY e2 + 12 * Y ^ 3 * b * e2 * dY e1 +
      8 * Y ^ 3 * e0 * e2 * dY a + 4 * Y ^ 3 * e1 ^ 2 * dY a + 12 * Y ^ 3 * e1 * e2 * dY b -
      24 * Y ^ 2 * b * e1 * e2 + 4 * Y * a ^ 2 * e2 * dY e2 - 2 * Y * a * e2 ^ 2 * dY a +
      3 * Y * e2 ^ 2 * dY e2 - 4 * a ^ 2 * e2 ^ 2 - 4 * e2 ^ 3) = 4 * Y ^ 3 * single 0 (2 * c') := by
    linear_combination (4 * Y ^ 3) * hU2 - (6 * Y ^ 2 * b) * h8dr0 - (2 * a ^ 2 + 2 * e2) * h8dr1 + (2 * a * dY a + dY e2) * h8r1
  have hN1 : 3 * (-4 * Y ^ 3 * a * e0 * dY e1 - 4 * Y ^ 3 * a * e1 * dY e0 + 4 * Y ^ 3 * e0 * e1 * dY a +
      8 * Y ^ 3 * e0 * e2 * dY b + 4 * Y ^ 3 * e1 ^ 2 * dY b + 4 * Y * a ^ 2 * e1 * dY e2 +
      4 * Y * a ^ 2 * e2 * dY e1 + 4 * Y * a * b * e2 * dY e2 - 2 * Y * a * e2 ^ 2 * dY b -
      2 * Y * b * e2 ^ 2 * dY a + 6 * Y * e1 * e2 * dY e2 + 3 * Y * e2 ^ 2 * dY e1 -
      8 * a ^ 2 * e1 * e2 - 4 * a * b * e2 ^ 2 - 10 * e1 * e2 ^ 2) = 4 * Y ^ 3 * (single 0 (-4 * c') * s) := by
    linear_combination (4 * Y ^ 3) * hU1 - (2 * a ^ 2 + 2 * e2) * h8dr0 - (2 * a * b + e1) * h8dr1 + (2 * a * dY b + 2 * b * dY a + dY e1) * h8r1
  have hN0 : 3 * (-4 * Y ^ 3 * a * e0 * dY e0 + 4 * Y ^ 3 * e0 * e1 * dY b +
      4 * Y * a * b * e1 * dY e2 + 4 * Y * a * b * e2 * dY e1 - 2 * Y * b * e2 ^ 2 * dY b +
      2 * Y * e1 ^ 2 * dY e2 + 2 * Y * e1 * e2 * dY e1 - Y * e2 ^ 2 * dY e0 - 8 * a * b * e1 * e2 - 4 * e1 ^ 2 * e2) =
      4 * Y ^ 3 * (single 0 (2 * c') * s ^ 2) := by
    linear_combination (4 * Y ^ 3) * hU0 - (2 * a * b + e1) * h8dr0 + (2 * b * dY b + dY e0) * h8r1
  have he2_3_ne : e2 ^ 3 ≠ 0 := by rw [pow_succ, pow_two]; exact L1_mul_ne_zero (L1_mul_ne_zero he2_ne he2_ne) he2_ne
  have he2_4_ne : e2 ^ 4 ≠ 0 := by rw [pow_succ]; exact L1_mul_ne_zero he2_3_ne he2_ne
  have hT2 : 3 * (-12 * Y ^ 5 * v * dY v + 3 * Y * e2 ^ 2 * dY e2 - 4 * e2 ^ 3) = 4 * Y ^ 3 * single 0 (2 * c') :=
    L1_mul_left_cancel he2_3_ne (by rw [← branchB_alg_J2 Y a b e2 e1 e0 v (dY a) (dY b) (dY e2) (dY e1) (dY e0) (dY v) hRv hRa hRb hdRv hdRa hdRb, hN2])
  have hT1 : 3 * (6 * Y * e1 * dY e2 + 3 * Y * e2 * dY e1 - 10 * e1 * e2) * e2 = 4 * Y ^ 3 * (single 0 (-4 * c') * s) :=
    L1_mul_left_cancel he2_4_ne (by rw [← branchB_alg_J1 Y a b e2 e1 e0 v (dY a) (dY b) (dY e2) (dY e1) (dY e0) (dY v) hRv hRa hRb hdRv hdRa hdRb, hN1])
  have hT0 : 3 * (12 * Y ^ 5 * e1 ^ 2 * v * dY v - 8 * Y ^ 5 * e2 * v ^ 2 * dY v +
      6 * Y * e1 * e2 ^ 3 * dY e1 - Y * e2 ^ 4 * dY v - 4 * e1 ^ 2 * e2 ^ 3) = e2 ^ 2 * (4 * Y ^ 3 * (single 0 (2 * c') * s ^ 2)) :=
    L1_mul_left_cancel he2_3_ne (by rw [← branchB_alg_J0 Y a b e2 e1 e0 v (dY b) (dY e2) (dY e1) (dY e0) (dY v) hRv hRa hRb hdRv hdRb, hN0])
  have hdY_F2 : dY (single (-4) (1 : k) * e2 ^ 3 - (6 : k) • (v ^ 2)) = single (-2) ((8 : k) / 3 * c') := by
    have hL : dY (single (-4) (1 : k) * e2 ^ 3 - (6 : k) • (v ^ 2)) =
        single (-5) (-(4 : k)) * e2 ^ 3 + single (-4) (3 : k) * (e2 ^ 2 * dY e2) - single 0 (12 : k) * (v * dY v) := by
      rw [map_sub, dY_mul, dY_single, dY_pow e2 3, map_smul, dY_pow v 2]
      have h1 : single (-4 - 1) (((-4 : ℤ) : k) * 1) = (single (-5) (-(4 : k)) : L1 k) := by congr 1 <;> norm_num <;> ring
      have h2 : single (-4) (1 : k) * ((3 : ℕ) : k) • (e2 ^ (3 - 1) * dY e2) = single (-4) (3 : k) * (e2 ^ 2 * dY e2) := by
        rw [show 3 - 1 = 2 by decide, L1_smul_eq_single_mul, ← mul_assoc, L1_single_mul_single]; congr 1 <;> norm_num <;> ring
      have h3 : (6 : k) • ((2 : ℕ) : k) • (v ^ (2 - 1) * dY v) = single 0 (12 : k) * (v * dY v) := by
        rw [show 2 - 1 = 1 by decide, pow_one, smul_smul, L1_smul_eq_single_mul]; congr 1; congr 1; norm_num
      rw [h1, h2, h3]
    rw [hL]; apply L1_mul_left_cancel (hmul_ne 3 5 (by decide))
    rw [Nat.cast_ofNat]
    have hc1 : (3 : L1 k) * Y ^ 5 * single (-5) (-(4 : k)) = -(12 : L1 k) := by
      rw [L1_nat 3, L1_nat 12, hY_pow 5, L1_single_mul_single, L1_single_mul_single, L1_single_neg]; congr 1 <;> norm_num
    have hc2 : (3 : L1 k) * Y ^ 5 * single (-4) (3 : k) = 9 * Y := by
      rw [L1_nat 3, L1_nat 9, hY_pow 5]; dsimp only [Y]; simp only [L1_single_mul_single]; congr 1 <;> norm_num
    have hc3 : (3 : L1 k) * Y ^ 5 * single 0 (12 : k) = 36 * Y ^ 5 := by
      rw [L1_nat 3, L1_nat 36, hY_pow 5]; simp only [L1_single_mul_single]; congr 1 <;> norm_num
    have hc4 : (3 : L1 k) * Y ^ 5 * single (-2) ((8 : k) / 3 * c') = 4 * Y ^ 3 * single 0 (2 * c') := by
      rw [L1_nat 3, L1_nat 4, hY_pow 5, hY_pow 3]; simp only [L1_single_mul_single]; congr 1 <;> ring
    rw [hc4]; linear_combination hT2 + (e2 ^ 3) * hc1 + (e2 ^ 2 * dY e2) * hc2 - (v * dY v) * hc3
  obtain ⟨C1, hC1⟩ := dY_eq_single_neg (m := 1) (by decide) hdY_F2
  have heq2 : e2 ^ 3 - single 4 (6 : k) * v ^ 2 = single 3 (-(8 : k) / 3 * c') + single 4 C1 := by
    have hm := congrArg (Y ^ 4 * ·) hC1
    rw [hY_pow 4, mul_sub, ← mul_assoc, L1_single_mul_single, L1_smul_eq_single_mul,
      ← mul_assoc, L1_single_mul_single, mul_add, L1_single_mul_single, L1_single_mul_single] at hm
    norm_num [← neg_div, neg_mul] at hm ⊢
    exact hm
  have heq1 : single 1 (3 : k) * dY (e1 * e2 ^ 2) - single 0 (10 : k) * (e1 * e2 ^ 2) = single 3 (-(16 : k) / 3 * c') * s := by
    apply L1_mul_left_cancel (L1_single_ne (m := 0) (by norm_num : (3 : k) ≠ 0))
    rw [← L1_nat 3]
    have hL : (3 : L1 k) * (single 1 (3 : k) * dY (e1 * e2 ^ 2) - single 0 (10 : k) * (e1 * e2 ^ 2)) =
        3 * (6 * Y * e1 * dY e2 + 3 * Y * e2 * dY e1 - 10 * e1 * e2) * e2 := by
      rw [dY_mul, pow_two, dY_mul, hsingle_13, show (single 0 (10 : k) : L1 k) = (10 : L1 k) from L1_single_zero_nat 10]; ring
    have hR : (3 : L1 k) * (single 3 (-(16 : k) / 3 * c') * s) = 4 * Y ^ 3 * (single 0 (-4 * c') * s) := by
      rw [← mul_assoc, ← mul_assoc, L1_nat 3, L1_nat 4, hY_pow 3]; simp only [L1_single_mul_single]; congr 2 <;> ring
    rw [hL, hR, hT1]
  have heq0 : single 3 (8 : k) * (e2 ^ 2 * (single 0 c' * s ^ 2)) =
      (3 : k) • (single 5 (12 : k) * (e1 ^ 2 * v * dY v) - single 5 (8 : k) * (e2 * v ^ 2 * dY v) +
        single 1 (6 : k) * (e1 * e2 ^ 3 * dY e1) - single 1 (1 : k) * (e2 ^ 4 * dY v) - single 0 (4 : k) * (e1 ^ 2 * e2 ^ 3)) := by
    have hL : single 3 (8 : k) * (e2 ^ 2 * (single 0 c' * s ^ 2)) = e2 ^ 2 * (4 * Y ^ 3 * (single 0 (2 * c') * s ^ 2)) := by
      linear_combination (e2 ^ 2 * s ^ 2) * (by rw [L1_nat 4, hY_pow 3]; simp only [L1_single_mul_single]; congr 1 <;> ring :
        single 3 (8 : k) * single 0 c' = 4 * Y ^ 3 * single 0 (2 * c'))
    rw [hL, ← hT0, L1_smul_eq_single_mul, ← L1_nat 3,
      show single 5 (12 : k) = 12 * Y ^ 5 by rw [L1_nat 12, hY_pow 5, L1_single_mul_single]; simp,
      show single 5 (8 : k) = 8 * Y ^ 5 by rw [L1_nat 8, hY_pow 5, L1_single_mul_single]; simp,
      show single 1 (6 : k) = 6 * Y by rw [L1_nat 6]; dsimp only [Y]; rw [L1_single_mul_single]; simp,
      show single 0 (4 : k) = (4 : L1 k) from L1_single_zero_nat 4]; ring
  refine ⟨he2_ne, v, C1, ?_, ?_, heq2, heq1, heq0⟩
  · rw [← hY2_eq, L1_smul_eq_single_mul, L1_smul_eq_single_mul, ← L1_nat 2, ← L1_nat 3]; linear_combination hRa
  · rw [← hY2_eq, L1_smul_eq_single_mul, L1_smul_eq_single_mul, ← L1_nat 2]; linear_combination hRb

end BlueWindowClass.C50
