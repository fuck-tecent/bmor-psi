import Conjectures.Tfc.Tf039.P2MassMoments

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# The DYY ball-interaction curvature coefficients

The algebraic positive-definiteness part of Proposition 4.5 / Lemma 4.6,
with the actual Heron factors and source coefficient expressions.  The
coefficients are defined explicitly, and their determinant is proved.
This file does not identify them with derivatives of a Lebesgue ball-pair
integral: that geometric and analytic bridge remains separately unpaid.
-/

noncomputable section

namespace TfcTf000.P2Mass

def heron (R r : ℝ) : ℝ :=
  (R + r + 1) * (-R + r + 1) * (R - r + 1) * (R + r - 1)

theorem heron_identity (R r : ℝ) :
    heron R r = 4 * R ^ 2 * r ^ 2 - (R ^ 2 + r ^ 2 - 1) ^ 2 := by
  unfold heron
  ring

theorem heron_pos {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hdiff : |R - r| < 1) (hsum : 1 < R + r) : 0 < heron R r := by
  have hdiff' := abs_lt.mp hdiff
  unfold heron
  apply mul_pos
  · apply mul_pos
    · apply mul_pos <;> linarith
    · linarith
  · linarith

/-- A complete elementary positive-definite quadratic-form proof. -/
theorem quadratic_positive {U V W a b : ℝ} (hU : 0 < U)
    (hdet : 0 < U * W - V ^ 2) (hvec : a ≠ 0 ∨ b ≠ 0) :
    0 < U * a ^ 2 + 2 * V * a * b + W * b ^ 2 := by
  have hid : U * (U * a ^ 2 + 2 * V * a * b + W * b ^ 2) =
      (U * a + V * b) ^ 2 + (U * W - V ^ 2) * b ^ 2 := by ring
  have hpos : 0 < (U * a + V * b) ^ 2 + (U * W - V ^ 2) * b ^ 2 := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hvec.resolve_right (not_not.mpr hb)
      rw [hb]
      have hUa : U * a ≠ 0 := mul_ne_zero hU.ne' ha
      simpa only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_pos_of_ne_zero hUa
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hb))
  rw [← hid] at hpos
  exact ((mul_pos_iff.mp hpos).resolve_right
    (by intro h; exact (not_lt_of_ge hU.le) h.1)).2

def curvatureFactor (N : ℕ) (R r : ℝ) : ℝ :=
  heron R r ^ (((N : ℝ) - 1) / 2)

def ballHessianA (N : ℕ) (R r K : ℝ) : ℝ :=
  (R / r) ^ ((N : ℝ) + 1) * K * R * r * curvatureFactor N R r

def ballHessianCross (N : ℕ) (R r K : ℝ) : ℝ :=
  -K / 2 * (R ^ 2 + r ^ 2 - 1) * curvatureFactor N R r

def ballHessianB (N : ℕ) (R r K : ℝ) : ℝ :=
  (r / R) ^ ((N : ℝ) + 1) * K * R * r * curvatureFactor N R r

theorem reciprocal_radius_power_product (N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (R / r) ^ ((N : ℝ) + 1) * (r / R) ^ ((N : ℝ) + 1) = 1 := by
  rw [← Real.mul_rpow (div_pos hR hr).le (div_pos hr hR).le]
  have hprod : R / r * (r / R) = 1 := by field_simp [hR.ne', hr.ne']
  rw [hprod, Real.one_rpow]

/-- The determinant follows from the actual Heron expression; it is not
an independently supplied positivity assumption. -/
theorem ballHessian_determinant (N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (K : ℝ) :
    ballHessianA N R r K * ballHessianB N R r K - ballHessianCross N R r K ^ 2 =
      K ^ 2 * curvatureFactor N R r ^ 2 * heron R r / 4 := by
  unfold ballHessianA ballHessianB ballHessianCross
  calc
    _ = ((R / r) ^ ((N : ℝ) + 1) * (r / R) ^ ((N : ℝ) + 1)) *
        K ^ 2 * R ^ 2 * r ^ 2 * curvatureFactor N R r ^ 2 -
        K ^ 2 / 4 * (R ^ 2 + r ^ 2 - 1) ^ 2 * curvatureFactor N R r ^ 2 := by ring
    _ = _ := by rw [reciprocal_radius_power_product N hR hr, heron_identity]; ring

theorem ballHessian_positive (N : ℕ) {R r K a b : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hK : 0 < K) (hdiff : |R - r| < 1) (hsum : 1 < R + r) (hvec : a ≠ 0 ∨ b ≠ 0) :
    0 < ballHessianA N R r K * a ^ 2 +
      2 * ballHessianCross N R r K * a * b + ballHessianB N R r K * b ^ 2 := by
  have hS := heron_pos hR hr hdiff hsum
  have hP : 0 < curvatureFactor N R r := Real.rpow_pos_of_pos hS _
  have hA : 0 < ballHessianA N R r K := by
    unfold ballHessianA
    exact mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hR hr) _) hK) hR) hr) hP
  have hdet : 0 < ballHessianA N R r K * ballHessianB N R r K -
      ballHessianCross N R r K ^ 2 := by
    rw [ballHessian_determinant N hR hr]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hK) (sq_pos_of_pos hP)) hS) (by norm_num)
  exact quadratic_positive hA hdet hvec

end TfcTf000.P2Mass
