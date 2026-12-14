import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/SmoothMovingHeckeShift.lean#L161-L212
-/

namespace SieveParity.SmoothMovingHeckeShift
open ArithmeticFunction
open scoped BigOperators

theorem oldform_sarnak_holder_contraction
    {σ q D_old M0 d2 : ℝ}
    (_hσ0 : 0 ≤ σ) (hσ_ub : σ ≤ 7 / 64)
    (hq1 : 1 ≤ q) (hD1 : 1 ≤ D_old) (_hDq : D_old ≤ q)
    (_hM0 : 0 ≤ M0) (hM0_sq : M0 ^ 2 ≤ q) (hd2 : 1 ≤ d2) :
    let q_star : ℝ := q / D_old
    ((1 / D_old + M0 ^ 2 / (d2 ^ 2 * q)) ^ (1 / 4 : ℝ) *
        (q_star ^ (1 - 4 * σ) / q) ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * D_old ^ (-(1 / 4 - σ)) * q ^ (-σ)) ∧
    ((2 : ℝ) ^ (1 / 4 : ℝ) * D_old ^ (-(1 / 4 - σ)) * q ^ (-σ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * q ^ (-σ)) := by
  dsimp only
  have hq0 : 0 < q := by linarith
  have hD0 : 0 < D_old := by linarith
  have hd2_pos : 0 < d2 := by linarith
  have hfirst_inner : 1 / D_old + M0 ^ 2 / (d2 ^ 2 * q) ≤ 2 := by
    have h1 : 1 / D_old ≤ 1 := (div_le_one hD0).mpr hD1
    have hd2_sq : 1 ≤ d2 ^ 2 := by nlinarith only [hd2]
    have hden_ge : q ≤ d2 ^ 2 * q := by nlinarith only [hd2_sq, hq0]
    have h2 : M0 ^ 2 / (d2 ^ 2 * q) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_trans hM0_sq hden_ge)
    linarith
  have hfirst :
      (1 / D_old + M0 ^ 2 / (d2 ^ 2 * q)) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hfirst_inner (by norm_num)
  have hsecond :
      ((q / D_old) ^ (1 - 4 * σ) / q) ^ (1 / 4 : ℝ) =
        D_old ^ (-(1 / 4 - σ)) * q ^ (-σ) := by
    have hq_split : q ^ (1 - 4 * σ) = q * q ^ (-4 * σ) := by
      rw [show (1 - 4 * σ : ℝ) = 1 + (-4 * σ) by ring, Real.rpow_add hq0, Real.rpow_one]
    have hinside :
        (q / D_old) ^ (1 - 4 * σ) / q = D_old ^ (-(1 - 4 * σ)) * q ^ (-4 * σ) := by
      rw [Real.div_rpow hq0.le hD0.le, hq_split, Real.rpow_neg hD0.le]
      have hq_ne : q ≠ 0 := ne_of_gt hq0
      field_simp [hq_ne]
    rw [hinside, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hD0.le, ← Real.rpow_mul hq0.le]
    congr 1 <;> (congr 1; ring)
  constructor
  · calc
      (1 / D_old + M0 ^ 2 / (d2 ^ 2 * q)) ^ (1 / 4 : ℝ) *
          ((q / D_old) ^ (1 - 4 * σ) / q) ^ (1 / 4 : ℝ)
        ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * ((q / D_old) ^ (1 - 4 * σ) / q) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hfirst (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * D_old ^ (-(1 / 4 - σ)) * q ^ (-σ) := by
          rw [hsecond, mul_assoc]
  · have hD_le : D_old ^ (-(1 / 4 - σ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
    calc
      (2 : ℝ) ^ (1 / 4 : ℝ) * D_old ^ (-(1 / 4 - σ)) * q ^ (-σ)
        ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * 1 * q ^ (-σ) := by
          gcongr
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * q ^ (-σ) := by ring

end SieveParity.SmoothMovingHeckeShift
