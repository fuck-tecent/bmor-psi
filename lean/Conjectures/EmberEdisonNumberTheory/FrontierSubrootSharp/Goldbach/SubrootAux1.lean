import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.SubrootAux1 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Subroot

open Filter

theorem eventually_log_le_rpow (a b η : ℝ) (hb : 0 ≤ b) (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, a + b * Real.log (t + Real.log 2) ≤ t ^ η := by
  have hb1 : (0 : ℝ) < 1 / (2 * (b + 1)) := by positivity
  have h1 : ∀ᶠ t : ℝ in atTop, ‖Real.log t‖ ≤ 1 / (2 * (b + 1)) * ‖t ^ η‖ :=
    (isLittleO_log_rpow_atTop hη).bound hb1
  have h2 : ∀ᶠ t : ℝ in atTop, 2 * (a + b * Real.log 2) ≤ t ^ η :=
    (tendsto_rpow_atTop hη).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with t ht1 ht2 ht
  have ht0 : 0 < t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hpow : 0 ≤ t ^ η := Real.rpow_nonneg ht0.le _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at ht1
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log (t + Real.log 2) ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hbc : b * (1 / (2 * (b + 1))) ≤ 1 / 2 := by
    have hb2 : (0 : ℝ) < 2 * (b + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ hb2]
    linarith
  have hb2 : b * Real.log t ≤ t ^ η / 2 := by
    calc b * Real.log t ≤ b * (1 / (2 * (b + 1)) * t ^ η) :=
          mul_le_mul_of_nonneg_left ht1 hb
      _ = b * (1 / (2 * (b + 1))) * t ^ η := by ring
      _ ≤ 1 / 2 * t ^ η := mul_le_mul_of_nonneg_right hbc hpow
      _ = t ^ η / 2 := by ring
  have hmul : b * Real.log (t + Real.log 2) ≤ b * (Real.log 2 + Real.log t) :=
    mul_le_mul_of_nonneg_left hle hb
  have hexp : b * (Real.log 2 + Real.log t) = b * Real.log 2 + b * Real.log t := by ring
  linarith

theorem log_K_le {CE S L M t η : ℝ} {BE : ℕ} (hCE : 0 < CE) (hS : 0 < S) (hL : 0 < L)
    (hpow1 : 1 ≤ t ^ η)
    (hb : Real.log CE + BE * Real.log L ≤ t ^ η)
    (hM : S * Real.exp (-(t ^ η)) < M) :
    Real.log (max 2 (CE * S * L ^ BE / M)) ≤ 2 * t ^ η := by
  have hM0 : 0 < M := lt_trans (mul_pos hS (Real.exp_pos _)) hM
  have hK0 : (0 : ℝ) < max 2 (CE * S * L ^ BE / M) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hLB : 0 < L ^ BE := pow_pos hL _
  have h1 : CE * L ^ BE ≤ Real.exp (t ^ η) := by
    rw [← Real.log_le_iff_le_exp (mul_pos hCE hLB), Real.log_mul hCE.ne' hLB.ne', Real.log_pow]
    exact hb
  have h3 : Real.exp (t ^ η) * Real.exp (-(t ^ η)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (2 * t ^ η) = Real.exp (t ^ η) * Real.exp (t ^ η) := by
    rw [← Real.exp_add, two_mul]
  have hE0 : 0 < Real.exp (t ^ η) := Real.exp_pos _
  have hE1 : 0 < Real.exp (-(t ^ η)) := Real.exp_pos _
  rw [Real.log_le_iff_le_exp hK0]
  refine max_le ?_ ?_
  · have h := Real.add_one_le_exp (2 * t ^ η)
    linarith
  · rw [div_le_iff₀ hM0, h2]
    calc CE * S * L ^ BE
        = CE * L ^ BE * (S * (Real.exp (t ^ η) * Real.exp (-(t ^ η)))) := by
          rw [h3]; ring
      _ ≤ Real.exp (t ^ η) * (S * (Real.exp (t ^ η) * Real.exp (-(t ^ η)))) :=
          mul_le_mul_of_nonneg_right h1
            (mul_nonneg hS.le (mul_nonneg hE0.le hE1.le))
      _ = Real.exp (t ^ η) * Real.exp (t ^ η) * (S * Real.exp (-(t ^ η))) := by ring
      _ ≤ Real.exp (t ^ η) * Real.exp (t ^ η) * M :=
          mul_le_mul_of_nonneg_left hM.le (mul_nonneg hE0.le hE0.le)

theorem log_H_le {c CP K L Hr : ℝ} {BP : ℕ} (hCP : 0 < CP) (hK : 0 < K) (hL : 0 < L)
    (hH1 : 1 ≤ Hr) (hH : Hr ≤ K ^ c * (CP * Hr ^ (2 / 3 : ℝ) * L ^ BP)) :
    Real.log Hr ≤ 3 * (Real.log CP + c * Real.log K + BP * Real.log L) := by
  have hH0 : 0 < Hr := by linarith
  have hKc : 0 < K ^ c := Real.rpow_pos_of_pos hK c
  have hHp : 0 < Hr ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hH0 _
  have hLp : 0 < L ^ BP := pow_pos hL _
  have h1 := Real.log_le_log hH0 hH
  rw [Real.log_mul hKc.ne' (mul_pos (mul_pos hCP hHp) hLp).ne',
    Real.log_mul (mul_pos hCP hHp).ne' hLp.ne', Real.log_mul hCP.ne' hHp.ne',
    Real.log_rpow hK, Real.log_rpow hH0, Real.log_pow] at h1
  linarith

end Goldbach.Subroot
