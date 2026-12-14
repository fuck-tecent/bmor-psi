import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthHuxleyLargeValuesExponent12over5Optimization : (letI := Classical.propDecidable;
∀ (σ T C L N_val : ℝ),
  ((1 : ℝ) / 2) ≤ σ → σ < 1 → 2 ≤ T → 0 ≤ C → 0 ≤ L →
  N_val ≤ C * (T ^ (3 * (1 - σ) / (2 - σ))) * L →
  N_val ≤ C * (T ^ (3 * (1 - σ) / (3 * σ - 1))) * L →
  N_val ≤ C * (T ^ (((12 : ℝ) / 5) * (1 - σ))) * L) := by
  intro σ T C L N_val hσ hσ1 hT hC hL hfirst hsecond
  have hbase : (1 : ℝ) ≤ T := by linarith
  have hnonneg : 0 ≤ 1 - σ := by linarith
  by_cases hsplit : σ ≤ (3 : ℝ) / 4
  · have hexp : 3 * (1 - σ) / (2 - σ) ≤ ((12 : ℝ) / 5) * (1 - σ) := by
      apply (div_le_iff₀ (by linarith : 0 < 2 - σ)).2
      nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hsplit)]
    exact hfirst.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp) hC) hL)
  · have hsplit' : (3 : ℝ) / 4 ≤ σ := by linarith
    have hexp : 3 * (1 - σ) / (3 * σ - 1) ≤ ((12 : ℝ) / 5) * (1 - σ) := by
      apply (div_le_iff₀ (by linarith : 0 < 3 * σ - 1)).2
      nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hsplit')]
    exact hsecond.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp) hC) hL)
