import Mathlib

theorem Conjectures.Goldbach.SynthKimSarnak7over64ToSelbergExceptionalGap : (letI := Classical.propDecidable;
∀ (θ X σ : ℝ), 0 ≤ θ → θ ≤ (7 : ℝ) / 64 → 2 ≤ X → (7 : ℝ) / 32 < σ → ((975 : ℝ) / 4096 ≤ 1 / 4 - θ ^ 2 ∧ (9 : ℝ) / 40 < (975 : ℝ) / 4096) ∧ (X ^ (2 * θ - σ) ≤ X ^ ((7 : ℝ) / 32 - σ) ∧ X ^ ((7 : ℝ) / 32 - σ) < 1)) := by
  intro θ X σ hθ hmax hX hσ
  refine ⟨⟨?_, by norm_num⟩, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hmax) (show 0 ≤ 7/64 + θ by linarith)]
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · calc
      X ^ (7 / 32 - σ) < X ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = 1 := Real.rpow_zero _
