import Mathlib

theorem Conjectures.Goldbach.ExploreMaynardBrunTitchmarshConstantTwoExcess : (letI := Classical.propDecidable;
∀ (θ : ℝ), 0 < θ → θ ≤ ((1 : ℝ) / 8) →
  ((2 : ℝ) / (1 - θ) - 2 = (2 * θ) / (1 - θ)) ∧
  (0 < (2 * θ) / (1 - θ)) ∧
  ((2 * θ) / (1 - θ) ≤ ((2 : ℝ) / 7)) ∧
  ((2 : ℝ) / (1 - θ) ≤ ((16 : ℝ) / 7))) := by
  intro θ h0 h8
  have h1 : 0 < 1 - θ := by linarith
  refine ⟨?_, div_pos (by linarith) h1, ?_, ?_⟩
  · rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    ring
  · rw [div_le_div_iff₀ h1 (by norm_num)]
    linarith
  · rw [div_le_div_iff₀ h1 (by norm_num)]
    linarith
