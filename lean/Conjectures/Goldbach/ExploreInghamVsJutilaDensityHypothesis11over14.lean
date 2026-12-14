import Mathlib

theorem Conjectures.Goldbach.ExploreInghamVsJutilaDensityHypothesis11over14 : (letI := Classical.propDecidable;
∀ (σ : ℝ), ((1 : ℝ) / 2) < σ → σ < 1 →
  ((3 : ℝ) / (2 - σ) - 2 = (2 * σ - 1) / (2 - σ)) ∧
  (2 < (3 : ℝ) / (2 - σ)) ∧
  ((3 : ℝ) / (2 - σ) < 3) ∧
  ((3 : ℝ) / (2 - ((11 : ℝ) / 14)) = ((42 : ℝ) / 17))) := by
  intro σ h1 h2
  have hd : 0 < 2 - σ := by linarith
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  · rw [lt_div_iff₀ hd]
    linarith
  · rw [div_lt_iff₀ hd]
    linarith
