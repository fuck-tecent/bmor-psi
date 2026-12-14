import Mathlib


theorem Conjectures.Goldbach.ExploreBrunTitchmarshAttenuationFamilyMonotonicity : (letI := Classical.propDecidable;
∀ θ : ℝ, 0 < θ → θ < 1 → 2 / (1 - 0 * θ) = 2 ∧ 2 / (1 - (3 / 8) * θ) = 16 / (8 - 3 * θ) ∧ (∀ α : ℝ, 0 ≤ α → α < 1 → 2 / (1 - θ) - 2 / (1 - α * θ) = 2 * (1 - α) * θ / ((1 - θ) * (1 - α * θ))) ∧ (∀ α₁ α₂ : ℝ, 0 ≤ α₁ → α₁ < α₂ → α₂ ≤ 1 → 2 / (1 - α₁ * θ) < 2 / (1 - α₂ * θ))) := by
  intro θ h0 h1
  have hd1 : (0 : ℝ) < 1 - θ := by linarith
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have ha8 : (0 : ℝ) < 1 - (3 / 8) * θ := by linarith
    have hb8 : (0 : ℝ) < 8 - 3 * θ := by linarith
    have ha := ha8.ne'
    have hb := hb8.ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  · intro α hα0 hα1
    have hαθ : α * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hα1.le h0.le
    have ha8 : (0 : ℝ) < 1 - α * θ := by linarith
    have ha := ha8.ne'
    have hb := hd1.ne'
    rw [div_sub_div _ _ hb ha]
    congr 1
    ring
  · intro α₁ α₂ h1' h12 h2'
    have hA : α₂ * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right h2' h0.le
    have hB : α₁ * θ < α₂ * θ := mul_lt_mul_of_pos_right h12 h0
    have h := one_div_lt_one_div_of_lt (by linarith : (0 : ℝ) < 1 - α₂ * θ)
      (by linarith : 1 - α₂ * θ < 1 - α₁ * θ)
    have e1 : 2 / (1 - α₁ * θ) = 2 * (1 / (1 - α₁ * θ)) := by ring
    have e2 : 2 / (1 - α₂ * θ) = 2 * (1 / (1 - α₂ * θ)) := by ring
    rw [e1, e2]
    linarith
