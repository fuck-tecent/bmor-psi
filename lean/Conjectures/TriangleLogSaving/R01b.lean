import Mathlib

theorem Conjectures.TriangleLogSaving.R01b : (∀ (w : ℂ) (r : ℝ), 0 ≤ r → r < 1/2 → ‖w‖ ≤ r/(1-r) →
 0 < (1-2*r)/(1-r) ∧ (1-2*r)/(1-r) ≤ ‖1 + w‖) := by
  intro w r hr0 hr hw
  have hden : 0 < 1 - r := by linarith
  have hnum : 0 < 1 - 2*r := by linarith
  constructor
  · exact div_pos hnum hden
  · have htri : 1 - ‖w‖ ≤ ‖1 + w‖ := by
      have h := norm_add_le (1 + w) (-w)
      simp only [add_neg_cancel_right, norm_one, norm_neg] at h
      linarith
    have hlow : 1 - r / (1 - r) ≤ 1 - ‖w‖ := by linarith
    have heq : 1 - r / (1 - r) = (1 - 2*r)/(1 - r) := by
      field_simp [hden.ne']
      ring
    rw [← heq]
    exact le_trans (le_refl _) (le_trans hlow htri)
