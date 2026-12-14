import Mathlib.Data.Real.Basic
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthChenSwitchingMarginBrunTitchmarshSensitivity : (letI := Classical.propDecidable;
∀ (c_low I_sw C₁ C₂ : ℝ),
  0 < c_low → 0 < I_sw → 0 < C₁ → C₁ < C₂ →
  ((c_low - ((1 : ℝ) / 2) * C₁ * I_sw) - (c_low - ((1 : ℝ) / 2) * C₂ * I_sw) =
    ((1 : ℝ) / 2) * (C₂ - C₁) * I_sw) ∧
  (0 < ((1 : ℝ) / 2) * (C₂ - C₁) * I_sw) ∧
  ((0 < c_low - ((1 : ℝ) / 2) * C₁ * I_sw) ↔ C₁ < 2 * c_low / I_sw)) := by
  intro c_low I_sw C₁ C₂ hc hI hC hCC
  refine ⟨?_, ?_, ?_⟩
  · ring
  · exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hCC)) hI
  · rw [lt_div_iff₀ hI]
    constructor <;> intro h <;> nlinarith
