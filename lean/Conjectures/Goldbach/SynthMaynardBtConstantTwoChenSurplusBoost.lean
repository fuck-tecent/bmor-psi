import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

 theorem Conjectures.Goldbach.SynthMaynardBtConstantTwoChenSurplusBoost : (letI := Classical.propDecidable;
∀ (c_low I_sw θ : ℝ),
  0 < c_low → 0 < I_sw → 0 < θ → θ ≤ ((1 : ℝ) / 8) →
  ((c_low - ((1 : ℝ) / 2) * 2 * I_sw) - (c_low - ((1 : ℝ) / 2) * ((2 : ℝ) / (1 - θ)) * I_sw) =
    (θ / (1 - θ)) * I_sw) ∧
  (0 < (θ / (1 - θ)) * I_sw) ∧
  ((θ / (1 - θ)) * I_sw ≤ ((1 : ℝ) / 7) * I_sw)) := by
  intro c_low I_sw θ hc hI hθ hθu
  have hd : 0 < 1 - θ := by linarith
  have hn : 1 - θ ≠ 0 := ne_of_gt hd
  constructor
  · field_simp
    <;> ring
  constructor
  · exact mul_pos (div_pos hθ hd) hI
  · apply mul_le_mul_of_nonneg_right _ (le_of_lt hI)
    apply (div_le_iff₀ hd).2
    linarith
