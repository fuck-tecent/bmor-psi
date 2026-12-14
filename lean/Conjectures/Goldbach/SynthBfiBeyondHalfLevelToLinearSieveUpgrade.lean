import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthBfiBeyondHalfLevelToLinearSieveUpgrade : (letI := Classical.propDecidable;
∀ (X θ c_θ C M_sieve R_sieve : ℝ),
  16 ≤ X → ((1 : ℝ) / 2) < θ → θ ≤ ((4 : ℝ) / 7) →
  0 < c_θ → 0 ≤ C →
  (2 * C / c_θ) ≤ Real.log X →
  c_θ * X / ((Real.log X) ^ 2) ≤ M_sieve →
  R_sieve ≤ C * X / ((Real.log X) ^ 3) →
  ((1 : ℝ) / 2) * c_θ * X / ((Real.log X) ^ 2) ≤ M_sieve - R_sieve ∧
  0 < ((1 : ℝ) / 2) * c_θ * X / ((Real.log X) ^ 2)) := by
  intro X θ c_θ C M_sieve R_sieve hX hθ hθupper hc hC hlog hM hR
  have hXp : 0 < X := by linarith
  have hLp : 0 < Real.log X := Real.log_pos (by linarith)
  have hLn : Real.log X ≠ 0 := ne_of_gt hLp
  have hscale : 2 * C ≤ Real.log X * c_θ := (div_le_iff₀ hc).mp hlog
  have herror : C * X / ((Real.log X) ^ 3) ≤
      ((1 : ℝ) / 2) * c_θ * X / ((Real.log X) ^ 2) := by
    apply (div_le_iff₀ (pow_pos hLp 3)).2
    have hcancel : ((1 : ℝ) / 2) * c_θ * X / ((Real.log X) ^ 2) *
        ((Real.log X) ^ 3) = ((1 : ℝ) / 2) * c_θ * X * Real.log X := by
      field_simp [hLn]
      <;> ring
    rw [hcancel]
    have hscaled := mul_le_mul_of_nonneg_right hscale (le_of_lt hXp)
    nlinarith
  have hmain : c_θ * X / ((Real.log X) ^ 2) =
      2 * (((1 : ℝ) / 2) * c_θ * X / ((Real.log X) ^ 2)) := by ring
  constructor
  · have hRhalf := le_trans hR herror
    rw [hmain] at hM
    linarith
  · exact div_pos (mul_pos (mul_pos (by norm_num) hc) hXp) (pow_pos hLp 2)
