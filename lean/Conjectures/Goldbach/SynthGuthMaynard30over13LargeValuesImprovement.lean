import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthGuthMaynard30over13LargeValuesImprovement : (letI := Classical.propDecidable;
∀ (σ T : ℝ),
  ((1 : ℝ) / 2) ≤ σ → σ < 1 → 2 ≤ T →
  (T ^ (((30 : ℝ) / 13) * (1 - σ)) =
    (T ^ (((12 : ℝ) / 5) * (1 - σ))) * (T ^ (-((6 : ℝ) / 65) * (1 - σ)))) ∧
  ((1 : ℝ) - 2 / ((12 : ℝ) / 5) = (1 : ℝ) / 6) ∧
  ((1 : ℝ) - 2 / ((30 : ℝ) / 13) = (2 : ℝ) / 15)) := by
  intro σ T hσ hσ₁ hT
  constructor
  · have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
    have hexp : ((30 : ℝ) / 13) * (1 - σ) =
        ((12 : ℝ) / 5) * (1 - σ) + (-((6 : ℝ) / 65) * (1 - σ)) := by
      ring
    rw [hexp, Real.rpow_add hTpos]
  · constructor <;> norm_num
