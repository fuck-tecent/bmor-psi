import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthTau3HyperKloostermanLevelGainOverBv : (letI := Classical.propDecidable;
∀ (X θ : ℝ), 16 ≤ X → ((1 : ℝ) / 2) ≤ θ → θ ≤ ((9 : ℝ) / 17) →
  ((34 : ℝ) / 9 ≤ 2 / θ) ∧
  (2 / θ ≤ 4) ∧
  ((4 : ℝ) - (34 : ℝ) / 9 = (2 : ℝ) / 9) ∧
  (X ^ ((9 : ℝ) / 17) = (X ^ ((1 : ℝ) / 2)) * (X ^ ((1 : ℝ) / 34)))) := by
  intro X θ hX hθlo hθhi
  have hθpos : 0 < θ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hθpos).2
    nlinarith
  · apply (div_le_iff₀ hθpos).2
    nlinarith
  · norm_num
  · rw [show (9 : ℝ) / 17 = (1 : ℝ) / 2 + (1 : ℝ) / 34 by norm_num,
      Real.rpow_add (by linarith : 0 < X)]
