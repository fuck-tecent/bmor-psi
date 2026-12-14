import Mathlib


theorem Conjectures.Goldbach.SynthBlomerPascadiBilinearKloostermanLevelGain : (letI := Classical.propDecidable;
(∀ (θ θ_exc : ℝ), (2 * θ - 1 < 1 / 4 - θ_exc ↔ θ < 5 / 8 - θ_exc / 2)) ∧ ((5 : ℝ) / 8 - ((7 : ℝ) / 64) / 2 = 73 / 128) ∧ ((1 : ℝ) / 2 < 73 / 128 ∧ (73 : ℝ) / 128 < 153 / 256 ∧ (153 : ℝ) / 256 < 5 / 8)) := by
  refine ⟨fun θ θ_exc => ⟨fun h => by linarith, fun h => by linarith⟩, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
