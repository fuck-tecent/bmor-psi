import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.SynthShortIntervalGoldbachPerelliPintzMikawaMvRatios : (letI := Classical.propDecidable;
∀ (X : ℝ), 16 ≤ X →
  (X ^ ((7 : ℝ) / 72) < X ^ ((7 : ℝ) / 48)) ∧
  (X ^ ((7 : ℝ) / 48) < X ^ ((7 : ℝ) / 36)) ∧
  (X ^ ((7 : ℝ) / 48) = (X ^ ((7 : ℝ) / 36)) * (X ^ (-((7 : ℝ) / 144)))) ∧
  (X ^ ((7 : ℝ) / 72) = (X ^ ((7 : ℝ) / 48)) * (X ^ (-((7 : ℝ) / 144))))) := by
  intro X hX
  have h1 : 1 < X := lt_of_lt_of_le (by norm_num) hX
  have h0 : 0 < X := lt_trans (by norm_num) h1
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_add h0]
    congr 1
    norm_num
  · rw [← Real.rpow_add h0]
    congr 1
    norm_num
