import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.ExploreHuxleyDivisor131over416VsVoronoiHardy : (letI := Classical.propDecidable;
∀ (X : ℝ), 16 ≤ X →
  (X ^ ((1 : ℝ) / 4) < X ^ ((131 : ℝ) / 416)) ∧
  (X ^ ((131 : ℝ) / 416) < X ^ ((1 : ℝ) / 3)) ∧
  (X ^ ((131 : ℝ) / 416) = (X ^ ((1 : ℝ) / 3)) * (X ^ (-((23 : ℝ) / 1248)))) ∧
  (X ^ ((131 : ℝ) / 416) = (X ^ ((1 : ℝ) / 4)) * (X ^ ((27 : ℝ) / 416)))) := by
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
