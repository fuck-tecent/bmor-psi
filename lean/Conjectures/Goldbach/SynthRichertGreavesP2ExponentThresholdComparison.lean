import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.SynthRichertGreavesP2ExponentThresholdComparison : (letI := Classical.propDecidable;
∀ (X α : ℝ), 16 ≤ X → ((1 : ℝ) / 3) < α → α ≤ ((1 : ℝ) / 2) →
  (X ^ ((9 : ℝ) / 20) < X ^ ((1 : ℝ) / 2)) ∧
  (X ^ ((9 : ℝ) / 20) = (X ^ ((1 : ℝ) / 2)) * (X ^ (-((1 : ℝ) / 20)))) ∧
  (X ^ ((9 : ℝ) / 20) = (X ^ ((11 : ℝ) / 20)) * (X ^ (-((1 : ℝ) / 10)))) ∧
  (X < (X ^ α) ^ (3 : ℕ))) := by
  intro X α hX hα hα₂
  have hpos : 0 < X := by linarith
  have hone : 1 < X := by linarith
  constructor
  · exact Real.rpow_lt_rpow_of_exponent_lt hone (by norm_num)
  constructor
  · rw [← Real.rpow_add hpos]
    congr 1
    norm_num
  constructor
  · rw [← Real.rpow_add hpos]
    congr 1
    norm_num
  · have hexp : (1 : ℝ) < α * (3 : ℕ) := by
      norm_num
      linarith
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hone hexp
    rw [Real.rpow_one] at hlt
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]
    exact hlt
