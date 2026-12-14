import Mathlib


theorem Conjectures.Goldbach.SynthSmoothApLevel5over8VsBvHalfSurplus : (letI := Classical.propDecidable;
∀ X : ℝ, 2 ≤ X → X ^ ((1 : ℝ) / 2) < X ^ ((11 : ℝ) / 21) ∧ X ^ ((11 : ℝ) / 21) < X ^ ((139 : ℝ) / 228) ∧ X ^ ((139 : ℝ) / 228) < X ^ ((5 : ℝ) / 8) ∧ X ^ ((11 : ℝ) / 21) = X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 42) ∧ X ^ ((139 : ℝ) / 228) = X ^ ((11 : ℝ) / 21) * X ^ ((137 : ℝ) / 1596) ∧ X ^ ((5 : ℝ) / 8) = X ^ ((139 : ℝ) / 228) * X ^ ((7 : ℝ) / 456) ∧ X ^ ((5 : ℝ) / 8) = X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 8)) := by
  intro X hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) < X := by linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hX0]
    congr 1
    norm_num
  · rw [← Real.rpow_add hX0]
    congr 1
    norm_num
  · rw [← Real.rpow_add hX0]
    congr 1
    norm_num
  · rw [← Real.rpow_add hX0]
    congr 1
    norm_num
