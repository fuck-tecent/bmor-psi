import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthBfiFouvryRadziwillLevelHierarchyBeyondHalf : (letI := Classical.propDecidable;
∀ (X : ℝ), 16 ≤ X →
  (X ^ ((1 : ℝ) / 2) < X ^ ((17 : ℝ) / 33)) ∧
  (X ^ ((17 : ℝ) / 33) < X ^ ((4 : ℝ) / 7)) ∧
  (X ^ ((4 : ℝ) / 7) < X ^ ((2 : ℝ) / 3)) ∧
  (X ^ ((17 : ℝ) / 33) = (X ^ ((1 : ℝ) / 2)) * (X ^ ((1 : ℝ) / 66))) ∧
  (X ^ ((4 : ℝ) / 7) = (X ^ ((17 : ℝ) / 33)) * (X ^ ((13 : ℝ) / 231))) ∧
  (X ^ ((2 : ℝ) / 3) = (X ^ ((4 : ℝ) / 7)) * (X ^ ((2 : ℝ) / 21)))) := by
  intro X hX
  have h1 : 1 < X := by linarith
  have h0 : 0 < X := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  · have he : (17 : ℝ) / 33 = 1 / 2 + 1 / 66 := by norm_num
    rw [he, Real.rpow_add h0]
  · have he : (4 : ℝ) / 7 = 17 / 33 + 13 / 231 := by norm_num
    rw [he, Real.rpow_add h0]
  · have he : (2 : ℝ) / 3 = 4 / 7 + 2 / 21 := by norm_num
    rw [he, Real.rpow_add h0]
