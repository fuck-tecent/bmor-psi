import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthSubconvexityHierarchyConvexityBurgessWeylBourgain : (letI := Classical.propDecidable;
∀ (T : ℝ), 16 ≤ T →
  (T ^ ((13 : ℝ) / 84) < T ^ ((1 : ℝ) / 6)) ∧
  (T ^ ((1 : ℝ) / 6) < T ^ ((3 : ℝ) / 16)) ∧
  (T ^ ((3 : ℝ) / 16) < T ^ ((1 : ℝ) / 4)) ∧
  (T ^ ((3 : ℝ) / 16) = (T ^ ((1 : ℝ) / 4)) * (T ^ (-((1 : ℝ) / 16)))) ∧
  (T ^ ((1 : ℝ) / 6) = (T ^ ((3 : ℝ) / 16)) * (T ^ (-((1 : ℝ) / 48)))) ∧
  (T ^ ((13 : ℝ) / 84) = (T ^ ((1 : ℝ) / 6)) * (T ^ (-((1 : ℝ) / 84)))) ∧
  (T ^ ((13 : ℝ) / 84) = (T ^ ((1 : ℝ) / 4)) * (T ^ (-((2 : ℝ) / 21))))) := by
  intro T hT
  have h1 : 1 < T := by linarith
  have h0 : 0 < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  · rw [← Real.rpow_add h0]
    norm_num
  · rw [← Real.rpow_add h0]
    norm_num
  · rw [← Real.rpow_add h0]
    norm_num
  · rw [← Real.rpow_add h0]
    norm_num
