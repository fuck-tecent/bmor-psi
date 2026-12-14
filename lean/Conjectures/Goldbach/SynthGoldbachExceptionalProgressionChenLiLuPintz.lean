import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem Conjectures.Goldbach.SynthGoldbachExceptionalProgressionChenLiLuPintz : (letI := Classical.propDecidable;
∀ (X : ℝ), 16 ≤ X →
  (X ^ ((72 : ℝ) / 100) < X ^ ((879 : ℝ) / 1000)) ∧
  (X ^ ((879 : ℝ) / 1000) < X ^ ((914 : ℝ) / 1000)) ∧
  (X ^ ((914 : ℝ) / 1000) < X ^ ((921 : ℝ) / 1000)) ∧
  (X ^ ((921 : ℝ) / 1000) < X ^ ((96 : ℝ) / 100)) ∧
  (X ^ ((96 : ℝ) / 100) < X ^ ((99 : ℝ) / 100)) ∧
  (X ^ ((879 : ℝ) / 1000) = (X ^ ((99 : ℝ) / 100)) * (X ^ (-(111 : ℝ) / 1000))) ∧
  (X ^ ((72 : ℝ) / 100) = (X ^ ((879 : ℝ) / 1000)) * (X ^ (-(159 : ℝ) / 1000)))) := by
  intro X hX
  have hbase : (1 : ℝ) < X := by linarith
  have hnonneg : 0 < X := by linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hbase (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hbase (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hbase (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hbase (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hbase (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_add hnonneg]
    congr 1
    norm_num
  · rw [← Real.rpow_add hnonneg]
    congr 1
    norm_num
