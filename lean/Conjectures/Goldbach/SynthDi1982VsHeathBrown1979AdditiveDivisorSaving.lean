import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

 theorem Conjectures.Goldbach.SynthDi1982VsHeathBrown1979AdditiveDivisorSaving : (letI := Classical.propDecidable;
∀ (X T ε : ℝ), 16 ≤ X → 16 ≤ T → 0 < ε → ε < ((1 : ℝ) / 8) →
  (X ^ ((2 : ℝ) / 3) < X ^ ((5 : ℝ) / 6)) ∧
  (X ^ ((2 : ℝ) / 3) = (X ^ ((5 : ℝ) / 6)) * (X ^ (-((1 : ℝ) / 6)))) ∧
  (T ^ (((7 : ℝ) / 8) + ε) < T) ∧
  (T ^ (((7 : ℝ) / 8) + ε) = T * (T ^ (-(((1 : ℝ) / 8) - ε))))) := by
  intro X T ε hX hT hε hε'
  have hXpos : 0 < X := by linarith
  have hTpos : 0 < T := by linarith
  have hXone : 1 < X := by linarith
  have hTone : 1 < T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hXone (by norm_num)
  · rw [← Real.rpow_add hXpos]
    norm_num
  · calc
      T ^ (((7 : ℝ) / 8) + ε) < T ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hTone (by linarith)
      _ = T := Real.rpow_one T
  · calc
      T ^ (((7 : ℝ) / 8) + ε) = T ^ ((1 : ℝ) + -(((1 : ℝ) / 8) - ε)) := by
        congr 1
        ring
      _ = T ^ (1 : ℝ) * T ^ (-(((1 : ℝ) / 8) - ε)) := Real.rpow_add hTpos _ _
      _ = T * T ^ (-(((1 : ℝ) / 8) - ε)) := by rw [Real.rpow_one]
