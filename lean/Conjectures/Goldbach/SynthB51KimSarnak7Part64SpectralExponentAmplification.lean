import Mathlib

theorem Conjectures.Goldbach.SynthB51KimSarnak7Part64SpectralExponentAmplification : (letI := Classical.propDecidable;
∀ (X : ℝ), (2 : ℝ) ^ (64 : ℕ) ≤ X →
  ((1 : ℝ) / 4 - 7 / 64 = 9 / 64) ∧
  ((5 : ℝ) / 28 - 7 / 64 = 31 / 448) ∧
  (X ^ ((1 : ℝ) / 2) / X ^ (2 * ((7 : ℝ) / 64)) = X ^ ((9 : ℝ) / 32)) ∧
  ((2 : ℝ) ^ (18 : ℕ) ≤ X ^ ((9 : ℝ) / 32))) := by
  intro X hX
  have hXpos : (0:ℝ) < X := lt_of_lt_of_le (by positivity) hX
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [← Real.rpow_sub hXpos]
    congr 1
    norm_num
  · have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (64:ℕ)) hX (by norm_num : (0:ℝ) ≤ 9 / 32)
    have heq : ((2:ℝ) ^ (64:ℕ)) ^ ((9:ℝ) / 32) = (2:ℝ) ^ (18:ℕ) := by
      rw [← Real.rpow_natCast (2:ℝ) 64, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rwa [heq] at h
