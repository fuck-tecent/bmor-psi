import Mathlib

theorem Conjectures.Goldbach.SynthB52LinnikXylouris5VsHeathBrownAndGrhGap : (letI := Classical.propDecidable;
∀ (q eps : ℝ), 16 ≤ q → 0 < eps → eps ≤ 1 / 2 →
  (q ^ ((11 : ℝ) / 2) / q ^ (5 : ℝ) = q ^ ((1 : ℝ) / 2)) ∧
  ((4 : ℝ) ≤ q ^ ((1 : ℝ) / 2)) ∧
  (q ^ (5 : ℝ) / q ^ (2 + eps) = q ^ (3 - eps)) ∧
  ((1024 : ℝ) ≤ q ^ ((5 : ℝ) / 2)) ∧
  (q ^ ((5 : ℝ) / 2) ≤ q ^ (3 - eps))) := by
  intro q eps hq16 heps hle
  have hq : (0 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) ≤ q := le_of_lt hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hsqrt4 : (4 : ℝ) ≤ q ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hq16
  have hpow : q ^ ((5 : ℝ) / 2) = (q ^ ((1 : ℝ) / 2)) ^ 5 := by
    rw [show (5 : ℝ) / 2 = (1 : ℝ) / 2 * ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul hq0, Real.rpow_natCast]
  refine ⟨?_, hsqrt4, ?_, ?_, ?_⟩
  · rw [← Real.rpow_sub hq]
    norm_num
  · rw [← Real.rpow_sub hq]
    congr 1
    ring
  · rw [hpow]
    calc (1024 : ℝ) = 4 ^ 5 := by norm_num
      _ ≤ (q ^ ((1 : ℝ) / 2)) ^ 5 := by gcongr
  · exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
