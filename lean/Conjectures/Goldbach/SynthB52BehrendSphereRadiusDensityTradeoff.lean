import Mathlib

theorem Conjectures.Goldbach.SynthB52BehrendSphereRadiusDensityTradeoff : (letI := Classical.propDecidable;
∀ (M d : ℕ), 2 ≤ M → 1 ≤ d →
  let dens : ℝ := ((M : ℝ) ^ d / ((d : ℝ) * (M : ℝ) ^ (2 : ℕ))) / ((2 * (M : ℝ)) ^ d)
  (dens = 1 / ((d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (2 : ℕ))) ∧
  (0 < dens) ∧
  ((2 : ℝ) ^ d ≤ (M : ℝ) ^ (2 : ℕ) → dens ≤ 1 / ((d : ℝ) * (4 : ℝ) ^ d)) ∧
  ((M : ℝ) ≤ (2 : ℝ) ^ d → 1 / ((d : ℝ) * (8 : ℝ) ^ d) ≤ dens)) := by
  intro M d hM hd dens
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hden : dens = 1 / ((d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (2 : ℕ)) := by
    show ((M : ℝ) ^ d / ((d : ℝ) * (M : ℝ) ^ (2 : ℕ))) / ((2 * (M : ℝ)) ^ d)
      = 1 / ((d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (2 : ℕ))
    have hMd : (0 : ℝ) < (M : ℝ) ^ d := by positivity
    rw [mul_pow]
    field_simp <;> ring
  have hpos : 0 < (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (2 : ℕ) := by positivity
  refine ⟨hden, ?_, fun h => ?_, fun h => ?_⟩
  · rw [hden]
    positivity
  · rw [hden]
    apply one_div_le_one_div_of_le (by positivity)
    have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    calc (d : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ) ^ d) = (d : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ d := by ring
      _ ≤ (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (2 : ℕ) := by gcongr
  · rw [hden]
    apply one_div_le_one_div_of_le hpos
    have h8 : (8 : ℝ) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ (2 : ℕ) := by
      rw [← pow_mul, ← pow_add, show d + d * 2 = 3 * d by ring, pow_mul]
      norm_num
    calc (d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ (2 : ℕ) := by
          gcongr
      _ = (d : ℝ) * (8 : ℝ) ^ d := by rw [h8]; ring
