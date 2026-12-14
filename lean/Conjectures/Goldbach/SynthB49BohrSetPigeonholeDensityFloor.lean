import Mathlib


theorem Conjectures.Goldbach.SynthB49BohrSetPigeonholeDensityFloor : (letI := Classical.propDecidable;
∀ (d : ℕ) (N alpha delta C_d B1 B2 S4 : ℝ),
  1 ≤ d → 0 < N → 0 < alpha → alpha ≤ 1 → 0 < delta → delta ≤ (1 : ℝ) / 2 → 1 ≤ C_d →
  (delta ^ d * N ≤ B1) → (B2 ≤ C_d * delta ^ d * N) →
  (B2 / B1 ≤ C_d) ∧
  ((((d : ℝ) ≤ 1 / alpha ^ 2) ∧ (((1 : ℝ) / 4) ^ d * N ≤ S4)) →
    (4 : ℝ) ^ (-(1 / alpha ^ 2)) * N ≤ S4)) := by
  intro d N alpha delta C_d B1 B2 S4 hd hN ha ha1 hdl hdl2 hC h1 h2
  have hpos : 0 < delta ^ d * N := by positivity
  have hB1 : 0 < B1 := lt_of_lt_of_le hpos h1
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hB1]
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C_d)
    first | linarith | nlinarith [h3]
  · rintro ⟨hda, hS⟩
    have h4 : (4 : ℝ) ^ (-(1 / alpha ^ 2)) ≤ (1 / 4 : ℝ) ^ d := by
      have e : (1 / 4 : ℝ) ^ d = (4 : ℝ) ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast, one_div, inv_pow]
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 hN.le
    linarith
