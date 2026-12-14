import Mathlib

theorem Conjectures.Goldbach.SynthB52MontgomeryGueSincRepulsionGap : (letI := Classical.propDecidable;
∀ (u : ℝ), 0 < u →
  let t : ℝ := Real.pi * u
  let R2 : ℝ := 1 - (Real.sin t / t) ^ (2 : ℕ)
  (0 ≤ R2 ∧ R2 ≤ 1) ∧
  (u < Real.sqrt 3 / Real.pi →
    R2 ≤ t ^ (2 : ℕ) / 3 ∧ 0 < 1 - t ^ (2 : ℕ) / 3 ∧ 1 - t ^ (2 : ℕ) / 3 ≤ 1 - R2)) := by
  intro u hu t R2
  have ht : 0 < t := mul_pos Real.pi_pos hu
  have hs2 : (Real.sin t / t) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    exact Real.sin_sq_le_sq
  refine ⟨⟨?_, ?_⟩, fun hu3 => ?_⟩
  · show 0 ≤ 1 - (Real.sin t / t) ^ 2
    linarith
  · show 1 - (Real.sin t / t) ^ 2 ≤ 1
    linarith [sq_nonneg (Real.sin t / t)]
  · have hut : u * Real.pi < Real.sqrt 3 := (lt_div_iff₀ Real.pi_pos).mp hu3
    have ht3 : t < Real.sqrt 3 := by
      show Real.pi * u < Real.sqrt 3
      linarith [mul_comm u Real.pi]
    have htt : t ^ 2 < 3 := by
      have h := pow_lt_pow_left₀ ht3 ht.le (by norm_num : (2 : ℕ) ≠ 0)
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
    have hlow : t - t ^ 3 / 6 ≤ Real.sin t := Real.sin_ge_sub_cube ht.le
    have hs : 1 - t ^ 2 / 6 ≤ Real.sin t / t := by
      rw [le_div_iff₀ ht]
      linarith
    have hpos : 0 ≤ 1 - t ^ 2 / 6 := by linarith
    have hsq1 : (1 - t ^ 2 / 6) ^ 2 ≤ (Real.sin t / t) ^ 2 := pow_le_pow_left₀ hpos hs 2
    have hexp : (1 - t ^ 2 / 6) ^ 2 = 1 - t ^ 2 / 3 + (t ^ 2 / 6) ^ 2 := by ring
    have hsq : 1 - t ^ 2 / 3 ≤ (Real.sin t / t) ^ 2 := by
      linarith [sq_nonneg (t ^ 2 / 6)]
    refine ⟨?_, ?_, ?_⟩
    · show 1 - (Real.sin t / t) ^ 2 ≤ t ^ 2 / 3
      linarith
    · linarith
    · show 1 - t ^ 2 / 3 ≤ 1 - (1 - (Real.sin t / t) ^ 2)
      linarith
