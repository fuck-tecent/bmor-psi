import Mathlib

theorem Conjectures.Goldbach.SynthB49InghamFourthMomentLargeValuesMeasure : (letI := Classical.propDecidable;
∀ (T C4 I4 V mu_V : ℝ),
  2 ≤ T → 0 < C4 → 0 < V → 0 ≤ mu_V →
  (I4 ≤ C4 * T * (Real.log T) ^ 4) →
  (V ^ 4 * mu_V ≤ I4) →
  (mu_V ≤ C4 * T * (Real.log T) ^ 4 / V ^ 4) ∧
  (V = T ^ ((1 : ℝ) / 6) → mu_V ≤ C4 * T ^ ((1 : ℝ) / 3) * (Real.log T) ^ 4) ∧
  (V = T ^ ((1 : ℝ) / 4) → mu_V ≤ C4 * (Real.log T) ^ 4)) := by
  intro T C4 I4 V mu_V hT hC4 hV hmu hI4 hMarkov
  have hTpos : (0 : ℝ) < T := by linarith
  have hTnn : (0 : ℝ) ≤ T := hTpos.le
  have hV4pos : (0 : ℝ) < V ^ 4 := pow_pos hV 4
  have hcomb : V ^ 4 * mu_V ≤ C4 * T * (Real.log T) ^ 4 := hMarkov.trans hI4
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hV4pos, mul_comm]
    exact hcomb
  · intro hV6
    have hV4 : V ^ 4 = T ^ ((2 : ℝ) / 3) := by
      rw [hV6, ← Real.rpow_natCast, ← Real.rpow_mul hTnn]
      congr 1
      norm_num
    have hmul : T ^ ((2 : ℝ) / 3) * T ^ ((1 : ℝ) / 3) = T := by
      rw [← Real.rpow_add hTpos]
      rw [show ((2 : ℝ) / 3) + ((1 : ℝ) / 3) = (1 : ℝ) by norm_num]
      exact Real.rpow_one T
    have hrhs : V ^ 4 * (C4 * T ^ ((1 : ℝ) / 3) * (Real.log T) ^ 4) =
        C4 * T * (Real.log T) ^ 4 := by
      rw [hV4]
      calc T ^ ((2 : ℝ) / 3) * (C4 * T ^ ((1 : ℝ) / 3) * (Real.log T) ^ 4)
          = C4 * (T ^ ((2 : ℝ) / 3) * T ^ ((1 : ℝ) / 3)) * (Real.log T) ^ 4 := by ring
        _ = C4 * T * (Real.log T) ^ 4 := by rw [hmul]
    exact le_of_mul_le_mul_left (hcomb.trans_eq hrhs.symm) hV4pos
  · intro hV4eq
    have hV4 : V ^ 4 = T := by
      rw [hV4eq, ← Real.rpow_natCast, ← Real.rpow_mul hTnn]
      rw [show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = (1 : ℝ) by norm_num]
      exact Real.rpow_one T
    have hrhs : V ^ 4 * (C4 * (Real.log T) ^ 4) = C4 * T * (Real.log T) ^ 4 := by
      rw [hV4]
      ring
    exact le_of_mul_le_mul_left (hcomb.trans_eq hrhs.symm) hV4pos
