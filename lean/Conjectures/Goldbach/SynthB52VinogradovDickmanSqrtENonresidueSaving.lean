import Mathlib

theorem Conjectures.Goldbach.SynthB52VinogradovDickmanSqrtENonresidueSaving : (letI := Classical.propDecidable;
∀ (p : ℝ), (2 : ℝ) ^ (32 : ℕ) ≤ p →
  ((8 : ℝ) / 5 < Real.sqrt (Real.exp 1)) ∧
  (1 / (4 * Real.sqrt (Real.exp 1)) < 5 / 32) ∧
  ((3 : ℝ) / 32 < 1 / 4 - 1 / (4 * Real.sqrt (Real.exp 1))) ∧
  ((8 : ℝ) ≤ p ^ ((3 : ℝ) / 32)) ∧
  (p ^ ((3 : ℝ) / 32) < p ^ ((1 : ℝ) / 4) / p ^ (1 / (4 * Real.sqrt (Real.exp 1))))) := by
  intro p hp
  have hs1 : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 5)]
    have h : (64 : ℝ) / 25 < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    nlinarith
  have hs2 : Real.sqrt (Real.exp 1) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    have := Real.exp_one_lt_three
    nlinarith
  have hpos : (0 : ℝ) < Real.sqrt (Real.exp 1) := lt_trans (by norm_num : (0 : ℝ) < 8 / 5) hs1
  have he : (1 : ℝ) < p := by
    have hbig : (1 : ℝ) < (2 : ℝ) ^ (32 : ℕ) := by norm_num
    linarith
  have hppos : (0 : ℝ) < p := lt_trans (by norm_num : (0 : ℝ) < 1) he
  have h2 : 1 / (4 * Real.sqrt (Real.exp 1)) < 5 / 32 := by
    have hs : (0 : ℝ) < Real.sqrt (Real.exp 1) := hpos
    field_simp
    nlinarith [hs1]
  refine ⟨hs1, h2, by linarith, ?_, ?_⟩
  · have hbase : ((2 : ℝ) ^ (32 : ℕ) : ℝ) ^ ((3 : ℝ) / 32) = 8 := by
      rw [← Real.rpow_natCast (x := (2 : ℝ)) (n := 32)]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (8 : ℝ) = ((2 : ℝ) ^ (32 : ℕ) : ℝ) ^ ((3 : ℝ) / 32) := hbase.symm
      _ ≤ p ^ ((3 : ℝ) / 32) :=
        Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 3 / 32)
  · rw [← Real.rpow_sub hppos]
    exact Real.rpow_lt_rpow_of_exponent_lt he (by linarith)
