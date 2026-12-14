import Mathlib

theorem Conjectures.Goldbach.SynthB53WaringWooleyLogVsClassical2PowKGap : (letI := Classical.propDecidable;
∀ (k : ℕ), 5 ≤ k →
  (k : ℝ) * (Real.log (k : ℝ) + 2) < (k : ℝ) * ((k : ℝ) + 1) ∧
  (k : ℝ) * ((k : ℝ) + 1) < (2 : ℝ) ^ k ∧
  (2 : ℝ) ^ k < (2 : ℝ) ^ k + 1) := by
  intro k hk
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk1 : (k : ℝ) ≠ 1 := by linarith
  refine ⟨mul_lt_mul_of_pos_left ?_ hk0, ?_, by linarith⟩
  · have hlog : Real.log (k : ℝ) < (k : ℝ) - 1 := by
      first | exact Real.log_lt_sub_one_of_pos hk0 hk1 | exact?
    linarith
  · clear hk1 hk0 hk5
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      rw [pow_succ]
      calc
        ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) ≤
            (n : ℝ) * ((n : ℝ) + 1) * 2 := by
          nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
            (show 0 ≤ (n : ℝ) + 1 by linarith)]
        _ < (2 : ℝ) ^ n * 2 := mul_lt_mul_of_pos_right ih (by norm_num)
