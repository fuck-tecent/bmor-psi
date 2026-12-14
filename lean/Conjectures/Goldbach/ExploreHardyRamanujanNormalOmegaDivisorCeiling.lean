import Mathlib

theorem Conjectures.Goldbach.ExploreHardyRamanujanNormalOmegaDivisorCeiling : (letI := Classical.propDecidable;
((6 : ℝ) / 5) * Real.log 2 < 1 ∧ (∀ (x : ℝ) (k : ℕ), Real.exp 1 < x → (k : ℝ) ≤ ((6 : ℝ) / 5) * Real.log (Real.log x) → (2 : ℝ) ^ k ≤ (Real.log x) ^ (((6 : ℝ) / 5) * Real.log 2) ∧ (Real.log x) ^ (((6 : ℝ) / 5) * Real.log 2) < Real.log x)) := by
  classical
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h65 : (0 : ℝ) < 6 / 5 := by norm_num
  have hcpos : (0 : ℝ) < ((6 : ℝ) / 5) * Real.log 2 := mul_pos h65 hlog2pos
  have hc1 : ((6 : ℝ) / 5) * Real.log 2 < 1 := by
    nlinarith [Real.log_two_lt_d9]
  refine ⟨hc1, ?_⟩
  intro x k hx hk
  have hxlog : 1 < Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hx
  have hlogpos : 0 < Real.log x := by linarith
  have hll : 0 ≤ Real.log (Real.log x) := by
    by_contra hneg
    push_neg at hneg
    have hm : ((6 : ℝ) / 5) * Real.log (Real.log x) < 0 := by
      have := mul_neg_of_pos_of_neg h65 hneg
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  constructor
  · have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm]
      rw [← Real.exp_nat_mul]
      congr 1
      rw [Real.log_exp]
    have hlx : (Real.log x) ^ (((6 : ℝ) / 5) * Real.log 2)
        = Real.exp (Real.log (Real.log x) * (((6 : ℝ) / 5) * Real.log 2)) :=
      Real.rpow_def_of_pos hlogpos _
    rw [h2k, hlx]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hk hlog2pos.le
    calc (k : ℝ) * Real.log 2 ≤ (((6 : ℝ) / 5) * Real.log (Real.log x)) * Real.log 2 := h
      _ = Real.log (Real.log x) * (((6 : ℝ) / 5) * Real.log 2) := by ring
  · calc (Real.log x) ^ (((6 : ℝ) / 5) * Real.log 2) < (Real.log x) ^ (1 : ℝ) :=
          (Real.rpow_lt_rpow_left_iff hxlog).mpr hc1
      _ = Real.log x := Real.rpow_one _
