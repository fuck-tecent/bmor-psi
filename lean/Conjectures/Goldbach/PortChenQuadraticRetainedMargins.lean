import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
-- Independent rational certificates for the three refined margins of
-- WestriverOfJLU/goldbach-1745928, Goldbach1745928/RefinedBound.lean
-- (70e18424dccaf9bf10046fb1056d89d5220acc25).
-- By Real.sum_le_exp_of_nonneg, the first eight exponential terms already
-- certify the upper bounds on the logarithms, with nonnegative remainder.

theorem Conjectures.Goldbach.PortChenQuadraticRetainedMargins : (by
  classical
  exact
    let L : ℝ := 520025515/100000000
      let K : ℝ := 678273257/100000000
      let J : ℝ := 473563690/1000000000
      (198819/100000 : ℝ) < L-K*J ∧
      (1/400000 : ℝ) < L-K*J-K*Real.log (1/(93241/125000 : ℝ)) ∧
      (3/5000 : ℝ) < L-K*J-K*Real.log (1/(372997/500000 : ℝ))) := by
  intro L K J
  have hK : 0 ≤ K := by norm_num [K]
  have h₁ : Real.log (1/(93241/125000 : ℝ)) ≤ 29312621 / 100000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have h₂ : Real.log (1/(372997/500000 : ℝ)) ≤ 293038 / 1000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  refine ⟨by norm_num [L, K, J], ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ hK) (L-K*J))
    norm_num [L, K, J]
  · refine lt_of_lt_of_le ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left h₂ hK) (L-K*J))
    norm_num [L, K, J]
