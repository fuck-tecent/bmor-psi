import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Z086 : (∀ (H0 : ℝ) (M K : ℕ),
  1 ≤ H0 →
  (∑ m ∈ (Finset.range (M + 1)).filter (fun m => H0 < ((2 ^ m : ℕ) : ℝ)),
    ∑ k : Fin (K + 2),
      Real.rpow (2 : ℝ) (-(((k.1 : ℤ) - 1 : ℤ) : ℝ)) *
        min 1 (Real.sqrt (Real.rpow (2 : ℝ) (((k.1 : ℤ) - 1 : ℤ) : ℝ) * H0 / ((2 ^ m : ℕ) : ℝ))))
    ≤ 100) := by
  intro H M K hh
  let r := (2:ℝ)^(-(1/2:ℝ))
  have rp : 0 < r := by unfold r;positivity
  have rl : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have d : 0 < 1-r := by linarith
  have rr : r^2 = 1/2 := by
    unfold r
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hp : 0 < H := by linarith
  have rq : r ≤ 3/4 := by nlinarith
  have sq (n : ℕ) : (r^n)^2 = 1/(2:ℝ)^n := by
    rw [← pow_mul,mul_comm n,pow_mul,rr,div_pow,one_pow]
  have geo : (∑ k : Fin (K+2), r^k.val) ≤ 4 := by
    rw [Fin.sum_univ_eq_sum_range]
    calc
      _ ≤ ∑ k ∈ range (K+2), 4 * (r^k - r^(k+1)) := by
        apply sum_le_sum
        intro k _
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left rq (by positivity : 0 ≤ r^k)]
      _ ≤ 4 := by
        rw [← mul_sum,sum_range_sub' (fun i => r^i),pow_zero]
        linarith [show 0 ≤ r^(K+2) by positivity]
  let g (m : ℕ) := min 1 (Real.sqrt H * r^m)
  have gm (m : ℕ) : g (m+1) ≤ g m := by
    unfold g
    rw [pow_succ]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) rl.le) (by positivity))
  push_cast
  rw [sum_filter]
  calc
    _ ≤ ∑ m ∈ range (M+1), 32 * (g m - g (m+1)) := by
      apply sum_le_sum
      intro m _
      split
      · rename_i h
        have ge : Real.sqrt H * r^m ≤ 1 := by
          apply le_of_sq_le_sq _ zero_le_one
          rw [mul_pow,Real.sq_sqrt hp.le,sq,one_pow,mul_one_div]
          exact (div_le_one (by positivity)).mpr h.le
        have gm0 : g m = Real.sqrt H * r^m := min_eq_right ge
        have gm1 : g (m+1) ≤ Real.sqrt H * r^m * r := by
          rw [mul_assoc,← pow_succ]
          exact min_le_right _ _
        calc
          _ ≤ ∑ k : Fin (K+2), 2 * (Real.sqrt H * r^m) * r^k.val := by
            apply sum_le_sum
            intro k _
            change (2:ℝ)^(-((k.val:ℝ)-1)) * min 1
              (Real.sqrt ((2:ℝ)^((k.val:ℝ)-1)*H/2^m)) ≤ _
            rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
              Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_one]
            refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
            apply le_of_sq_le_sq _ (by positivity)
            rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,
              Real.sq_sqrt hp.le,sq,sq]
            field_simp
            nlinarith
          _ ≤ 2 * (Real.sqrt H * r^m) * 4 := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left geo (by positivity)
          _ ≤ _ := by
            rw [gm0]
            nlinarith only [gm1,mul_le_mul_of_nonneg_left rq
              (by positivity : 0 ≤ Real.sqrt H * r^m)]
      · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (gm m))
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub']
      have gn : 0 ≤ g (M+1) := by unfold g;positivity
      linarith [show g 0 ≤ 1 from min_le_left _ _]
