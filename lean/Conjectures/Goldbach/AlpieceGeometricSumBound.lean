import Mathlib

/-!
# 几何和的末项估计
题源为 Levent Alpöge、匿名合作者与 Claude 的 M17711.lean 第 35 行。
此处依据题面独立证明，原引理 w654219 对应下方的 AlpieceGeometricSumBound。
-/

/-- 公比至少为二时，几何和不超过末项的两倍。 -/
theorem Conjectures.Goldbach.AlpieceGeometricSumBound : (by
  classical
  exact
    ∀ {p : ℝ} (hp : 2 ≤ p) (m : ℕ), ∑ j ∈ Finset.range (m + 1), p ^ j ≤ 2 * p ^ m) := by
  intro p hp m
  have hp0 : 0 ≤ p := le_trans (by norm_num : (0 : ℝ) ≤ 2) hp
  induction m with
  | zero =>
    -- 只有常数项，故只需验证一不超过二。
    norm_num
  | succ m ih =>
    -- 分离新末项，旧和由归纳假设控制。
    rw [Finset.sum_range_succ, two_mul]
    refine add_le_add ?_ le_rfl
    -- 公比至少为二，故旧末项的两倍不超过新末项。
    apply ih.trans
    rw [pow_succ, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hp (pow_nonneg hp0 m)
