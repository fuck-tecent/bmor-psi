import Mathlib

/-!
# 单位区间上的幂差比较

题源为 Levent Alpöge、匿名合作者和 Claude 的 Arithmetic 项目。
MIT 核验档案第十包 project-10/src/Q/M15210.lean 第 49 行的
w548559.w207321.w788308 对应 AlpieceGeometricDeficitComparison。
这里独立改用指数归纳，逐次估计幂差的增量。
-/

/-- 若 β ≤ α，则前 β 步的平均幂差至少等于前 α 步的平均幂差。
写成交叉乘积形式也涵盖指数为零的情形。 -/
theorem Conjectures.Goldbach.AlpieceGeometricDeficitComparison : (by
  classical
  exact
    ∀ (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α), (β : ℝ) * (1 - t ^ α) ≤ α * (1 - t ^ β)) := by
  intro t h0 h1 α β h
  -- 从两个指数相等的情形出发，每次只增加较大的指数。
  induction α, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    -- 前 β 项均不小于第 n 次幂，因此其和至少为 β 倍的第 n 次幂。
    have lower : (β : ℝ) * t ^ n ≤ ∑ i ∈ Finset.range β, t ^ i := by
      calc
        _ = ∑ _i ∈ Finset.range β, t ^ n := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
          pow_le_pow_of_le_one h0 h1 ((Finset.mem_range.mp hi).le.trans hn)
    -- 乘以非负的公因子，把几何和化成幂差，得到单步增量的界。
    have step : (1 - t) * ((β : ℝ) * t ^ n) ≤ 1 - t ^ β := by
      rw [← mul_neg_geom_sum]
      exact mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr h1)
    -- 把新增的一步与归纳假设相加。
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, step]
