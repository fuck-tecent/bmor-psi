import Mathlib

/-!
# 二元熵的平方根上界

题目源自 Levent Alpöge、匿名合作者与 Claude 的 M32900.lean 第 152 行。
原名 w882061 对应 AlpieceBinaryEntropyBound。以下证明独立重写。
-/

/-- 在单位区间上，二元熵不超过概率平方根的两倍。 -/
theorem Conjectures.Goldbach.AlpieceBinaryEntropyBound : (by
  classical
  exact
    ∀ {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1), Real.binEntropy q ≤ 2 * √q) := by
  intro q h₀ h₁
  -- 对补概率使用 x - 1 ≤ x log x，第二项至多为 q。
  have hcomp := Real.self_sub_one_le_mul_log (sub_nonneg.mpr h₁)
  -- 对平方根使用同一不等式，再乘以非负的平方根。
  have hs := mul_le_mul_of_nonneg_left
    (Real.self_sub_one_le_mul_log (Real.sqrt_nonneg q)) (Real.sqrt_nonneg q)
  rw [← mul_assoc, Real.mul_self_sqrt h₀, Real.log_sqrt h₀, mul_sub,
    Real.mul_self_sqrt h₀] at hs
  -- 第一项至多为 2√q - 2q，合并后舍去非正的余项。
  rw [Real.binEntropy, Real.log_inv, Real.log_inv]
  linarith
