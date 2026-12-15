import Mathlib

/-!
# 阶乘控制指数衰减的幂函数
原题来自 Levent Alpöge、匿名合作者与 Claude 的 part10，M43114.lean。
原名 w648502 对应 AlpieceFactorialExponentialBound。此处独立使用指数级数估计证明。
-/

/-- 对非负实数，幂函数乘以指数衰减因子后不超过对应的阶乘。 -/
theorem Conjectures.Goldbach.AlpieceFactorialExponentialBound : (by
  classical
  exact
    ∀ {x : ℝ} (hx : 0 ≤ x) (n : ℕ), x ^ n * Real.exp (-x) ≤ n.factorial) := by
  intro x hx n
  -- 把指数衰减写成除法，再将正分母移到右侧。
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x), mul_comm (n.factorial : ℝ)]
  -- 指数级数的各项非负，因此第 n 项不超过总和。
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp x hx n)
