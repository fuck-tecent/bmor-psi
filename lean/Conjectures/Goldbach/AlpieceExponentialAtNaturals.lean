import Mathlib

/-!
自然数点的指数上界。题源为 Levent Alpöge、匿名合作者与 Claude
的第十部分 M52480.lean。原名 w893363 对应下方的
Conjectures.Goldbach.AlpieceExponentialAtNaturals。此处独立证明。
-/

/-- 对任意自然数 k，实指数函数在 k 处的值不超过三的 k 次幂。 -/
theorem Conjectures.Goldbach.AlpieceExponentialAtNaturals : (by
  classical
  exact
    ∀ (k : ℕ), Real.exp k ≤ 3 ^ k) := by
  intro k
  -- 由指数函数的倍角公式，把左侧写成以 exp 1 为底的自然数次幂。
  have h : Real.exp k = Real.exp 1 ^ k := by
    simpa only [mul_one] using Real.exp_nat_mul 1 k
  rw [h]
  -- 底数为正且小于三，取相同的自然数次幂保持弱不等式。
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
