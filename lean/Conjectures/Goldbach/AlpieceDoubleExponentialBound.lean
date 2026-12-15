import Mathlib

/-! 双指数上界。原题来自 Levent Alpöge、匿名合作者与 Claude 的
Arithmetic/project-10/src/P/M34170.lean 第 233 行。以下证明独立重写。 -/

/-- 原名 w890227。用相邻的二次幂控制线性项与指数项之和。 -/
theorem Conjectures.Goldbach.AlpieceDoubleExponentialBound : (by
  classical
  exact
    ∀ (k : ℕ) (hk : 1 ≤ k), 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4)) := by
  intro k hk
  -- 展开偏移四位的幂，用 k 小于二的 k 次幂控制线性项。
  have h : 5 * k + 4 < 2 ^ (k + 4) := by
    have hkpow : k < 2 ^ k := Nat.lt_two_pow_self
    rw [pow_add]
    norm_num
    omega
  -- 左侧小于指数项的两倍，而目标的外层指数至少为 k + 5。
  calc
    _ < 2 ^ (k + 4) * 2 := by omega
    _ = 2 ^ (k + 4 + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_two_pow_self (n := k + 4))
