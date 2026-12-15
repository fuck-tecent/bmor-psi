import Mathlib

/-! 原题来自 Levent Alpöge、匿名合作者与 Claude 的算术项目。
原名 M00201.lean 第 116 行 w713612 对应 AlpiecePolynomialGrowthBound。
下证由题面独立推导。 -/

/-- 用共同底数的五次幂控制三次幂与线性因子的乘积。 -/
theorem Conjectures.Goldbach.AlpiecePolynomialGrowthBound : (by
  classical
  exact
    ∀ {g k θ' : ℕ} (hk : θ' ≤ k), (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5) := by
  intro g k θ' hk
  -- 分别放大底数与线性因子。
  have hbase : g + 2 ≤ g + k + 2 := by omega
  have hlinear : θ' + 1 ≤ g + k + 2 := by omega
  -- 合并为四次幂，再利用底数至少为一放大指数。
  calc
    _ ≤ (g + k + 2) ^ 3 * (g + k + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase 3) hlinear
    _ = (g + k + 2) ^ 4 := (pow_succ _ 3).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
