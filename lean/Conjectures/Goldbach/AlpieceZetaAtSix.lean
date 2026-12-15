import Mathlib

/-!
# 黎曼 ζ 函数在六处的值

题源为 Levent Alpöge、匿名合作者与 Claude 的算术项目第十包。
原文件 M47382 第 26 行的 w812639 对应下方的 AlpieceZetaAtSix。
本证明独立使用数学库的偶数点公式。
-/

/-- 将黎曼 ζ 函数的偶数点公式用于六，得到 π 的六次方除以 945。 -/
theorem Conjectures.Goldbach.AlpieceZetaAtSix : (by
  classical
  exact
    riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945) := by
  -- 第六个伯努利数可由内核在有理数上直接算出。
  have hB : bernoulli 6 = 1 / 42 := by decide +kernel
  -- 在偶数点公式中取 k = 3，展开阶乘并代入伯努利数。
  have hz := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [Nat.factorial, hB] at hz
  -- 将剩下的有理系数合并为 1 / 945。
  rw [hz]
  ring
