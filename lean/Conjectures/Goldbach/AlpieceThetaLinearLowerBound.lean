import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
切比雪夫 θ 函数的线性下界。
原题来自 Levent Alpöge、匿名合作者与 Claude 的 MIT 核验档案，
Arithmetic/project-10/src/P/M43732.lean 第 31 行。
原名 w387988.w279366 对应 Conjectures.Goldbach.AlpieceThetaLinearLowerBound。
此处独立重证，用配方法直接控制素数幂的贡献。
-/

/-- 存在统一的非负常数 b，使所有自然数 n 都满足 θ(n) ≥ n/4 − b。 -/
theorem Conjectures.Goldbach.AlpieceThetaLinearLowerBound : (by
  classical
  exact
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ, (n : ℝ) / 4 - b ≤ Chebyshev.theta n) := by
  -- 素数幂给 ψ 带来的额外贡献至多为 C 乘以平方根。
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C ^ 2 + 2, by positivity, fun n => ?_⟩
  by_cases hn : 7 ≤ n
  · -- 从 7 起，ψ(n) 至少是 n 乘以 log 2，故不小于 n/2。
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpsi := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)).trans
      (Chebyshev.psi_ge_of_seven_le hn)
    -- 展开非负平方 (√n − 2C)²，得到 C√n ≤ n/4 + C²。
    have hs := sq_nonneg (Real.sqrt n - 2 * C)
    linarith only [hs, Real.sq_sqrt (Nat.cast_nonneg n), hpsi, hC n]
  · -- 小于 7 时，常数中的 2 已足以抵消 n/4。
    have hn' : (n : ℝ) < 7 := by exact_mod_cast Nat.lt_of_not_ge hn
    linarith [sq_nonneg C, Chebyshev.theta_nonneg n]
