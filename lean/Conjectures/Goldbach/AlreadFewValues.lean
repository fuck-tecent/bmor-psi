import Mathlib
import Conjectures.Goldbach.AlreadFewValues.Rational

/-!
# 有下界的二元有理多项式在整数格点上的不同值

题源为 Alpöge、匿名合作者与 Claude 的 project-07，由 MIT 核验。
原 Statements.PolynomialValuesProvedA 中的 w364194.w765667 经 P.M03983
的 w627533 对应这里的入口定理，原 w856689 对应冻结陈述中的 LandauFew。
本证明独立组织，不复制原项目的编号模块。牛顿归纳和插值两部分改写自
goldbach-proofs 的 AlreadSectorSlope 系列，沿用 Apache 2.0 许可。
依赖关系为 Character、Convolution、Norm、Bounds 给出二次范数估计，
Newton 与 Low 排除变换后的低次情形，Interpolation 和 Curve 控制例外曲线，
Combine 合并整系数上界，Rational 返回有理系数。
核验索引 https://math.mit.edu/~drew/alpoge-anon-claude/project-07/index.html
-/

/-- 只计互异的值，实数高度 N 至少为二。 -/

theorem Conjectures.Goldbach.AlreadFewValues : (by
  classical
  exact
    let evaluation (f : (MvPolynomial (Fin 2) ℚ)) (z : ℚ × ℚ) : ℚ := MvPolynomial.eval ![z.1, z.2] f
    let integerEvaluation (f : (MvPolynomial (Fin 2) ℚ)) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))
    let LandauFew (f : (MvPolynomial (Fin 2) ℚ)) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)
    ∀ f : (MvPolynomial (Fin 2) ℚ), BddBelow (Set.range (integerEvaluation f)) → LandauFew f) := by
  exact Conjectures.Goldbach.ValueCount.rational_sparse
