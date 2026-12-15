import Mathlib

/-!
复伽马函数在右半平面上的模估计。题源为 Levent Alpöge、匿名合作者与 Claude
的第十部分 M38176.lean 第 129 行。原名 w078178 对应 AlpieceGammaNormBound。
以下证明依据 Mathlib 的欧拉积分公式独立重写。
-/

/-- 实部为正时，复伽马函数的模不超过实部处的实伽马值。 -/
theorem Conjectures.Goldbach.AlpieceGammaNormBound : (by
  classical
  exact
    ∀ {w : ℂ} (hw : 0 < w.re), ‖Complex.Gamma w‖ ≤ Real.Gamma w.re) := by
  intro w hw
  -- 正实部保证两边都可写成欧拉积分。
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral, Real.Gamma_eq_integral hw]
  -- 积分的三角不等式把问题化为比较被积函数。
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  -- 正实数的复幂取模后只保留指数的实部。
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx _]
  simp
