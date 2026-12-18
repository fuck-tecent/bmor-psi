import Conjectures.Goldbach.AlreadSectorSlope.SectorJacobianPlaces
import Conjectures.Goldbach.AlreadSectorSlope.SectorHeights

/-!
# 整数平面上的统一雅可比界

除去一个固定非零多项式的零点集，雅可比行列式的绝对值至多等于
两个输出绝对值的乘积乘以坐标半径的任意小正次幂以及一个固定常数。
-/

namespace Conjectures.Goldbach.SectorPacking
open MvPolynomial
open JacobianTransfer

/-- 把对数不等式的加法误差换成乘法误差。 -/
theorem JacobianTransfer.of_log (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : Real.log a - (Real.log b + Real.log c) ≤ t) : a ≤ Real.exp t * (b*c) := by
  -- 先移项再取指数，利用正性抵消三个对数。
  have h' := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h)
  rwa [Real.exp_log ha, Real.exp_add, Real.exp_add, Real.exp_log hb, Real.exp_log hc] at h'

/-- 行列式非零时，把所有要求非零的量乘进例外多项式，然后选取统一高度。 -/
theorem JacobianTransfer.nontrivial_bound (g h : Poly) (hj : jacobianPair g h ≠ 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (P : Poly) (C₀ : ℝ), P ≠ 0 ∧ 0 < C₀ ∧ ∀ x : Fin 2 → ℤ, eval x P ≠ 0 →
      |(eval x (jacobianPair g h):ℝ)| ≤ C₀ * radius x ^ ε *
        (|(eval x g:ℝ)| * |(eval x h:ℝ)|) := by
  have hg : g ≠ 0 := by intro e; simp [jacobianPair,e] at hj
  have hh : h ≠ 0 := by intro e; simp [jacobianPair,e] at hj
  -- 用共同的多项式增长次数除误差指数，以抵消随后用到的高度放大。
  obtain ⟨B,d,hB,hd,hbd⟩ := common_growth g h
  obtain ⟨P,H₀,hP,hlog⟩ := local_log g h hg hh hj (ε/d) (by positivity)
  obtain ⟨C₀,hC,hgt⟩ := height B hB d hd H₀ ε
  -- 把各项的非零条件都归入一条例外曲线。
  refine ⟨P * X 0 * X 1 * g * h * jacobianPair g h,C₀,?_,hC,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP
      (X_ne_zero _)) (X_ne_zero _)) hg) hh) hj
  intro x hx
  simp only [map_mul,eval_X,ne_eq,mul_eq_zero,not_or] at hx
  obtain ⟨⟨⟨⟨⟨hp,h₀⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hx
  have hxi (i : Fin 2) : x i ≠ 0 := by fin_cases i <;> assumption
  have hm : 1 ≤ radius x := le_max_left _ _
  -- 以当前半径选取对数高度，使输入与两个输出同时落在允许范围内。
  obtain ⟨H,hH,hM,hout,hpow⟩ := hgt (radius x) hm
  obtain ⟨h₁',h₂'⟩ := hbd x _ hm (radius_bound x)
  have hl := hlog x hp hxi h₂ h₃ h₄ H hH (fun i => (radius_bound x i).trans hM)
    (h₁'.trans hout) (h₂'.trans hout)
  -- 指数化后高度的常数部分不再依赖于格点。
  rw [← hpow]
  exact of_log _ _ _ _ (abs_pos.mpr (by exact_mod_cast h₄))
    (abs_pos.mpr (by exact_mod_cast h₂)) (abs_pos.mpr (by exact_mod_cast h₃)) hl

/-- 统一界也包括恒为零的雅可比行列式，此时可用常数一作为例外多项式。 -/
theorem jacobian_bound (g h : MvPolynomial (Fin 2) ℤ) (ε : ℝ) (he : 0 < ε) :
    ∃ (P : MvPolynomial (Fin 2) ℤ) (C₀ : ℝ), P ≠ 0 ∧ 0 < C₀ ∧ ∀ x : Fin 2 → ℤ, eval x P ≠ 0 →
      |(eval x (jacobianPair g h):ℝ)| ≤ C₀ * max 1 (max |(x 0:ℝ)| |(x 1:ℝ)|) ^ ε *
        (|(eval x g:ℝ)| * |(eval x h:ℝ)|) := by
  -- 若行列式恒为零，左端为零，不需要删除任何格点。
  by_cases hj : jacobianPair g h = 0
  · refine ⟨1,1,one_ne_zero,zero_lt_one,?_⟩
    intro x _
    rw [hj,map_zero,Int.cast_zero,abs_zero]
    positivity
  · exact nontrivial_bound g h hj ε he

end Conjectures.Goldbach.SectorPacking
