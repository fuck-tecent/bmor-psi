import Conjectures.Goldbach.AlreadSectorSlope.SectorHeights
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finset.Prod

/-!
# 任意阶偏导数的联合界

先把一个坐标方向的估计迭代，再分别走两个方向。每次组合时平分实指数，
故任意有限阶数都能保留所需的小指数。最后以例外多项式的乘积统一例外集合。
-/

namespace Conjectures.Goldbach.SectorPacking
open MvPolynomial

namespace JacobianTransfer

/-- 用一个坐标函数作为第二个输出时，雅可比估计化为另一方向的偏导数估计。 -/
def AxisEstimate : Prop :=
  ∀ (k l : Fin 2), k ≠ l → ∀ (F : MvPolynomial (Fin 2) ℤ) (ε : ℝ), 0 < ε →
    ∃ (P : MvPolynomial (Fin 2) ℤ) (C₀ : ℝ), P ≠ 0 ∧ 0 < C₀ ∧ ∀ x : Fin 2 → ℤ,
      eval x P ≠ 0 → |(eval x (pderiv k F):ℝ)| ≤ C₀ * radius x ^ ε *
        (|(eval x F:ℝ)| * |(x l:ℝ)|)

/-- 半径的实数次幂可以按加法分解，尤其可将指数平分。 -/
theorem half_radius (x : Fin 2 → ℤ) (ε : ℝ) :
    radius x ^ (ε/2) * radius x ^ (ε/2) = radius x ^ ε := by
  -- 半径严格为正，两个一半指数对应的实数幂可直接相乘。
  have hx : 0 < radius x := zero_lt_one.trans_le (le_max_left _ _)
  rw [← Real.rpow_add hx,add_halves]

/-- 同一方向的任意多次偏导数由另一坐标的相应幂控制。 -/
theorem repeated (h : AxisEstimate) (k l : Fin 2) (hkl : k ≠ l)
    (F : MvPolynomial (Fin 2) ℤ) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (P : MvPolynomial (Fin 2) ℤ) (C₀ : ℝ), P ≠ 0 ∧ 0 < C₀ ∧ ∀ x : Fin 2 → ℤ,
      eval x P ≠ 0 → |(eval x ((pderiv k)^[n] F):ℝ)| ≤
        C₀ * radius x ^ ε * |(x l:ℝ)| ^ n * |(eval x F:ℝ)| := by
  -- 归纳时保留任意正误差指数，下一步才能给旧估计重新分配误差。
  induction n generalizing ε with
  | zero =>
    refine ⟨1,1,one_ne_zero,zero_lt_one,?_⟩
    intro x _
    rw [Function.iterate_zero_apply,pow_zero,mul_one,one_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (le_max_left _ _) he.le)
  | succ n ih =>
    -- 将总误差平分给已有迭代和新增的一次偏导。
    have hpos : 0 < ε/2 := half_pos he
    obtain ⟨P,A,hp,ha,h₁⟩ := ih _ hpos
    obtain ⟨Q,B,hq,hb,h₂⟩ := h k l hkl ((pderiv k)^[n] F) _ hpos
    -- 例外多项式相乘，在乘积非零处两条估计同时有效。
    refine ⟨P*Q,A*B,mul_ne_zero hp hq,mul_pos ha hb,?_⟩
    intro x hx
    simp only [map_mul,ne_eq,mul_eq_zero,not_or] at hx
    have hr : 0 < radius x := zero_lt_one.trans_le (le_max_left _ _)
    rw [Function.iterate_succ_apply']
    refine (h₂ x hx.2).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h₁ x hx.1)
      (abs_nonneg _)) (by positivity)).trans ?_
    rw [pow_succ,← half_radius x ε]
    exact le_of_eq (by ring)

/-- 在先纵后横的约定下合成固定的两阶偏导数，过程中不需要交换导数次序。 -/
theorem mixed (h : AxisEstimate) (F : MvPolynomial (Fin 2) ℤ)
    (i j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (P : MvPolynomial (Fin 2) ℤ) (C₀ : ℝ), P ≠ 0 ∧ 0 < C₀ ∧ ∀ x : Fin 2 → ℤ,
      eval x P ≠ 0 → |(eval x ((pderiv 0)^[i] ((pderiv 1)^[j] F)):ℝ)| ≤
      C₀ * radius x ^ ε * |(x 1:ℝ)| ^ i * |(x 0:ℝ)| ^ j * |(eval x F:ℝ)| := by
  have hpos := half_pos he
  -- 先估计纵向迭代，再把所得多项式作为横向迭代的输入。
  obtain ⟨P,A,hp,ha,h₁⟩ := repeated h 1 0 (by decide) F j _ hpos
  obtain ⟨Q,B,hq,hb,h₂⟩ := repeated h 0 1 (by decide) ((pderiv 1)^[j] F) i _ hpos
  refine ⟨P*Q,A*B,mul_ne_zero hp hq,mul_pos ha hb,?_⟩
  intro x hx
  simp only [map_mul,ne_eq,mul_eq_zero,not_or] at hx
  have hr : 0 < radius x := zero_lt_one.trans_le (le_max_left _ _)
  refine (h₂ x hx.2).trans ?_
  -- 代入第一步的上界，两个半指数合并为原定的误差指数。
  refine (mul_le_mul_of_nonneg_left (h₁ x hx.1) (by positivity)).trans ?_
  rw [← half_radius x ε]
  exact le_of_eq (by ring)

end JacobianTransfer
end Conjectures.Goldbach.SectorPacking
