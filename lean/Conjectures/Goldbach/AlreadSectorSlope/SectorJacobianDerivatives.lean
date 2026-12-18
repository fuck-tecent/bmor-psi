import Conjectures.Goldbach.AlreadSectorSlope.SectorIterate
import Conjectures.Goldbach.AlreadSectorSlope.SectorJacobianBound

/-!
# 偏导数估计的例外集统一与无条件版本

把两个坐标函数依次作为雅可比的第二行。所得两个方向的估计允许迭代，
最后取阶数矩形内的所有偏导数，共用一个常数与一个例外多项式。
-/

namespace Conjectures.Goldbach.SectorPacking
open MvPolynomial
namespace JacobianTransfer

/-- 两个不同坐标只可能按两个顺序出现，行列式的符号取绝对值后消失。 -/
theorem axes : AxisEstimate := by
  intro k l hkl F ε he
  -- 将另一坐标作为第二个分量，二阶行列式只保留一个方向的导数。
  obtain ⟨P,A,hP,hA,h⟩ := jacobian_bound F (X l) ε he
  refine ⟨P,A,hP,hA,?_⟩
  intro x hx
  have hb := h x hx
  rw [eval_X] at hb
  fin_cases k <;> fin_cases l
  · exact (hkl rfl).elim
  · simpa [jacobianPair,pderiv_X,Pi.single_apply,radius] using hb
  · simpa [jacobianPair,pderiv_X,Pi.single_apply,radius] using hb
  · exact (hkl rfl).elim

/-- 有限多个阶数组合共享同一个界，例外多项式取乘积。 -/
theorem simultaneous (F : Poly) (T : Finset (ℕ × ℕ)) (ε : ℝ) (he : 0 < ε) :
    ∃ (P : Poly) (C₀ : ℝ), P ≠ 0 ∧ 0 < C₀ ∧ ∀ x : Fin 2 → ℤ, eval x P ≠ 0 →
      ∀ i j : ℕ, (i,j) ∈ T →
        |(eval x ((pderiv 0)^[i] ((pderiv 1)^[j] F)):ℝ)| ≤
        C₀ * radius x ^ ε * |(x 1:ℝ)| ^ i * |(x 0:ℝ)| ^ j * |(eval x F:ℝ)| := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,1,one_ne_zero,zero_lt_one,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨P,A,hp,ha,h₁⟩ := ih
    -- 新阶数单独应用迭代界，再合并例外集并取较大常数。
    obtain ⟨Q,B,hq,hb,h₂⟩ := mixed axes F p.1 p.2 ε he
    refine ⟨P*Q,max A B,mul_ne_zero hp hq,ha.trans_le (le_max_left _ _),?_⟩
    intro x hx i j hij
    have hr : 0 < radius x := zero_lt_one.trans_le (le_max_left _ _)
    simp only [map_mul,ne_eq,mul_eq_zero,not_or] at hx
    -- 按当前阶数是否为新添元素，分别使用新界和原有界。
    rcases Finset.mem_insert.mp hij with rfl|hi
    · refine (h₂ x hx.2).trans ?_
      dsimp
      gcongr
      exact le_max_right _ _
    · refine (h₁ x hx.1 i j hi).trans ?_
      gcongr
      exact le_max_left _ _

end JacobianTransfer
open JacobianTransfer

/-- 应用于整数平面，任意固定上限以内的全部偏导数都具有统一控制。 -/
theorem jacobian_derivatives (F : MvPolynomial (Fin 2) ℤ) (D : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (H : MvPolynomial (Fin 2) ℤ) (C₀ : ℝ), H ≠ 0 ∧ 0 < C₀ ∧
      ∀ z : ℤ × ℤ, eval ![z.1,z.2] H ≠ 0 → ∀ i j : ℕ, i+j ≤ D →
      |(eval ![z.1,z.2] ((pderiv 0)^[i] ((pderiv 1)^[j] F)):ℝ)| ≤
      C₀ * max 1 (max |(z.1:ℝ)| |(z.2:ℝ)|) ^ ε * |(z.2:ℝ)| ^ i * |(z.1:ℝ)| ^ j *
        |(eval ![z.1,z.2] F:ℝ)| := by
  -- 总阶数不超过上限时，两项阶数都在同一有限正方形中。
  let T := Finset.range (D+1) ×ˢ Finset.range (D+1)
  obtain ⟨P,A,hp,ha,h⟩ := simultaneous F T ε he
  refine ⟨P,A,hp,ha,?_⟩
  intro z hz i j hij
  have hin : (i,j) ∈ T := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (show i < D+1 by omega),Finset.mem_range.mpr (show j < D+1 by omega)⟩
  exact h ![z.1,z.2] hz i j hin

end Conjectures.Goldbach.SectorPacking
