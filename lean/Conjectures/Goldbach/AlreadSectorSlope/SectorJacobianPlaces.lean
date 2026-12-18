import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 从 OpenAI 的整数雅可比界提取平面格点不等式

使用题库已经核验的定理 OaiVojtaIntegerJacobianBound，原始出处为
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerBound.lean 。
本文件仅调用其命题，在有理数域上选择两个多项式映射和相应的赋值。
-/

namespace Conjectures.Goldbach.SectorPacking
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial

/-- 二元多项式对的雅可比行列式。 -/
noncomputable def jacobianPair (g h : MvPolynomial (Fin 2) ℤ) :=
  pderiv 0 g * pderiv 1 h - pderiv 1 g * pderiv 0 h

namespace JacobianTransfer
/-- 这里的输入是二元整系数多项式。 -/
abbrev Poly := MvPolynomial (Fin 2) ℤ

/-- 在无穷处选用给定映射，在所有有限处选用恒等映射。 -/
def branch : Place ℚ → Bool
  | .inf _ => true
  | .fin _ => false

/-- 两行对应两个备选映射，公共分母恒等于一。 -/
noncomputable def maps (g h : Poly) (a : Bool) : Fin 2 → Poly :=
  if a then ![g,h] else fun i => X i

/-- 目标映射的清分母行列式正好是雅可比行列式。 -/
theorem target_det (g h : Poly) :
    clearedJacobian 1 (maps g h true) = jacobianPair g h := by
  -- 公共分母取一，展开二阶行列式仅留下两个偏导乘积之差。
  simp [clearedJacobian,maps,Matrix.det_fin_two,jacobianPair]

/-- 恒等映射行列式为一，所以有限处的对数项消失。 -/
theorem identity_det (g h : Poly) :
    clearedJacobian 1 (maps g h false) = 1 := by
  simp [clearedJacobian,maps,Matrix.det_fin_two]

/-- 无穷处的均值给出普通绝对值的对数差，其余各处贡献为零。 -/
theorem arch_exact (g h : Poly) (x : Fin 2 → ℤ) :
    Gauge.mean (fun v : Place ℚ =>
      Real.log (v.abv (eval x (clearedJacobian 1 (maps g h (branch v))))) -
        Gauge.arch v (∑ i, Real.log |(eval x (maps g h (branch v) i):ℝ)|)) =
    Real.log |(eval x (jacobianPair g h):ℝ)| -
      (Real.log |(eval x g:ℝ)| + Real.log |(eval x h:ℝ)|) := by
  -- 先证明被平均函数就是无穷处的截取，再用均值归一化。
  refine Eq.trans ?_ (Gauge.mean_arch (P := Place ℚ) _)
  congr 1
  funext v
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp),Gauge.arch_eq (by simp),branch,target_det,Fin.sum_univ_two]
    -- 无穷赋值在整数上的绝对值不依赖于所选嵌入。
    have hv (a : ℤ) : (Place.inf v).abv a = |(a:ℝ)| := by
      change v a = _
      rw [v.map_intCast,Int.norm_eq_abs]
    rw [hv]
    rfl
  | fin v =>
    -- 有限处只有恒等映射，行列式为一，对数为零。
    have hv : ¬ Gauge.IsArch (Place.fin v) := by simp
    rw [Gauge.arch_eq_zero hv,Gauge.arch_eq_zero hv,branch,identity_det]
    simp

/-- 在同一个指数高度界内，目标行列式的对数只超过两个输出对数之和一个小量。 -/
theorem local_log (g h : Poly) (hg : g ≠ 0) (hh : h ≠ 0)
    (hj : jacobianPair g h ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ (P : Poly) (H₀ : ℝ), P ≠ 0 ∧
      ∀ x : Fin 2 → ℤ, eval x P ≠ 0 → (∀ i, x i ≠ 0) →
        eval x g ≠ 0 → eval x h ≠ 0 → eval x (jacobianPair g h) ≠ 0 →
        ∀ H : ℝ, H₀ ≤ H → (∀ i, |(x i:ℝ)| ≤ Real.exp H) →
          |(eval x g:ℝ)| ≤ Real.exp H → |(eval x h:ℝ)| ≤ Real.exp H →
          Real.log |(eval x (jacobianPair g h):ℝ)| -
            (Real.log |(eval x g:ℝ)| + Real.log |(eval x h:ℝ)|) ≤ ε*H := by
  -- 分别检验原映射和恒等映射的分量、行列式作为多项式都不为零。
  have nm (a : Bool) (i : Fin 2) : maps g h a i ≠ 0 := by
    cases a
    · exact X_ne_zero _
    · fin_cases i
      · exact hg
      · exact hh
  have nd (a : Bool) : clearedJacobian 1 (maps g h a) ≠ 0 := by
    cases a
    · rw [identity_det]; exact one_ne_zero
    · rw [target_det]; exact hj
  -- 在选择格点之前先固定例外多项式和最小允许高度。
  obtain ⟨P,H₀,hP,h₁⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound
      (Fin 2) Bool 1 (maps g h) one_ne_zero nm nd ε he
  refine ⟨P,H₀,hP,?_⟩
  intro x hp hx h₁' h₂' h₃' H h₀ Xh G B
  -- 把实对数差改写回全体赋值的均值，用同一高度约束两个映射。
  rw [← arch_exact]
  refine h₁ x (fun a i => eval x (maps g h a i)) hp hx ?_ (by simp) ?_
    (by intros; simp) H h₀ Xh ?_ branch
  · rintro (_|_) i
    · simpa [maps] using hx i
    · fin_cases i
      · exact h₁'
      · exact h₂'
  · rintro (_|_)
    · rw [identity_det]; simp
    · rw [target_det]; exact h₃'
  · rintro (_|_) i
    · simpa [maps] using Xh i
    · fin_cases i
      · exact G
      · exact B

end JacobianTransfer
end Conjectures.Goldbach.SectorPacking
