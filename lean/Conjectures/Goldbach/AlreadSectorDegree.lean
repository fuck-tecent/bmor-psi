import Conjectures.Goldbach.AlreadSectorDegree.AngleGeometry
import Conjectures.Goldbach.AlreadSectorDegree.AngleIntegral
import Conjectures.Goldbach.AlreadSectorDegree.AngleLower
import Conjectures.Goldbach.AlreadSectorDegree.AngleUpper

/-!
# 任意角扇区格点上的双射多项式次数

原题为 Alpöge、匿名合作者与 Claude 所研究的 PolynomialValues.Sectors。
核验索引 https://math.mit.edu/~drew/alpoge-anon-claude/project-07/index.html#PolynomialValuesProvedB 。
其中 Statements.PolynomialValuesProvedB 的 w338165.w765667 对应扇区命题，
这里按题库冻结的任意角版本证明 Conjectures.Goldbach.AlreadSectorDegree。
本解独立重写，没有移植或复编原作的编号源码包，下层引理不存在逐条改名关系。

本解通过题库已核验的 Conjectures.Goldbach.AlreadSectorSlope 引用斜率题的辅助结果。
原题要求区分角度、实坐标与格点。AngleBasic 的 slice 保留原题中的整数到实数转换，
AngleGeometry 用整格基把任意正角宽分解为包括边界的标准块，允许端点重复覆盖。
AngleIntegral 沿每条平移射线插值，清分母并排除仿射函数。
AngleLower 通过曲线消元与同余提升，给出曲线外的线性下界。
AngleUpper 通过换元与牛顿多边形归纳取得次数至少三时的严格次线性上界。
两者不能同时成立。

使用项目锁定的 4.36.0 工具链，关闭两种自动隐式参数并将警告作为错误。
独立用冻结类型检查入口，并审计几何分解、清分母、次数、上下界及入口的公理。
-/

open Conjectures.Goldbach.SectorPacking.Angle

/-- 任意正角宽的闭扇区中，若整格上的多项式值恰好遍历自然数一次，则总次数为二。 -/

theorem Conjectures.Goldbach.AlreadSectorDegree : (by
  classical
  exact
    let sector (s t : ℝ) : Set (ℝ × ℝ) :=
      {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}
    ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
      Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
        (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2) := by
  intro sector s t f hst hf
  -- 极坐标条件逐字对应于整数格点上的角扇区定义。
  have hs := geometric s t hst
  obtain ⟨hd,F,K,hk,hF,he⟩ := integral (f := f) hs hf
  -- 排除高次后，已有的低次下界将总次数唯一确定为二。
  have hi : ¬ 3 ≤ F.totalDegree := fun h => lower hs hk hF (upper hs hk hF h)
  omega
