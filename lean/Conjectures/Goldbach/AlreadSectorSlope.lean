import Conjectures.Goldbach.AlreadSectorSlope.SectorStart
import Conjectures.Goldbach.AlreadSectorSlope.SectorOrdinary
import Conjectures.Goldbach.AlreadSectorSlope.SectorCuspSparse
import Conjectures.Goldbach.AlreadSectorSlope.SectorOddSparse
import Conjectures.Goldbach.AlreadSectorSlope.SectorEvenSparse

/-!
# 扇区上的多项式格点双射

原命题为 Alpöge、匿名合作者与 Claude 的 PolynomialValuesProvedB。
原题定位 https://math.mit.edu/~drew/alpoge-anon-claude/project-07/index.html#PolynomialValuesProvedB 。
本解为独立重写，沿用冻结命题的原常量名和类型，未复制原项目的证明程序。
参考 MichaelDevine 所公开题表中的面方向分类、阈值与有理换元。
https://github.com/MichaelDevine/Alpoge-Anonymous-Claude/blob/main/Arithmetic/polynomial-values-fueter-polya/src/Proofs/PolynomialRings/BinaryValuesBinaryPolynomial.lean
来源与依赖对应如下。MIT 索引中的 Statements.PolynomialValuesProvedB 和
w338165.w765667 所证的 PolynomialValues.Sectors 对应本文件的
Conjectures.Goldbach.AlreadSectorSlope。下层引理按本解的数学步骤重新组织，
与原来编号模块没有逐个对应关系。未使用原作的源码包，也不主张复编过该源码包。
OpenAI 的 OAI.NumberTheory.Vojta.Geometry.Jacobian.integerJacobianBound
经题库定理 Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound
在 SectorJacobianPlaces 中专门化，原始文件见该模块的说明。

在工具链 4.36.0 上，从题库锁定的 154 份公开源码构建上述依赖。
关闭隐式参数自动生成，视警告为错误。另以冻结类型直接检查结论，
并核对下述四个分支、总计数、计数等价、曲线稠密性、雅可比导数界与入口的公理。
仅用命题外延性、经典选择及商类型的标准原则。

对实系数多项式先清分母，给每个整数格点赋予等差数列中的唯一编号。
若次数至少三，例外曲线以外的小值点数既有线性下界，又有严格次线性上界。
后一个估计由牛顿多边形上的变换归纳，分别处理普通方向、尖点及两种无理方向。
次数至多二时再用二次项和边界上的格点计数确定次数及斜率的有理性。
-/

open Conjectures.Goldbach.SectorPacking

/-- 扇区整格上的多项式若与自然数双射，则总次数为二且边界斜率为有理数。 -/
theorem Conjectures.Goldbach.AlreadSectorSlope : (by
  classical
  exact
    ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
      Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
        f.totalDegree = 2 ∧ ¬ Irrational α) := by
  -- 计数等价式排除所有高次整数模型，低次模型已在归约中处理。
  apply counting_iff.mpr
  -- 牛顿多边形的归纳从四个互补的方向估计得到所需的全局界。
  exact Newton.Branches.count
    ⟨Newton.TopLayer.strict_sparse, Newton.TopLayer.cusp_sparse,
      Newton.TopLayer.odd_sparse, Newton.TopLayer.even_sparse⟩
