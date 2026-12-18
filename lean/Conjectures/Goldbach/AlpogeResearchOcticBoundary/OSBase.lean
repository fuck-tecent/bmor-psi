import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctLine
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORPlane

/-!
# 八次幂相等的有理点与函数域点

沿用已核验模块 Goldbach.Octic 的函数域框架。整数四元组归一化时始终
保留原来的第四项作为分母。最大坐标是第二项，故计算高度时另用 b。
特别要允许 c = d，故不假设第三个比值的八次幂异于 1。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four

/-- 题面的全部假设。公因子条件只施加在四个整数的整体上。 -/
structure Solution where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  prim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1
  ab : a ≤ b
  cd : c ≤ d
  ac : a < c
  eq : a^8 + b^8 = c^8 + d^8

/-- 分子为 n、原分母为 d 的比值，嵌入代数数域。 -/
def Solution.ratio (s : Solution) (n : ℕ) : K := (n:K) / s.d

/-- 保留有理专门化所需的四个仿射坐标。 -/
def Solution.pt (s : Solution) : Fin 4 → K := ![1,s.ratio s.a,s.ratio s.b,s.ratio s.c]

/-- 八次幂关系以及不落在抵消直线上的条件。 -/
structure Shape {F : Type} [Field F] (x y z : F) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  hz : z ≠ 0
  nx : x^8 ≠ 1
  ny : y^8 ≠ 1
  xz : x^8 ≠ z^8
  yz : y^8 ≠ z^8
  sum : x^8 + y^8 ≠ 0
  eq : x^8 + y^8 = z^8 + 1

/-- 若低亏格曲线均落在三种配对的例外八次型上，可逐点使用同余排除。 -/
def Exceptional : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [IsCurve F] (x y z : F),
    Shape x y z → (Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) →
    IntermediateField.adjoin K (Set.range ![1,x,y,z]) = ⊤ → ¬2 ≤ genus F →
    Goldbach.Boundary.special (x^8) (y^8) (-(z^8)) (-1)

/-- 同一个函数域问题的点态版本。条件保留原整数以及有理比值。 -/
def Low : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [IsCurve F] (x y z : F),
    Shape x y z → (Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) →
    IntermediateField.adjoin K (Set.range ![1,x,y,z]) = ⊤ → ¬2 ≤ genus F →
    ∀ (P : Place F) (s : Solution), P.res ∘ ![1,x,y,z] = s.pt → False

end Goldbach.Octic.Boundary
