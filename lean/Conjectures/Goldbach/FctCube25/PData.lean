import Conjectures.Goldbach.FctCube25.Bridge
import Conjectures.Erdos.Oai14Beal.CyclicPart03

/-!
# 四次覆盖的局部估计接口

使用 K. Z.-U. Hotta 的预印本 *Beal, Pillai and Fermat–Catalan*（Hexagon
2612.02415，第 8、13 节）中标为 P 的有理函数。本文改用已核验的三阶循环
谱不等式，把每个四次根上方的一对平方根一起计价。平衡坐标满足
`a^6 b^2 = z^25`，故在绝大多数有限处无需计入公共分母。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- 两个坐标的公共赋值只可能在二进处产生正费用。 -/
def fee (p : Nat.Primes) : ℝ := if p.val = 2 then 1/2 else 0

/-- 当素数整除立方底数时，靠近两个靶点之一的深度。 -/
def credit (y : ℤ) (p : Nat.Primes) (t : PadicAlgCl p.val) : ℝ :=
  if p.val ∣ y.natAbs then padVal (t^2 - 1) else 0

/-- 一对平方根共同支付的坏约化费用上界。 -/
def loss (p : Nat.Primes) : ℝ :=
  if p.val = 2 then 4 else if p.val = 3 then 16/3 else 0

/-- P 图每对相反平方根上的局部结论，保留齐次坐标的修正。 -/
def PairBound (y : ℤ) (p : Nat.Primes) (a b : PadicAlgCl p.val) : Prop :=
  ∃ d e : ℝ, Shape.hex.Local p 4 (a / b) d ∧ Shape.hex.Local p 4 (-a / b) e ∧
    Shape.hex.padMin a b ≤ fee p ∧
    (4/5 : ℝ) * credit y p (a / b) - loss p ≤ d + e + 2 * Shape.hex.padMin a b

end CubeTwentyFive.Price
