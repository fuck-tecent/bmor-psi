import Mathlib

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 先规定二元型的权、系数范数和截断赋值，再引入素数集合外的高度与目标逼近界。 -/

/- P.M97282 → P.AbcPolynomialMethod.BinaryFormValueBounds.CoefficientNorm
   直接导入 Mathlib。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 二元式的两个变量分别赋权 a 与 b。 原名 w439130.v447140.wt。-/
def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]
/-- 将两个整数代入二元式。 原名 w439130.v447140.w206100。-/
def evalPair (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ
/-- 二元式的系数绝对值和，仅遍历非零项。 原名 w439130.v447140.w859874。-/
def formMass (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|
/-- 权互素且正，次数超过权之和。有理数域上无重因子，并限制坐标轴因子。 原名 w439130.v447140.v999155。-/
structure WeightedFormHyp (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  isRelPrimeBind : Nat.Coprime a b
  factorialBound : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  squarefreePull : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  adjoinMembership_2 : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)
/-- 采用整系数一元多项式的系数绝对值和来控制高度。 原名 w439130.v447140.v804937。-/
def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
end Arithmetic.Roth
end
end

/- P.M21204 → P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition
   直接导入 P.M97282。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 对二项分布的第 n 至第 2n−1 项求和。 原名 w439130.v447140.w027890。-/
def upperBinomialTail (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)
/-- 用二项式尾和规定次数与指数的关系。 原名 w439130.v447140.w449064。-/
def BinomialAdmissible (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * upperBinomialTail n (1 / κ) ≤ 1
/-- 取两个坐标绝对值的最大值。 原名 w439130.v447140.w696871。-/
def pairHeight (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|
/-- 二元型齐次且映到有理系数环后无重因子。 原名 w439130.v447140.w000119。-/
def SquarefreeBinary (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)
/-- 用整数次幂的比较判定允许的逼近指数。 原名 w439130.v447140.w433496。-/
def IsRothExponentAdmissible (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)
end Arithmetic.Roth
end
end

/- P.M65598 → P.AbcPolynomialMethod.BinaryFormValueBounds.LogSum
   直接导入 P.M21204。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 对素因子的重数在 r 处截断，再以相应素数的对数加权。 原名 w439130.v447140.w372658。-/
def truncatedLogVal (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l
/-- 素数集合以外的分解重数按对数加权。 原名 w439130.v447140.w832505。-/
def logAway (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l
/-- 累加给定素数集合的对数。 原名 w439130.v447140.w990363。-/
def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l
/-- 允许二项式尾界或二阶的平方根界。 原名 w439130.v447140.w680457。-/
def TailOrQuadratic (n d : ℕ) (κ : ℝ) : Prop := BinomialAdmissible n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)
/-- 在互素坐标取非零值时，以坐标高度下界控制截断赋值。 原名 w439130.v447140.w285561。-/
def TruncatedFormBound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → evalPair F x y ≠ 0 → C * (1 + Real.log (formMass F)) ≤ Real.log (pairHeight x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (pairHeight x y) < truncatedLogVal (n - 1) (evalPair F x y)
/-- 对满足指数条件的无重齐次型统一要求截断估计。 原名 w439130.v447140.w213947。-/
def TruncatedFamily (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, TailOrQuadratic n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → TruncatedFormBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 对给定素数集合，将估计分成集合外的赋值和集合的对数和。 原名 w439130.v447140.w235207。-/
def OutsideFormBound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → evalPair F x y ≠ 0 →
    C * (1 + Real.log (formMass F)) ≤ Real.log (pairHeight x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (pairHeight x y) < logAway S (evalPair F x y) + ((n - 1 : ℕ) : ℝ) * logSum S
/-- 对各个次数和精度统一量化集合外的估计。 原名 w439130.v447140.w178029。-/
def OutsideFamily (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, TailOrQuadratic n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → OutsideFormBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 当素因子全部落在给定集合时，分离小高度情形。 原名 w439130.v447140.w376432。-/
def SupportedFormBound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → evalPair F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (evalPair F x y).natAbs → l ∈ S) →
      Real.log (pairHeight x y) < C * (1 + Real.log (formMass F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (pairHeight x y) < ((n - 1 : ℕ) : ℝ) * logSum S
/-- 对支集受限的二元型取值统一量化。 原名 w439130.v447140.w093200。-/
def SupportedFamily (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, TailOrQuadratic n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → SupportedFormBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 固定次数和精度时，同时估计实逼近误差和有限多个素数处的因子。 原名 w439130.v447140.w589546。-/
def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)
/-- 对每个次数和倒数精度应用同一阈值函数。 原名 w439130.v447140.w066673。-/
def RidoutWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)
/-- 在高度门槛以上比较 c 与三元组根基的幂。 原名 w439130.v447140.w760579。-/
def RadicalExponent (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)
/-- 在倒数精度尺度上要求上面的根基界。 原名 w439130.v447140.w781762。-/
def RadicalForPrecision (C : ℕ → ℕ) : Prop := ∀ t : ℕ, RadicalExponent (1 / ((t : ℝ) + 1)) (C t)
/-- 三个一次因子的积是三次齐次式，并在互素点 (1,2) 取值 6。 原名 w439130.v447140.w610865。-/
theorem cubicAtOneTwo :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ evalPair (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [evalPair]
end Arithmetic.Roth
end
end

/- P.M35311 → P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomialCondition
   直接导入 P.M65598。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 将幂次判据与二阶平方根判据合并。 原名 w439130.v447140.w975574。-/
def PowerOrQuadratic (n d : ℕ) (κ : ℝ) : Prop := IsRothExponentAdmissible n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)
/-- 以抽象指数条件为参数量化截断下界。 原名 w439130.v447140.w999191。-/
def TruncatedFor (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → TruncatedFormBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 以抽象指数条件为参数量化集合外下界。 原名 w439130.v447140.w001968。-/
def OutsideFor (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → OutsideFormBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F
/-- 对每个允许指数控制素因子支集受限的坐标高度。 原名 w439130.v447140.w209558。-/
def SupportedFor (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → SupportedFormBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F
end Arithmetic.Roth
end
end
