import Mathlib
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadManyFold.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 列出高度和根基估计所需的条件。利用局部覆盖控制对数朗斯基行列式。通过超滤子极限构造局部标架。 -/

/- P.M24050 -/
section
namespace AbcStatement
open NumberField Real Module
/-- 限制 ht x 的上界。 -/ def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C
/-- 要求存在 C 使 SharpInequalityAt d ε C。 -/ def SharpInequalityAtCond : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt d ε C
/-- 要求存在 C 使 Computable₂ C。 -/ def ComputableSharpInequalityAtCond : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (C d n)
end AbcStatement
end

/- P.M66801 -/
section
namespace AbcStatement
/-- 规定 SharpInequalityAt 的适用条件。 -/ def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)
end AbcStatement
end

/- P.M81064 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Module
open scoped Pointwise Classical
/-- 固定次数与指数损失后，规定三集合的渐近和积界。 -/ def SumProduct : Prop := ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ N₀ : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    (#A) ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-η) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-η) < #(A * C)
/-- 取所有 h 元组的坐标和组成和集，允许重复取值。 -/ def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i
/-- 取所有 h 元组的坐标积组成积集，允许重复取值。 -/ def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i
/-- 指定依赖于 h、次数及指数损失的正常数，规定多重和积界。 -/ def NumFieldFinrankCond_258 : Prop := ∀ (h d : ℕ) (ε : ℝ), 2 ≤ h → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ)
end Corollaries.SumProduct
end
end

/- P.M90735 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Module AbcStatement
open scoped Pointwise Classical
/-- 给定依赖次数 d 和精度 n 的门槛，要求和集或积集有严格增长。 -/ def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    (#A) ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)
/-- 以 h 重和与 h 重积基数的较大者控制集合大小的指定实数次幂。 -/ def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)
/-- 三集合门槛的塔高为九，初值为十亿乘以精度参数的平方再加 d。 -/ def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)
/-- 多重和积的系数也取九层塔，初值中引入 h 的四次方。 -/ def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M62125 -/
section
noncomputable section
namespace Arithmetic.Superelliptic
open NumberField IsDedekindDomain Module Polynomial AbcStatement
section
variable {F : Type} [Field F] [NumberField F]
/-- 取值为 ∑ i ∈ f.support, ht (f.coeff i)。 -/ def l1Aux (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)
variable (F) in
/-- 取值为 Real.log |(discr F : ℝ)| / finrank ℚ F。 -/ def logDiscr_14 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F
/-- 规定 v.valuation F (b i) = 1。 -/ def ValH {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1
/-- 用绝对范数定义 heightOneSpectrumVal_4。 -/ def heightOneSpectrumVal_4 {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ ValH b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
/-- 规定 v.valuation F 6 = 1 等条件。 -/ def ValCondValCond_13 {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, ValH b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end
/-- 规定 N = 2 等条件。 -/ def Hyperbolic (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m
/-- 限制 ht x 的上界。 -/ def HyperbolicNumFieldCond (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * logDiscr_14 F + 200 * m ^ 2 * (l1Aux f + 1) + C
/-- 要求存在 C 使 HyperbolicNumFieldCond m d C。 -/ def LeadInlCarrier : Prop := ∀ m d, ∃ C, HyperbolicNumFieldCond m d C
/-- 要求存在 C 使 Computable₂ C。 -/ def ComputableCond_146 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, HyperbolicNumFieldCond m d (C m d)
/-- 规定 0 ≤ ε 等条件。 -/ def SharpInequalityAtCond_3 (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, SharpInequalityAt d ε C
/-- 限制 (1 - 3 * ε) * ht x 的上界。 -/ def NumFieldInjectiveCond_29 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → ValCondValCond_13 b 2 α x → SharpInequalityAtCond_3 (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (heightOneSpectrumVal_4 b + logDiscr_14 F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10
/-- 限制 (2 - ε) * ht x 的上界。 -/ def NumFieldInjectiveCond_27 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → ValCondValCond_13 b 3 α x → SharpInequalityAtCond_3 (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (heightOneSpectrumVal_4 b + logDiscr_14 F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30
/-- 限制 (1 - 3 * (1 + ε) / n) * ht x 的上界。 -/ def NumFieldInjectiveCond_21 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → ValCondValCond_13 b n α x →
    SharpInequalityAtCond_3 (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (heightOneSpectrumVal_4 b + logDiscr_14 F + 1) + C + 3 * ∑ i, ht (α i) + 10
/-- 规定条件 HyperbolicNumFieldCond m d (17 * C)。 -/ def FactorialCond_25 : Prop := ∀ (m d : ℕ) (C : ℝ), SharpInequalityAtCond_3 (54 * m.factorial * d) (1 / 67) C → HyperbolicNumFieldCond m d (17 * C)
/-- 规定所列各项结构映射条件。 -/ def NumMap : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n
/-- 要求存在满足所列约束的 δ。 -/ def NumFieldHeightOneSpectrum_110 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))
/-- 限制 logDiscr_14 L 的上界。 -/ def NumFieldHeightOneSpectrum_27 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    logDiscr_14 L ≤ logDiscr_14 F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L
/-- 规定所列情形至少成立一种。 -/ def NumFieldAlgebraMapCond_9 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, ValH b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    heightOneSpectrumVal_4 (algebraMap F L ∘ b) + logDiscr_14 L ≤ heightOneSpectrumVal_4 b + logDiscr_14 F + Real.log n
/-- 规定条件 NumFieldAlgebraMapCond_9。 -/ def ArithSuperellipticCond_7 : Prop := NumFieldHeightOneSpectrum_110 → NumFieldHeightOneSpectrum_27 → NumFieldAlgebraMapCond_9
/-- 规定所列各项判别式条件。 -/ def NumFieldValCond_6 : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, ValH b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      heightOneSpectrumVal_4 (algebraMap F L ∘ b) + logDiscr_14 L ≤ heightOneSpectrumVal_4 b + logDiscr_14 F + k * Real.log n
/-- 规定条件 NumFieldValCond_6。 -/ def ArithSuperellipticCond_6 : Prop := NumFieldAlgebraMapCond_9 → NumFieldValCond_6
/-- 规定 ValCondValCond_13 的适用条件。 -/ def NumFieldAlgebraMapCond_10 : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), ValCondValCond_13 b n α x →
    ValCondValCond_13 (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)
/-- 规定所列情形至少成立一种。 -/ def DisjointSubgroupEquivCond {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)
/-- 限制 logarithmicRadical u 的上界。 -/ def NumFieldValCond_7 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, ValH b v → DisjointSubgroupEquivCond (v.valuation F) k u) →
    logarithmicRadical u ≤ heightOneSpectrumVal_4 b + (3 * ht u + Real.log 2) / k
/-- 规定 DisjointSubgroupEquivCond 的适用条件。 -/ def ValWithZeroCond_4 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    DisjointSubgroupEquivCond v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))
/-- 规定 DisjointSubgroupEquivCond 的适用条件。 -/ def ValWithZeroCond_5 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    DisjointSubgroupEquivCond v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))
/-- 规定条件 NumFieldInjectiveCond_29。 -/ def ArithSuperellipticCond_5 : Prop := NumMap → NumFieldValCond_6 → NumFieldAlgebraMapCond_10 → NumFieldValCond_7 → ValWithZeroCond_4 → NumFieldInjectiveCond_29
/-- 规定条件 NumFieldInjectiveCond_27。 -/ def ArithSuperellipticCond_3 : Prop := NumMap → NumFieldValCond_6 → NumFieldAlgebraMapCond_10 → NumFieldValCond_7 → ValWithZeroCond_5 → NumFieldInjectiveCond_27
/-- 规定条件 NumFieldInjectiveCond_21。 -/ def ArithSuperellipticCond_2 : Prop := NumMap → NumFieldValCond_7 → NumFieldInjectiveCond_21
/-- 限制 logDiscr_14 L 的上界。 -/ def NumFieldAevalCond_3 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    logDiscr_14 L ≤ logDiscr_14 F + f.natDegree * (l1Aux f + 2)
/-- 规定条件 NumFieldAevalCond_3。 -/ def ArithSuperellipticCond_4 : Prop := NumMap → NumFieldHeightOneSpectrum_110 → NumFieldHeightOneSpectrum_27 → NumFieldAevalCond_3
/-- 要求存在 L 等，使所列约束同时成立。 -/ def LevelRed : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ l1Aux f + 1) ∧ logDiscr_14 L ≤ logDiscr_14 F + f.natDegree ^ 2 * (l1Aux f + 2)
/-- 规定条件 LevelRed。 -/ def ArithSuperellipticCond : Prop := NumMap → NumFieldAevalCond_3 → LevelRed
/-- 规定 0 ≤ heightOneSpectrumVal_4 b 等条件。 -/ def NumFieldCond_56 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ heightOneSpectrumVal_4 b ∧ heightOneSpectrumVal_4 b ≤ 2 * ∑ i, ht (b i)
/-- 规定条件 FactorialCond_25。 -/ def FactorialCondComputable : Prop := NumMap → LevelRed → NumFieldCond_56 → NumFieldInjectiveCond_29 → NumFieldInjectiveCond_27 → NumFieldInjectiveCond_21 → FactorialCond_25
/-- 规定关于 subringWittVector 的条件。 -/ def subringWittVector : Prop := FactorialCond_25 → (SharpInequalityAtCond → LeadInlCarrier) ∧ (ComputableSharpInequalityAtCond → ComputableCond_146)
end Arithmetic.Superelliptic
end
end

/- P.M73732 -/
section
noncomputable section
namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
open NumberField IsDedekindDomain Real Module
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
/-- 取值为 -WithZero.log (v.valuation F x)。 -/ def vAdd (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)
/-- 取值为 log (Ideal.absNorm v.asIdeal)。 -/ def logNorm (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)
/-- 用赋值定义 maxVal_2。 -/ def maxVal_2 (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (vAdd v x : ℝ) - b * max 0 (vAdd v (x - 1) : ℝ) - c * max 0 (-(vAdd v x) : ℝ))
/-- 用素位定义 heightOneSpectrumMaxVal。 -/ def heightOneSpectrumMaxVal (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), maxVal_2 a b c v x * logNorm v) / finrank ℚ F
/-- 规定 v.valuation F W.a₁ ≤ 1 等条件。 -/ def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1
/-- 要求存在 C 使 IntegralAt v (C • W)。 -/ def MvPolySubtypeCond (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧ v.valuation F (C • W).Δ = 1
/-- 要求存在 C 使 IntegralAt v (C • W)。 -/ def WeierstrassCurveVariableChange_8 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1
/-- 区分条件成立与否，分段定义 condExp。 -/ def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if MvPolySubtypeCond v W then 0 else if WeierstrassCurveVariableChange_8 v W then 1 else 2
/-- 用素位定义 heightOneSpectrumVal_4。 -/ def heightOneSpectrumVal_4 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if MvPolySubtypeCond v W then 0 else 1) * logNorm v) / finrank ℚ F
/-- 用素位定义 heightOneSpectrumCondExp_2。 -/ def heightOneSpectrumCondExp_2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * logNorm v) / finrank ℚ F
/-- 由 sInf 构造 sInfWeierstrassCurve。 -/ def sInfWeierstrassCurve (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧
    vAdd v (C • W).Δ = n}
/-- 用素位定义 heightOneSpectrumNormFinrank。 -/ def heightOneSpectrumNormFinrank (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (sInfWeierstrassCurve v W : ℝ) * logNorm v) / finrank ℚ F
end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
end
end

/- P.M55949 -/
section
noncomputable section
namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
open NumberField Real Module AbcStatement
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_184 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (heightOneSpectrumMaxVal a b c x + log |(discr F : ℝ)| / d) + C
/-- 要求存在满足条件的实数 A。 -/ def NumFieldFinrankCond_180 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * heightOneSpectrumMaxVal a b c x + A * (1 + log |(discr F : ℝ)|)
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_219 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (heightOneSpectrumVal_4 W + log |(discr F : ℝ)| / d) + C
/-- 要求存在满足条件的实数 A。 -/ def NumFieldFinrankCond_270 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * heightOneSpectrumVal_4 W + A * (1 + log |(discr F : ℝ)|)
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_372 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => sInfWeierstrassCurve v W).Finite ∧
        heightOneSpectrumNormFinrank W ≤ (6 + ε) * (heightOneSpectrumCondExp_2 W + log |(discr F : ℝ)| / d) + C
/-- 要求存在满足条件的实数 A。 -/ def NumFieldFinrankCond_344 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => sInfWeierstrassCurve v W).Finite ∧
        heightOneSpectrumNormFinrank W ≤ (6 + ε) * heightOneSpectrumCondExp_2 W + A * (1 + log |(discr F : ℝ)|)
end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
end
end

/- P.M91011 -/
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyIsHomogCond_15 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
/-- 要求存在 G 使 ¬ F ∣ G。 -/ def NumFieldMvPolyCond_32 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0
/-- 汇集 K、M 等数据。 -/ structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType91011 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection91011Aux1Part0 : projectionType91011 @Pair.field := @Pair.field
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection91011Aux1Part1 : projectionType91011 @Pair.charZero := @Pair.charZero
namespace Pair
variable (P : Pair)
/-- 用商定义 chartA。 -/ def chartA (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)
/-- 要求存在 s 使 s ∉ q.asIdeal。 -/ def ChartAsIdealCond (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b)) (y : P.K) : Prop :=
  ∃ s : P.chartA b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chartA b
/-- 规定 u ≠ 0 等条件。 -/ def AevalCond_8 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.ChartAsIdealCond b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.ChartAsIdealCond b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)
/-- 用行列式定义 matrixDet。 -/ noncomputable def matrixDet (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.evalEqPoly j (u i) / u i).det
/-- 要求存在 t 等，使所列约束同时成立。 -/ def AevalCondMatrixDetCond (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.ChartAsIdealCond b q (c a)) ∧ (∀ a e i, P.AevalCond_8 b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.matrixDet (u a e)
/-- 用绝对范数定义 heightOneSpectrumVal。 -/ noncomputable def heightOneSpectrumVal {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
/-- 汇集 A、fg 等数据。 -/ structure SubalgebraPairData {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  singleMemAntidiagonalTupleMem : ∀ i, P.x i ∈ A
  fMembership_4 : ∀ i, f i ∈ A
/-- 估计对数高度的上界。 -/ def NumFieldFinrankCond_43 (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.SubalgebraPairData f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.fMembership_4 i⟩) / d ≤ m * P.heightOneSpectrumVal (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair
/-- 要求存在 U 等，使所列约束同时成立。 -/ def PairCond_2 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SubalgebraPairData f) (C : ℝ), P.NumFieldFinrankCond_43 m k U d ε fun L => C * (1 + L)
/-- 要求存在满足所列约束的 U。 -/ def PairCond_4 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ ε > 0, ∃ U : P.SubalgebraPairData f, ∀ d, ∃ C : ℝ, P.NumFieldFinrankCond_43 m k U d ε fun L => C * (1 + L)
/-- 要求存在 U 等，使所列约束同时成立。 -/ def PairCond_3 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SubalgebraPairData f) (C : ℝ), P.NumFieldFinrankCond_43 m k U d ε fun L => m * (L / d) + C
/-- 要求存在满足所列约束的 U。 -/ def IsCMCondCurvesCond : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.AevalCondMatrixDetCond m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.SubalgebraPairData f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.heightOneSpectrumVal fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩
end AbcStatement
end

/- P.M06465 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves
open NumberField Height IsDedekindDomain Real Module Polynomial Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
/-- 规定 2 ≤ N 等条件。 -/ def Hyperbolic (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)
/-- 规定给定的整除关系。 -/ def HyperbolicCond_2 (N s : ℕ) : Prop := if N ∣ s then Hyperbolic N (s - 1) else Hyperbolic N s
/-- 取值为 {p | p.2 ^ N = f.eval p.1}。 -/ def evalAux_18 {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}
/-- 要求存在满足条件的自然数 B。 -/ def HyperbolicCondNumField : Prop :=
  ∀ N s d : ℕ, HyperbolicCond_2 N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (evalAux_18 N f).encard ≤ B
section Roots
variable {L : Type} [Field L] {k : ℕ}
/-- 取值为 Fin.cons 0 ρ。 -/ def aevalEq_13 (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ
/-- 规定 ρ 0 = 1 等条件。 -/ def InjectiveAevalEqCond (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (aevalEq_13 ρ)
/-- 取值为 ∏ a, (x - aevalEq_13 ρ a)。 -/ def aevalEq_39 (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - aevalEq_13 ρ a)
/-- 用有限积定义 aevalEqUniv。 -/ def aevalEqUniv (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - aevalEq_13 ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - aevalEq_13 ρ p.1)⁻¹ - (x - aevalEq_13 ρ p.2)⁻¹)
variable [NumberField L]
/-- 用对数高度定义 logHeightAevalEq。 -/ def logHeightAevalEq (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - aevalEq_13 ρ a)⁻¹
/-- 取值为 ∑ j, logHeight₁ (ρ j)。 -/ def logHeightAux_4 (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)
/-- 用多项式取值定义 heightOneSpectrum_7。 -/ def heightOneSpectrum_7 (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ vAdd v (aevalEq_13 ρ a - aevalEq_13 ρ b) ≠ 0}
/-- 用多项式取值定义 heightOneSpectrum_9。 -/ def heightOneSpectrum_9 (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, vAdd v (x - aevalEq_13 ρ a) ≠ 0}
/-- 取值为 ∑ᶠ v ∈ S, logNorm v。 -/ def normFinrank_2 (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, logNorm v
end Roots
/-- 规定 X.card ≤ B。 -/ def NumFieldFinrankCond_101 (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, InjectiveAevalEqCond ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, aevalEq_39 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * aevalEq_39 ρ x) →
      X.card ≤ B
/-- 要求存在 B 使 NumFieldFinrankCond_101 N k e B。 -/ def ArH (N k e : ℕ) : Prop := ∃ B : ℕ, NumFieldFinrankCond_101 N k e B
/-- 要求存在满足条件的自然数 B。 -/ def NumFieldFinrankCond_17 (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, InjectiveAevalEqCond ρ →
    ∀ (x₀ : L) (Y : Finset L), aevalEq_39 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, aevalEq_39 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * aevalEq_39 ρ x₀ = aevalEq_39 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + logHeightAux_4 ρ + e)) →
      Y.card ≤ B
end Arithmetic.SuperellipticCurves
end
end

/- P.M66442 -/
section
universe u
namespace Arithmetic.V.SchemeSetting
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module MvPolynomial
/-- 规定所列各项张成空间条件。 -/ def IsRegularParameterSystem (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R
/-- 规定 IsRegularLocalRing (Y.presheaf.stalk y) 等条件。 -/ def IsStrictNormalCrossingsDivisor {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularParameterSystem (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}
/-- 规定 y 属于右端集合。 -/ def RegAt {X : Scheme.{u}} [IsIntegral X] (x : X) (y : X.functionField) : Prop :=
  y ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)
/-- 汇集 X、toBase 等数据。 -/ structure SchemeToBaseSpecToBaseData (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
  M : ℕ
  coord : Fin (M + 1) → X.functionField
  coordNeZero : ∀ i, coord i ≠ 0
  chartA : Fin (M + 1) → X.affineOpens
  chartIffMvPoly : ∀ b x, x ∈ (chartA b).1 ↔ ∀ i, RegAt x (coord i / coord b)
  hChartMembership : ∀ x, ∃ b, x ∈ (chartA b).1
  hChartIff : ∀ b y, (∀ x ∈ (chartA b).1, RegAt x y) ↔
    y ∈ Algebra.adjoin k (Set.range fun i => coord i / coord b)
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType66442 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection66442Aux1Part0 : projectionType66442 @SchemeToBaseSpecToBaseData.isIntegral := @SchemeToBaseSpecToBaseData.isIntegral
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection66442Aux1Part1 : projectionType66442 @SchemeToBaseSpecToBaseData.isProper := @SchemeToBaseSpecToBaseData.isProper
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection66442Aux1Part2 : projectionType66442 @SchemeToBaseSpecToBaseData.smooth := @SchemeToBaseSpecToBaseData.smooth
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection66442Aux1Part3 : projectionType66442 @SchemeToBaseSpecToBaseData.algebra := @SchemeToBaseSpecToBaseData.algebra
namespace SchemeToBaseSpecToBaseData
variable {k : Type} [Field k] (V : SchemeToBaseSpecToBaseData k)
/-- 取值为 V.X.functionField。 -/ abbrev K : Type := V.X.functionField
/-- 用ΓSpecIso 定义 const。 -/ noncomputable def const : k →+* Γ(V.X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom
/-- 汇集 pt、iso 等数据。 -/ structure PtA (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  iso : V.X.residueField pt ≃+* F
  toBaseAux : ∀ c : k,
    iso ((V.X.residue pt).hom (V.X.presheaf.germ ⊤ pt trivial (V.const c))) = algebraMap k F c
variable {V}
/-- 要求存在 w 等，使所列约束同时成立。 -/ def PresheafStalkCond {F : Type} [Field F] [Algebra k F] (P : V.PtA F) {ι E : Type}
    [AddCommGroup E] [Module V.K E] (v : ι → E) (z : ι → F) : Prop :=
  ∃ (w : E) (a : ι → V.X.presheaf.stalk P.pt), w ≠ 0 ∧
    (∀ i, v i = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w) ∧ (∃ i, IsUnit (a i)) ∧
      ∀ i, z i = P.iso ((V.X.residue P.pt).hom (a i))
variable (V)
/-- 要求存在 T 等，使所列约束同时成立。 -/ def PresheafStalkCond_2 (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.X.presheaf.stalk x) (a : Fin T → Fin V.dim → V.X.presheaf.stalk x),
    ω = ∑ τ, algebraMap _ V.K (c τ) • exteriorPower.ιMulti V.K V.dim
      (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (a τ i)))
/-- 要求存在 b 使 x ∈ (V.chartA b).1。 -/ def ChartAffineOpensCond (D : V.X.IdealSheafData) (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∀ x : V.X, ∃ b, x ∈ (V.chartA b).1 ∧ ∃ (U : V.X.affineOpens) (hx : x ∈ U.1) (h : Γ(V.X, U.1)),
    D.ideal U = Ideal.span {h} ∧
    V.PresheafStalkCond_2 x
      ((algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) * (V.coord 0 / V.coord b) ^ a) • ω)
/-- 规定所列各项结构映射条件。 -/ def AevalEqMatrixDependent [NumberField k] (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : Prop :=
  (∃ e, g.IsHomogeneous e) ∧ ∀ x ∈ D.support, ∀ b, x ∈ (V.chartA b).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))
/-- 要求存在 b 使 y b ≠ 0。 -/ def ValAevalCond_2 [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (y : Fin (V.M + 1) → F) (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ g, V.AevalEqMatrixDependent D g → ∃ b, y b ≠ 0 ∧ (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
    w.valuation F (aeval (fun i => y i / y b) (g.map (algebraMap (𝓞 k) k))) < 1
/-- 用绝对范数定义 heightOneSpectrumLog。 -/ noncomputable def heightOneSpectrumLog [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F) : ℝ :=
  (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : V.ValAevalCond_2 D y w),
    Real.log (Ideal.absNorm w.asIdeal)) / finrank k F
end SchemeToBaseSpecToBaseData
end Arithmetic.V.SchemeSetting
end

/- P.M60675 -/
section
namespace Arithmetic.V.SchemeSetting
open AlgebraicGeometry NumberField Module MvPolynomial
/-- 用结构映射定义 isLtAlgebraMap。 -/ def isLtAlgebraMap {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)
/-- 给出 E 的计算公式。 -/ def ExteriorPowerMultiCond {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => evalEqPoly j (v i)).det
namespace SchemeToBaseSpecToBaseData
variable {k : Type} [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
/-- 将 injective 作为可推断的实例。 -/ instance instCharZeroAdjoinRoot : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective
/-- 用结构映射定义 isHomogEqEval_2。 -/ noncomputable def isHomogEqEval_2 (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  isLtAlgebraMap V.M θ fun i => V.coord i / V.coord 0
/-- 证明 V.isHomogEqEval_2 θ 0 = 1。 -/ theorem oneEq_339 (θ : 𝓞 k) : V.isHomogEqEval_2 θ 0 = 1 := by
  simp [isHomogEqEval_2, isLtAlgebraMap, div_self (V.coordNeZero 0)]
/-- 证明 V.isHomogEqEval_2 θ j 非零。 -/ theorem valueNeZero_170 (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.isHomogEqEval_2 θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.coordNeZero _) (V.coordNeZero 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))
/-- 要求存在满足所列约束的 c。 -/ def SupportChartCond (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.chartA ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.isHomogEqEval_2 θ i / V.isHomogEqEval_2 θ j) g
/-- 规定 u ≠ 0 等条件。 -/ def RegAtSupportCond (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ RegAt x u ∧ ∀ f : V.K, RegAt x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    RegAt x (f * u⁻¹)
/-- 汇集 θ、hValueNeZero_7 等数据。 -/ structure ModelMvPolyDualIsHomog (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  hValueNeZero_7 : θ ≠ 0
  hIntermediateFieldEqTop_2 : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  hIntermediateFieldEqTop_3 : IntermediateField.adjoin ℚ (Set.range (V.isHomogEqEval_2 θ)) = ⊤
  evalEqPoly : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  valuationIff_16 : ∀ j, V.SupportChartCond θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.SupportChartCond θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.isHomogEqEval_2 θ) (g j) ≠ 0
variable {V}
/-- 用积定义 abcStatementPair。 -/ noncomputable def ModelMvPolyDualIsHomog.abcStatementPair {D : V.X.IdealSheafData} (d : V.ModelMvPolyDualIsHomog D) : AbcStatement.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.isHomogEqEval_2 d.θ
  x_zero := V.oneEq_339 d.θ
  x_ne := V.valueNeZero_170 d.θ d.hValueNeZero_7
  adjoin_x := d.hIntermediateFieldEqTop_3
  n := V.dim
  evalEqPoly := d.evalEqPoly
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper
end SchemeToBaseSpecToBaseData
end Arithmetic.V.SchemeSetting
end

/- P.M43082 -/
section
namespace AbcStatement.Pair
open MvPolynomial
variable (P : Pair)
/-- 用多项式取值定义 localizationAwayMap。 -/ def localizationAwayMap (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))
/-- 证明 P.x i ∈ P.localizationAwayMap g。 -/ theorem subsetAdjoinMemInsertOfMemMem (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.localizationAwayMap g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
/-- 证明左端属于 P.localizationAwayMap g。 -/ theorem algebraMapMembership_7 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.localizationAwayMap g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)
/-- 证明条件 (P.localizationAwayMap g).FG。 -/ theorem insertAeval_2 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.localizationAwayMap g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [localizationAwayMap]
/-- 用多项式取值定义 insertAeval。 -/ def SubalgebraPairData.insertAeval {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.localizationAwayMap g) : P.SubalgebraPairData f where
  A := P.localizationAwayMap g
  fg := P.insertAeval_2 g
  singleMemAntidiagonalTupleMem := P.subsetAdjoinMemInsertOfMemMem g
  fMembership_4 := hf
end AbcStatement.Pair
end

/- P.M09773 -/
section
namespace Arithmetic.V.BddDegA
open AbcStatement NumberField Height MvPolynomial Module
/-- 限制 logHeight₁ α 的上界。 -/ def NumFieldPolyCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2
/-- 要求存在满足条件的实数 c。 -/ def MvPolyTotalDegreeCond_45 : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → MvPolynomial ι ℚ) (D : ℕ), (∀ j, (a j).totalDegree ≤ D) →
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (r : ι → F),
      logHeight (fun j => aeval r (a j)) ≤ D * logHeight (fun o : Option ι => o.elim 1 r) + c * finrank ℚ F
/-- 规定 logHeight y ≤ ∑ i, logHeight₁ (y i)。 -/ def NumFieldLogHeightCond_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)
/-- 规定 logHeight₁ (y i) ≤ logHeight y。 -/ def NumFieldLogHeightCond_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y
/-- 规定集合的有限性。 -/ def NumFieldLogHeightCond_25 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (B : ℝ),
    {y : Fin (n + 1) → F | y 0 = 1 ∧ logHeight y ≤ B}.Finite
/-- 要求存在 g 等，使所列约束同时成立。 -/ def PairIsAlgCond : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (hf : ∀ i, f i ∈ P.localizationAwayMap g) (c c' : ℝ), aeval P.x g ≠ 0 ∧ 0 < c ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : P.localizationAwayMap g →ₐ[ℚ] F),
        logHeight (fun i => φ ⟨P.x i, P.subsetAdjoinMemInsertOfMemMem g i⟩) ≤
          c * logHeight (fun i => φ ⟨f i, hf i⟩) + c' * finrank ℚ F
end Arithmetic.V.BddDegA
end

/- P.M73417 -/
section
namespace Arithmetic.SuperellipticCurves.ExplicitInequalities
open NumberField Height Real Module Polynomial Arithmetic.SuperellipticCurves
/-- 规定 (evalAux_18 N f).encard ≤ B N s d。 -/ def HyperbolicCondNumField_3 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, HyperbolicCond_2 N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (evalAux_18 N f).encard ≤ B N s d
/-- 规定条件 NumFieldFinrankCond_101 N k e (S N k e)。 -/ def HyperbolicCond_4 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, Hyperbolic N (k + 2) → NumFieldFinrankCond_101 N k e (S N k e)
/-- 规定 Y.card ≤ B。 -/ def PrimesSubCond_2 (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, InjectiveAevalEqCond ρ →
    ∀ (x₀ : L) (Y : Finset L), aevalEq_39 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, aevalEq_39 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * aevalEq_39 ρ x₀ = aevalEq_39 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + logHeightAux_4 ρ + e)) →
      Y.card ≤ B
/-- 规定条件 PrimesSubCond_2 N k e K (U N k e K)。 -/ def HyperbolicCond_3 (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, Hyperbolic N (k + 2) → PrimesSubCond_2 N k e K (U N k e K)
/-- 用阶乘定义 rangeFactorial_17。 -/ def rangeFactorial_17 (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s
/-- 用有限和定义 rangeAux_51。 -/ def rangeAux_51 (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))
end Arithmetic.SuperellipticCurves.ExplicitInequalities
end

/- P.M53298 -/
section
noncomputable section
namespace Arithmetic.V
open NumberField Height Module AbcStatement
/-- 用行列式定义 matrixDet_2。 -/ def matrixDet_2 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det
/-- 汇集 A、φ 等数据。 -/ structure PtA (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F
open Classical in
/-- 区分条件成立与否，分段定义 PtA.val。 -/ def PtA.val {K F : Type} [Field K] [Field F] (z : PtA K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0
open Classical in
/-- 用有限和定义 infinitePlaceMult。 -/ def infinitePlaceMult {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
/-- 汇集 K、κ 等数据。 -/ structure FieldCharZeroCharZeroContractionData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  contractionAux : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType53298 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection53298Aux1Part0 : projectionType53298 @FieldCharZeroCharZeroContractionData.field := @FieldCharZeroCharZeroContractionData.field
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection53298Aux1Part1 : projectionType53298 @FieldCharZeroCharZeroContractionData.charZero := @FieldCharZeroCharZeroContractionData.charZero
/-- 要求存在 J₀ 等，使所列约束同时成立。 -/ def ArithCond_64 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, NumFieldFinrankCond_11 d ι κ n s k J₀ Q
/-- 要求存在满足所列约束的 D。 -/ def DualCond_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 要求存在 ψ 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_11 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, matrixDet_2 evalEqPoly (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : PtA X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (matrixDet_2 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (matrixDet_2 evalEqPoly (u a)))) ≤ N * μ * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (matrixDet_2 evalEqPoly (u a)))) ≤ μ * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))))
/-- 要求存在 S 等，使所列约束同时成立。 -/ def MatFld (𝒟 : Set ℕ) : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : PtA X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0
/-- 要求存在满足条件的有限集 G。 -/ def PairNumFieldCond_2 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDet (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : PtA P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)
/-- 要求存在满足所列约束的 U。 -/ def PairCond_12 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ ε > 0, ∃ U : P.SubalgebraPairData f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.NumFieldFinrankCond_43 m k U d ε fun L => C * (1 + L)
/-- 规定条件 MatFld {d}。 -/ def UnivDualCondCond : Prop := ArithCond_64 → ∀ d, MatFld {d}
/-- 规定条件 MatFld Set.univ。 -/ def UnivDualCondCond_2 : Prop := ArithCond_64 → MatFld Set.univ
/-- 规定 PairNumFieldCond_2 的适用条件。 -/ def AbcRelativeFixedDegreeCond : Prop := DualCond_2 → CharZeroIntermediateFieldCond_11 → ∀ 𝒟, MatFld 𝒟 → PairNumFieldCond_2 𝒟 fun C L => C * (1 + L)
/-- 规定条件 PairCond_12 𝒟。 -/ def GermCond : Prop := ∀ 𝒟, (PairNumFieldCond_2 𝒟 fun C L => C * (1 + L)) → PairCond_12 𝒟
/-- 规定条件 PairCond_3。 -/ def UniformCond_4 : Prop := (∀ d, PairNumFieldCond_2 {d} fun C L => L + C) → PairCond_3
/-- 规定条件 IsCMCondCurvesCond。 -/ def UniformCond_15 : Prop := PairCond_2 → IsCMCondCurvesCond
/-- 规定条件 MvPolyIsHomogCond_15。 -/ def UniformCond_13 : Prop := PairCond_2 → MvPolyIsHomogCond_15
/-- 规定条件 NumFieldMvPolyCond_32。 -/ def MonotoneCondExplicitCond : Prop := IsCMCondCurvesCond → NumFieldMvPolyCond_32
/-- 规定关于 UniformCond 的条件。 -/ def UniformCond : Prop := (PairCond_2 → Uniform) ∧ (PairCond_3 → SharpInequalityAtCond)
/-- 证明条件 PairCond_2。 -/ theorem dualContraction_3 (maxAux_9 : ArithCond_64) (dual : DualCond_2) (contraction : CharZeroIntermediateFieldCond_11) (gate : UnivDualCondCond)
    (algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond) (valuationCondIff : GermCond) : PairCond_2 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := valuationCondIff _ (algebraicIndependentGtIdeal dual contraction _ (gate maxAux_9 d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩
/-- 证明条件 PairCond_4。 -/ theorem dualContraction_2 (maxAux_9 : ArithCond_64) (dual : DualCond_2) (contraction : CharZeroIntermediateFieldCond_11) (gate : UnivDualCondCond_2)
    (algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond) (valuationCondIff : GermCond) : PairCond_4 := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := valuationCondIff _ (algebraicIndependentGtIdeal dual contraction _ (gate maxAux_9)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩
end Arithmetic.V
end
end

/- P.M73202 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame
open Polynomial NumberField Height
section Defs
variable {F : Type} [Field F]
/-- 取值为 {p | p.1 ^ N = f.eval p.2}。 -/ def evalAux_24 (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.1 ^ N = f.eval p.2}
/-- 用幂定义 evalAux_16。 -/ def evalAux_16 (N : ℕ) (f : F[X]) : Set F := {t | f.eval t ≠ 0 ∧ ∃ y : F, y ^ N = f.eval t}
/-- 用多项式次数定义 taylorNextCoeff。 -/ def taylorNextCoeff (g : F[X]) : F[X] := taylor (-(g.nextCoeff / (g.natDegree : F))) g
/-- 用次数定义 natDegreeAux_3。 -/ def natDegreeAux_3 (g : F[X]) : Fin (g.natDegree - 1) → F :=
  fun i => (taylorNextCoeff g).coeff (g.natDegree - (i + 2)) ^ (g.natDegree.factorial / (i + 2))
/-- 用对数高度定义 logHeightNatDegree。 -/ def logHeightNatDegree [NumberField F] (g : F[X]) : ℝ := logHeight (natDegreeAux_3 g) / (g.natDegree.factorial : ℝ)
/-- 取值为 C (f.eval t)⁻¹ * (taylor t f).reverse。 -/ def evalTaylor_2 (f : F[X]) (t : F) : F[X] := C (f.eval t)⁻¹ * (taylor t f).reverse
/-- 取值为 logHeightNatDegree (evalTaylor_2 f t)。 -/ def evalTaylor [NumberField F] (f : F[X]) (t : F) : ℝ := logHeightNatDegree (evalTaylor_2 f t)
/-- 区分条件成立与否，分段定义 natDegreeDerivative_2。 -/ def natDegreeDerivative_2 (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i] f).eval t
  else if i = f.natDegree then t
  else if i = f.natDegree + 1 then t + 1
  else if i = f.natDegree + 2 then 1 + 1 / t
  else 1 + y
/-- 区分条件成立与否，分段定义 natDegreeDerivative。 -/ def natDegreeDerivative (N : ℕ) (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i + 1] f).eval t / (derivative^[i] f).eval t
  else if i = f.natDegree then 1 / t
  else if i = f.natDegree + 1 then 1 / (t + 1)
  else if i = f.natDegree + 2 then -1 / (t * (t + 1))
  else (derivative f).eval t / ((N : F) * y ^ (N - 1) * (1 + y))
/-- 用有限和定义 rangeCoeff_12。 -/ def rangeCoeff_12 (M : ℕ) (γ : Matrix (Fin 2) (Fin 2) F) (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (M + 1), C (f.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (M - i)
end Defs
/-- 规定所列各项次数条件。 -/ def IsSmoothIsSaturatedCond {F : Type} [Field F] [NumberField F] (N : ℕ) (f : F[X]) (w : FinitePlace F) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1
/-- 用商定义 val5。 -/ def val5 (N M : ℕ) : ℝ := 1 - (M : ℝ) / ((N : ℝ) * ((M : ℝ) - 2))
/-- 规定 PairNumFieldCond_2 的适用条件。 -/ def ArithCond_14 (𝒟 : Set ℕ) : Prop := Arithmetic.V.PairNumFieldCond_2 𝒟 fun C L => C * (1 + L)
end Arithmetic.SuperellipticCurves.Frame
end
end

/- P.M81247 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame
open Polynomial NumberField Height Module
/-- 要求存在满足条件的实数 A。 -/ def NumFieldMonicCond_3 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, logHeightNatDegree f ≤ η →
    evalTaylor f 0 ≤ η → evalTaylor f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + evalTaylor f t)
/-- 要求存在满足条件的实数 C。 -/ def NumFieldMonicCond_9 : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), natDegreeDerivative_2 f t y i ≠ 0) → (∀ i : Fin (a * N + 4), natDegreeDerivative N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, IsSmoothIsSaturatedCond N f w → w (natDegreeDerivative_2 f t y (q w)) = 1) ∧
        val5 N (a * N) * evalTaylor f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (natDegreeDerivative N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (natDegreeDerivative N f t y (q w))) + C * finrank ℚ F
/-- 要求存在满足条件的自然数 k。 -/ def NumFieldFinrankCond_375 (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, logHeightNatDegree f ≤ η → evalTaylor f 0 ≤ η →
      evalTaylor f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ evalAux_16 N f ∧ η ≤ evalTaylor f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < evalTaylor f t) → W.card ≤ k
/-- 规定条件 NumFieldFinrankCond_375 𝒟。 -/ def ArithCondCond_114 : Prop := NumFieldMonicCond_3 → NumFieldMonicCond_9 → ∀ 𝒟 : Set ℕ, ArithCond_14 𝒟 → NumFieldFinrankCond_375 𝒟
end Arithmetic.SuperellipticCurves.Frame
end
end

/- P.M09836 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.Ultralimits
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame
/-- 用对数高度定义 evalReflect。 -/ def evalReflect {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  logHeightNatDegree (C (f.eval t)⁻¹ * reflect M (taylor t f))
/-- 用上确界定义 natDegreeCoeff_2。 -/ def natDegreeCoeff_2 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((taylorNextCoeff g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))
/-- 要求存在 g 等，使所列约束同时成立。 -/ def NumFieldSeparableCond_5 : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ evalAux_16 N f → s₂ ∈ evalAux_16 N f → s₃ ∈ evalAux_16 N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          rangeCoeff_12 (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            logHeightNatDegree g = evalReflect (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (evalAux_16 N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ evalAux_16 N f, t ≠ s₁ →
                φ t ∈ evalAux_16 N g ∧ evalTaylor g (φ t) = evalReflect (a * N) f t
end Arithmetic.SuperellipticCurves.Frame.Ultralimits
end
end

/- P.M60333 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement NumberField Height Real Module MvPolynomial
/-- 用代入值定义 specEq_3。 -/ def specEq_3 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p
/-- 汇集 msLeVolume、algMapIff 等数据。 -/ structure UniformlyEncardCond (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  msLeVolume : ℕ
  algMapIff : ℕ
  chartA : Fin msLeVolume → Fin (P.M + 1)
  s : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chartA t = b, specEq_3 P b (r t * s t) = den
  c : Fin msLeVolume → Fin N → Fin algMapIff → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin msLeVolume → Fin algMapIff → Fin m → Fin P.n → P.K
  expand : ∀ t i, specEq_3 P (chartA t) (s t) * (f i / P.x (chartA t) ^ k) =
    ∑ a, specEq_3 P (chartA t) (c t i a) * ∏ l, P.matrixDet (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    specEq_3 P (chartA t) (s t * P.g j ^ n) * u t a l i = specEq_3 P (chartA t) p ∧
    specEq_3 P (chartA t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = specEq_3 P (chartA t) p'
/-- 取值为 log (Ideal.absNorm w.maximalIdeal.asIdeal)。 -/ def logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)
/-- 要求存在满足所列约束的 b。 -/ def AevalDegCond (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j
/-- 汇集 infinite、finite 等数据。 -/ structure NumFieldFinitePlaceValData {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (suppLeLog : FinitePlace F → Prop) (valuationSubringAux_10 : Fin m → InfinitePlace F → B)
    (finitePlace_19 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (valuationSubringAux_10 l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (finitePlace_19 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ suppLeLog w → ∀ l i, w (U (finitePlace_19 l w) i) = 1
/-- 规定 aeval y p = 0。 -/ def MvPolyIsHomogCond_37 (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0
/-- 规定非空性。 -/ def PairCond_6 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.AevalCondMatrixDetCond m k (f i)) → Nonempty (UniformlyEncardCond P m k f)
/-- 要求存在 n 等，使所列约束同时成立。 -/ def PairNumFieldCond_4 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → UniformlyEncardCond P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.matrixDet (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (valuationSubringAux_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
        NumFieldFinitePlaceValData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a)))
          (fun a i => z.val (u a i)) (AevalDegCond P fun b => z.val (P.x b)) valuationSubringAux_10 finitePlace_19
/-- 限制 logHeight y 的上界。 -/ def NumFieldFinitePlaceCond_3 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (suppLeLog : FinitePlace F → Prop)
  (valuationSubringAux_10 : Fin m → InfinitePlace F → B) (finitePlace_19 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | suppLeLog w}.Finite → NumFieldFinitePlaceValData k R y x J U suppLeLog valuationSubringAux_10 finitePlace_19 →
  logHeight y ≤ k * logHeight x + ∑ l, infinitePlaceMult J U (valuationSubringAux_10 l) (finitePlace_19 l) + m * (∑ᶠ (w) (_ : suppLeLog w), logNorm w) +
    (m + 2) * finrank ℚ F * log R
/-- 规定所列各项素位条件。 -/ def PairNumFieldCond : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.heightOneSpectrumVal y = (∑ᶠ (w) (_ : AevalDegCond P y w), logNorm w) / finrank ℚ F ∧ 0 ≤ P.heightOneSpectrumVal y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | AevalDegCond P y w}.Finite)
/-- 要求存在满足所列约束的 U。 -/ def ErrPairCond_2 : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), PairNumFieldCond_2 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.SubalgebraPairData f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.NumFieldFinrankCond_43 m k U d ε fun L => m * (err C L / d) + C'
/-- 规定条件 ErrPairCond_2。 -/ def PairCondCond_2 : Prop := PairCond_6 → PairNumFieldCond_4 → NumFieldFinitePlaceCond_3 → PairNumFieldCond → ErrPairCond_2
/-- 规定 GermCond ∧ UniformCond_4。 -/ def UniformCondCond_4 : Prop := PairNumFieldCond → ErrPairCond_2 → GermCond ∧ UniformCond_4
/-- 要求存在 P 等，使所列约束同时成立。 -/ def PairErrCond_2 : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.AevalCondMatrixDetCond 1 0 (f i)) ∧ ∀ U : P.SubalgebraPairData f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.NumFieldFinrankCond_43 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ logarithmicRadical x + err (log |(discr F : ℝ)|)
/-- 规定条件 UniformCond。 -/ def UniformCondCond_3 : Prop := PairErrCond_2 → UniformCond
/-- 要求存在 e 等，使所列约束同时成立。 -/ def PairSubalgebraCond_3 : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → MvPolyIsHomogCond_37 P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b
/-- 规定条件 Prime F。 -/ def NumFieldMvPolyCond_104 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F
/-- 汇集 ι、z 等数据。 -/ structure BinGauss {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aevalIffSumAlgEquiv : e 0 = 0
  inlEqValueNonpos_2 : ∀ b, P.x b = ι (γ b) * z (e b)
  gEqInl : ∀ i, ∃ b, e b = i
  algebraMapMembership : ∀ b c, ι c ∈ P.chartA b
  empty : ∀ j, P.g j = 1
  specIdentity : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.evalEqPoly j (z i.succ.castSucc) = if i = j then 1 else 0
/-- 要求存在 P 等，使所列约束同时成立。 -/ def NumFieldMvPolyCond_103 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (BinGauss P (rename (Fin.cast (congrArg (· + 2) h)) F))
/-- 规定 AevalCondMatrixDetCond 的适用条件。 -/ def NumFieldPairCond_13 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : BinGauss P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.AevalCondMatrixDetCond 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))
/-- 规定条件 MonotoneCondExplicitCond。 -/ def ArithCond_519 : Prop := PairSubalgebraCond_3 → NumFieldMvPolyCond_104 → NumFieldMvPolyCond_103 → NumFieldPairCond_13 → MonotoneCondExplicitCond
/-- 证明 GermCond ∧ UniformCond_4。 -/ theorem uniformCond_5 (cover : PairCond_6) (normLeEval : PairNumFieldCond_4) (sum : NumFieldFinitePlaceCond_3) (count : PairNumFieldCond)
    (fmA : PairCondCond_2) (sqrtBound_14 : UniformCondCond_4) : GermCond ∧ UniformCond_4 :=
  sqrtBound_14 count (fmA cover normLeEval sum count)
/-- 由 glue 推出 UniformCond。 -/ theorem uniformCond_2 (pair : PairErrCond_2) (glue : UniformCondCond_3) : UniformCond := glue pair
/-- 由 glue 推出 MonotoneCondExplicitCond。 -/ theorem gluePoints (points : PairSubalgebraCond_3) (prime : NumFieldMvPolyCond_104) (model : NumFieldMvPolyCond_103)
    (residue : NumFieldPairCond_13) (glue : ArithCond_519) : MonotoneCondExplicitCond := glue points prime model residue
end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M95559 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement MvPolynomial
/-- 给出 D (aeval w p) 的等价表达式。 -/ theorem mvPolyEq_9 {K : Type*} [Field K] [CharZero K] {s : ℕ} (D : Derivation ℚ K K) (w : Fin s → K)
    (p : MvPolynomial (Fin s) ℚ) : D (aeval w p) = ∑ i, aeval w (pderiv i p) * D (w i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
  have h : ∀ i, aeval w (pderiv i (p * X k)) = aeval w p * (if k = i then 1 else 0) + w k * aeval w (pderiv i p) := by
    intro i
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
  simp only [h, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
/-- 证明 (pderiv i p).totalDegree < p.totalDegree。 -/ theorem mvPolyLtTotalDegree {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℚ} {i : σ} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := ne_zero_iff.mp h
  have hpos : 0 < p.totalDegree := lt_of_lt_of_le (Nat.succ_pos _) (key m (mem_support_iff.mpr hm))
  exact (Finset.sup_lt_iff hpos).2 fun m hm => Nat.lt_of_succ_le (key m hm)
/-- 由外延性得 p = C (p.coeff 0)。 -/ theorem fEqAlgebraMap {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℚ} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! hc
      exact hm (Finsupp.ext fun j => by simp [hc j])
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    have : (pderiv i p).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at this
    exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
/-- 证明代数无关性。 -/ theorem algebraicIndependent_5 {K : Type*} [Field K] [CharZero K] {s : ℕ} (w : Fin s → K)
    (D : Fin s → Derivation ℚ K K) (hD : ∀ i j, D j (w i) = if i = j then 1 else 0) :
    AlgebraicIndependent ℚ w := by
  rw [algebraicIndependent_iff]
  have hd : ∀ j (p : MvPolynomial (Fin s) ℚ), aeval w (pderiv j p) = D j (aeval w p) := by
    intro j p
    rw [mvPolyEq_9]
    simp [hD]
  suffices ∀ d (p : MvPolynomial (Fin s) ℚ), p.totalDegree = d → aeval w p = 0 → p = 0 from
    fun p => this _ p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hpd hp
  have hderAux : ∀ j, pderiv j p = 0 := fun j => by
    by_contra hNeA
    exact hNeA (ih _ (hpd ▸ mvPolyLtTotalDegree hNeA) _ rfl (by rw [hd, hp, map_zero]))
  have hC := fEqAlgebraMap hderAux
  rw [hC, aeval_C] at hp
  rw [hC, (algebraMap ℚ K).injective (hp.trans (map_zero _).symm), C_0]
/-- 证明 pderiv l F 非零。 -/ theorem pderivNeZero_2 {K L σ : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype σ]
    [DecidableEq σ] {F : MvPolynomial σ K} {N : ℕ} (hF : F.IsHomogeneous N) (hN : 2 ≤ N)
    (hs : ∀ x : σ → L, (∀ i, aeval x (pderiv i F) = 0) → x = 0) (l : σ) : pderiv l F ≠ 0 := by
  intro h0
  have hcomm : ∀ i, pderiv l (pderiv i F) = 0 := by
    intro i
    ext m
    have : (pderiv l F).coeff (m + Finsupp.single i 1) = 0 := by simp [h0]
    rw [coeff_pderiv] at this
    have hc : (F.coeff (m + Finsupp.single i 1 + Finsupp.single l 1)) = 0 :=
      (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
    rw [coeff_pderiv, coeff_pderiv, add_right_comm, hc]
    simp
  have hNeA : ((N - 1 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega))
  have hx := hs (Pi.single l 1) fun i => by
    have he := congrArg (aeval (Pi.single l (1 : L))) (hF.pderiv (i := i)).sum_X_mul_pderiv
    rw [map_sum, map_nsmul] at he
    simp only [map_mul, aeval_X, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hcomm, map_zero] at he
    rw [nsmul_eq_mul] at he
    exact (mul_eq_zero.1 he.symm).resolve_left hNeA
  simpa using congrFun hx l
/-- 给出 eval₂ f (c • v) φ 的等价表达式。 -/ theorem evalEq_96 {R S σ : Type*} [CommSemiring R] [CommSemiring S] {φ : MvPolynomial σ R}
    {d : ℕ} (hφ : φ.IsHomogeneous d) (f : R →+* S) (c : S) (v : σ → S) :
    eval₂ f (c • v) φ = c ^ d * eval₂ f v φ := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegAux : (∑ i ∈ m.support, m i) = d := by
    have := hφ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegAux]
  ring
/-- 归纳得两侧 eval₂ 的值相同。 -/ theorem evalEq_341 {R K L σ τ : Type*} [CommSemiring R] [CommSemiring K] [CommSemiring L] (ρ : R →+* K)
    (ι : K →+* L) (z : τ → L) (γ : σ → K) (e : σ → τ) (p : MvPolynomial σ R) :
    eval₂ ι z (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p) = eval₂ (ι.comp ρ) (fun b => ι (γ b) * z (e b)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p k hp => simp [eval₂_mul, hp]
/-- 给出代入值的等价表达式。 -/ theorem evalEq_508 {R K σ τ : Type*} [CommSemiring R] [CommSemiring K] (ρ : R →+* K) (x : τ → K)
    (γ : σ → K) (e : σ → τ) (p : MvPolynomial σ R) :
    eval x (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p) = eval₂ ρ (fun b => γ b * x (e b)) p :=
  evalEq_341 ρ (RingHom.id K) x γ e p
/-- 证明关于积的条件。 -/ theorem evalGtIsHomog {R K σ τ : Type*} [CommSemiring R] [CommSemiring K] (ρ : R →+* K) (γ : σ → K)
    (e : σ → τ) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p).IsHomogeneous d := by
  have h1 : ∀ b, (C (γ b) * X (e b) : MvPolynomial τ K).IsHomogeneous 1 := fun b => by
    have := (isHomogeneous_C τ (γ b)).mul (isHomogeneous_X K (e b))
    rwa [zero_add] at this
  have := hp.eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) (fun r => isHomogeneous_C _ _) h1
  rwa [one_mul] at this
/-- 证明条件 ArithCond_519。 -/ theorem unfoldPoints : ArithCond_519 := by
  unfold ArithCond_519 MonotoneCondExplicitCond NumFieldMvPolyCond_32
  intro points prime model residue taylorExpansion K _ _ n N F hn hnN hF hsmImpl
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have hN2 : 2 ≤ N := by omega
  have hprime : Prime F := prime K (n' + 2) N F hn (by omega) hF hsmImpl
  have hlast : pderiv (Fin.last _) F ≠ 0 := pderivNeZero_2 hF hN2 hsmImpl _
  obtain ⟨P, h, ⟨W⟩⟩ := model K n' N F hN2 hF hprime hlast
  subst h
  have hEval4 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply F
  rw [hEval4] at W
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.specIdentity (N - 1) _ hF.pderiv).1 h0
    have hq0Aux : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hF.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero hq0Aux, hF.totalDegree hprime.ne_zero] at h1
    omega
  have hValueNonneg_24 : W.γ 0 = 1 := by
    have := W.inlEqValueNonpos_2 0
    rw [P.x_zero, W.aevalIffSumAlgEquiv, W.z_zero, mul_one] at this
    exact W.ι.injective (by rw [← this, map_one])
  have diffExp : ∀ i : Fin (P.n + 1), P.AevalCondMatrixDetCond 1 0
      (W.z (Fin.castSucc i) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) :=
    fun i => residue K P N F W (by omega) hF hsmImpl (Fin.castSucc i)
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n =>
      (W.z (Fin.castSucc i.succ) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) /
        (W.z (Fin.castSucc 0) / eval₂ W.ι W.z (pderiv (Fin.last _) F))) := by
    have : (fun i : Fin P.n =>
        (W.z (Fin.castSucc i.succ) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) /
          (W.z (Fin.castSucc 0) / eval₂ W.ι W.z (pderiv (Fin.last _) F))) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]
    exact algebraicIndependent_5 _ (fun j => P.evalEqPoly j) fun i j => W.dual i j
  obtain ⟨U, hU⟩ := taylorExpansion P 1 _ (by omega) diffExp hind K 0
  have htc : ∀ y : Fin (P.M + 1) → K, P.heightOneSpectrumVal y = 0 := by
    intro y
    obtain ⟨j, -⟩ := P.proper
    have hdegAux : P.deg j = 0 := by
      have h1 := P.homogeneous j
      rw [W.empty j] at h1
      exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
    unfold Pair.heightOneSpectrumVal
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro hvAux
    obtain ⟨b, hb⟩ := hvAux j
    rw [W.empty j, hdegAux, map_one, map_one, pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hno : ∀ φ : U.A →ₐ[ℚ] K, False := fun φ => by
    have := hU φ
    rw [htc] at this
    exact lt_irrefl _ this
  obtain ⟨e, G₀, hG₀, hEvalNeZero, hpts⟩ := points P U.A U.singleMemAntidiagonalTupleMem U.fg
  refine ⟨X 0 * eval₂ (C.comp (Int.castRingHom K)) (fun b => C (W.γ b) * X (W.e b)) G₀, ?_, ?_⟩
  · intro hdvd
    apply hEvalNeZero
    have hCoeffEqBy := (isHomogeneous_X K (0 : Fin (P.n + 2))).mul (evalGtIsHomog (Int.castRingHom K) W.γ W.e hG₀)
    have := (W.specIdentity _ _ hCoeffEqBy).2 hdvd
    rw [eval₂_mul, eval₂_X, W.z_zero, one_mul, evalEq_341] at this
    rwa [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom K) from Subsingleton.elim _ _,
      show P.x = fun b => W.ι (W.γ b) * W.z (W.e b) from funext W.inlEqValueNonpos_2]
  · intro x hx
    rw [eval_mul, eval_X, evalEq_508]
    by_cases hx0 : x 0 = 0
    · rw [hx0, zero_mul]
    set y : Fin (P.M + 1) → K := fun b => W.γ b * x (W.e b) / x 0 with hy
    have hxy : (fun b => W.γ b * x (W.e b)) = x 0 • y := by
      funext b
      simp only [hy, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hy0 : y 0 = 1 := by simp [hy, W.aevalIffSumAlgEquiv, hValueNonneg_24, hx0]
    have hdiscAux_2 : MvPolyIsHomogCond_37 P y := by
      intro d p hp hpx
      have hp' := evalGtIsHomog (algebraMap ℚ K) W.γ W.e hp
      have h1 : eval₂ W.ι W.z (eval₂ (C.comp (algebraMap ℚ K)) (fun b => C (W.γ b) * X (W.e b)) p) = 0 := by
        rw [evalEq_341, show W.ι.comp (algebraMap ℚ K) = algebraMap ℚ P.K from RingHom.ext_rat _ _,
          show (fun b => W.ι (W.γ b) * W.z (W.e b)) = P.x from funext fun b => (W.inlEqValueNonpos_2 b).symm, ← aeval_def, hpx]
      obtain ⟨q, hq⟩ := (W.specIdentity _ _ hp').1 h1
      have h2 := congrArg (eval x) hq
      rw [eval_mul, hx, zero_mul, evalEq_508, hxy, evalEq_96 hp] at h2
      rw [aeval_def]
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hx0)
    have hPowEqAeval : aeval y G₀ = 0 := by
      by_contra hNeA
      obtain ⟨φ, -⟩ := hpts K y hy0 hdiscAux_2 hNeA
      exact hno φ
    rw [hxy, evalEq_96 hG₀, ← algebraMap_int_eq, ← aeval_def, hPowEqAeval, mul_zero, mul_zero]
end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M41776 -/
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height Module AbcStatement MvPolynomial
/-- 汇集 B、u 等数据。 -/ structure Frames (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  valueNeZero_18 : ∀ β, P.matrixDet (u β) ≠ 0
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType41776 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection41776Aux1Part0 : projectionType41776 @Frames.fintype := @Frames.fintype
/-- 用对数高度定义 evalIff。 -/ def evalIff (P : Pair) {F : Type} [Field F] [NumberField F] (z : PtA P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F
/-- 规定所列各项多项式取值条件。 -/ def AevalElimCond_2 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0
/-- 排除指定的参数条件。 -/ def CharZeroAlgIndependent_2 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), AevalElimCond_2 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)
/-- 规定两组条件等价。 -/ def Dominates {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0
namespace Frames
variable {P : Pair} (𝒰 : Frames P)
/-- 用和定义 Index。 -/ abbrev Index : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B
/-- 用矩阵定义 gen。 -/ def gen : 𝒰.Index → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.matrixDet (𝒰.u β))
/-- 规定所列各项判别式条件。 -/ def LogDiscrCond (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : PtA P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * evalIff P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    infinitePlaceMult (fun β => z.val (P.matrixDet (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
/-- 要求存在满足条件的有限集 G。 -/ def NumFieldFinrankCond_151 (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.Index) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : PtA P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * evalIff P z) →
      AevalElimCond_2 I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.LogDiscrCond ε ρ z
/-- 规定 NumFieldFinrankCond_151 的适用条件。 -/ def IdealMvPolyCond_52 (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.Index) ℤ),
    CharZeroAlgIndependent_2 I h s → 𝒰.NumFieldFinrankCond_151 𝒟 ε I h
end Frames
/-- 要求存在 G 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_13 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))
/-- 规定 logHeight₁ (y i) ≤ logHeight y。 -/ def NumFieldLogHeightCond_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y
/-- 限制 infinitePlaceMult j u a b 的上界。 -/ def NumFieldInfinitePlaceCond_2 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), infinitePlaceMult j u a b ≤ ∑ β, logHeight₁ (j β)
/-- 要求存在 a' 等，使所列约束同时成立。 -/ def NumFieldAbsValCond_2 : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', infinitePlaceMult j u a b ≤ infinitePlaceMult j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))
/-- 要求存在 h 使 aeval v h ≠ 0。 -/ def CharZeroIntermediateFieldCond_20 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : PtA K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i
/-- 要求存在 h 使 aeval v h ≠ 0。 -/ def CharZeroIsAlgCond_4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)
/-- 排除 AlgebraicIndependent κ y。 -/ def AlgIndependentIsAlg : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y
/-- 要求存在 X 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_46 : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → Dominates I e →
    ∃ (X : FieldCharZeroCharZeroContractionData) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I
/-- 要求存在 G₀ 等，使所列约束同时成立。 -/ def PairFramesCond_2 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : FieldCharZeroCharZeroContractionData) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : PtA P.K F) (z : PtA X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * evalIff P z₀) → 𝒰.LogDiscrCond ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * evalIff P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0
/-- 要求存在满足所列约束的 h'。 -/ def PairFramesCond (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.IdealMvPolyCond_52 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.Index) ℤ), I.IsPrime → Dominates I 𝒰.gen → h ∉ I → CharZeroAlgIndependent_2 I h (s + 1) →
      ∃ h' ∉ I, 𝒰.NumFieldFinrankCond_151 𝒟 ε I h'
/-- 规定条件 𝒰.IdealMvPolyCond_52 𝒟 ε s。 -/ def PairFramesCond_3 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.IdealMvPolyCond_52 𝒟 ε s
/-- 规定条件 CharZeroIntermediateFieldCond_46。 -/ def DualCondCond_15 : Prop := DualCond_2 → CharZeroIntermediateFieldCond_46
/-- 规定条件 PairFramesCond_2 𝒟。 -/ def FramesCond_7 : Prop := CharZeroIntermediateFieldCond_13 → NumFieldLogHeightCond_5 → NumFieldAbsValCond_2 → CharZeroIntermediateFieldCond_11 →
  ∀ 𝒟, MatFld 𝒟 → PairFramesCond_2 𝒟
/-- 规定条件 PairFramesCond 𝒟。 -/ def FramesCond_5 : Prop := CharZeroIntermediateFieldCond_20 → CharZeroIsAlgCond_4 → AlgIndependentIsAlg → CharZeroIntermediateFieldCond_46 →
  ∀ 𝒟, PairFramesCond_2 𝒟 → PairFramesCond 𝒟
/-- 规定条件 PairFramesCond_3 𝒟。 -/ def FramesCond_4 : Prop := ∀ 𝒟, PairFramesCond 𝒟 → PairFramesCond_3 𝒟
/-- 规定 PairNumFieldCond_2 的适用条件。 -/ def FramesCond_6 : Prop := CharZeroIntermediateFieldCond_13 → NumFieldLogHeightCond_5 → NumFieldInfinitePlaceCond_2 →
  ∀ 𝒟, PairFramesCond_3 𝒟 → PairNumFieldCond_2 𝒟 fun C L => C * (1 + L)
/-- 证明条件 AbcRelativeFixedDegreeCond。 -/ theorem dualContraction (mvPolyDistinct : CharZeroIntermediateFieldCond_13) (coordinate : NumFieldLogHeightCond_5) (le : NumFieldInfinitePlaceCond_2)
    (compare : NumFieldAbsValCond_2) (point : CharZeroIntermediateFieldCond_20) (isAlgAdjoin : CharZeroIsAlgCond_4)
    (exchange : AlgIndependentIsAlg) (specIdentity : DualCondCond_15) (relation : FramesCond_7)
    (part : FramesCond_5) (all : FramesCond_4) (final : FramesCond_6) : AbcRelativeFixedDegreeCond :=
  fun dual contraction 𝒟 gate => final mvPolyDistinct coordinate le 𝒟 (all 𝒟
    (part point isAlgAdjoin exchange (specIdentity dual) 𝒟 (relation mvPolyDistinct coordinate compare contraction 𝒟 gate)))
end Arithmetic.V.CharZeroH
end
end

/- P.M64442 -/
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height
/-- 证明 Real.log t ≤ Real.log (max t 1)。 -/ private lemma logBound_565 {t : ℝ} (ht : 0 ≤ t) : Real.log t ≤ Real.log (max t 1) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_max_right _ _)
  · exact Real.log_le_log h (le_max_left _ _)
/-- 分类得集合的有限性。 -/ private lemma mulSupportGtMax_2 {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.mulSupport fun w : FinitePlace F => max (w x) 1).Finite := by
  by_cases hx : x = 0
  · refine Set.finite_empty.subset ?_
    intro w hw
    simp [hx] at hw
  · refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h, max_self]
/-- 分类得 ∑ᶠ x, f x ≤ ∑ᶠ x, g x。 -/ private lemma sumBound_75 {α : Type} {f g : α → ℝ} (hg : (Function.support g).Finite) (h0 : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ≤ g x) : ∑ᶠ x, f x ≤ ∑ᶠ x, g x := by
  by_cases hf : (Function.support f).Finite
  · exact finsum_le_finsum hf hg h
  · rw [finsum_of_infinite_support hf]
    exact finsum_nonneg h0
/-- 证明条件 NumFieldInfinitePlaceCond_2。 -/ theorem finitePlaceUniv : NumFieldInfinitePlaceCond_2 := by
  intro F B τ _ _ _ j u a b
  classical
  set S : Finset (FinitePlace F) := Finset.univ.biUnion fun β => (mulSupportGtMax_2 (j β)).toFinset with hS
  have hsupp : ∀ β, (Function.mulSupport fun w : FinitePlace F => max (w (j β)) 1) ⊆ S := by
    intro β w hw
    rw [hS, Finset.coe_biUnion]
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.Finite.coe_toFinset]
    exact ⟨β, hw⟩
  have hpos : ∀ t : ℝ, 0 ≤ Real.log (max t 1) := fun t => Real.log_nonneg (le_max_right _ _)
  have hRkE : ∀ β, logHeight₁ (j β) = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max (v (j β)) 1) +
      ∑ w ∈ S, Real.log (max (w (j β)) 1) := by
    intro β
    have h1 : logHeight₁ (j β) = Real.log (mulHeight₁ (j β)) := rfl
    rw [h1, NumberField.mulHeight₁_eq, finprod_eq_prod_of_mulSupport_subset _ (hsupp β),
      Real.log_mul (Finset.prod_pos fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _).ne'
        (Finset.prod_pos fun w _ => zero_lt_one.trans_le (le_max_right _ _)).ne',
      Real.log_prod (fun v _ => (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _).ne'),
      Real.log_prod (fun w _ => (zero_lt_one.trans_le (le_max_right _ _)).ne')]
    simp only [Real.log_pow]
  simp only [hRkE, Finset.sum_add_distrib]
  unfold infinitePlaceMult
  apply add_le_add
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (logBound_565 (v.1.nonneg _)).trans
      (Finset.single_le_sum (fun β _ => hpos (v (j β))) (Finset.mem_univ (a v)))
  · rw [Finset.sum_comm]
    have hsub : (Function.support fun w : FinitePlace F => ∑ β, Real.log (max (w (j β)) 1)) ⊆ S := by
      intro w hw
      by_contra hwS
      apply hw
      refine Finset.sum_eq_zero fun β _ => ?_
      have honeA : max (w (j β)) 1 = 1 := by
        by_contra hNeA
        exact hwS (hsupp β hNeA)
      rw [honeA, Real.log_one]
    refine le_trans ?_ (finsum_eq_sum_of_support_subset _ hsub).le
    refine sumBound_75 (α := FinitePlace F) (g := fun w => ∑ β, Real.log (max (w (j β)) 1))
      (S.finite_toSet.subset hsub) (fun w => Finset.sum_nonneg fun β _ => hpos (w (j β))) ?_
    intro w
    refine (sub_le_self _ ?_).trans ((logBound_565 (w.1.nonneg _)).trans
      (Finset.single_le_sum (fun β _ => hpos (w (j β))) (Finset.mem_univ (b w))))
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
end Arithmetic.V.CharZeroH
end
end

/- P.M08593 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc
open NumberField Module AbcStatement Filter Matrix
/-- 汇集 L、val 等数据。 -/ structure UltrafilterNumFieldFieldCharData (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType08593 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection08593Aux1Part0 : projectionType08593 @UltrafilterNumFieldFieldCharData.field := @UltrafilterNumFieldFieldCharData.field
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection08593Aux1Part1 : projectionType08593 @UltrafilterNumFieldFieldCharData.charZero := @UltrafilterNumFieldFieldCharData.charZero
/-- 规定 ht (𝔸.val i x) ≤ ε * J i。 -/ def UltrafilterNumFieldFieldCharData.CharZeroH {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : UltrafilterNumFieldFieldCharData U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i
/-- 由 elim 构造 elimPadicNorm。 -/ def elimPadicNorm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)
/-- 汇集 U、J 等数据。 -/ structure UFZero : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : UltrafilterNumFieldFieldCharData U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i
/-- 汇集 K、ι 等数据。 -/ structure FldZeroZero (𝒮 : UFZero) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.CharZeroH (ι x)
  gEqInl : ∀ y, 𝒮.𝔸.CharZeroH y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection08593Aux2Part0 : projectionType08593 @FldZeroZero.field := @FldZeroZero.field
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection08593Aux2Part1 : projectionType08593 @FldZeroZero.charZero := @FldZeroZero.charZero
namespace FldZeroZero
variable {𝒮 : UFZero} (X : FldZeroZero 𝒮)
/-- 规定所列各项和条件。 -/ def CharZero2 (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ
/-- 规定左端为 1。 -/ def CharZero4 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → elimPadicNorm w (𝒮.𝔸.val i (X.ι f)) = 1
/-- 用商定义 coeffEq_2。 -/ def coeffEq_2 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)
/-- 用上确界定义 matrixDet_6。 -/ def matrixDet_6 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZero4 i w (f k)},
    elimPadicNorm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)
/-- 用对数定义 intE。 -/ def intE {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.matrixDet_6 Φ m i w)) / 𝒮.J i) 𝒮.U
/-- 规定给定的指数函数界。 -/ def ElimExp {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.CharZero4 i w f →
    elimPadicNorm w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1
/-- 要求存在 e 使 e.det ≠ 0。 -/ def MatrixDetCond_6 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.ElimExp Φ (fun f => e *ᵥ X.coeffEq_2 v f) a μ
/-- 逐一检验参数所需的条件。 -/ def LinearIndependentCond {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v
/-- 规定 X.LinearIndependentCond v 等条件。 -/ def SubmodSpanCond_7 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.LinearIndependentCond v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)
/-- 用系数定义 intCoeff。 -/ def intCoeff {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.intE Φ (X.coeffEq_2 X.D) - X.intE Φ (X.coeffEq_2 v)
/-- 要求存在 b 等，使所列约束同时成立。 -/ def AlgIndependentCond {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end FldZeroZero
/-- 规定非空性。 -/ def UltrafilterNumFieldCond : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (UltrafilterNumFieldFieldCharData U J F)
/-- 规定符合约束的对象存在。 -/ def FieldRangeSubfieldCond : Prop := ∀ 𝒮 : UFZero, (∀ y : Finset 𝒮.𝔸.L, ∃ X : FldZeroZero 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.CharZeroH x} ∪ y)) ∧ ∀ X : FldZeroZero 𝒮, X.SubmodSpanCond_7 X.D
open Classical in
/-- 以 ε * 𝒮.J i 作为有限支撑和的上界。 -/ def PrimesLogCond_8 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, elimPadicNorm w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i
/-- 规定 X.intCoeff Φ v ≤ X.intCoeff Φ' v。 -/ def DerivationCond_6 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZero2 Φ → X.CharZero2 Φ' → Φ ⊆ Φ' → X.LinearIndependentCond v → X.intCoeff Φ v ≤ X.intCoeff Φ' v
/-- 规定条件 X.AlgIndependentCond v。 -/ def DerivationLamCond : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.CharZero2 Φ → X.SubmodSpanCond_7 v →
    (∀ Φ', X.CharZero2 Φ' → Φ ⊆ Φ' → X.MatrixDetCond_6 Φ' v (-lam)) → X.AlgIndependentCond v
/-- 规定 X.intCoeff Φ v ≤ 𝒮.η。 -/ def DerivationCond_2 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZero2 Φ → X.LinearIndependentCond v → X.AlgIndependentCond v → X.intCoeff Φ v ≤ 𝒮.η
/-- 规定条件 X.MatrixDetCond_6 Φ X.D (𝒮.η + ε)。 -/ def CharZeroCond_6 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K), X.CharZero2 Φ →
  ∀ ε > (0 : ℝ), X.MatrixDetCond_6 Φ X.D (𝒮.η + ε)
/-- 规定条件 PrimesLogCond_8。 -/ def DualCondCond_8 : Prop := DualCond_2 → MatFld {1} → PrimesLogCond_8
end Arithmetic.V.RationalAbc
end
end

end
