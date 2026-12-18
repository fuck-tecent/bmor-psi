import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution4
import Conjectures.Goldbach.AlreadSumProduct.EtaleCharts
import Conjectures.Goldbach.AlreadSumProduct.PlaceDeformations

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
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 研究绝对值与一阶形变。 -/

/- P.M72203 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial NumberField Arithmetic.submoduleMatrix.NumberFieldSide
/-- 用结构映射定义 val5。 -/ def val5 {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((arithmeticOne_3 (lmulCharpoly d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (arithmeticOne_3 (lmulCharpoly d x₀))))
/-- 规定所列各项系数条件。 -/ def PowerSeriesCoeffCond {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rangeCoeffSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0
/-- 用多元多项式定义 valuationEq_9。 -/ def valuationEq_9 {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f
/-- 要求存在满足所列约束的 η。 -/ def NumFieldCharZeroCond_3 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  PowerSeriesCoeffCond (lmulCharpoly d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    arithmeticOne_3 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (val5 x₀ u)
/-- 规定所列各项赋值条件。 -/ def NumFieldAbsValCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → PowerSeriesCoeffCond (lmulCharpoly d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (valuationEq_9 (lmulCharpoly d x₀) u f : F) ≤ 1) →
    w (val5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (val5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (lmulCharpoly d x₀) f ≠ 0 →
        padicNorm q (valuationEq_9 (lmulCharpoly d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f)) < 1) →
        w x₀ = 1 → w (val5 x₀ u) < 1
/-- 要求存在满足所列不等条件的 A。 -/ def NumFieldMatrixCond_8 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (val5 x₀ (v b))).det ≠ 0
/-- 要求存在 C' 使 C'.det = C.det。 -/ def MatrixPrimeCond_2 : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, IdealAbsNormCond q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧ IdealAbsNormCond q x ((C' * V) a₀) ∧
      ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)
/-- 规定 FinitePlaceInfinitePlaceCond 的适用条件。 -/ def NumFieldMatrixCond_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (lmulCharpoly d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (lmulCharpoly d x₀) f ∧
      ∀ b, V b l / x l = valuationEq_9 (lmulCharpoly d x₀) (v b) f) →
  FinitePlaceInfinitePlaceCond x V (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - factorialAux_3 d)
/-- 规定条件 NumFieldCharZeroCond_3。 -/ def ArithRelativeFormCond_4 : Prop := MvPolyFactorialCond → CharZeroIsAlgClosedCond_24 → NumFieldCharZeroCond_3
/-- 规定条件 NumFieldAbsValCond。 -/ def ArithRelativeFormCond_10 : Prop := MvPolyFactorialCond → NumFieldCharZeroCond_3 → CharZeroIsAlgClosedCond_19 → CharZeroIsAlgClosedCond_18 → NumFieldAbsValCond
/-- 规定条件 NumFieldMatrixCond_8。 -/ def ArithRelativeFormCond_9 : Prop := NumFieldCharZeroCond_3 → NumFieldMatrixCond_8
/-- 规定条件 NumFieldMatrixCond_9。 -/ def ArithRelativeFormCond_11 : Prop := NumFieldAbsValCond → NumFieldMatrixCond_8 → MatrixPrimeCond_2 → NumFieldMatrixCond_9
/-- 规定条件 SymbolBound。 -/ def ArithRelativeFormCond_8 : Prop := MvPolyFactorialCond → NumFieldMatrixCond_9 → SymbolBound
/-- 证明条件 SymbolBound。 -/ theorem rootsAux_3 (h₀ : PolyPowerSeriesCond) (h₁ : MvPolyFactorialCond) (h₂ : CharZeroIsAlgClosedCond_12) (h₃ : IsDomainAevalCond) (h₄ : ArithOneCond)
    (h₅ : ArithOneCond_2) (h₆ : ArithRelativeFormCond_4) (h₇ : ArithRelativeFormCond_10) (h₈ : ArithRelativeFormCond_9) (h₉ : MatrixPrimeCond_2)
    (h₁₀ : ArithRelativeFormCond_11) (h₁₁ : ArithRelativeFormCond_8) : SymbolBound :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have iooNeHasDerivAt := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ iooNeHasDerivAt roots.1 roots.2) (h₈ iooNeHasDerivAt) h₉)
end Arithmetic.One
end
end

/- P.M55297 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 用矩阵定义 matrixAux_164。 -/ def matrixAux_164 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (val5 x₀ (u a))
/-- 用赋值定义 valuationValEq。 -/ def valuationValEq {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ) (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (valIdL P (q : F) : ℝ) else 1
/-- 给出 val5 x₀ (c • u + u') 的等价表达式。 -/ def NumFieldValEq_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ) (u u' : Fin d → ℚ),
  val5 x₀ (c • u + u') = (c : F) * val5 x₀ u + val5 x₀ u'
/-- 给出 (matrixAux_164 x₀ ψ (C * v)).det 的等价表达式。 -/ def NumFieldCharZeroCond_10 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (matrixAux_164 x₀ ψ (C * v)).det = (C.det : L) * (matrixAux_164 x₀ ψ v).det
/-- 以 pMemIdeal w q N.det 作为有限和的上界。 -/ def NumFieldHeightOneSpectrum_25 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), Over w q → (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ pMemIdeal w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ pMemIdeal w q N.det
/-- 限制 ‖N.det‖ 的上界。 -/ def MatrixDetCond_10 : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'
/-- 规定所列各项素位条件。 -/ def NumFieldHeightOneSpectrum_86 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → Over w q → x₀ ≠ 0 → x₀ ≠ 1 → PowerSeriesCoeffCond (lmulCharpoly d x₀) u γ → val5 x₀ u ≠ 0 →
  let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (valuationEq_9 (lmulCharpoly d x₀) u f) ≤ 1) →
    maxAux_10 (pMemIdeal w q) (ψ x₀) - d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)) ≤
      pMemIdeal w q (ψ (val5 x₀ u)) ∧
    (d < q → maxAux_10 (pMemIdeal w q) (ψ x₀) ≤ pMemIdeal w q (ψ (val5 x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (lmulCharpoly d x₀) f ≠ 0 →
      padicNorm q (valuationEq_9 (lmulCharpoly d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f)) < 1) →
      w.valuation L (ψ x₀) = 1 → ∀ P : HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
        1 / (valIdL P (q : F) : ℝ) ≤ pMemIdeal w q (ψ (val5 x₀ u)))
/-- 规定 Module.finrank ℚ F = d 等条件。 -/ def FinrankLinearIndependentCond {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (lmulCharpoly d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (lmulCharpoly d x₀) f ∧
      ∀ b, V b l / x l = valuationEq_9 (lmulCharpoly d x₀) (v b) f
/-- 比较有限和与行列式。 -/ def NumFieldMatrixCond_2 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  FinrankLinearIndependentCond d s e x₀ v x V → Over w q → d < q → (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (matrixAux_164 x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, IdealAbsNormCond q x ((C * V) a)) →
    ∑ a', (maxAux_10 (pMemIdeal w q) (ψ a' x₀) - valuationValEq (P a') q x₀) ≤ pMemIdeal w q (matrixAux_164 x₀ ψ (C * v)).det
/-- 比较有限和与行列式。 -/ def NumFieldMatrixCond_54 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  FinrankLinearIndependentCond d s e x₀ v x V → Over w q → (matrixAux_164 x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, IdealAbsNormCond q x ((C * V) a)) →
    ∑ a', maxAux_10 (pMemIdeal w q) (ψ a' x₀) - s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
      pMemIdeal w q (matrixAux_164 x₀ ψ (C * v)).det
/-- 估计有限和的上界。 -/ def NumFieldMatrixCond_45 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L)) (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), FinrankLinearIndependentCond d s e x₀ v x V → (matrixAux_164 x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', maxAux_10 (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (matrixAux_164 x₀ ψ (C * v)).det‖
/-- 限制 AbcStatement.ht x - Real.log 2 的上界。 -/ def NumFieldIsGaloisCond_44 : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F) (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧ (w q).valuation L (1 - g (σ x)) = 1) →
    AbcStatement.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, maxAux_10 (pMemIdeal (w q) q) (g (σ x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, maxAux_10 (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)
/-- 要求存在 L 等，使所列约束同时成立。 -/ def NumFieldFinrankCond_150 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))
/-- 规定条件 NumFieldMatrixCond_9。 -/ def ArithVariantsCond_7 : Prop := NumFieldFinrankCond_150 → NumFieldMatrixCond_8 → NumFieldCharZeroCond_10 → NumFieldMatrixCond_2 → NumFieldMatrixCond_54 → NumFieldMatrixCond_45 → NumFieldIsGaloisCond_44 →
  NumFieldIsGaloisCond_13 → NumFieldIsGaloisCond_8 → NumFieldIsGaloisCond_15 → NumFieldMatrixCond_9
/-- 规定条件 NumFieldMatrixCond_2。 -/ def ArithVariantsCond_29 : Prop := MatrixPrimeCond_2 → NumFieldValEq_2 → NumFieldCharZeroCond_10 → NumFieldHeightOneSpectrum_86 → NumFieldHeightOneSpectrum_25 → NumFieldMatrixCond_2
/-- 规定条件 NumFieldMatrixCond_54。 -/ def ArithVariantsCond_24 : Prop := NumFieldValEq_2 → NumFieldCharZeroCond_10 → NumFieldHeightOneSpectrum_86 → NumFieldHeightOneSpectrum_25 → NumFieldMatrixCond_54
/-- 规定条件 NumFieldMatrixCond_45。 -/ def ArithVariantsCond_25 : Prop := NumFieldCharZeroCond_10 → NumFieldAbsValCond → MatrixDetCond_10 → NumFieldMatrixCond_45
/-- 规定条件 NumFieldHeightOneSpectrum_86。 -/ def ArithVariantsCond_30 : Prop := NumFieldAbsValCond → NumFieldHeightOneSpectrum_86
/-- 规定条件 NumFieldIsGaloisCond_44。 -/ def ArithVariantsCond_22 : Prop := NumFieldIsGaloisCond_13 → NumFieldIsGaloisCond_8 → NumFieldIsGaloisCond_16 → NumFieldIsGaloisCond_44
/-- 规定条件 NumFieldCharZeroCond_10。 -/ def ArithVariantsCond_28 : Prop := NumFieldValEq_2 → NumFieldCharZeroCond_10
/-- 汇集 linear、mul 等数据。 -/ structure LinearOrderArchPlaceData : Prop where
  linear : NumFieldValEq_2
  mul : ArithVariantsCond_28
  order : NumFieldHeightOneSpectrum_25
  arch : MatrixDetCond_10
  place : ArithVariantsCond_30
  powDvdIdeal : ArithVariantsCond_29
  multiplicityLeMul : ArithVariantsCond_24
  infinity : ArithVariantsCond_25
  avg : ArithVariantsCond_22
  frame : NumFieldFinrankCond_150
  mvP4 : ArithVariantsCond_7
/-- 证明条件 ArithRelativeFormCond_11。 -/ theorem linearPlace (s : LinearOrderArchPlaceData) (hP : NumFieldIsGaloisCond_13) (hC : NumFieldIsGaloisCond_8) (hH : NumFieldIsGaloisCond_16) (hR : NumFieldIsGaloisCond_15) :
    ArithRelativeFormCond_11 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.mvP4 s.frame hM mul (s.powDvdIdeal hL s.linear mul place s.order) (s.multiplicityLeMul s.linear mul place s.order) (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M60327 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithVariantsCond_7
open MapRingEquivApplyMapRingHomApplyTheory SubLeSubImpliesTrueTheory_2
/-- 反证得 q = q'。 -/ theorem qEq_2 {F : Type} [Field F] [NumberField F] {P : PrA F} {q q' : ℕ} (h : Over P q) (h' : Over P q') :
    q = q' := by
  by_contra hNeA
  have hc : IsCoprime (q : ℤ) (q' : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 hNeA)
  obtain ⟨u, u', hIdealGtElim⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← hIdealGtElim]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
/-- 证明集合的有限性。 -/ theorem finitePlaceIsUnramifiedIn (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : PrA F, Over P q ∧ valIdL P ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | Over P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (qEq_2 hq hq')
  · rintro q ⟨P, hP, hNeA⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro hunImpl
    apply hNeA
    rw [IntValLiesOverMemUnderTheory.valuationEqEqAsIdeal P hP.1 hP.2, Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl
/-- 证明 w.valuation L (g y) = 1。 -/ theorem valuationEqOne_98 {L : Type} [Field L] [NumberField L] {y : L} {w : PrA L} {q : Nat.Primes}
    (hw : Over w q) (hq : q ∉ primesAux_7 y) (g : L ≃ₐ[ℚ] L) : w.valuation L (g y) = 1 := by
  rw [← valuationEq_34]
  by_contra h
  exact hq ⟨heightOneSpectrumComap g w, overAux_5 g hw, h⟩
/-- 化简左端为 g (matrixAux_164 x₀ ψ u).det。 -/ theorem matrixEq_538 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (matrixAux_164 x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (matrixAux_164 x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl
/-- 证明所列各项赋值条件。 -/ theorem valuationEq_79 {F : Type} [Field F] [NumberField F] (P : PrA F) (q : ℕ) (x₀ : F) :
    valuationValEq P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (valIdL P (q : F) : ℝ) else 1 := by
  unfold valuationValEq
  split_ifs <;> rfl
/-- 证明 (∑ g, f g) / Nat.card G ≤ c。 -/ theorem cardLeC {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
/-- 证明 Real.log (4 * d * 4 ^ d) ≤ 5 * d。 -/ theorem logLeMul_12 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h4Impl : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith
/-- 证明 padicValNat q d.factorial ≤ d。 -/ theorem padicValNatLeD {q : ℕ} (hq : q.Prime) (d : ℕ) : padicValNat q d.factorial ≤ d := by
  have h := hq.sub_one_mul_multiplicity_factorial (n := d)
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial := Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [Nat.padicValNat_def, h]; exact Nat.sub_le _ _
/-- 以 7 * d ^ 4 作为左端的上界。 -/ theorem padicValNatLePow {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (hNatDegreeStrictBound : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤ 7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hLogBound_53 : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have hLogEqBy_77 : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast hNatDegreeStrictBound
    linarith
  have hvAux : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast padicValNatLeD hq d
  have hK := logLeMul_12 hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q =
      s * Real.log q + s * d * (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← hLogBound_53]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hv0Aux : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' hLogEqBy_77 hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d := mul_le_mul hvAux hLogEqBy_77 hlq.le (by linarith)
  have t3A : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have univPiFinset : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul t3A t2 (mul_nonneg hv0Aux hlq.le) (by positivity)
  have ltOfLeOfNeSubAddCancel : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) := mul_le_mul t3A hK hK0 (by positivity)
  have hdd : (1 : ℝ) ≤ d * d := by nlinarith
  have hd2Impl : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left hdd (by positivity)
      _ = d ^ 4 := by ring
  have hD3EqAdd : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith
/-- 以 (factorialAux_3 d : ℝ) 作为左端的上界。 -/ theorem logBd5 {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤ (factorialAux_3 d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hl2Aux : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogEqLogNonneg_6 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := logLeMul_12 hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have hRealEqTrue : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have p3A : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have primrecGtPair : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have e3A : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine hRealEqTrue.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have hDLeN : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have q1A : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hDLeN 5
    have q2A : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have q3A : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold factorialAux_3
  exact_mod_cast key
end ArithVariantsCond_7
open ArithVariantsCond_7 MapRingEquivApplyMapRingHomApplyTheory SubLeSubImpliesTrueTheory_2 in
/-- 证明条件 ArithVariantsCond_7。 -/ theorem finrankPosFintypeCardLeFinran : ArithVariantsCond_7 := by
  intro err15 hSM hMulEqOne_2 monicAux_37 loc62 pointAux_17 hCA setAux_2 hPCImpl supportCoeff_37 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli lmulCharpoly_4 hsym
  have hCoeffAux_9 : FinrankLinearIndependentCond d s e x₀ v x V := ⟨hd, hx0, hx1, hli, lmulCharpoly_4, hsym⟩
  have hd1Aux : 1 ≤ d := hd ▸ Module.finrank_pos
  have hsdImpl : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := err15 F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (matrixAux_164 x₀ (fun a => σ (A a)) v).det
  have hM0Aux : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have hDetEq_3 : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (matrixAux_164 x₀ (ψ g) (C * v)).det = (C.det : L) * g M := fun g C => by
    rw [hMulEqOne_2 F L d s x₀ (ψ g) C v]
    exact congrArg _ (matrixEq_538 x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have hGLeM : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 hM0Aux
  have hMatrixDistinct_6 : ∀ g, (matrixAux_164 x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (matrixAux_164 x₀ (ψ g) v).det = g M from matrixEq_538 x₀ (fun a => σ (A a)) v g]
    exact hGLeM g
  have hOverEq_2 : ∀ q : Nat.Primes, ∃ w : PrA L, Over w q := fun q => existsHeightOneSpectrumAsIdeal q.2
  choose w hw using hOverEq_2
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have hMvPoly_2 := fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) => asIdealE (ψ g a) (hw q)
  choose P hP using hMvPoly_2
  have algMap146 : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, primesAux_7 (σ (A a) x₀) ∪ primesAux_7 (1 - σ (A a) x₀)) ∪ primesAux_7 M ∪
      {q : Nat.Primes | ∃ Q : PrA F, Over Q q ∧ valIdL Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion fun a => (primesAux_9 (algMap146 a)).union (primesAux_9 (hσ1 a))).union
      (primesAux_9 hM0Aux)).union (finitePlaceIsUnramifiedIn F)
  obtain ⟨S, hSdef⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ primesAux_7 (σ (A a) x₀) ∧ q ∉ primesAux_7 (1 - σ (A a) x₀)) ∧
      q ∉ primesAux_7 M ∧ ∀ Q : PrA F, Over Q q → valIdL Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (hSdef ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (hSdef ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have padicValIntAux_4 := fun q : Nat.Primes => Arithmetic.submoduleMatrix.ExplicitInequalities.arithmeticSubmodMatrix_35 L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨valuationEqOne_98 (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact valuationEqOne_98 (hw q) ((hoff q hq).2.1 a).2 g
  let differentiableOnEq_2 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => ∑ a, maxAux_10 (pMemIdeal (w q) q) (g (σ (A a) x₀))
  let logA : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => if d < (q : ℕ) then ∑ a, valuationValEq (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let finsuppAntidiagIffDegree : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => pMemIdeal (w q) q (g M)
  let sub56 : (L ≃ₐ[ℚ] L) → ℝ := fun g => ∑ a, maxAux_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let auxTerm : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a, IdealAbsNormCond q x ((C * V) a)) →
      differentiableOnEq_2 q g - logA q g - finsuppAntidiagIffDegree q g ≤ padicValRat q C.det := by
    intro q g C hC smSpan52
    have hb : differentiableOnEq_2 q g - logA q g ≤ pMemIdeal (w q) q (matrixAux_164 x₀ (ψ g) (C * v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := monicAux_37 F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C hCoeffAux_9 (hw q) hq (hP q g) (hMatrixDistinct_6 g) hC smSpan52
        simp only [logA, ite_eq_left hq, differentiableOnEq_2, ← Finset.sum_sub_distrib]
        exact this
      · have := loc62 F L ι d s e x₀ v x V (ψ g) (w q) q C hCoeffAux_9 (hw q) (hMatrixDistinct_6 g) hC smSpan52
        simp only [logA, ite_eq_right hq, differentiableOnEq_2]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [hDetEq_3, (padicValIntAux_4 q).2.1 _ _ hC' (hGLeM g), (padicValIntAux_4 q).1 _ hC] at hb
    simp only [finsuppAntidiagIffDegree]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      sub56 g - K - auxTerm g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC hsmImpl
    have := pointAux_17 F L ι d s e x₀ v x V (ψ g) τ C hCoeffAux_9 (hMatrixDistinct_6 g) hC hsmImpl
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (hGLeM g))
    rw [hDetEq_3, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2, ← hK] at this
    simp only [hψ] at this
    simp only [sub56, auxTerm]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (differentiableOnEq_2 q g - logA q g - finsuppAntidiagIffDegree q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (sub56 g - K - auxTerm g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q smSpan52 => ?_, fun hsmImpl => ?_⟩⟩
  rotate_left
  · by_cases hqS : q ∈ S
    · simp only [o, ite_eq_left hqS]
      exact cardLeC _ fun g => hloc q g C hC smSpan52
    · simp only [o, ite_eq_right hqS]
      have h := hloc q 1 C hC smSpan52
      obtain ⟨hNatDegreeStrictBound, -, hMq, isDedekindDomainHeightOneSpectrum_8⟩ := hoff q hqS
      have hc : differentiableOnEq_2 q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q hqS 1 a
        have h0 := ((padicValIntAux_4 q).2.2 _ ((map_ne_zero _).2 (algMap146 a))).2.1 hu.1
        have h1 := ((padicValIntAux_4 q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [maxAux_10, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : logA q 1 = 0 := by
        simp only [logA, ite_eq_left hNatDegreeStrictBound]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have hoverImpl : Over (P q 1 a) q := ⟨q.2, (valuationIffAsIdeal _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (valuationIffAsIdeal _ q).2 (hw q).2))⟩
        have hv0Aux : (P q 1 a).valuation F x₀ = 1 := (valuationIff_13 hPa hx0).2 (hunit q hqS 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (valuationIff_13 hPa (sub_ne_zero.2 hx1)).2 ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q hqS 1 a).2
        rw [valuationEq_79, ite_eq_left ⟨hv0Aux, hv1⟩, isDedekindDomainHeightOneSpectrum_8 _ hoverImpl]
        simp
      have hm : finsuppAntidiagIffDegree q 1 = 0 := by
        simp only [finsuppAntidiagIffDegree, AlgEquiv.one_apply]
        exact valueEqZero_161 (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact cardLeC _ fun g => hinf g C hC hsmImpl
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        disjointUnionA S (fun q g => differentiableOnEq_2 q g - logA q g - finsuppAntidiagIffDegree q g) (fun g => sub56 g - K - auxTerm g) / Nat.card (L ≃ₐ[ℚ] L) := by
      simp only [disjointUnionA, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : disjointUnionA S (fun q g => differentiableOnEq_2 q g - logA q g - finsuppAntidiagIffDegree q g) (fun g => sub56 g - K - auxTerm g) =
        disjointUnionA S differentiableOnEq_2 sub56 - ∑ q ∈ S, ∑ g, logA q g * Real.log (q : ℕ) - Nat.card (L ≃ₐ[ℚ] L) * K -
          disjointUnionA S finsuppAntidiagIffDegree auxTerm := by
      simp only [disjointUnionA, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤ disjointUnionA S differentiableOnEq_2 sub56 := by
      have he : disjointUnionA S differentiableOnEq_2 sub56 = ∑ a, disjointUnionA S (fun q g => maxAux_10 (pMemIdeal (w q) q) (g (σ (A a) x₀)))
          (fun g => maxAux_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← disjointUnionEq S Finset.univ (fun a q g => maxAux_10 (pMemIdeal (w q) q) (g (σ (A a) x₀)))
          (fun a g => maxAux_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [differentiableOnEq_2, Finset.sum_apply]
        · funext g
          simp [sub56, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          disjointUnionA S (fun q g => maxAux_10 (pMemIdeal (w q) q) (g (σ (A a) x₀)))
            (fun g => maxAux_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, logA q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            valuationValEq (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := supportCoeff_37 hPCImpl L F (σ (A a)) w x₀ (fun q g => P q g a) (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [valuationEq_79]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, logA q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                valuationValEq (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [logA, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                valuationValEq (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                valuationValEq (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, logA q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hNatDegreeStrictBound := (Finset.mem_filter.1 hq).2
              simp only [logA, ite_eq_right hNatDegreeStrictBound, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (padicValNatLePow hd1Aux hsdImpl q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : disjointUnionA S finsuppAntidiagIffDegree auxTerm = 0 := by
      have := primesLogEqDisjointUnion w τ id M S fun q hq g => by
        rw [id, ← adicAbvEq]
        exact valueEqZero_161 (overAux_5 g (hw q)) (hoff q hq).2.2.1
      rw [setAux_2 L w τ M hw hM0Aux, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (logBd5 hd1Aux hsdImpl) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M34455 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial NumberField Arithmetic.One Arithmetic.submoduleMatrix.NumberFieldSide
/-- 要求存在 L 等，使所列约束同时成立。 -/ def NumFieldAbsValCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z
/-- 规定条件 NumFieldAbsValCond。 -/ def ArithVariantsCond_26 : Prop :=
  MvPolyFactorialCond → NumFieldCharZeroCond_3 → CharZeroIsAlgClosedCond_19 → CharZeroIsAlgClosedCond_18 → NumFieldAbsValCond_3 → NumFieldAbsValCond
/-- 证明条件 ArithRelativeFormCond_10。 -/ theorem fEqArith (hE : NumFieldAbsValCond_3) (hB : ArithVariantsCond_26) : ArithRelativeFormCond_10 :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M89261 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial NumberField Arithmetic.One Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithVariantsCond_26
/-- 给出 constantCoeff 的计算公式。 -/ theorem powerSeriesEqMvPoly_2 {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.eval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]
/-- 给出 coeff 的计算公式。 -/ theorem powerSeriesEqMvPoly_3 {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.eval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.eval _), map_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf
/-- 选取满足所列约束的 f。 -/ theorem sEqPowerSeries (hS : MvPolyFactorialCond) {L : Type} [Field L] [CharZero L] {d : ℕ} {t u : Fin d → ℚ}
    {γ : Fin d → PowerSeries ℚ} (hγ : PowerSeriesCoeffCond t u γ) {s : PowerSeries L}
    (hs : s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap ℚ L) (γ l))) :
    ∃ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s = (MvPolynomial.eval t f : L) ∧
        powerSeriesCoeff s = (valuationEq_9 t u f : L) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap ℚ L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries ℚ) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap ℚ L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap ℚ L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : ∀ l, PowerSeries.constantCoeff (γ l) = t l := fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have hc' : (fun l => PowerSeries.constantCoeff (γ l)) = t := funext hc
  have h0Aux : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.eval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesEqMvPoly_2, hc']
  have h1Impl : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l := by
    rw [powerSeriesEqMvPoly_3, hc']
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap ℚ L)).toRatAlgHom (MvPolynomial.aeval γ f)) =
      algebraMap ℚ L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) := fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, h0Aux, map_eq_zero_iff _ (algebraMap ℚ L).injective] at h0
    rw [hγ.2 _ hs₀ (h0Aux.trans h0), map_zero]
  · rw [hm, h0Aux, eq_ratCast]
  · rw [powerSeriesCoeff, hm, hm, h0Aux, h1Impl, eq_ratCast, eq_ratCast, valuationEq_9, Rat.cast_div]
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqEval {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
/-- 化简左端为 ∏ i, (X - C (1 - a i))。 -/ theorem prodEq_25 {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring
/-- 选取 L 等，使所列约束同时成立。 -/ theorem algebraMapDistinct (hE : NumFieldAbsValCond_3) {F : Type} [Field F] [NumberField F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ w 2 = 2) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ, fun z => ?_,
      Or.inr ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_ofNat]
      norm_num
/-- 证明所列各项赋值条件。 -/ theorem normLeEval (hS : MvPolyFactorialCond) (hA : NumFieldCharZeroCond_3) (hR : CharZeroIsAlgClosedCond_19) (hT : CharZeroIsAlgClosedCond_18)
    {F : Type} [Field F] [NumberField F] (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → ℚ)
    (γ : Fin d → PowerSeries ℚ) (hd : Module.finrank ℚ F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (lmulCharpoly_4 : PowerSeriesCoeffCond (lmulCharpoly d x₀) u γ) {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L)
    (w' : AbsoluteValue L ℝ) (fIdentity : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ w 2 = 2)
    (diffExp : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (valuationEq_9 (lmulCharpoly d x₀) u f : F) ≤ 1) :
    w (val5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (val5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (lmulCharpoly d x₀) f ≠ 0 →
        padicNorm q (valuationEq_9 (lmulCharpoly d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f)) < 1) →
        w x₀ = 1 → w (val5 x₀ u) < 1 := by
  have hcard : Fintype.card (F →ₐ[ℚ] L) = d := (AlgHom.card ℚ F L).trans hd
  obtain ⟨η, hη, hPowerSeriesEq_3⟩ := hA F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd lmulCharpoly_4
  set i₀ := Fintype.equivFinOfCardEq hcard ι.toRatAlgHom
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀]
  have hValueNonneg_21 : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(hPowerSeriesEq_3 i₀).1, hσ]
  have hOneBd22 : PowerSeries.coeff 1 (η i₀) = ι (val5 x₀ u) := by rw [(hPowerSeriesEq_3 i₀).2, hσ]
  have hsym : ∀ s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (powerSeriesCoeff s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 hs
    refine ⟨h0, ?_⟩
    rw [hj, ← map_ratCast ι, fIdentity]
    exact diffExp f hf
  obtain ⟨hm₁, hn₁, he₁⟩ := monicEqEval η
  obtain ⟨hm₂, hn₂, he₂⟩ := monicEqEval fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prodEq_25, ← hη] at hm₂ hn₂ he₂
  have hMemAppendLeftEq := fun s hs => hsym s (List.mem_append_left _ hs)
  have hMemAppendRightEq := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hValueNonneg_21
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (val5 x₀ u) := by simp [hOneBd22, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hValueNonneg_21, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (powerSeriesCoeff (η i₀)) = w (val5 x₀ u) / w x₀ := by rw [powerSeriesCoeff, hValueNonneg_21, hOneBd22, map_div₀, fIdentity, fIdentity]
  have hj₂ : w' (powerSeriesCoeff (1 - η i₀)) = w (val5 x₀ u) / w (1 - x₀) := by
    rw [powerSeriesCoeff, hy0, hy1, map_div₀, AbsoluteValue.map_neg, fIdentity, fIdentity]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, fIdentity]
  refine ⟨?_, fun q hq hDLtQ hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hMemAppendLeftEq).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy hMemAppendRightEq).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have := Fact.mk hq
  have hQ : ∀ r : ℚ, w' (r : L) = padicNorm q r := fun r => by rw [← map_ratCast ι, fIdentity, hwq]
  have hAbvEq : IsNonarchimedean w' := by
    refine hna.resolve_right fun h2 => ?_
    have h := hQ 2
    rw [← map_ratCast ι, fIdentity, Rat.cast_ofNat, h2] at h
    have : padicNorm q ((2 : ℕ) : ℚ) ≤ 1 := padicNorm.of_nat 2
    have : (2 : ℝ) ≤ 1 := by rw [h]; exact_mod_cast this
    norm_num at this
  have hfac1 : w' (d.factorial : L) = 1 := by
    have h := hQ d.factorial
    rw [Rat.cast_natCast] at h
    rw [h, (padicNorm.nat_eq_one_iff _).2 fun h' => absurd ((hq.dvd_factorial).1 h') (not_le.2 hDLtQ)]
    simp
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hAbvEq hfac1 hMemAppendLeftEq
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hAbvEq hfac1 hMemAppendRightEq
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun ρ hρ hcong hMulNeZeroIffEq => ?_⟩
  have hq1Aux : w' (q : L) = (q : ℝ)⁻¹ := by
    have h := hQ q
    rw [Rat.cast_natCast] at h
    rw [h, padicNorm.padicNorm_p_of_prime]
    push_cast
    rfl
  have hLamBd4 : w' (ρ : L) ≤ 1 := by
    rw [hQ]
    exact_mod_cast hρ
  have hc : ∀ s ∈ rangeCoeff_2 d (arithmeticOne_3 fun l => PowerSeries.map (algebraMap ℚ L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w' (powerSeriesCoeff s - ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 (List.mem_append_left _ hs)
    have hvAux : MvPolynomial.eval (lmulCharpoly d x₀) f ≠ 0 := fun hvAux => hs0 (h0 (by rw [hc0, hvAux, Rat.cast_zero]))
    refine ⟨padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f), ?_, ?_⟩
    · rw [hc0, hQ, padicNorm.eq_zpow_of_nonzero hvAux]
      push_cast
      rfl
    · have h := hQ (valuationEq_9 (lmulCharpoly d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f))
      push_cast at h
      rw [hj, h]
      exact_mod_cast hcong f hf hvAux
  obtain ⟨e, -, he0, he1⟩ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hMemAppendLeftEq).2 q ρ hq hDLtQ hAbvEq hq1Aux hLamBd4 hc
  rw [hValueNonneg_21, fIdentity, hMulNeZeroIffEq] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by exact_mod_cast hq.pos)] at h
    have hlq : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hlq
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, hMulNeZeroIffEq, div_one] at he1
  exact he1
end ArithVariantsCond_26
/-- 证明条件 ArithVariantsCond_26。 -/ theorem fEq_16 : ArithVariantsCond_26 := by
  intro hS hA hR hT hE F _ _ w d x₀ u γ hd hx0 hx1 lmulCharpoly_4 hw 𝒮 diffExp
  obtain ⟨L, _, _, _, ι, w', fIdentity, hna⟩ := ArithVariantsCond_26.algebraMapDistinct hE w hw
  exact ArithVariantsCond_26.normLeEval hS hA hR hT w x₀ u γ hd hx0 hx1 lmulCharpoly_4 ι w' fIdentity hna diffExp
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M88606 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithVariantsCond_29
section FiniteDimensionalSubalgebraCond
variable {L : Type} [Field L] [NumberField L]
/-- 证明 valIdL w (y * z) = valIdL w y + valIdL w z。 -/ theorem orderEq_2 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    valIdL w (y * z) = valIdL w y + valIdL w z := by
  unfold valIdL
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring
/-- 证明 valIdL w (q : L) 为正。 -/ theorem valuationEqPos_2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Over w q) : 0 < valIdL w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have hNeA : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log hNeA one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold valIdL
  omega
/-- 给出 pMemIdeal w q ((q : L) * y) 的等价表达式。 -/ theorem mulEqAdd_39 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    pMemIdeal w q ((q : L) * y) = 1 + pMemIdeal w q y := by
  have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < valIdL w (q : L) := by exact_mod_cast valuationEqPos_2 hq
  unfold pMemIdeal
  rw [orderEq_2 w hq0Aux hy]
  push_cast
  field_simp
/-- 证明 pMemIdeal w q y = 0。 -/ theorem valueEqZero_310 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) : pMemIdeal w q y = 0 := by
  simp [pMemIdeal, valIdL, h]
/-- 证明 maxAux_10 (pMemIdeal w q) y = 0。 -/ theorem maxEqZero_3 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : maxAux_10 (pMemIdeal w q) y = 0 := by
  simp [maxAux_10, valueEqZero_310 q h₀, valueEqZero_310 q h₁]
/-- 证明 w.valuation L (ψ y) = 1。 -/ theorem valuationEqOne_92 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L) (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) := not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁
end FiniteDimensionalSubalgebraCond
/-- 证明 valuationValEq P q x₀ 非负。 -/ theorem valueNonneg_266 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ) (x₀ : F) :
    0 ≤ valuationValEq P q x₀ := by
  unfold valuationValEq
  split_ifs
  · have h : (1 : ℝ) / (valIdL P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (valIdL P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one
section Padic
variable {q : ℕ} [Fact q.Prime]
/-- 证明 padicNorm q t ≤ 1。 -/ theorem padicNormLeOne {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le) (neg_nonpos.2 ht)
/-- 证明 padicNorm q (q * t) < 1。 -/ theorem padicNormLtOne {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padicNormLeOne (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂
end Padic
/-- 化简左端为 ∑ b, c b * valuationEq_9 t (v b) f。 -/ theorem valuationEqEq_14 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : valuationEq_9 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * valuationEq_9 t (v b) f := by
  unfold valuationEq_9
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring
/-- 给出 valuationEq_9 t (r • u) f 的等价表达式。 -/ theorem valuationEqEq_22 {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    valuationEq_9 t (r • u) f = r * valuationEq_9 t u f := by
  unfold valuationEq_9
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
/-- 给出 valuationEq_9 t ((C' * v) a) f 的等价表达式。 -/ theorem valuationEqEqMul_2 {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = valuationEq_9 t (v b) f) (a : Fin s) :
    valuationEq_9 t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, valuationEqEq_14]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]
end ArithVariantsCond_29
open ArithVariantsCond_29 in
/-- 证明条件 ArithVariantsCond_29。 -/ theorem hrowsValEq : ArithVariantsCond_29 := by
  intro indepAux_39 hSLImpl hMulEqOne_2 err14 hMem_2 F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw hDLtQ hP hdetAux hC hrows
  obtain ⟨hd, hx0, hx1, -, lmulCharpoly_4, hsym⟩ := hG
  rcases s with _ | n
  · simp [pMemIdeal, valIdL]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, hHrows_4, ⟨c, hc, hclAux⟩, hint⟩ := indepAux_39 ι n q x V C hw.1 hrows
  have hDetEq_2 : (matrixAux_164 x₀ ψ (C * v)).det = (matrixAux_164 x₀ ψ (C' * v)).det := by
    rw [hMulEqOne_2, hMulEqOne_2, hHrows_4]
  have inlInr : (matrixAux_164 x₀ ψ (C' * v)).det ≠ 0 := by
    rw [hMulEqOne_2, hHrows_4]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hdetAux
  have hsum : ∑ a, ∑ a', (if a = a₀ then valuationValEq (P a') q x₀ else 0) = ∑ a', valuationValEq (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [hDetEq_2, Finset.sum_sub_distrib, ← hsum]
  refine hMem_2 L w q (n + 1) _ (fun a' => maxAux_10 (pMemIdeal w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then valuationValEq (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [valueNonneg_266 _ _ _, le_rfl]) ?_ inlInr
  intro a a' hNeA
  simp only [matrixAux_164, Matrix.of_apply] at hNeA ⊢
  have equationA : val5 x₀ ((C' * v) a) ≠ 0 := fun h => hNeA (by rw [h, map_zero])
  have mulLeAdd : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at hclAux
    have hValEq_53 : val5 x₀ (0 : Fin d → ℚ) = 0 := by simpa using hSLImpl F d x₀ 1 0 0
    have hslAux : val5 x₀ ((q : ℚ) • (C' * v) a) = (q : F) * val5 x₀ ((C' * v) a) := by
      simpa [hValEq_53] using hSLImpl F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (val5 x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (val5 x₀ ((C' * v) a)) := by
      rw [hslAux, map_mul, map_natCast]
    have hValEqDistinct_2 : val5 x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [hslAux]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) equationA
    have hov : pMemIdeal w q (ψ a' (val5 x₀ ((q : ℚ) • (C' * v) a))) = 1 + pMemIdeal w q (ψ a' (val5 x₀ ((C' * v) a))) := by
      rw [hψ, mulEqAdd_39 hw hNeA]
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (lmulCharpoly d x₀) f ≠ 0 →
        padicNorm q (valuationEq_9 (lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have hvAux : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [valuationEqEq_22, valuationEqEqMul_2 _ C' v x V f l hl, ← hvAux]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padicNormLtOne (hclAux l)
    have hint' : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (valuationEq_9 (lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (lmulCharpoly d x₀) f = 0
      · simp [valuationEq_9, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans (padicNormLeOne hc)
      calc padicNorm q (valuationEq_9 (lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((valuationEq_9 (lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (lmulCharpoly d x₀) f)) := by rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have hHintEq := err14 F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ hValEqDistinct_2 hint'
    unfold valuationValEq
    split_ifs with hunit
    · have hw0 := valuationEqOne_92 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuationEqOne_92 (ψ a') (P a') w (hP a') hunit.2
      rw [maxEqZero_3 q hw0 hw1]
      have h := hHintEq.2.2 hDLtQ ((q : ℚ) * c) (padicNormLeOne hc) hcong hw0 (P a') (hP a')
      rw [hov] at h
      linarith
    · have h := hHintEq.2.1 hDLtQ
      rw [hov] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 (C' a)
    rw [← mulLeAdd] at hγ
    rw [sub_zero]
    refine (err14 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ equationA ?_).2.1 hDLtQ
    intro f hf
    by_cases h0 : MvPolynomial.eval (lmulCharpoly d x₀) f = 0
    · simp [valuationEq_9, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [valuationEqEqMul_2 _ C' v x V f l hl]
    exact padicNormLeOne (hint a ha l)
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M26872 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithRelativeFormCond_9
/-- 用系数定义 powerSeriesDualNumber_2。 -/ def powerSeriesDualNumber_2 (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext <;> simp [PowerSeries.coeff_one_mul, MulOpposite.smul_eq_mul_unop]
    ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
/-- 给出 powerSeriesDualNumber_2 L f 的等价表达式。 -/ theorem trivSqZeroExtEq_2 {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesDualNumber_2 L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
      DualNumber.eps * TrivSqZeroExt.inl (PowerSeries.coeff 1 f) := by
  ext <;> simp [powerSeriesDualNumber_2]
/-- 给出 ∏ i ∈ s, (X - C (a i + e * b i)) 的等价表达式。 -/ theorem prodEqErase {S ι : Type} [CommRing S] [DecidableEq ι] (e : S) (he : e * e = 0) (a b : ι → S)
    (s : Finset ι) :
    ∏ i ∈ s, (X - C (a i + e * b i)) =
      ∏ i ∈ s, (X - C (a i)) - C e * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hrestA : ∀ i ∈ s, C (b i) * ∏ j ∈ (insert k s).erase i, (X - C (a j)) =
        (X - C (a k)) * (C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hik.symm, Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    have hC : C e * C e = (0 : S[X]) := by rw [← C_mul, he, C_0]
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, ih, Finset.erase_insert hk,
      Finset.sum_congr rfl hrestA, ← Finset.mul_sum, C_add, C_mul]
    linear_combination (C (b k) * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) * hC
/-- 给出 (u l : L) 的等价表达式。 -/ theorem algebraMapEqUniv {L : Type} [Field L] [CharZero L] {d : ℕ} (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ)
    (hγ : ∀ l, PowerSeries.coeff 1 (γ l) = u l) (η : Fin d → PowerSeries L) (x z : Fin d → L)
    (hx : ∀ i, PowerSeries.coeff 0 (η i) = x i) (hz : ∀ i, PowerSeries.coeff 1 (η i) = z i)
    (h : arithmeticOne_3 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i))) (l : Fin d) :
    (u l : L) = -(∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff l := by
  have h2 := congrArg (fun P => ((P.map (powerSeriesDualNumber_2 L)).coeff l).snd) h
  have hR : (∏ i, (X - C (η i))).map (powerSeriesDualNumber_2 L) =
      (∏ i, (X - C (x i))).map (TrivSqZeroExt.inlHom L L) - C DualNumber.eps *
        (∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).map (TrivSqZeroExt.inlHom L L) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, trivSqZeroExtEq_2, hx, hz]
    rw [prodEqErase _ DualNumber.eps_mul_eps]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]
  have hL : (((arithmeticOne_3 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l))).map (powerSeriesDualNumber_2 L)).coeff l).snd =
      u l := by
    simp only [arithmeticOne_3, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul,
      map_C, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp [l.isLt.ne, powerSeriesDualNumber_2, hγ]
  simp only [hR, hL] at h2
  rw [h2]
  simp [coeff_sub, coeff_C_mul, coeff_map, TrivSqZeroExt.fst_sum]
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtVal (hA : NumFieldCharZeroCond_3) {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] {d s : ℕ} (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ)
    (hd : Module.finrank ℚ F = d) (hvAux : LinearIndependent ℚ v.row)
    (lmulCharpoly_4 : ∀ b, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly d x₀) (v b) γ) :
    LinearIndependent ℚ (fun b => val5 x₀ (v b)) := by
  have hidAux : ∀ b l, (v b l : L) = -(∑ i, C (σ i (val5 x₀ (v b))) *
      ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
    intro b l
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 b
    obtain ⟨η, hη, existsCongr⟩ := hA F L d x₀ σ (v b) γ hd hγ
    exact algebraMapEqUniv (v b) γ (fun l => (hγ.1 l).2) η _ _ (fun i => (existsCongr i).1) (fun i => (existsCongr i).2) hη l
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hσ : ∀ i, ∑ b, (g b : L) * σ i (val5 x₀ (v b)) = 0 := by
    intro i
    have := congrArg (σ i) hg
    simpa [map_sum, map_smul, Rat.smul_def] using this
  have mulLeAdd : ∑ b, g b • v.row b = 0 := by
    funext l
    have hl : ((∑ b, g b * v b l : ℚ) : L) = 0 := by
      push_cast
      simp_rw [hidAux]
      calc ∑ b, (g b : L) * -(∑ i, C (σ i (val5 x₀ (v b))) *
            ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l
          = -∑ i, (∑ b, (g b : L) * σ i (val5 x₀ (v b))) *
              (∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
            simp only [Polynomial.finsetSum_coeff, coeff_C_mul, Finset.mul_sum, Finset.sum_mul, mul_neg,
              Finset.sum_neg_distrib, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hσ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast hl
  exact Fintype.linearIndependent_iff.mp hvAux g mulLeAdd
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtVal_2 (hA : NumFieldCharZeroCond_3) {F : Type} [Field F] [NumberField F] (K : Type) [Field K]
    [CharZero K] [IsAlgClosed K] {d s : ℕ} (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ)
    (hd : Module.finrank ℚ F = d) (hvAux : LinearIndependent ℚ v.row)
    (lmulCharpoly_4 : ∀ b, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly d x₀) (v b) γ) :
    LinearIndependent ℚ (fun b => val5 x₀ (v b)) :=
  linearIndependentGtVal hA x₀ (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F K).trans hd)).symm v hd hvAux lmulCharpoly_4
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtRow_2 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (hd : Module.finrank ℚ F = d) {T : Type} [Fintype T]
    (B : Module.Basis T ℚ F) : LinearIndependent L (Matrix.of fun k i => σ i (B k)).row := by
  set N : Matrix T (Fin d) L := Matrix.of fun k i => σ i (B k)
  have hD : LinearIndependent L (fun i => ((σ i : F →ₐ[ℚ] L) : F → L)) :=
    (linearIndependent_monoidHom F L).comp (fun i => ((σ i).toRingHom.toMonoidHom : F →* L))
      (fun i j hij => σ.injective (AlgHom.ext fun x => DFunLike.congr_fun hij x))
  have hcols : LinearIndependent L N.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hD c ?_
    have hlinAux : (∑ i, c i • (σ i).toLinearMap : F →ₗ[ℚ] L) = 0 := B.ext fun k => by
      simpa [N, Matrix.col] using congrFun hc k
    funext x
    simpa using LinearMap.congr_fun hlinAux x
  have hrank : N.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, (Module.finrank_eq_card_basis B).symm.trans hd]
  show d = Module.finrank L (Submodule.span L (Set.range N.row))
  rw [← Matrix.rank_eq_finrank_span_row, hrank]
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtRow {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (hd : Module.finrank ℚ F = d) (y : Fin s → F) (hy : LinearIndependent ℚ y) :
    LinearIndependent L (Matrix.of fun b i => σ i (y b)).row := by
  have hs := hy.linearIndepOn_id
  let B := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have h := linearIndependentGtRow_2 σ hd B
  have hsub : ∀ b, y b ∈ hs.extend (Set.subset_univ _) := fun b => Module.Basis.subset_extend hs ⟨b, rfl⟩
  have := h.comp (fun b => ⟨y b, hsub b⟩) (fun b b' hbbImpl => hy.injective (congrArg Subtype.val hbbImpl))
  convert this using 1
  funext b i
  simp only [B, Module.Basis.coe_extend]
  rfl
/-- 选取满足所列不等条件的 A。 -/ theorem matrixNeSubmod {L : Type} [Field L] {s : ℕ} {n : Type} [Fintype n] (M : Matrix (Fin s) n L)
    (hM : LinearIndependent L M.row) : ∃ A : Fin s → n, (Matrix.of fun b a => M b (A a)).det ≠ 0 := by
  have hrank : Module.finrank L (Submodule.span L (Set.range M.col)) = s := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hM,
      Fintype.card_fin]
  have htop : Submodule.span L (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, hspanA, hli⟩ := exists_linearIndependent' L M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    have := finrank_span_eq_card hli
    rw [hspanA, htop, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent L (Matrix.of fun b j => M b ((a ∘ e.symm) j)).col :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
end ArithRelativeFormCond_9
open ArithRelativeFormCond_9 in
/-- 证明条件 ArithRelativeFormCond_9。 -/ theorem algebraicClosureArith : ArithRelativeFormCond_9 := by
  intro hA F L _ _ _ _ d s x₀ σ v hd hvAux lmulCharpoly_4
  have hy := linearIndependentGtVal_2 hA (AlgebraicClosure L) x₀ v hd hvAux lmulCharpoly_4
  exact matrixNeSubmod _ (linearIndependentGtRow σ hd _ hy)
end Arithmetic.One
end
end

/- P.M67604 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open NumberField Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithVariantsCond_25
/-- 给出 valuationEq_9 t ((C * v) a) f 的等价表达式。 -/ theorem valuationEqEq_29 {d s : ℕ} (t : Fin d → ℚ) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) (a : Fin s) :
    valuationEq_9 t ((C * v) a) f = ∑ b, C a b * valuationEq_9 t (v b) f := by
  simp only [valuationEq_9, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring
/-- 以 1 作为绝对值的上界。 -/ theorem valuationEqLmulCharpoly {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} (h : FinrankLinearIndependentCond d s e x₀ v x V)
    {C : Matrix (Fin s) (Fin s) ℚ} (hC : ∀ a l, |(C * V) a l / x l| ≤ 1) (a : Fin s)
    {f : MvPolynomial (Fin d) ℚ} (hf : f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) :
    |valuationEq_9 (lmulCharpoly d x₀) ((C * v) a) f| ≤ 1 := by
  by_cases h0 : MvPolynomial.eval (lmulCharpoly d x₀) f = 0
  · simp [valuationEq_9, h0]
  obtain ⟨l, -, hl⟩ := h.2.2.2.2.2 f hf h0
  have hs : valuationEq_9 (lmulCharpoly d x₀) ((C * v) a) f = (C * V) a l / x l := by
    rw [valuationEqEq_29, Matrix.mul_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_div_assoc, hl b]
  rw [hs]
  exact hC a l
/-- 估计 -Real.log A + max (-Real.log B) 0 的上界。 -/ theorem logBound_414 {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 1 ≤ A + B) :
    -Real.log A + max (-Real.log B) 0 ≤ -Real.log (min A B) + Real.log 2 := by
  rcases le_or_gt 1 B with hB1 | hB1
  · rw [max_eq_right (by linarith [Real.log_nonneg hB1])]
    have := Real.log_le_log (lt_min hA hB) (min_le_left A B)
    linarith [Real.log_pos one_lt_two]
  · have hmax : (2 : ℝ)⁻¹ ≤ max A B :=
      le_max_iff.2 (by by_contra hc; rw [not_or, not_le, not_le] at hc; linarith [hc.1, hc.2])
    have diffExp : Real.log (min A B) + Real.log (max A B) = Real.log A + Real.log B := by
      rw [← Real.log_mul (lt_min hA hB).ne' (lt_max_of_lt_left hA).ne', min_mul_max,
        Real.log_mul hA.ne' hB.ne']
    have h2 : -Real.log 2 ≤ Real.log (max A B) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) hmax
    rw [max_eq_left (by linarith [Real.log_neg hB hB1])]
    linarith
/-- 证明给定的对数界。 -/ theorem logBound_188 {L : Type} [Field L] (τ : L →+* ℂ) {y : L} (h0 : y ≠ 0) (h1 : y ≠ 1) :
    maxAux_10 (fun z => -Real.log ‖τ z‖) y ≤ -Real.log (min ‖τ y‖ ‖τ (1 - y)‖) + Real.log 2 := by
  have hA : 0 < ‖τ y‖ := norm_pos_iff.2 ((map_ne_zero τ).2 h0)
  have hB : 0 < ‖τ (1 - y)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (sub_ne_zero.2 h1.symm))
  have hAB : 1 ≤ ‖τ y‖ + ‖τ (1 - y)‖ := by
    calc (1 : ℝ) = ‖τ y + τ (1 - y)‖ := by rw [← map_add]; simp
      _ ≤ _ := norm_add_le _ _
  have key := logBound_414 hA hB hAB
  have hy : max (-Real.log ‖τ y‖) 0 - max (-(-Real.log ‖τ y‖)) 0 = -Real.log ‖τ y‖ := by
    rw [neg_neg]
    rcases le_total 0 (Real.log ‖τ y‖) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  simp only [maxAux_10]
  linarith
/-- 估计 ‖τ (ψ (val5 x₀ ((C * v) a)))‖ 的上界。 -/ theorem valuationEqLeMin {F L ι : Type} [Field F] [NumberField F] [Field L] [NumberField L] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} (hB : NumFieldAbsValCond)
    (h : FinrankLinearIndependentCond d s e x₀ v x V) {C : Matrix (Fin s) (Fin s) ℚ} (hC : ∀ a l, |(C * V) a l / x l| ≤ 1)
    (ψ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (a : Fin s) :
    ‖τ (ψ (val5 x₀ ((C * v) a)))‖ ≤ (4 * d * 4 ^ d) ^ d * min ‖τ (ψ x₀)‖ ‖τ (ψ (1 - x₀))‖ := by
  let φ : F →+* ℂ := τ.comp (ψ : F →+* L)
  have hφ : ∀ z, place φ z = ‖τ (ψ z)‖ := fun z => place_apply φ z
  obtain ⟨γ, hγ⟩ := h.2.2.2.2.1 (C a)
  have hu : (fun l => ∑ b, C a b * v b l) = (C * v) a := funext fun l => (Matrix.mul_apply ..).symm
  rw [hu] at hγ
  have hbdAux := (hB F (place φ) d x₀ ((C * v) a) γ h.1 h.2.1 h.2.2.1 hγ (Or.inr ⟨φ, fun z => place_apply φ z⟩)
    (fun f hf => by
      rw [place_apply, map_ratCast, Complex.norm_ratCast]
      exact_mod_cast valuationEqLmulCharpoly h hC a hf)).1
  have hfac : max 1 (place φ (d.factorial : F))⁻¹ = 1 := by
    rw [place_apply, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (by exact_mod_cast d.factorial_pos))
  rw [hfac, mul_one, hφ, hφ, hφ] at hbdAux
  exact hbdAux
end ArithVariantsCond_25
open ArithVariantsCond_25 in
/-- 证明条件 ArithVariantsCond_25。 -/ theorem mapNeZeroSubNeZero_2 : ArithVariantsCond_25 := by
  intro hM hB hD F L ι _ _ _ _ d s e x₀ v x V ψ τ C h hdetAux hMatrixEq_23 hC
  have hx0 : ∀ a', τ (ψ a' x₀) ≠ 0 := fun a' => (map_ne_zero τ).2 ((map_ne_zero (ψ a')).2 h.2.1)
  have hx1 : ∀ a', τ (ψ a' (1 - x₀)) ≠ 0 := fun a' =>
    (map_ne_zero τ).2 ((map_ne_zero (ψ a')).2 (sub_ne_zero.2 (Ne.symm h.2.2.1)))
  set m : Fin s → ℝ := fun a' => min ‖τ (ψ a' x₀)‖ ‖τ (ψ a' (1 - x₀))‖ with hm
  have hm0 : ∀ a', 0 < m a' := fun a' => lt_min (norm_pos_iff.2 (hx0 a')) (norm_pos_iff.2 (hx1 a'))
  set K : ℝ := (4 * d * 4 ^ d) ^ d with hK
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hK, hd]
    · positivity
  have hdet0 : τ (matrixAux_164 x₀ ψ (C * v)).det ≠ 0 := by
    rw [map_ne_zero, hM F L d s x₀ ψ C v]
    exact mul_ne_zero (by exact_mod_cast hMatrixEq_23) hdetAux
  have hMapMatrixEq := hD s (τ.mapMatrix (matrixAux_164 x₀ ψ (C * v))) K m hK0.le fun a a' => by
    simpa [matrixAux_164, hK, hm] using valuationEqLeMin hB h hC (ψ a') τ a
  rw [← RingHom.map_det] at hMapMatrixEq
  have hpos : 0 < ‖τ (matrixAux_164 x₀ ψ (C * v)).det‖ := norm_pos_iff.2 hdet0
  have diffExp := Real.log_le_log hpos hMapMatrixEq
  rw [Real.log_mul (by positivity) (Finset.prod_pos fun a' _ => hm0 a').ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, hK, Real.log_pow,
    Real.log_prod fun a' _ => (hm0 a').ne'] at diffExp
  have algebraMapAux_149 : ∑ a', maxAux_10 (fun y => -Real.log ‖τ y‖) (ψ a' x₀) ≤ ∑ a', (-Real.log (m a') + Real.log 2) :=
    Finset.sum_le_sum fun a' _ => by
      have := logBound_188 τ ((map_ne_zero (ψ a')).2 h.2.1) (fun h1 => h.2.2.1 ((map_eq_one_iff _ (ψ a').injective).1 h1))
      simpa [hm] using this
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at algebraMapAux_149
  have h2 : 0 ≤ (s : ℝ) * Real.log 2 := by positivity
  linarith
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M61497 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial NumberField IsDedekindDomain Arithmetic.One Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithVariantsCond_24
/-- 化简左端为 ∑ b, c b * valuationEq_9 t (v b) f。 -/ theorem valuationEqEq_14 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    valuationEq_9 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * valuationEq_9 t (v b) f := by
  simp only [valuationEq_9, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 证明 padicNorm q r ≤ 1。 -/ theorem padicNormLeOne {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)
/-- 以 1 作为左端的上界。 -/ theorem mvPolyLeOne_20 {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : FinrankLinearIndependentCond d s e x₀ v x V) (a : Fin s) (hC : IdealAbsNormCond q x ((C * V) a)) :
    ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (valuationEq_9 (lmulCharpoly d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have mulLeAdd : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [mulLeAdd, valuationEqEq_14]
  by_cases h0 : MvPolynomial.eval (lmulCharpoly d x₀) f = 0
  · simp [valuationEq_9, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * valuationEq_9 (lmulCharpoly d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padicNormLeOne (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padicNormLeOne hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]
/-- 给出 pMemIdeal w q (y * z) 的等价表达式。 -/ theorem mulEqAdd_21 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) : pMemIdeal w q (y * z) = pMemIdeal w q y + pMemIdeal w q z := by
  unfold pMemIdeal valIdL
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring
/-- 证明 valIdL w (q : L) 非零。 -/ theorem valueNeZero_150 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) :
    valIdL w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have hNeA : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log hNeA one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold valIdL
  omega
/-- 证明 pMemIdeal w q ((q : L) ^ s) = s。 -/ theorem powEqS {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) (s : ℕ) :
    pMemIdeal w q ((q : L) ^ s) = s := by
  have h : (valIdL w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (valueNeZero_150 hw)
  have hp : valIdL w ((q : L) ^ s) = s * valIdL w (q : L) := by
    unfold valIdL
    rw [map_pow, WithZero.log_pow]
    ring
  unfold pMemIdeal
  rw [hp]
  push_cast
  field_simp
end ArithVariantsCond_24
open ArithVariantsCond_24 in
/-- 证明条件 ArithVariantsCond_24。 -/ theorem primePadicValNat : ArithVariantsCond_24 := by
  intro _ hMulEqOne_2 err14 hMem_2 F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw hM0Aux hC smSpan52
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := matrixAux_164 x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, lmulCharpoly_4, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (matrixAux_164 x₀ ψ (C * v)).det ≠ 0 := by
    rw [hMulEqOne_2]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hM0Aux
  have hdetAux : N.det = (q : L) ^ s * (matrixAux_164 x₀ ψ (C * v)).det := by
    rw [hN, hMulEqOne_2, hMulEqOne_2, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      maxAux_10 (pMemIdeal w q) (ψ a' x₀) - K - 0 ≤ pMemIdeal w q (N a a') := by
    intro a a' hNeA
    have equationA : val5 x₀ ((C' * v) a) ≠ 0 := fun h0 => hNeA (by simp [hN, matrixAux_164, h0])
    have mulLeAdd : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 (C' a)
    rw [← mulLeAdd] at hγ
    have hb := (err14 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ equationA
      (mvPolyLeOne_20 hG a (smSpan52 a))).1
    simpa [hN, matrixAux_164] using hb
  have hmainA := hMem_2 L w q s N (fun a' => maxAux_10 (pMemIdeal w q) (ψ a' x₀) - K) (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [hdetAux]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [hdetAux, mulEqAdd_21 w q (pow_ne_zero _ hq) hD0, powEqS hw] at hmainA
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hmainA
  linarith
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M07826 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithRelativeFormCond_8
/-- 给出 aeval y q 的等价表达式。 -/ theorem aevalEq_121 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A) (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
/-- 证明 aeval y q = c • aeval y f。 -/ theorem aevalEq_113 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aevalEq_121, h, map_smul]
/-- 给出 (pderiv l q).map (Int.castRingHom ℚ) 的等价表达式。 -/ theorem pderivEq_6 {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]
/-- 给出 PowerSeries.coeff 0 (aeval γ f) 的等价表达式。 -/ theorem powerSeriesEqAeval_2 {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p l hp => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp ⊢
/-- 证明 2 * (d + 1).factorial ≤ factorialAux_3 d。 -/ theorem factorialBound_13 (d : ℕ) : 2 * (d + 1).factorial ≤ factorialAux_3 d := by
  unfold factorialAux_3
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _
end ArithRelativeFormCond_8
open ArithRelativeFormCond_8 in
/-- 证明条件 ArithRelativeFormCond_8。 -/ theorem mvPolyFactorial : ArithRelativeFormCond_8 := by
  intro hS hG d
  set 𝒮 := rangeCoeffSymbols (X : Fin d → MvPolynomial (Fin d) ℚ) with hMem_30
  have htLeRk : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
      F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • 𝒮.get i :=
    fun i => (htLeRk.2 _ (List.get_mem _ _)).2
  choose ξ hAlgOfSizeGt hξ using hF
  refine ⟨𝒮.length, ξ, htLeRk.1.trans (factorialBound_13 d), hAlgOfSizeGt, ?_⟩
  intro F _ _ x₀ s v hd h0 h1 hvAux hHeightOneSpectrumAsIdeal
  set a := lmulCharpoly d x₀
  set c : ℚ := (d.factorial : ℚ) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 hvAux ?_ ?_
  · intro cc
    obtain ⟨γ, hValueNonneg_24, hγ⟩ := hHeightOneSpectrumAsIdeal cc
    refine ⟨γ, hValueNonneg_24, ?_⟩
    intro g hg hg0
    have hEval44 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries ℚ) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [hMem_30, ← hS.1, ← hEval44]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hptAux : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (hValueNonneg_24 l).1.symm
    have hzeroA : aeval a (ξ i) = 0 := by
      rw [aevalEq_113 (hξ i), hptAux, ← powerSeriesEqAeval_2, hg0, smul_zero]
    have h := hγ i hzeroA
    rw [show aeval γ (ξ i) = c • aeval γ (𝒮.get i) by
      convert aevalEq_113 (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left hc
  · intro f hf rEqZero
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * eval a (𝒮.get i) := by
      rw [aevalEq_113 (hξ i), smul_eq_mul]; rfl
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc rEqZero⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * eval a (pderiv l (𝒮.get i)) := fun l => by
      rw [aevalEq_113 (pderivEq_6 (hξ i) l), smul_eq_mul]; rfl
    simp only [Matrix.of_apply, hx, hd', valuationEq_9, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc
end Arithmetic.One
end
end

/- P.M97509 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open NumberField IsDedekindDomain Arithmetic.submoduleMatrix.Core
variable {L : Type} [Field L] [NumberField L]
/-- 证明 valIdL w (q : L) 为正。 -/ private theorem valuationEqPos_2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) :
    0 < valIdL w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [valIdL]
  omega
/-- 证明 valIdL w z ≤ valIdL w y。 -/ private theorem valuationEqBound_8 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : valIdL w z ≤ valIdL w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [valIdL, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h
/-- 证明 valIdL w (y * z) = valIdL w y + valIdL w z。 -/ private theorem orderEq_2 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    valIdL w (y * z) = valIdL w y + valIdL w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [valIdL, map_mul, WithZero.log_mul hy' hz']
  ring
/-- 给出 valIdL w (∏ i ∈ t, f i) 的等价表达式。 -/ private theorem cardGt_6 {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : valIdL w (∏ i ∈ t, f i) = ∑ i ∈ t, valIdL w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [valIdL]
  | insert a t ha ih =>
    have hrestA : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      orderEq_2 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 hrestA), ih hrestA]
/-- 证明 valIdL w (u • y) = valIdL w y。 -/ private theorem valuationEqEq_67 {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    valIdL w (u • y) = valIdL w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, valIdL, Units.smul_def]
/-- 证明条件 NumFieldHeightOneSpectrum_25。 -/ theorem valuationEqEquiv : NumFieldHeightOneSpectrum_25 := by
  intro L _ _ w q s N β ℓ hw hℓ hN hdetAux
  classical
  have hc : (0 : ℝ) < (valIdL w (q : L) : ℝ) := by exact_mod_cast valuationEqPos_2 hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with adicAbvAddLeMax_2
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact hdetAux ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have hprodA : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [adicAbvAddLeMax_2, h])
    exact fun i => Finset.prod_ne_zero_iff.1 hprodA i (Finset.mem_univ i)
  have hordAux : valIdL w (t σ) = ∑ i, valIdL w (N (σ i) i) := by
    rw [adicAbvAddLeMax_2, valuationEqEq_67, cardGt_6 _ _ fun i _ => hentry i]
  have h1 : pMemIdeal w q (t σ) ≤ pMemIdeal w q N.det := by
    have := valuationEqBound_8 hdetAux ht hle
    unfold pMemIdeal
    gcongr
  have h2 : pMemIdeal w q (t σ) = ∑ i, pMemIdeal w q (N (σ i) i) := by
    simp only [pMemIdeal, hordAux, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, pMemIdeal w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M17521 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
namespace NumFieldAbsValCond_3
open UniformSpace
/-- 由 f 构造 absoluteValueAux_2。 -/ def absoluteValueAux_2 {K L : Type*} [NormedField K] [Field L] [Algebra K L]
    (f : MulAlgebraNorm K L) : AbsoluteValue L ℝ :=
  { toFun := f
    map_mul' := map_mul f
    nonneg' := apply_nonneg f
    eq_zero' _ := map_eq_zero_iff_eq_zero f
  , add_le' := map_add_le_add f }
/-- 证明条件 IsNonarchimedean。 -/ theorem isNonarchimedeanAbsVal {L : Type*} [Field L] [DecidableEq L] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue L ℝ) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]
    by_cases hxy : x + y = 0
    · simp [hxy]
    · rw [AbsoluteValue.trivial_apply hxy]
      exact le_max_left _ _
/-- 选取 L 等，使所列约束同时成立。 -/ theorem isNonarchimedeanEq_2 {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (hw : ¬ w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  classical
  refine ⟨AlgebraicClosure F, inferInstance,
    (RingHom.charZero_iff (algebraMap F (AlgebraicClosure F)).injective).mp inferInstance, inferInstance,
    algebraMap F (AlgebraicClosure F), AbsoluteValue.trivial, isNonarchimedeanAbsVal, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · rw [AbsoluteValue.trivial_apply ((map_ne_zero _).mpr hz), AbsoluteValue.not_isNontrivial_apply hw hz]
/-- 证明条件 IsUltrametricDist。 -/ theorem isUltrametricDistCompletion {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    IsUltrametricDist (Completion (WithAbs w)) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    exact hw a.ofAbs b.ofAbs
/-- 选取 L 等，使所列约束同时成立。 -/ theorem isNonarchimedeanEq {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hnt : w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  have : IsUltrametricDist (Completion (WithAbs w)) := isUltrametricDistCompletion w hw
  obtain ⟨x, hx⟩ := hnt.exists_abv_gt_one
  have hnorm : ‖((WithAbs.toAbs w x : WithAbs w) : (Completion (WithAbs w)))‖ = w x := by
    rw [Completion.norm_coe, WithAbs.norm_toAbs_eq]
  let _ : NontriviallyNormedField (Completion (WithAbs w)) := NontriviallyNormedField.ofNormNeOne
    ⟨_, norm_ne_zero_iff.mp (by rw [hnorm]; linarith), by rw [hnorm]; exact hx.ne'⟩
  let ι : F →+* AlgebraicClosure (Completion (WithAbs w)) := (algebraMap (Completion (WithAbs w)) _).comp
    (Completion.coeRingHom.comp (WithAbs.equiv w).symm.toRingHom)
  refine ⟨AlgebraicClosure (Completion (WithAbs w)), inferInstance, (RingHom.charZero_iff ι.injective).mp inferInstance,
    inferInstance, ι, absoluteValueAux_2 (spectralMulAlgNorm (Completion (WithAbs w)) _),
    isNonarchimedean_spectralNorm, fun z => ?_⟩
  change spectralNorm (Completion (WithAbs w)) _ (algebraMap (Completion (WithAbs w)) _ _) = w z
  rw [spectralNorm_extends]
  exact (Completion.norm_coe _).trans (WithAbs.norm_toAbs_eq w z)
end NumFieldAbsValCond_3
open NumFieldAbsValCond_3 in
/-- 证明条件 NumFieldAbsValCond_3。 -/ theorem isNontrivialAux : NumFieldAbsValCond_3 := by
  intro F _ _ w hw
  by_cases hnt : w.IsNontrivial
  · exact isNonarchimedeanEq w hw hnt
  · exact isNonarchimedeanEq_2 w hnt
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M77908 -/
section
noncomputable section
namespace Arithmetic.One
open Matrix
namespace MatrixPrimeCond_2
variable {q : ℕ} [Fact q.Prime]
/-- 分类得 padicValRat q (r + t) 非负。 -/ theorem padicValRatNonneg_3 {r t : ℚ} (hr : 0 ≤ padicValRat q r) (ht : 0 ≤ padicValRat q t) :
    0 ≤ padicValRat q (r + t) := by
  by_cases h : r + t = 0
  · simp [h]
  · exact (le_min hr ht).trans (padicValRat.min_le_padicValRat_add h)
/-- 分类得 padicValRat q (r * t) 非负。 -/ theorem padicValRatNonneg_2 {r t : ℚ} (hr : 0 ≤ padicValRat q r) (ht : 0 ≤ padicValRat q t) :
    0 ≤ padicValRat q (r * t) := by
  by_cases h₁ : r = 0
  · simp [h₁]
  by_cases h₂ : t = 0
  · simp [h₂]
  rw [padicValRat.mul h₁ h₂]
  exact add_nonneg hr ht
/-- 选取 a₀ 等，使所列约束同时成立。 -/ theorem wEqSpan {n : ℕ} (c : Fin (n + 1) → ℚ) :
    ∃ (a₀ : Fin (n + 1)) (m : Fin (n + 1) → ℚ), m a₀ = 0 ∧
      ∀ a ≠ a₀, c a = m a * c a₀ ∧ 0 ≤ padicValRat q (m a) := by
  by_cases h : ∃ a, c a ≠ 0
  · obtain ⟨a₀, ha₀, hminAux⟩ := Finset.exists_min_image (Finset.univ.filter fun a => c a ≠ 0)
      (fun a => padicValRat q (c a)) (by obtain ⟨a, ha⟩ := h; exact ⟨a, by simpa using ha⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₀ hminAux
    refine ⟨a₀, fun a => if a = a₀ then 0 else c a / c a₀, by simp, fun a ha => ?_⟩
    simp only [ha, ite_false]
    refine ⟨(div_mul_cancel₀ _ ha₀).symm, ?_⟩
    by_cases hc : c a = 0
    · simp [hc]
    · rw [padicValRat.div hc ha₀]
      exact sub_nonneg.mpr (hminAux a hc)
  · push Not at h
    exact ⟨0, 0, rfl, fun a _ => by simp [h a]⟩
/-- 化简左端为 C.det。 -/ theorem matrixEqDet_16 {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (a₀ : Fin (n + 1))
    (m : Fin (n + 1) → ℚ) (hm : m a₀ = 0) :
    (Matrix.of fun a j => C a j - m a * C a₀ j).det = C.det := by
  have hE : (Matrix.of fun a j => C a j - m a * C a₀ j) =
      (1 + replicateCol (Fin 1) (-m) * replicateRow (Fin 1) (Pi.single a₀ (1 : ℚ))) * C := by
    ext a j
    simp [Matrix.mul_apply, replicateCol, replicateRow, Pi.single_apply, sub_eq_add_neg, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul]
  rw [hE, det_mul]
  erw [det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply, hm]
/-- 化简左端为 (C * V) a l - m a * (C * V) a₀ l。 -/ theorem matrixEqMul_60 {n : ℕ} {ι : Type} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (V : Matrix (Fin (n + 1)) ι ℚ) (a₀ : Fin (n + 1)) (m : Fin (n + 1) → ℚ) (a : Fin (n + 1)) (l : ι) :
    ((Matrix.of fun a j => C a j - m a * C a₀ j) * V) a l = (C * V) a l - m a * (C * V) a₀ l := by
  simp [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
end MatrixPrimeCond_2
open MatrixPrimeCond_2 in
/-- 证明条件 MatrixPrimeCond_2。 -/ theorem hrowsMatrix : MatrixPrimeCond_2 := by
  intro ι s q x V C hq hrows
  have := Fact.mk hq
  choose c hcqImpl hc using hrows
  obtain ⟨a₀, m, hm₀, hm⟩ := wEqSpan (q := q) c
  refine ⟨Matrix.of fun a j => C a j - m a * C a₀ j, a₀, matrixEqDet_16 C a₀ m hm₀, ?_, ?_⟩
  · refine ⟨c a₀, hcqImpl a₀, fun l => ?_⟩
    rw [matrixEqMul_60, hm₀, zero_mul, sub_zero]
    exact hc a₀ l
  · intro a ha l
    obtain ⟨hca, charZeroSubEqZero⟩ := hm a ha
    have key : ((Matrix.of fun a j => C a j - m a * C a₀ j) * V) a l / x l =
        ((C * V) a l / x l - c a * padicValRat q (x l)) +
          (-m a) * ((C * V) a₀ l / x l - c a₀ * padicValRat q (x l)) := by
      rw [matrixEqMul_60, hca]
      ring
    rw [key]
    refine padicValRatNonneg_3 (hc a l) (padicValRatNonneg_2 ?_ (hc a₀ l))
    rwa [padicValRat.neg]
end Arithmetic.One
end
end

/- P.M62322 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open IntermediateField
/-- 证明条件 NumFieldFinrankCond_150。 -/ theorem algebraicClosureIsAlgClosed : NumFieldFinrankCond_150 := by
  intro F _ _ d hd
  have : Nonempty (F →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
  let K := normalClosure ℚ F (AlgebraicClosure ℚ)
  have : NumberField K := ⟨⟩
  have hc : Fintype.card (F →ₐ[ℚ] K) = d :=
    hd ▸ AlgHom.card_of_splits ℚ F K IsNormalClosure.splits
  exact ⟨K, inferInstance, inferInstance, inferInstance, ⟨(Fintype.equivFinOfCardEq hc).symm⟩⟩
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

end
