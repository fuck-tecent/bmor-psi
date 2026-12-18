import Conjectures.Goldbach.AlreadSumProduct.AbcStatementSettings
import Conjectures.Goldbach.AlreadSumProduct.DivisorialForms
import Conjectures.Goldbach.AlreadSumProduct.FunctionFieldDerivations
import Conjectures.Goldbach.AlreadSumProduct.VojtaBoundAssembly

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

/-! 合并消元与增长估计，得到显式高度界。组合标架估计与降阶步骤，得到高度不等式。 -/

/- P.M82343 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
/-- 规定所列各项多项式取值条件。 -/ def Tangent {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval x (ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0
/-- 用行列式定义 matrixDet_3。 -/ def matrixDet_3 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] (x : ι → F) (v : σ → ι → F) (I : σ → ι) : F :=
  (Matrix.of fun s t => v s (I t) / x (I t)).det
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_4 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent ρ x v →
      Exceptional (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 规定所列情形至少成立一种。 -/ def NumFieldExceptionalCond (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), Exceptional (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), MatrixLinearIndependentCondition.logNorm w) +
      C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 规定所列情形至少成立一种。 -/ def UnivGcdCond_2 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ BddDegA (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
/-- 规定所列情形至少成立一种。 -/ def MvPolyIsHomogCond_11 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → BddDegA g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ BddDegA (e g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 规定 P.M + P.r ≤ g 等条件。 -/ def AlgIndependentAlgOfSize (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, AlgOfSize g (P.x ∘ T) (P.x b)) ∧ ∀ j, BddDegA g (P.g j)
/-- 规定所列各项和条件。 -/ def DenBddDegreeCond (g : ℕ) {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f) : Prop :=
  m + k + N + 𝒞.msLeVolume + 𝒞.algMapIff + 𝒞.den ≤ g ∧ (∀ t, BddDegA g (𝒞.s t) ∧ BddDegA g (𝒞.r t)) ∧
    (∀ t i a, BddDegA g (𝒞.c t i a)) ∧ ∀ t a l i, QuotOfSize g P.x (𝒞.u t a l i)
/-- 规定所列情形至少成立一种。 -/ def AbcStatementPairCond (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 →
    (∀ i, BddDegA g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (e g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumVal y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
end Arithmetic.V.EffectiveForm
end
end

/- P.M54094 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_7 (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent ρ x v →
      Exceptional (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + C g
/-- 规定所列情形至少成立一种。 -/ def NumFieldFinrankCond_79 (e C : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ x : Fin n → F, Exceptional (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      ((∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), MatrixLinearIndependentCondition.logNorm w) +
        Real.log |(discr F : ℝ)|) + C g
/-- 规定所列情形至少成立一种。 -/ def PairMvPolyCond (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 →
    (∀ i, BddDegA g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, Specialises P.x y →
      Exceptional (e g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.heightOneSpectrumVal y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g
end Arithmetic.V.EffectiveLogDerivatives
end
end

/- P.M87127 -/
section
noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset NumberField IsDedekindDomain Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
/-- 规定关于判别式的条件。 -/ def InfinitePlaceFinitePlaceCond_2 (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → BddDegA g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (Exceptional (G g) fun o : Option (Fin k) => o.elim s t) ∨
        NumFieldInfinitePlaceCond_2 s a t (leTransZeroLeOne_2 s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)
/-- 规定所列各项多项式取值条件。 -/ def TendstoSum (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ Exceptional e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, BddDegA (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0
/-- 要求存在 T 使 card T ≤ G e。 -/ def CardMvPolyCond_28 (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, BddDegA e f → f ∈ T
/-- 规定所列各项素位条件。 -/ def NumMap : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, logNorm p ≤ 2 * logHeight₁ x) ∧
  ∀ (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (valuationNormFinrank grpOver Q).Γ,
    logHeight₁ u ≤ (valuationNormFinrank grpOver Q).size u
/-- 限制 Real.log |(discr K : ℝ)| 的上界。 -/ def NumFieldHeightOneSpectrum_27 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2
/-- 规定 card U ≤ G H。 -/ def BoundedHeightCount (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H
/-- 估计有限和的上界。 -/ def NumFieldGrpOverCond : Prop := ∀ (K : Type) [Field K] [NumberField K] (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (valuationNormFinrank grpOver Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (valuationNormFinrank grpOver Q).Γ) → NumFieldInfinitePlaceCond_2 s (σ * grpOver σ) (fun j => u j / σ) E →
    ∑ j, (valuationNormFinrank grpOver Q).inlGt S σ (u j) ≤
      E + ∑ p ∈ S, (valuationNormFinrank grpOver Q).w p + 2 * (logHeight₁ σ + logHeight₁ (grpOver σ) + logHeight₁ s)
/-- 规定 logHeight₁ σ ≤ 4 * q * V 等条件。 -/ def NumFieldFinrankCond_332 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (grpOver : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * grpOver (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (grpOver σ) ≤ 4 * q * V ∧ logHeight₁ (σ * grpOver σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * grpOver σ - 1) ≤ 8 * q * V
/-- 规定关于赋值的条件。 -/ def NumFieldFinrankCond_326 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (grpOver : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (valuationNormFinrank grpOver Q).FewOptimal q (G q)
/-- 要求存在 A 等，使所列约束同时成立。 -/ def CorollariesCond_674 (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0
/-- 规定条件 CorollariesCond_674 S。 -/ def CorollariesCond_573 : Prop := ∀ S, LinearIndependentCond_6 S → CorollariesCond_674 S
/-- 要求存在 K 等，使所列约束同时成立。 -/ def IntermediateFieldModelCond : Prop := ∀ S, CorollariesCond_674 S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (grpOver : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * grpOver (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1
/-- 限制 ballDetEq l S b 的上界。 -/ def HtTransferA : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → NumRk5 (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → ballDetEq l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l
/-- 规定所列各项范数条件。 -/ def ExpCond_32 : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), hermiteAux_4 2 (expAux_99 S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, hermiteAux_4 (2 * l) (expAux_99 S a) ≤ ballDetEq l S fun ξ => ‖a ξ‖
/-- 规定 f = expAux_99 S (genFinsuppMembership_2 f)。 -/ def ContinuousUncurryCond_2 : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, genFinsuppMembership_2 f ξ = 0) →
    f = expAux_99 S (genFinsuppMembership_2 f)
/-- 规定左端为 0。 -/ def LinearIndependentContDiffCond_3 : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0
open Laplacian in
/-- 要求存在 S 使 LinearIndependentCond_6 S。 -/ def LinearIndependentContDiffCond_2 : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, LinearIndependentCond_6 S ∧ ∀ ξ ∉ S, genFinsuppMembership_2 (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0
/-- 规定条件 InfinitePlaceFinitePlaceCond_2 G。 -/ def SubmodCondConeCond : Prop := MvPolyBddDegreeCond → ∀ G, MvPolyCardCond_7 G G → InfinitePlaceFinitePlaceCond_2 G
/-- 规定条件 CardMvPolyCond_28 G^[5]。 -/ def ValCondValCond : Prop := ValCondJumpCond → ∀ G, ValH G → CardMvPolyCond_28 G^[5]
/-- 规定条件 TendstoSum G^[9]。 -/ def ValCond_9 : Prop := ValCondJumpCond → MvPolyBddDegreeCond → ∀ G, ValH G → CardMvPolyCond_28 G^[5] → TendstoSum G^[9]
/-- 规定条件 BoundedHeightCount G^[9]。 -/ def ValCondHeightTransfer_3 : Prop := ValCondJumpCond → ∀ G, ValH G → BoundedHeightCount G^[9]
/-- 规定条件 NumFieldGrpOverCond。 -/ def ValCondHeightTransfer_2 : Prop := NumMap → NumFieldGrpOverCond
/-- 规定条件 NumFieldFinrankCond_326 G^[50]。 -/ def ValCondHeightTransfer : Prop := ValCondJumpCond → MvPolyBddDegreeCond → NumMap → NumFieldHeightOneSpectrum_27 → NumFieldGrpOverCond → NumFieldFinrankCond_332 →
  ∀ G, ValH G → InfinitePlaceFinitePlaceCond_2 G → TendstoSum G^[9] → BoundedHeightCount G^[9] → NumFieldFinrankCond_326 G^[50]
/-- 规定条件 CorollariesCond_432 G^[90]。 -/ def HeightTransferValCond : Prop := ValCondJumpCond → NumMap → CorollariesCond_573 → IntermediateFieldModelCond → HtTransferA → PrimeAlgNumbersPadicAlgClMul →
  ∀ G, ValH G → NumFieldFinrankCond_326 G^[50] → CorollariesCond_432 G^[90]
/-- 规定条件 ExpCond_30 K'。 -/ def ExpCondCond_19 : Prop := ExpCond_32 → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → CorollariesCond_432 K → ExpCond_30 K'
/-- 规定条件 LinearIndependentContDiffCond_2。 -/ def ExpCondCond_18 : Prop := LinearIndependentContDiffCond_3 → LinearIndependentContDiffCond_2
/-- 规定条件 LinearIndependentContDiffCond K。 -/ def ExpCondCond_20 : Prop := ExpCond_32 → ContinuousUncurryCond_2 → LinearIndependentContDiffCond_2 → ∀ K, ExpCond_30 K → LinearIndependentContDiffCond K
/-- 汇集 birationalAux_3、momentAux_7 等数据。 -/ structure BirationalData : Prop where
  birationalAux_3 : SpaceContinuousOnCond
  momentAux_7 : CorollariesCond_471
  square : FrameDerivationCond_2
  momentAux_23 : CardCondHasLargeHeightCond_3
  logDetEq : CorollariesCond_43
  momentAux : HasLargeHeightSubmodCond_2
  cover : UniformlyEncardCond
  rkBd7 : ArithGeneratorsCond
  valuationDistinct_2 : ValEqCond
  momentAux_11 : HasLargeHeightSubmodCond
  momentAux_22 : CardValEqCond
  momentAux_4 : SubmodCondCardCond_2
  shortPrimes : LiftBoundCondCond
  momentAux_10 : CardCondHasLargeHeightCond
  momentAux_3 : CardCondHasLargeHeightCond_2
  momentAux_18 : SubmodCondCardCond
  momentAux_9 : CardCondLiftCondCond
  momentAux_6 : LiftCondCardCondCond
  addLtCard : NumHt
  liftCond_194 : LiftCond_71
  famCond : FamCond
  sizesFrames : SubmodCondConeCond
  momentAux_14 : ValCondValCond
  valCond_20 : ValCond_9
  finrankFinrankPos_2 : NumMap
  momentAux_24 : NumFieldHeightOneSpectrum_27
  momentAux_16 : ValCondHeightTransfer_3
  momentAux_12 : ValCondHeightTransfer_2
  momentAux_13 : NumFieldFinrankCond_332
  momentAux_21 : ValCondHeightTransfer
  momentAux_5 : CorollariesCond_573
  embed : IntermediateFieldModelCond
  transfer : HtTransferA
  momentAux_17 : HeightTransferValCond
  exp6 : ExpCond_32
  momentAux_2 : ExpCondCond_19
  momentAux_8 : ContinuousUncurryCond_2
  momentAux_15 : LinearIndependentContDiffCond_3
  momentAux_19 : ExpCondCond_18
  momentAux_20 : ExpCondCond_20
/-- 证明条件 PrimeAlgNumbersPadicAlgClMul。 -/ theorem BirationalData.fderivEqMul (s : BirationalData) : PrimeAlgNumbersPadicAlgClMul :=
  have d := s.momentAux_23 s.square
  s.famCond s.momentAux_7 (s.liftCond_194 s.birationalAux_3 d (s.momentAux s.logDetEq) s.cover s.rkBd7 s.addLtCard
    (s.momentAux_6 (s.momentAux_9 s.birationalAux_3 d (s.momentAux_18 (s.shortPrimes s.momentAux_22 (s.momentAux_4 s.valuationDistinct_2))
      (s.momentAux_10 s.birationalAux_3) (s.momentAux_3 s.birationalAux_3 d (s.momentAux_11 s.valuationDistinct_2))))))
/-- 证明 CorollariesCond_432 (jump G) 等条件。 -/ theorem BirationalData.sumProductAndManyTerms (s : BirationalData) (bGt : ValCondJumpCond) (sizes : MvPolyBddDegreeCond) {G : ℕ → ℕ} (h : ValH G)
    (frames : MvPolyCardCond_7 G G) :
    CorollariesCond_432 (jump G) ∧ ExpCond_30 (jump G) ∧ LinearIndependentContDiffCond (jump G) := by
  have ballDetEq := s.momentAux_17 bGt s.finrankFinrankPos_2 s.momentAux_5 s.embed s.transfer s.fderivEqMul G h
    (s.momentAux_21 bGt sizes s.finrankFinrankPos_2 s.momentAux_24 (s.momentAux_12 s.finrankFinrankPos_2) s.momentAux_13 G h
      (s.sizesFrames sizes G frames) (s.valCond_20 bGt sizes G h (s.momentAux_14 bGt G h))
      (s.momentAux_16 bGt G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := bGt G h
  have hlt : ∀ l, G^[90] l < jump G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ jump G l := le 1 (by norm_num) l
  have moment := s.momentAux_2 s.exp6 _ _ hlt ballDetEq
  refine ⟨fun l S hS b hb => (ballDetEq l S hS b hb).trans ?_, moment,
    s.momentAux_20 s.exp6 s.momentAux_8 (s.momentAux_19 s.momentAux_15) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)
end Corollaries.LaplacianWNonnegTheory
end
end

/- P.M35486 -/
section
noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset NumberField IsDedekindDomain Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
variable {K : Type} [Field K] {k : ℕ}
/-- 按构造子分别给出 inlElim_2 的值。 -/ private def inlElim_2 (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1
/-- 取值为 ![.inl none, .inr none]。 -/ private def genusRangeIcc_2 (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]
/-- 按构造子分别给出 mvPolyAux_720 的值。 -/ private def mvPolyAux_720 (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (genusRangeIcc_2 k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1
/-- 用多项式取值定义 val5。 -/ private def val5 (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)
/-- 按构造子分别给出 inlInr_118 的值。 -/ private def inlInr_118 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then val5 f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then val5 f s a else 0) + a * if i = some j then 1 else 0
/-- 规定 I none = .inl none 等条件。 -/ private def IsFrame (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))
open Classical in
/-- 按构造子分别给出 frameAux_43 的值。 -/ private def frameAux_43 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < valIdL (p.valuation K) (t j - 1) ∧ valIdL (p.valuation K) (a * t j - 1) ≤ valIdL (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < valIdL (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)
/-- 证明 (genusRangeIcc_2 k) 单射。 -/ private theorem injectiveAux_164 : Function.Injective (genusRangeIcc_2 k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [genusRangeIcc_2]
/-- 给出 inlElim_2 s a t ∘ genusRangeIcc_2 k 的等价表达式。 -/ private theorem inlElimEq (s a : K) (t : Fin k → K) : inlElim_2 s a t ∘ genusRangeIcc_2 k = ![s, a] := by
  funext i
  fin_cases i <;> rfl
/-- 分类得条件 aeval。 -/ private theorem aevalEqInl_2 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (inlElim_2 s a t) (pderiv l (rename (genusRangeIcc_2 k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = genusRangeIcc_2 k 0 from rfl,
      pderiv_rename injectiveAux_164, aeval_rename, inlElimEq]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = genusRangeIcc_2 k 1 from rfl,
      pderiv_rename injectiveAux_164, aeval_rename, inlElimEq]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl
/-- 证明条件 Tangent。 -/ private theorem tangentMvPoly {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    Tangent (mvPolyAux_720 f) (inlElim_2 s a t) (inlInr_118 f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [mvPolyAux_720]
      rw [aeval_rename, inlElimEq, hf]
    all_goals simp [mvPolyAux_720, inlElim_2]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (inlElim_2 s a t) (pderiv (.inr j) (mvPolyAux_720 f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, mvPolyAux_720, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, mvPolyAux_720, aevalEqInl_2]
      · simp [e, M, mvPolyAux_720, aevalEqInl_2]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [mvPolyAux_720, aevalEqInl_2]
      simp [Fintype.sum_sum_type, inlInr_118]
      split_ifs
      · rw [val5, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [mvPolyAux_720, inlInr_118, Fintype.sum_sum_type, Pi.single_apply]
    · simp [mvPolyAux_720, inlInr_118, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [inlElim_2, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [inlElim_2]
        · simp [h, Ne.symm h]
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_103 (sizes : MvPolyBddDegreeCond) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : BddDegA g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : BddDegA g (mvPolyAux_720 (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → BddDegA m P → BddDegA n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, BddDegA 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have honeA : ∀ m, BddDegA m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, BddDegA m P → BddDegA m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have haddAux : ∀ {m} {P Q : MvPolynomial V ℤ}, BddDegA m P → BddDegA m Q → BddDegA (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, BddDegA m P → BddDegA n Q → BddDegA (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [mvPolyAux_720, sub_eq_add_neg]
    exact mono (by omega) (haddAux (haddAux (hX _) (hneg (hX _))) (honeA 2))
  · have hk : 0 < k := j.pos
    simp only [mvPolyAux_720, sub_eq_add_neg]
    exact mono (by omega) (haddAux (haddAux (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (honeA 3))
/-- 给出 M.det 的等价表达式。 -/ private theorem detEqProd_4 {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
    (h0 : ∀ i, M (some i) none = 0) (h1 : ∀ i j, i ≠ j → M (some i) (some j) = 0) :
    M.det = M none none * ∏ j, M (some j) (some j) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv k) M, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, finSuccEquiv_zero, finSuccEquiv_succ, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [← Matrix.det_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, h1 i j hij]
/-- 给出 matrixDet_3 的计算公式。 -/ private theorem matrixEq_196 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : IsFrame I) :
    matrixDet_3 (inlElim_2 s a t) (inlInr_118 f s a t) I =
      s⁻¹ * ∏ j, inlInr_118 f s a t (some j) (I (some j)) / inlElim_2 s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [matrixDet_3, detEqProd_4]
  · simp [hI0, inlInr_118, inlElim_2]
  · intro i
    simp [hI0, inlInr_118]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, inlInr_118, hij']
/-- 证明左端非零。 -/ private theorem inlInrNeZero_3 (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : IsFrame I) (j : Fin k) : inlInr_118 f s a t (some j) (I (some j)) / inlElim_2 s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, inlInr_118, inlElim_2, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]
/-- 给出 Real.log (w y) 的等价表达式。 -/ private theorem logEqValEq [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(valIdL (w.maximalIdeal.valuation K) y : ℝ) * logNorm w.maximalIdeal := by
  have hvAux : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvAux,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, valIdL, Int.cast_neg, neg_neg, logNorm]
/-- 化简左端为 0。 -/ private theorem infinitePlaceEqZero_8 [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have diffExp := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at diffExp
  simpa [Real.log_pow] using diffExp
/-- 证明 w y = 1。 -/ private theorem oneEq_487 [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have diffExp := logEqValEq w hy
  rw [(valuationEqIff_9 _ hy).2 h] at diffExp
  simp only [Int.cast_zero, neg_zero, zero_mul] at diffExp
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) diffExp
/-- 给出对数的等价表达式。 -/ private theorem logEqStepBound [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (inlInr_118 f s a t (some j) (frameAux_43 Q a t w.maximalIdeal (some j)) /
        inlElim_2 s a t (frameAux_43 Q a t w.maximalIdeal (some j))))) =
      (stepBd2 (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * logNorm w.maximalIdeal := by
  obtain ⟨ht0Aux, ht1Aux, powEq_75⟩ := ht j
  have hCoeffEqAlgebraMap : t j - 1 ≠ 0 := sub_ne_zero.2 ht1Aux
  have hMulNeSubNeZero : a * t j - 1 ≠ 0 := sub_ne_zero.2 powEq_75
  have hMulNeMulNeZero_7 : a * t j ≠ 0 := mul_ne_zero ha ht0Aux
  simp only [frameAux_43]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with hvAux <;>
    have hord1 : valIdL v 1 = 0 := (valuationEqIff_9 v one_ne_zero).2 (map_one v)
  · have hz : t j * (inlInr_118 f s a t (some j) (.inr (some (.inl j))) /
        inlElim_2 s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [inlInr_118, inlElim_2]
    have hordAux : valIdL v (t j) = 0 := by
      have := (valuationEqEq_9 v one_ne_zero hCoeffEqAlgebraMap (hord1 ▸ h1.2.1)).2
      rwa [add_sub_cancel, hord1] at this
    rw [hz, logEqValEq w (mul_ne_zero ht0Aux (inv_ne_zero hCoeffEqAlgebraMap)),
      orderEq_2 v ht0Aux (inv_ne_zero hCoeffEqAlgebraMap), orderEq, hordAux]
    have hc : stepBd2 v (t j) (a * t j) = valIdL v (t j - 1) := by
      simp only [stepBd2, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (inlInr_118 f s a t (some j) (.inr (some (.inr j))) /
        inlElim_2 s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [inlInr_118, inlElim_2]; ring
    have hordAux : valIdL v (a * t j) = 0 := by
      have := (valuationEqEq_9 v one_ne_zero hMulNeSubNeZero (hord1 ▸ h2.2)).2
      rwa [add_sub_cancel, hord1] at this
    rw [hz, logEqValEq w (mul_ne_zero hMulNeMulNeZero_7 (inv_ne_zero hMulNeSubNeZero)),
      orderEq_2 v hMulNeMulNeZero_7 (inv_ne_zero hMulNeSubNeZero), orderEq, hordAux]
    have hc : stepBd2 v (t j) (a * t j) = valIdL v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [stepBd2, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (inlInr_118 f s a t (some j) (.inl (some j)) / inlElim_2 s a t (.inl (some j))) = 1 := by
      simp [inlInr_118, inlElim_2, ht0Aux]
    have hc : stepBd2 v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [stepBd2, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp
open Classical in
/-- 证明符合约束的对象存在。 -/ private theorem stepBoundNeLog [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, stepBd2 (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        stepBd2 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * logNorm w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (inlInr_118 f s a t (some j) (frameAux_43 Q a t w.maximalIdeal (some j)) /
        inlElim_2 s a t (frameAux_43 Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (inlElim_2 s a t (frameAux_43 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => logEqStepBound f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ logNorm w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (inlElim_2 s a t (frameAux_43 Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        stepBd2 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        logNorm w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [logNorm]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (oneEq_487 w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [frameAux_43] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (oneEq_487 w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith
open Classical in
/-- 化简左端为 0。 -/ private theorem logEqZero_17 [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (ht1Aux : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (inlInr_118 f s a t (some j) (frameAux_43 Q a t w.maximalIdeal (some j)) /
        inlElim_2 s a t (frameAux_43 Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (inlElim_2 s a t (frameAux_43 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, frameAux_43 Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [frameAux_43, hw]
  have hex : ¬ ∃ i, w (inlElim_2 s a t (frameAux_43 Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (oneEq_487 w hs hs1)
    · rw [hI j] at hi
      exact hi (oneEq_487 w (ht j) (ht1Aux j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [inlInr_118, inlElim_2, ht j]
/-- 证明条件 IsFrame (frameAux_43 Q a t p)。 -/ private theorem frameAux_89 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : IsFrame (frameAux_43 Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [frameAux_43]
  split_ifs <;> simp
/-- 证明条件 IsFrame。 -/ private theorem inlAux_49 : IsFrame (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩
/-- 证明条件 SubmodCondConeCond。 -/ theorem sizesFrames : SubmodCondConeCond := by
  intro sizes G frames g k f hg hf K _ _ hK s a t rEqZero hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (mvPolyAux_720 f) hcard
    (boundedDegreeMvPoly_103 sizes hf hg) K hK (inlElim_2 s a t) (inlInr_118 f s a t) (tangentMvPoly rEqZero hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := inlElim_2 s a t
  set v := inlInr_118 f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have hprodA : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with hPdef
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs hprodA)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have hjacImpl : ∀ I, IsFrame I → matrixDet_3 x v I = P * ∏ j, z I j := by
    intro I hI
    rw [matrixEq_196 f s a t hI, hPdef, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, IsFrame I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (inlInrNeZero_3 f ha ht hI j)
  have hMapZeroDistinct_2 : ∀ I, IsFrame I → matrixDet_3 x v I ≠ 0 := fun I hI => by
    rw [hjacImpl I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => frameAux_43 Q a t w.maximalIdeal) (fun _ => hMapZeroDistinct_2 _ inlAux_49)
    (fun w => hMapZeroDistinct_2 _ (frameAux_89 Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = leTransZeroLeOne_2 s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, inlElim_2, Option.elim, leTransZeroLeOne_2, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : matrixDet_3 x v Sum.inl = P := by
    rw [hjacImpl _ inlAux_49]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, inlInr_118, inlElim_2, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (frameAux_43 Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (frameAux_43 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (matrixDet_3 x v (frameAux_43 Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (frameAux_43 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := frameAux_89 Q a t w.maximalIdeal
    rw [hjacImpl _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have hSupportEqBy_36 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have hSubalgebraEqLog : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, ht1Aux⟩ := hQ _ hSubalgebraEqLog
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (logEqZero_17 f hs htne Q w hSubalgebraEqLog hs1 ht1Aux))
  have hSupportEqBy_31 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold Arithmetic.V.infinitePlaceMult
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib hSupportEqBy_31 ((Q.image FinitePlace.mk).finite_toSet.subset hSupportEqBy_36),
    ← add_assoc, infinitePlaceEqZero_8 hP, zero_add, finsum_eq_sum_of_support_subset Y hSupportEqBy_36,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := stepBoundNeLog f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)
end Corollaries.LaplacianWNonnegTheory
end
end

/- P.M95839 -/
section
noncomputable section
namespace Arithmetic.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)
/-- 取值为 (M + 2) * (g + 1) ^ (M + 2)。 -/ def arithmeticAux_41 (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)
/-- 取值为 (g + M + 3) ^ (4 * (M + 2) ^ 3)。 -/ def arithmeticAux_13 (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)
/-- 用和定义 arithmeticAux_182。 -/ def arithmeticAux_182 (M g : ℕ) : ℕ := arithmeticAux_13 (M + 1) (arithmeticAux_13 M g)
/-- 要求存在 n 等，使所列约束同时成立。 -/ def InfiniteIsDomainCond : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A
/-- 要求存在 W 使 W ≠ 0。 -/ def PrimeCharPCond_16 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0
/-- 要求存在满足所列约束的 h。 -/ def InfiniteMvPolyCond : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ arithmeticAux_41 (card ι) g) ∧ ∑ i, h i * f i = 1
/-- 要求存在满足所列约束的 y。 -/ def AevalElimCond {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0
/-- 要求存在 μ 等，使所列约束同时成立。 -/ def CharZeroIsAlgClosedCond_29 : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, BddDegA g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), BddDegA (arithmeticAux_13 M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, BddDegA (arithmeticAux_13 M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (AevalElimCond Y c' ↔ AevalElimCond Y c)
/-- 要求存在 E 等，使所列约束同时成立。 -/ def EtaleCoordinatesDerivationCond_2 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [NumberField F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, BddDegA g (Y i)) →
  AevalElimCond Y (algebraMap F (AlgebraicClosure F) ∘ c) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (y : ι → E), Module.finrank F E ≤ arithmeticAux_13 M g ^ M ∧ (∀ l, ht (y l) ≤ arithmeticAux_13 M g ^ 3 * (1 + ∑ j, ht (c j))) ∧
      ∀ i, aeval (Sum.elim (algebraMap F E ∘ c) y) (Y i) = 0
/-- 规定 Exceptional 的适用条件。 -/ def HtTransferA : Prop := ∀ (σ γ ι κ κ' : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Fintype κ'] (M g : ℕ)
  (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card γ ≤ M → card ι ≤ M →
  (∀ i, BddDegA g (V i)) → (∀ i, BddDegA g (Y i)) →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), AlgebraicIndependent ℚ t →
    (∀ i, aeval (Sum.elim t c) (V i) = 0) → AevalElimCond Y c) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), (∀ i, aeval (Sum.elim t c) (V i) = 0) →
    Exceptional (arithmeticAux_182 M g) t ∨ AevalElimCond Y c
/-- 规定条件 InfiniteMvPolyCond。 -/ def LiftCondHeightTransferCond : Prop := InfiniteIsDomainCond → PrimeCharPCond_16 → InfiniteMvPolyCond
/-- 规定条件 CharZeroIsAlgClosedCond_29。 -/ def LiftCondHeightTransferCond_2 : Prop := InfiniteMvPolyCond → CharZeroIsAlgClosedCond_29
/-- 规定条件 EtaleCoordinatesDerivationCond_2。 -/ def LiftCond_19 : Prop := CharZeroIsAlgClosedCond_29 → EtaleCoordinatesDerivationCond_2
/-- 规定条件 HtTransferA。 -/ def HeightTransferCond : Prop := CharZeroIsAlgClosedCond_29 → HtTransferA
end Arithmetic.PolynomialElimination
end
end

/- P.M44083 -/
section
noncomputable section
namespace Arithmetic.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)
namespace CharZeroIsAlgClosedCond_29
section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]
/-- 选取 s 使 LinearIndependent K (v ∘ s)。 -/ theorem existsLinearIndependent_2 {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, hspImpl, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← hspImpl, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩
omit [Fintype m] in
/-- 证明 k ≤ A.rank。 -/ theorem kLeRank (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this
/-- 选取 r 等，使所列约束同时成立。 -/ theorem submatrixNeZero_5 (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := existsLinearIndependent_2 A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := existsLinearIndependent_2 (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero
/-- 用矩阵定义 matrixAux_320。 -/ def matrixAux_320 {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)
omit [Fintype m] [Fintype n] in
/-- 证明两侧 span 的值相同。 -/ theorem submodEq_160 (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (matrixAux_320 A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl
/-- 证明两组条件等价。 -/ theorem submodIffMatrix_3 (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (matrixAux_320 A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (matrixAux_320 A e), submodEq_160]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    by_contra he
    have hlt : Submodule.span K (Set.range A.col) < Submodule.span K (insert e (Set.range A.col)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq => he ?_
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact absurd h (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hlt))
end Linear
section MatrixDetCarrier
variable {γ : Type}
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeSubmatrix {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, BddDegA g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : BddDegA (k * (g + k)) (A.submatrix r s).det := by
  have := (boundedDegree_2 γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this
/-- 给出 aeval c (A.submatrix r s).det 的等价表达式。 -/ theorem aevalEq_303 {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _
/-- 给出 (matrixAux_320 A e).map f 的等价表达式。 -/ theorem matrixEq_712 {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (matrixAux_320 A e).map f = matrixAux_320 (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl
/-- 选取 μ 等，使所列约束同时成立。 -/ theorem aevalIff_44 {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, BddDegA g (A i j))
    (he : ∀ i, BddDegA g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, BddDegA (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, BddDegA (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have hMatrixNonneg : ∀ i o, BddDegA g (matrixAux_320 A e i o) := fun i o => by cases o <;> simp [matrixAux_320, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases hinAux : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have hMatrixEqBy_23 := (submodIffMatrix_3 _ _).mp hinAux
    rw [hj] at hMatrixEqBy_23
    obtain ⟨r, s, hrs⟩ := submatrixNeZero_5 (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun sm2 : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((matrixAux_320 A e).submatrix sm2.1 sm2.2).det, ⟨j, by omega, boundedDegreeSubmatrix A hA r s⟩,
      by rwa [aevalEq_303], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, boundedDegreeSubmatrix _ hMatrixNonneg r' s'⟩, ?_⟩
      rw [aevalEq_303, matrixEq_712]
      by_contra h
      have := kLeRank _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hinAux, iff_true]
      rw [submodIffMatrix_3]
      rw [aevalEq_303] at hμ
      have h1 := kLeRank _ r s hμ
      have h2 : (matrixAux_320 (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := submatrixNeZero_5 _ (not_lt.mp h)
        apply h'
        rw [← matrixEq_712, ← aevalEq_303]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have hMatrixEqBy_23 : j + 1 ≤ (matrixAux_320 (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [submodIffMatrix_3, hj] at hinAux
      omega
    obtain ⟨r, s, hrs⟩ := submatrixNeZero_5 _ hMatrixEqBy_23
    refine ⟨((matrixAux_320 A e).submatrix r s).det, Finset.univ.image fun sm2 : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix sm2.1 sm2.2).det, ⟨j + 1, by omega, boundedDegreeSubmatrix _ hMatrixNonneg r s⟩,
      by rwa [aevalEq_303, matrixEq_712], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, boundedDegreeSubmatrix _ hA r' s'⟩, ?_⟩
      rw [aevalEq_303]
      by_contra h
      have := kLeRank _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hinAux, iff_false]
      rw [submodIffMatrix_3]
      rw [aevalEq_303, matrixEq_712] at hμ
      have h1 := kLeRank _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := submatrixNeZero_5 _ (not_lt.mp h)
        apply h'
        rw [← aevalEq_303]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
end MatrixDetCarrier
section coeffMonomMul
variable {ι κ : Type} [Fintype ι]
/-- 由 symm 构造 expAux_13。 -/ def expAux_13 {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)
/-- 证明 expAux_13 a l = a l。 -/ @[simp] theorem expEq_86 {b : ℕ} (a : ι → Fin b) (l : ι) : expAux_13 a l = a l := by
  simp [expAux_13]
/-- 证明单射性。 -/ theorem injectiveExp {b : ℕ} : Function.Injective (expAux_13 : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)
/-- 选取 a 使 expAux_13 a = s。 -/ theorem expEqS {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, expAux_13 a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩
/-- 用系数定义 matrixMvPoly_18。 -/ def matrixMvPoly_18 {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (expAux_13 ia.2) 1 * P ia.1).coeff (expAux_13 β)
/-- 用系数定义 mvPolyCoeff_2。 -/ def mvPolyCoeff_2 (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (expAux_13 β)
/-- 给出 (matrixMvPoly_18 N D P).map f 的等价表达式。 -/ theorem matrixMapApplyGt_2 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (matrixMvPoly_18 N D P).map f = matrixMvPoly_18 N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, matrixMvPoly_18, matrixMvPoly_18, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]
/-- 给出 f (mvPolyCoeff_2 S D β) 的等价表达式。 -/ theorem coeffMapMapOneEq {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (mvPolyCoeff_2 S D β) = mvPolyCoeff_2 T D β := by
  rw [mvPolyCoeff_2, mvPolyCoeff_2, ← coeff_map, map_one]
/-- 取值为 ∑ α, monomial (expAux_13 α) (x (i, α))。 -/ def mvPolyAux_517 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (expAux_13 α) (x (i, α))
/-- 给出 (matrixMvPoly_18 N D P).mulVec x β 的等价表达式。 -/ theorem mulVecEqMvPoly_2 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (matrixMvPoly_18 N D P).mulVec x β = (∑ i, mvPolyAux_517 x i * P i).coeff (expAux_13 β) := by
  simp only [Matrix.mulVec, dotProduct, matrixMvPoly_18, Matrix.of_apply, mvPolyAux_517, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring
/-- 证明 (monomial (expAux_13 α) r * P).coeff s = 0。 -/ theorem monomialEqZero_5 {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (expAux_13 α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - expAux_13 α) = 0 := by
      by_contra hNeA
      have hd := (Finsupp.le_degree l (s - expAux_13 α)).trans
        ((le_totalDegree (mem_support_iff.mpr hNeA)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, expEq_86] at hd
      omega
    rw [this, mul_zero]
  · rfl
/-- 由外延性得 ∑ i, mvPolyAux_517 x i * P i = 1。 -/ theorem mvPolyEqOne_12 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (matrixMvPoly_18 N (N + g) P).mulVec x = mvPolyCoeff_2 K (N + g)) : ∑ i, mvPolyAux_517 x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := expEqS s hs
    rw [← mulVecEqMvPoly_2, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [mvPolyAux_517, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => monomialEqZero_5 (N := N) (hP i) α _ (l := l) (by omega)
/-- 化简左端为 H i。 -/ theorem mvPolyAux_577 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    mvPolyAux_517 (N := N) (fun ia => (H ia.1).coeff (expAux_13 ia.2)) i = H i := by
  ext s
  simp only [mvPolyAux_517, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := expEqS s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (injectiveExp h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra hNeA
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm hNeA))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [expEq_86] at hl
      omega
end coeffMonomMul
section EquationSystem
variable {γ ι : Type}
/-- 取值为 sumAlgEquiv ℤ ι γ (rename Sum.swap Q)。 -/ def mvPolyAux_118 (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)
/-- 用代入值定义 mvPolyAux_613。 -/ def mvPolyAux_613 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q
/-- 化简左端为 mvPolyAux_613 c Q。 -/ theorem aevalEqMvPoly_7 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (mvPolyAux_118 Q) = mvPolyAux_613 c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_118, mvPolyAux_613]
  | add p q hp hq => simp only [mvPolyAux_118, mvPolyAux_613, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [mvPolyAux_118, mvPolyAux_613, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp
/-- 给出 eval y (mvPolyAux_613 c Q) 的等价表达式。 -/ theorem evalEqAeval_17 {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (mvPolyAux_613 c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_613]
  | add p q hp hq => simp only [mvPolyAux_613, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [mvPolyAux_613, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp
/-- 估计 (mvPolyAux_613 c Q).totalDegree 的上界。 -/ theorem mvPolyLeTotalDegree_18 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvPolyAux_613 c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [mvPolyAux_613, Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc (s.prod fun v e => Sum.elim (fun v => C (c v)) X v ^ e).totalDegree
      ≤ ∑ v ∈ s.support, (Sum.elim (fun v => C (c v)) (X : ι → MvPolynomial ι L) v ^ s v).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ s.support, s v := Finset.sum_le_sum fun v _ => by
        refine (totalDegree_pow _ _).trans ?_
        rcases v with v | v
        · simp
        · rcases subsingleton_or_nontrivial L with hL | hL
          · rw [Subsingleton.elim (Sum.elim (fun v => C (c v)) X (Sum.inr v) : MvPolynomial ι L) 0]
            simp
          · simp
    _ ≤ Q.totalDegree := le_totalDegree hs
end EquationSystem
section AevalElimCond
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
omit [Fintype ι] [DecidableEq ι] in
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly_65 {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : BddDegA g Q) (a : ι →₀ ℕ) :
    BddDegA g ((mvPolyAux_118 Q).coeff a) :=
  (boundedDegree_2 ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((boundedDegree_2 (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a
/-- 估计 arithmeticAux_41 M g 的上界。 -/ theorem mulLeMulPowLePowRightLe {M M' : ℕ} (h : M ≤ M') (g : ℕ) : arithmeticAux_41 M g ≤ arithmeticAux_41 M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
/-- 证明两组条件等价。 -/ theorem aevalIff_50 (hNS : InfiniteMvPolyCond) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    AevalElimCond Y c ↔ (fun β => aeval c (mvPolyCoeff_2 (ι := ι) (MvPolynomial γ ℤ) (arithmeticAux_41 M g + g) β)) ∉
      Submodule.span Ω (Set.range ((matrixMvPoly_18 (arithmeticAux_41 M g) (arithmeticAux_41 M g + g)
        fun i => mvPolyAux_118 (Y i)).map (aeval c)).col) := by
  set N := arithmeticAux_41 M g
  set P : κ → MvPolynomial ι Ω := fun i => mvPolyAux_613 c (Y i) with hPdef
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (mvPolyLeTotalDegree_18 c (Y i)).trans (hY i)
  have hmat : (matrixMvPoly_18 N (N + g) fun i => mvPolyAux_118 (Y i)).map (aeval c) = matrixMvPoly_18 N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, matrixMapApplyGt_2]
    simp only [aevalEqMvPoly_7, hPdef]
  have periodPair : (fun β => aeval c (mvPolyCoeff_2 (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = mvPolyCoeff_2 Ω (N + g) :=
    funext fun β => coeffMapMapOneEq (aeval c).toRingHom _ β
  rw [hmat, periodPair, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (mvPolyEqOne_12 P hP x hx)
    simp [hPdef, evalEqAeval_17, hy] at h1
  · intro hx
    by_contra aevalElim_16
    apply hx
    obtain ⟨H, hH, hsum⟩ := hNS Ω ι κ g P hP (by
      intro y
      by_contra hallAux
      push Not at hallAux
      apply aevalElim_16
      obtain ⟨y0A, hy0⟩ : ∃ y0A : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ y0A = y := by
        choose y0A hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨y0A, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ y0A) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval y0A p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨y0A, fun i => ?_⟩
      have h := hallAux i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, hPdef,
        evalEqAeval_17] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (expAux_13 ia.2), funext fun β => ?_⟩
    rw [mulVecEqMvPoly_2]
    have hc : ∀ i, mvPolyAux_517 (N := N) (fun ia => (H ia.1).coeff (expAux_13 ia.2)) i = H i :=
      mvPolyAux_577 H fun i => (hH i).trans (mulLeMulPowLePowRightLe hM g)
    simp only [hc, hsum]
    rfl
/-- 证明 k * (g + k) ≤ arithmeticAux_13 M g - 1。 -/ theorem addLeSub_3 {M g k : ℕ} (hk : k ≤ (arithmeticAux_41 M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ arithmeticAux_13 M g - 1 := by
  unfold arithmeticAux_13
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have hpowA : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : arithmeticAux_41 M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : arithmeticAux_41 M g ≤ B ^ (M + 3) := by
      rw [arithmeticAux_41, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc arithmeticAux_41 M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (arithmeticAux_41 M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := hpowA ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := hpowA ((M + 4) * M + 1)
    nlinarith
  have hprodA : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have hexpAux : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) hexpAux
  omega
end AevalElimCond
end CharZeroIsAlgClosedCond_29
open CharZeroIsAlgClosedCond_29 in
/-- 证明条件 LiftCondHeightTransferCond_2。 -/ theorem boundedDegreeMvPoly_14 : LiftCondHeightTransferCond_2 := by
  intro hNS γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := arithmeticAux_41 M g
  have hA : ∀ β ia, BddDegA g ((matrixMvPoly_18 N (N + g) fun i => mvPolyAux_118 (Y i)) β ia) := by
    intro β ia
    simp only [matrixMvPoly_18, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact boundedDegreeMvPoly_65 (hY ia.1) _
    · exact (boundedDegree_2 γ γ g g 0 0).2.1
  have he : ∀ β, BddDegA g (mvPolyCoeff_2 (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [mvPolyCoeff_2, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (boundedDegree_2 γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (boundedDegree_2 γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, hNormBound_3, hR, hValIff⟩ := aevalIff_44 g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have differentiableOnBall_3 : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, boundedDegree (addLeSub_3 (hk.trans hcard)) hμB, hNormBound_3, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨boundedDegree ((addLeSub_3 (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [aevalIff_50 hNS hM Y differentiableOnBall_3 c', aevalIff_50 hNS hM Y differentiableOnBall_3 c]
    exact not_congr (hValIff Ω' c' h1 h2)
end Arithmetic.PolynomialElimination
end
end

/- P.M85934 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open AbcStatement NumberField Height MvPolynomial Arithmetic.V.EffectiveForm
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_45 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), Tangent ρ x v →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g
/-- 规定 MvPolyCardCond_45 的适用条件。 -/ def TowerCond_6 : Prop := MvPolyCardCond_45 fun g => tower 3 (10 ^ 15 * (g + 1) ^ 5)
/-- 规定 UnivGcdCond_2 的适用条件。 -/ def TowerCond_8 : Prop :=
  UnivGcdCond_2 (fun g => tower 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => tower 4 (10 ^ 18 * (g + 1) ^ 10)
end Arithmetic.V.SubIffFam
end
end

/- P.M22613 -/
section
noncomputable section
open MvPolynomial
namespace Arithmetic.PolynomialElimination
variable {σ κ K : Type} [Field K] [Fintype κ]
/-- 要求存在满足所列约束的 H。 -/ private def MvPolyTotalDegreeCond_52 (c : κ → MvPolynomial σ K) (d : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∃ H : κ → MvPolynomial σ K, (∀ i, (H i).totalDegree ≤ d) ∧ p = ∑ i, c i * H i
variable {c : κ → MvPolynomial σ K}
/-- 证明条件 MvPolyTotalDegreeCond_52 c d 0。 -/ private lemma MvPolyTotalDegreeCond_52.zero (d : ℕ) : MvPolyTotalDegreeCond_52 c d 0 :=
  ⟨0, fun _ => by simp, by simp⟩
/-- 证明条件 MvPolyTotalDegreeCond_52 c d (p + q)。 -/ private lemma MvPolyTotalDegreeCond_52.add {d : ℕ} {p q : MvPolynomial σ K} (hp : MvPolyTotalDegreeCond_52 c d p)
    (hq : MvPolyTotalDegreeCond_52 c d q) : MvPolyTotalDegreeCond_52 c d (p + q) := by
  obtain ⟨H, hH, rfl⟩ := hp
  obtain ⟨H', hHAux, rfl⟩ := hq
  exact ⟨H + H', fun i => (totalDegree_add _ _).trans (max_le (hH i) (hHAux i)), by
    simp [mul_add, Finset.sum_add_distrib]⟩
/-- 证明条件 MvPolyTotalDegreeCond_52 c e p。 -/ private lemma MvPolyTotalDegreeCond_52.mono {d e : ℕ} {p : MvPolynomial σ K} (hp : MvPolyTotalDegreeCond_52 c d p) (hde : d ≤ e) :
    MvPolyTotalDegreeCond_52 c e p := by
  obtain ⟨H, hH, rfl⟩ := hp
  exact ⟨H, fun i => (hH i).trans hde, rfl⟩
/-- 证明条件 MvPolyTotalDegreeCond_52。 -/ private lemma MvPolyTotalDegreeCond_52.pivotA {d e : ℕ} {p r : MvPolynomial σ K} (hp : MvPolyTotalDegreeCond_52 c d p)
    (hr : r.totalDegree ≤ e) : MvPolyTotalDegreeCond_52 c (e + d) (r * p) := by
  obtain ⟨H, hH, rfl⟩ := hp
  refine ⟨fun i => r * H i, fun i => (totalDegree_mul _ _).trans (add_le_add hr (hH i)), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
/-- 归纳得条件 MvPolyTotalDegreeCond_52。 -/ private lemma MvPolyTotalDegreeCond_52.mprA {ι : Type} {d : ℕ} (s : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ j ∈ s, MvPolyTotalDegreeCond_52 c d (p j)) : MvPolyTotalDegreeCond_52 c d (∑ j ∈ s, p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolyTotalDegreeCond_52.zero d
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hp j (Finset.mem_insert_self _ _)).add (ih fun k hk => hp k (Finset.mem_insert_of_mem hk))
/-- 归纳得条件 MvPolyTotalDegreeCond_52。 -/ private lemma MvPolyTotalDegreeCond_52.spanBound_6 {G : ℕ} {a b : MvPolynomial σ K} (hab : MvPolyTotalDegreeCond_52 c 0 (a - b))
    (ha : a.totalDegree ≤ G) (hb : b.totalDegree ≤ G) (e : ℕ) :
    MvPolyTotalDegreeCond_52 c (e * G) (a ^ e - b ^ e) := by
  induction e with
  | zero => simpa using MvPolyTotalDegreeCond_52.zero 0
  | succ e ih =>
    have hae : (a ^ e).totalDegree ≤ e * G :=
      (totalDegree_pow a e).trans (Nat.mul_le_mul_left e ha)
    have h1 := (hab.pivotA hae).mono (show e * G + 0 ≤ (e + 1) * G by nlinarith)
    have h2 := (ih.pivotA hb).mono (show G + e * G ≤ (e + 1) * G by nlinarith)
    have := h1.add h2
    convert this using 1
    ring
/-- 证明条件 MvPolyTotalDegreeCond_52。 -/ private lemma MvPolyTotalDegreeCond_52.sumMemProd_5 {ι : Type} {G : ℕ} {a b : ι → MvPolynomial σ K}
    (hab : ∀ j, MvPolyTotalDegreeCond_52 c 0 (a j - b j)) (ha : ∀ j, (a j).totalDegree ≤ G)
    (hb : ∀ j, (b j).totalDegree ≤ G) (e : ι → ℕ) (s : Finset ι) :
    MvPolyTotalDegreeCond_52 c ((∑ j ∈ s, e j) * G) (∏ j ∈ s, a j ^ e j - ∏ j ∈ s, b j ^ e j) := by
  classical
  have hdegAux : ∀ (x : ι → MvPolynomial σ K), (∀ j, (x j).totalDegree ≤ G) → ∀ t : Finset ι,
      (∏ j ∈ t, x j ^ e j).totalDegree ≤ (∑ j ∈ t, e j) * G := by
    intro x hx t
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hx j))
  induction s using Finset.induction_on with
  | empty => simpa using MvPolyTotalDegreeCond_52.zero 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 := ((MvPolyTotalDegreeCond_52.spanBound_6 (hab j) (ha j) (hb j) (e j)).pivotA (hdegAux a ha s)).mono
      (show (∑ k ∈ s, e k) * G + e j * G ≤ (e j + ∑ k ∈ s, e k) * G by nlinarith)
    have h2 := (ih.pivotA ((totalDegree_pow (b j) (e j)).trans (Nat.mul_le_mul_left _ (hb j)))).mono
      (show e j * G + (∑ k ∈ s, e k) * G ≤ (e j + ∑ k ∈ s, e k) * G by nlinarith)
    have := h1.add h2
    convert this using 1
    ring
/-- 证明条件 MvPolyTotalDegreeCond_52。 -/ private lemma MvPolyTotalDegreeCond_52.totalDegreeAeval_2 {ι : Type} [Fintype ι] {G : ℕ} {a b : ι → MvPolynomial σ K}
    (hab : ∀ j, MvPolyTotalDegreeCond_52 c 0 (a j - b j)) (ha : ∀ j, (a j).totalDegree ≤ G)
    (hb : ∀ j, (b j).totalDegree ≤ G) (q : MvPolynomial ι K) :
    MvPolyTotalDegreeCond_52 c (q.totalDegree * G) (aeval a q - aeval b q) := by
  simp only [aeval_def, eval₂_eq', ← Finset.sum_sub_distrib, ← mul_sub]
  refine MvPolyTotalDegreeCond_52.mprA _ _ fun d hd => ?_
  have hDLtQ : (∑ j, d j) ≤ q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have := ((MvPolyTotalDegreeCond_52.sumMemProd_5 hab ha hb d Finset.univ).pivotA
    (totalDegree_C (q.coeff d)).le).mono (show 0 + (∑ j, d j) * G ≤ q.totalDegree * G by
      simpa using Nat.mul_le_mul_right G hDLtQ)
  simpa [MvPolynomial.algebraMap_eq] using this
/-- 用积定义 mvPolyAux_475。 -/ private def mvPolyAux_475 {ι : Type} (f : κ → MvPolynomial ι K) : κ → MvPolynomial (Option ι) K :=
  fun i => X none * rename some (f i)
omit [Fintype κ] in
/-- 给出 optionEquivLeft K ι (rename some p) 的等价表达式。 -/ private lemma mvPolyEqPoly_2 {ι : Type} (p : MvPolynomial ι K) :
    optionEquivLeft K ι (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp, optionEquivLeft_X_some]
/-- 选取满足所列约束的 h。 -/ private lemma mvPolyEqOne_14 {ι : Type} {n g E : ℕ} (f : κ → MvPolynomial ι K)
    (ψ : Fin n → MvPolynomial (Option ι) K) (ℓ : Fin n → MvPolynomial ι K)
    (hψ : ∀ j, (ψ j).totalDegree ≤ g + 1) (hℓ : ∀ j, (ℓ j).totalDegree ≤ 1)
    (mvPolyAux_1038 : ∀ j, MvPolyTotalDegreeCond_52 (mvPolyAux_475 f) 0 (ψ j - rename some (ℓ j)))
    (m : Polynomial (MvPolynomial (Fin n) K)) (hm : m.Monic)
    (hdegAux : ∀ k ≤ m.natDegree, (m.coeff k).totalDegree + k ≤ E)
    (oneLeExpExp : m.eval₂ (aeval ψ).toRingHom (X none) = 0) :
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ E * (g + 1)) ∧ ∑ i, h i * f i = 1 := by
  have hb : ∀ j, (rename some (ℓ j) : MvPolynomial (Option ι) K).totalDegree ≤ g + 1 :=
    fun j => (totalDegree_rename_le _ _).trans ((hℓ j).trans (by omega))
  have hdiff : MvPolyTotalDegreeCond_52 (mvPolyAux_475 f) (E * (g + 1)) (m.eval₂ (aeval ψ).toRingHom (X none) -
      m.eval₂ (aeval fun j => rename some (ℓ j)).toRingHom (X none)) := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    refine MvPolyTotalDegreeCond_52.mprA _ _ fun k hk => ?_
    have hk' : k ≤ m.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← sub_mul]
    have hX : ((X none : MvPolynomial (Option ι) K) ^ k).totalDegree ≤ k :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    have := (MvPolyTotalDegreeCond_52.totalDegreeAeval_2 mvPolyAux_1038 hψ hb (m.coeff k)).pivotA hX
    have hbound : k + (m.coeff k).totalDegree * (g + 1) ≤ E * (g + 1) := by nlinarith [hdegAux k hk']
    have h2 := this.mono hbound
    rw [mul_comm (X none ^ k)] at h2
    exact h2
  rw [oneLeExpExp, zero_sub] at hdiff
  obtain ⟨H, hH, hsum⟩ := hdiff
  have hL : optionEquivLeft K ι (m.eval₂ (aeval fun j => rename some (ℓ j)).toRingHom (X none)) =
      m.map (aeval ℓ).toRingHom := by
    have := Polynomial.hom_eval₂ m (aeval fun j => rename some (ℓ j)).toRingHom
      (optionEquivLeft K ι).toRingEquiv.toRingHom (X none)
    refine this.trans ?_
    rw [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, optionEquivLeft_X_none]
    have hcomp : ((optionEquivLeft K ι : MvPolynomial (Option ι) K →+* _).comp
        (aeval fun j => rename some (ℓ j)).toRingHom) =
        (Polynomial.C : MvPolynomial ι K →+* _).comp (aeval ℓ : MvPolynomial (Fin n) K →ₐ[K] _).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · simp [optionEquivLeft_C]
      · simp [mvPolyEqPoly_2]
    rw [hcomp]
    rfl
  have key := congrArg (fun p => (optionEquivLeft K ι p).coeff m.natDegree) hsum
  simp only [map_neg, hL, Polynomial.coeff_neg, Polynomial.coeff_map, hm.coeff_natDegree, map_one, map_sum,
    map_mul, mvPolyAux_475, optionEquivLeft_X_none, mvPolyEqPoly_2, Polynomial.finsetSum_coeff] at key
  cases hN : m.natDegree with
  | zero =>
    rw [hN] at key
    simp at key
  | succ N =>
    rw [hN] at key
    simp only [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at key
    refine ⟨fun i => -((optionEquivLeft K ι (H i)).coeff N), fun i => ?_, ?_⟩
    · rw [totalDegree_neg]
      exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (hH i)
    · simp only [neg_mul, Finset.sum_neg_distrib]
      rw [← neg_eq_iff_eq_neg.mpr key.symm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
/-- 选取 c 使 ∑ i, c i * f i = 1。 -/ private lemma aevalEqOne {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι K)
    (hf : ∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) :
    ∃ c : κ → MvPolynomial ι K, ∑ i, c i * f i = 1 := by
  rw [← Ideal.mem_span_range_iff_exists_fun]
  by_contra h1
  have hI : Ideal.span (Set.range f) ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let _ := Ideal.Quotient.field m
  have : Module.Finite K (MvPolynomial ι K ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let φ : (MvPolynomial ι K ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨i, hi⟩ := hf (fun l => φ (Ideal.Quotient.mk m (X l)))
  apply hi
  have : ∀ p : MvPolynomial ι K, aeval (fun l => φ (Ideal.Quotient.mk m (X l))) p = φ (Ideal.Quotient.mkₐ K m p) := by
    intro p
    rw [← AlgHom.comp_apply]
    congr 1
    ext l
    simp
  rw [this, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span ⟨i, rfl⟩)), map_zero]
/-- 化简左端为 ⊤。 -/ private lemma mvPolyEqTop_2 {K ι κ : Type} [Field K] [Fintype κ] (f u : κ → MvPolynomial ι K)
    (hu : ∑ i, u i * f i = 1) :
    Algebra.adjoin K (Set.range (Sum.elim (fun l => X (some l)) (fun i => X none * rename some (f i)) :
      ι ⊕ κ → MvPolynomial (Option ι) K)) = ⊤ := by
  set S := Algebra.adjoin K (Set.range (Sum.elim (fun l => X (some l)) (fun i => X none * rename some (f i)) :
      ι ⊕ κ → MvPolynomial (Option ι) K))
  have hEval4 : ∀ p : MvPolynomial ι K, rename some p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using S.algebraMap_mem a
    | add p q hp hq => simpa using S.add_mem hp hq
    | mul_X p l hp =>
      rw [map_mul, rename_X]
      exact S.mul_mem hp (Algebra.subset_adjoin ⟨Sum.inl l, rfl⟩)
  rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff, Set.range_subset_iff]
  intro o
  cases o with
  | some l => exact Algebra.subset_adjoin ⟨Sum.inl l, rfl⟩
  | none =>
    have : (X none : MvPolynomial (Option ι) K) = ∑ i, rename some (u i) * (X none * rename some (f i)) := by
      calc (X none : MvPolynomial (Option ι) K) = X none * rename some (∑ i, u i * f i) := by simp [hu]
        _ = _ := by rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [this]
    exact S.sum_mem fun i _ => S.mul_mem (hEval4 _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
/-- 证明 n = Fintype.card σ。 -/ private lemma nEqCard {K σ : Type} [Field K] [Fintype σ] {n : ℕ}
    {ψ : Fin n → MvPolynomial σ K} (hψ : AlgebraicIndependent K ψ)
    (hint : Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) (MvPolynomial σ K)) :
    n = Fintype.card σ := by
  have h1 : IsTranscendenceBasis K ψ := hψ.isTranscendenceBasis_iff_isAlgebraic.mpr inferInstance
  have h2 : IsTranscendenceBasis K (X : σ → MvPolynomial σ K) := by
    refine (algebraicIndependent_X σ K).isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    exact ⟨fun x => by
      exact isAlgebraic_algebraMap (R := Algebra.adjoin K (Set.range (X : σ → MvPolynomial σ K)))
        (⟨x, by rw [adjoin_range_X]; trivial⟩)⟩
  have := h1.cardinalMk_eq h2
  simpa using this
/-- 选取 m 使 m.Monic。 -/ private lemma monicEqZero_10 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {n : ℕ}
    {ψ : Fin n → A} (hψ : AlgebraicIndependent K ψ) {z : A}
    (hz : IsIntegral (Algebra.adjoin K (Set.range ψ)) z) {W : Polynomial (MvPolynomial (Fin n) K)}
    (hW : W.eval₂ (aeval ψ).toRingHom z = 0) :
    ∃ m : Polynomial (MvPolynomial (Fin n) K), m.Monic ∧ m ∣ W ∧ m.eval₂ (aeval ψ).toRingHom z = 0 := by
  let _ : Algebra (MvPolynomial (Fin n) K) A := (aeval ψ).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) A) := hψ
  have : Module.IsTorsionFree (MvPolynomial (Fin n) K) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hz' : IsIntegral (MvPolynomial (Fin n) K) z := by
    obtain ⟨p, hp, hpz⟩ := hz
    refine ⟨p.map hψ.aevalEquiv.symm.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpz using 2
    ext b
    change aeval ψ (hψ.aevalEquiv.symm b) = (b : A)
    rw [← hψ.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  exact ⟨minpoly _ z, minpoly.monic hz', minpoly.isIntegrallyClosed_dvd hz' hW, minpoly.aeval _ z⟩
/-- 用多元多项式定义 existsIsIntegralFunctionField。 -/ private def existsIsIntegralFunctionField {ι : Type} (f : κ → MvPolynomial ι K) : ι ⊕ κ → MvPolynomial (Option ι) K :=
  Sum.elim (fun l => X (some l)) (mvPolyAux_475 f)
/-- 证明 p.totalDegree ≤ g + 1 等条件。 -/ private lemma totalDegreeLeMvPoly_2 {ι : Type} [Fintype ι] {g : ℕ} (f : κ → MvPolynomial ι K)
    (hf : ∀ i, (f i).totalDegree ≤ g) {p : MvPolynomial (Option ι) K}
    (hp : p ∈ Submodule.span K (Set.range (existsIsIntegralFunctionField f))) :
    p.totalDegree ≤ g + 1 ∧ ∃ ℓ : MvPolynomial ι K, ℓ.totalDegree ≤ 1 ∧
      MvPolyTotalDegreeCond_52 (mvPolyAux_475 f) 0 (p - rename some ℓ) := by
  refine ⟨?_, ?_⟩
  · have hle : Submodule.span K (Set.range (existsIsIntegralFunctionField f)) ≤ restrictTotalDegree (Option ι) K (g + 1) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      rintro (l | i)
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        simp [existsIsIntegralFunctionField, totalDegree_X]
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, add_comm]
        exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (hf i)) 1
    exact (mem_restrictTotalDegree _ _ _).mp (hle hp)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp
    refine ⟨∑ l, a (Sum.inl l) • X l, ?_, fun i => C (a (Sum.inr i)), fun i => by simp, ?_⟩
    · exact (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun l _ => (totalDegree_smul_le _ _).trans (by simp [totalDegree_X]))
    · rw [Fintype.sum_sum_type]
      simp only [existsIsIntegralFunctionField, Sum.elim_inl, Sum.elim_inr, map_sum, map_smul, rename_X, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_C_mul, mul_comm]
/-- 证明条件 LiftCondHeightTransferCond。 -/ theorem hlocNoethHzero : LiftCondHeightTransferCond := by
  intro hlocNoeth hRD K ι κ _ _ _ _ g f hf hzeroA
  classical
  obtain ⟨u, hu⟩ := aevalEqOne f hzeroA
  obtain ⟨n, ψ, hind, hspanA, hint⟩ := hlocNoeth K (MvPolynomial (Option ι) K) (ι ⊕ κ) (existsIsIntegralFunctionField f)
    (mvPolyEqTop_2 f u hu)
  have hn : n = Fintype.card (Option ι) := nEqCard hind hint
  choose hNatDegreeEq_9 ℓ hℓ mvPolyAux_1038 using fun j => totalDegreeLeMvPoly_2 f hf (hspanA j)
  let e : Option ι ≃ Fin n := Fintype.equivFinOfCardEq hn.symm
  obtain ⟨W, hPolyGtMap, hNatDegreeEq, hOverEqAr⟩ := hRD K (Option ι) (g + 1)
    (fun o => o.elim (X none) fun o' => ψ (e o')) (Nat.succ_pos g) (by
      rintro (_ | o)
      · simp [totalDegree_X]
      · exact hNatDegreeEq_9 _)
  set E := (Fintype.card (Option ι) + 1) * (g + 1) ^ Fintype.card (Option ι) with hE
  set W₂ := rename (Option.map e) W with hW₂
  have hRenameInjectiveDistinct_2 : W₂ ≠ 0 := fun h => hPolyGtMap (rename_injective _ (Option.map_injective e.injective) (by
    rw [← hW₂, h, map_zero]))
  have hTotalDegreeEqTotalDegreeRenameLe : W₂.totalDegree ≤ E := (totalDegree_rename_le _ _).trans hNatDegreeEq
  have hAevalEq_104 : aeval (fun o : Option (Fin n) => o.elim (X none) ψ) W₂ = 0 := by
    have hcomp : ((fun o : Option (Fin n) => o.elim (X none) ψ) ∘ Option.map e) =
        fun o => o.elim (X none) fun o' => ψ (e o') := by
      funext o
      cases o <;> rfl
    rw [hW₂, aeval_rename, hcomp]
    exact hOverEqAr
  have heval : ∀ p : MvPolynomial (Option (Fin n)) K,
      (optionEquivLeft K (Fin n) p).eval₂ (aeval ψ).toRingHom (X none) =
        aeval (fun o : Option (Fin n) => o.elim (X none) ψ) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [optionEquivLeft_C]
    | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
    | mul_X p o hp =>
      rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
      cases o with
      | none => rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
      | some j =>
        rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]
        exact congrArg _ (aeval_X ψ j)
  obtain ⟨m, hm, hdvd, oneLeExpExp⟩ := monicEqZero_10 hind (hint.isIntegral (X none))
    ((heval W₂).trans hAevalEq_104)
  have hMinpolyEq_6 : ∀ k ≤ m.natDegree, (m.coeff k).totalDegree + k ≤ E := by
    set m' := (optionEquivLeft K (Fin n)).symm m with hm'
    have hTotalDegreeEqBy_7 : m'.totalDegree ≤ W₂.totalDegree := by
      obtain ⟨q, hq⟩ := hdvd
      have hOptionEquivLeftEq : W₂ = m' * (optionEquivLeft K (Fin n)).symm q := by
        rw [hm', ← map_mul, ← hq, AlgEquiv.symm_apply_apply]
      have hq0Aux : (optionEquivLeft K (Fin n)).symm q ≠ 0 := fun h => hRenameInjectiveDistinct_2 (by rw [hOptionEquivLeftEq, h, mul_zero])
      have hm0 : m' ≠ 0 := fun h => hRenameInjectiveDistinct_2 (by rw [hOptionEquivLeftEq, h, zero_mul])
      rw [hOptionEquivLeftEq, totalDegree_mul_of_isDomain hm0 hq0Aux]
      omega
    have hcoe : optionEquivLeft K (Fin n) m' = m := AlgEquiv.apply_symm_apply _ _
    intro k hk
    have hnatImpl := natDegree_optionEquivLeft K m'
    rw [hcoe] at hnatImpl
    have injRingHom : k ≤ m'.totalDegree := (hk.trans_eq hnatImpl).trans (degreeOf_le_totalDegree _ _)
    have := totalDegree_coeff_optionEquivLeft_add_le K (Fin n) m' k injRingHom
    rw [hcoe] at this
    omega
  obtain ⟨h, hh, hsum⟩ := mvPolyEqOne_14 f ψ ℓ hNatDegreeEq_9 hℓ mvPolyAux_1038 m hm hMinpolyEq_6 oneLeExpExp
  refine ⟨h, fun i => (hh i).trans (le_of_eq ?_), hsum⟩
  simp only [hE, arithmeticAux_41, Fintype.card_option]
  ring
end Arithmetic.PolynomialElimination
end
end

/- P.M75655 -/
section
noncomputable section
namespace Arithmetic.PolynomialElimination
namespace InfiniteIsDomainCond
open scoped Polynomial
section Poly
variable {B : Type*} [CommRing B]
/-- 化简左端为 ∏ i ∈ s, (g i).coeff (e i)。 -/ theorem coeffEq_136 {ι : Type*} (s : Finset ι) (g : ι → B[X]) (e : ι → ℕ)
    (h : ∀ i ∈ s, (g i).natDegree ≤ e i) :
    (∏ i ∈ s, g i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (g i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    exact (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 证明所列各项次数条件。 -/ theorem mvPolyEq_181 {σ K : Type*} [Fintype σ] [CommRing K] (f : K →+* B) (w : σ → B) (μ : σ → K)
    (P : MvPolynomial σ K) :
    (MvPolynomial.eval₂ (Polynomial.C.comp f)
        (fun i => Polynomial.C (f (μ i)) * Polynomial.X + Polynomial.C (w i)) P).natDegree ≤ P.totalDegree ∧
      (MvPolynomial.eval₂ (Polynomial.C.comp f)
        (fun i => Polynomial.C (f (μ i)) * Polynomial.X + Polynomial.C (w i)) P).coeff P.totalDegree =
        f (MvPolynomial.eval μ (MvPolynomial.homogeneousComponent P.totalDegree P)) := by
  set L : σ → B[X] := fun i => Polynomial.C (f (μ i)) * Polynomial.X + Polynomial.C (w i)
  have hL : ∀ i, (L i).natDegree ≤ 1 := fun i => by simp only [L]; compute_degree
  have hL1Aux : ∀ i, (L i).coeff 1 = f (μ i) := fun i => by simp [L]
  have hmonAux : ∀ m : σ →₀ ℕ, (∏ i, L i ^ m i).natDegree ≤ m.degree ∧
      (∏ i, L i ^ m i).coeff m.degree = ∏ i, f (μ i) ^ m i := by
    intro m
    have hb : ∀ i ∈ Finset.univ, (L i ^ m i).natDegree ≤ m i * 1 :=
      fun i _ => Polynomial.natDegree_pow_le_of_le _ (hL i)
    rw [Finsupp.degree_eq_sum]
    refine ⟨(Polynomial.natDegree_prod_le _ _).trans (by simpa using Finset.sum_le_sum hb), ?_⟩
    have h2 := coeffEq_136 Finset.univ (fun i => L i ^ m i) (fun i => m i * 1) hb
    simp only [mul_one] at h2
    rw [h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h3 := Polynomial.coeff_pow_of_natDegree_le (m := m i) (hL i)
    rwa [mul_one, hL1Aux] at h3
  have hdegAux : ∀ m ∈ P.support, m.degree ≤ P.totalDegree := fun m hm => by
    rw [Finsupp.degree_apply]; exact MvPolynomial.le_totalDegree hm
  rw [MvPolynomial.eval₂_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((hmonAux m).1.trans (hdegAux m hm)), ?_⟩
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [RingHom.comp_apply, Polynomial.coeff_C_mul]
  split_ifs with hd
  · rw [← hd, (hmonAux m).2, MvPolynomial.eval_monomial, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    simp [map_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact (hmonAux m).1.trans_lt (lt_of_le_of_ne (hdegAux m hm) hd)
end Poly
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
/-- 证明整性。 -/ theorem isIntegralAux_47 {σ : Type*} [Fintype σ] (R : Subalgebra K A) (w : σ → R) (μ : σ → K) (t : A)
    (P : MvPolynomial σ K) (hP : MvPolynomial.aeval (fun i => (w i : A) + μ i • t) P = 0)
    (hμ : MvPolynomial.eval μ (MvPolynomial.homogeneousComponent P.totalDegree P) ≠ 0) : IsIntegral R t := by
  obtain ⟨hdegAux, hcoeff⟩ := mvPolyEq_181 (algebraMap K R) w μ P
  set c := MvPolynomial.eval μ (MvPolynomial.homogeneousComponent P.totalDegree P)
  set Q := MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K R))
    (fun i => Polynomial.C (algebraMap K R (μ i)) * Polynomial.X + Polynomial.C (w i)) P
  have h1 : (Polynomial.aeval t : R[X] →ₐ[R] A).toRingHom.comp (Polynomial.C.comp (algebraMap K R)) =
      algebraMap K A := by
    ext a; simp
  have h2 : (Polynomial.aeval t : R[X] →ₐ[R] A).toRingHom ∘
      (fun i => Polynomial.C (algebraMap K R (μ i)) * Polynomial.X + Polynomial.C (w i)) =
      fun i => (w i : A) + μ i • t := by
    funext i; simp [Algebra.smul_def, add_comm]
  have hQ : Polynomial.aeval t Q = 0 := by
    rw [← hP, MvPolynomial.aeval_def, ← h1, ← h2]
    exact MvPolynomial.eval₂_comp_left _ _ _ _
  refine ⟨Polynomial.C (algebraMap K R c⁻¹) * Q, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
    ((Polynomial.natDegree_C_mul_le _ _).trans hdegAux) ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hμ, map_one]
  · rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def t Q, hQ, mul_zero]
/-- 选取 μ 使 MvPolynomial.eval μ Q ≠ 0。 -/ theorem evalNeZero [Infinite K] {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (j : σ) :
    ∃ μ : σ → K, MvPolynomial.eval μ Q ≠ 0 ∧ μ j ≠ 0 := by
  by_contra h
  push Not at h
  refine mul_ne_zero hQ (MvPolynomial.X_ne_zero j) (MvPolynomial.funext fun μ => ?_)
  by_cases hq : MvPolynomial.eval μ Q = 0
  · simp [hq]
  · simp [h μ hq]
/-- 证明左端非零。 -/ theorem mvPolyNeZero_5 {σ : Type*} {P : MvPolynomial σ K} (hP : P ≠ 0) :
    MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P.support
    (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hP)) (fun s => s.sum fun _ e => e)
  intro h
  have h1 := congrArg (fun p : MvPolynomial σ K => p.coeff m) h
  have hd : m.degree = P.totalDegree := by rw [MvPolynomial.totalDegree, hmax, Finsupp.degree_apply]; rfl
  simp [MvPolynomial.coeff_homogeneousComponent, hd] at h1
  exact MvPolynomial.mem_support_iff.mp hm h1
/-- 证明整性。 -/ theorem isIntegralAux_92 {R S : Subalgebra K A} (hR : ∀ r ∈ R, IsIntegral S r) {x : A}
    (hx : IsIntegral R x) : IsIntegral S x := by
  let φ : R →+* integralClosure S A :=
    { toFun := fun r => ⟨r, (mem_integralClosure_iff S A).mpr (hR r r.2)⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h : IsIntegral (integralClosure S A) x :=
    IsIntegral.map_of_comp_eq φ (RingHom.id A) (by ext; rfl) hx
  exact isIntegral_trans x h
/-- 证明整性。 -/ theorem isIntegralAux_3 {S : Subalgebra K A} {x : A} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : S))
/-- 选取 m 等，使所列约束同时成立。 -/ theorem algebraicIndependentMemAdjoin_2 [Infinite K] [Nontrivial A] (n : ℕ) : ∀ z : Fin n → A, ∃ (m : ℕ) (ψ : Fin m → A),
    AlgebraicIndependent K ψ ∧ (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧
      ∀ x ∈ Algebra.adjoin K (Set.range z), IsIntegral (Algebra.adjoin K (Set.range ψ)) x := by
  induction n with
  | zero =>
    intro z
    exact ⟨0, z, algebraicIndependent_empty_type, fun i => Submodule.subset_span ⟨i, rfl⟩,
      fun _ hx => isIntegralAux_3 hx⟩
  | succ k ih =>
    intro z
    by_cases hz : AlgebraicIndependent K z
    · exact ⟨k + 1, z, hz, fun i => Submodule.subset_span ⟨i, rfl⟩, fun _ hx => isIntegralAux_3 hx⟩
    obtain ⟨P, hP0, hP⟩ : ∃ P, P ≠ 0 ∧ MvPolynomial.aeval z P = 0 := by
      rw [algebraicIndependent_iff] at hz
      push Not at hz
      obtain ⟨p, h1, h2⟩ := hz
      exact ⟨p, h2, h1⟩
    obtain ⟨μ, hμ, hlast⟩ := evalNeZero (mvPolyNeZero_5 hP0) (Fin.last k)
    set t := (μ (Fin.last k))⁻¹ • z (Fin.last k) with adicAbvAddLeMax_2
    set z' : Fin k → A := fun i => z i.castSucc - μ i.castSucc • t
    obtain ⟨m, ψ, hind, hspanA, hint⟩ := ih z'
    have hSubmodEq_57 : ∀ i, z' i ∈ Submodule.span K (Set.range z) := fun i =>
      Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    refine ⟨m, ψ, hind, fun i => Submodule.span_le.mpr (Set.range_subset_iff.mpr hSubmodEq_57) (hspanA i), ?_⟩
    set R := Algebra.adjoin K (Set.range z')
    have hw : ∀ i, z i - μ i • t ∈ R := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [adicAbvAddLeMax_2, smul_smul, mul_inv_cancel₀ hlast, one_smul, sub_self]
        exact R.zero_mem
      | cast i => exact Algebra.subset_adjoin ⟨i, rfl⟩
    have ht : IsIntegral R t := by
      refine isIntegralAux_47 R (fun i => ⟨_, hw i⟩) μ t P ?_ hμ
      simpa only [sub_add_cancel] using hP
    have hLogLeR_2 : ∀ x ∈ Algebra.adjoin K (Set.range z), IsIntegral R x := by
      intro x hx
      refine (Algebra.adjoin_le (S := (integralClosure R A).restrictScalars K)
        (Set.range_subset_iff.mpr fun i => ?_) hx : x ∈ integralClosure R A)
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff, ← sub_add_cancel (z i) (μ i • t)]
      exact (isIntegralAux_3 (hw i)).add (ht.smul _)
    exact fun x hx => isIntegralAux_92 hint (hLogLeR_2 x hx)
end InfiniteIsDomainCond
/-- 证明条件 InfiniteIsDomainCond。 -/ theorem existsEquivFinRange : InfiniteIsDomainCond := by
  intro K A ι _ _ _ _ _ _ z hz
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hr : Set.range (z ∘ e.symm) = Set.range z := e.symm.surjective.range_comp z
  obtain ⟨m, ψ, hind, hspanA, hint⟩ := InfiniteIsDomainCond.algebraicIndependentMemAdjoin_2 (K := K) n (z ∘ e.symm)
  refine ⟨m, ψ, hind, fun i => hr ▸ hspanA i, ⟨fun x => hint x ?_⟩⟩
  rw [hr, hz]
  exact Algebra.mem_top
end Arithmetic.PolynomialElimination
end
end

/- P.M05848 -/
section
noncomputable section
namespace Arithmetic.PolynomialElimination
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
namespace HtTransferA
/-- 估计有限和的上界。 -/ theorem supportBound_8 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P - Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset (support_sub σ P Q)
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _
    _ = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs + ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ = _ := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm
/-- 给出有限和的等价表达式。 -/ theorem supportEq_9 {σ : Type} (P : MvPolynomial σ ℤ) (u : σ) :
    ∑ a ∈ (P * X u).support, ((P * X u).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]
/-- 证明 (P * X u - 1) 满足规模界 e。 -/ theorem boundedDegree_59 {σ : Type} {e : ℕ} (he : 1 ≤ e) {P : MvPolynomial σ ℤ} (hP : BddDegA (e - 1) P)
    (u : σ) : BddDegA e (P * X u - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hP
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (by simp)), ?_⟩
  · rw [totalDegree_X]
    have := hP.1
    omega
  · refine (supportBound_8 _ _).trans ?_
    rw [supportEq_9]
    have h1 : ∑ a ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff a).natAbs ≤ 1 := by
      simp
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h3 := hP.2
    rw [pow_succ]
    omega
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩
/-- 证明 (rename f P) 满足规模界 g。 -/ theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (f : σ → τ) :
    BddDegA g (rename f P) :=
  (boundedDegree_2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f
/-- 证明 1 ≤ arithmeticAux_13 M g。 -/ theorem oneBound_215 (M g : ℕ) : 1 ≤ arithmeticAux_13 M g :=
  Nat.one_le_pow _ _ (by omega)
/-- 证明 g ≤ arithmeticAux_13 M g。 -/ theorem gBound_5 (M g : ℕ) : g ≤ arithmeticAux_13 M g :=
  (by omega : g ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)
/-- 按构造子分别给出 mvPolyAux_887 的值。 -/ def mvPolyAux_887 {σ γ κ' : Type} (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (R : Finset (MvPolynomial γ ℤ))
    (μ : MvPolynomial γ ℤ) : κ' ⊕ (R ⊕ Unit) → MvPolynomial (σ ⊕ (γ ⊕ Unit)) ℤ
  | .inl i => rename (Sum.map id Sum.inl) (V i)
  | .inr (.inl r) => rename (Sum.inr ∘ Sum.inl) r.1
  | .inr (.inr _) => rename (Sum.inr ∘ Sum.inl) μ * X (Sum.inr (Sum.inr ())) - 1
/-- 证明两组条件等价。 -/ theorem aevalIff_60 {σ γ κ' Ω : Type} [CommRing Ω] (V : κ' → MvPolynomial (σ ⊕ γ) ℤ)
    (R : Finset (MvPolynomial γ ℤ)) (μ : MvPolynomial γ ℤ) (t : σ → Ω) (y : γ ⊕ Unit → Ω) :
    (∀ i, aeval (Sum.elim t y) (mvPolyAux_887 V R μ i) = 0) ↔
      (∀ i, aeval (Sum.elim t (y ∘ Sum.inl)) (V i) = 0) ∧ (∀ r ∈ R, aeval (y ∘ Sum.inl) r = 0) ∧
        aeval (y ∘ Sum.inl) μ * y (Sum.inr ()) = 1 := by
  have e1 : Sum.elim t y ∘ Sum.map id Sum.inl = Sum.elim t (y ∘ Sum.inl) := by
    funext x
    cases x <;> rfl
  have e2 : Sum.elim t y ∘ (Sum.inr ∘ Sum.inl) = y ∘ Sum.inl := rfl
  simp only [Sum.forall, mvPolyAux_887, aeval_rename, e1, e2, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
    Sum.elim_inr, Subtype.forall]
  constructor
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, hy ()⟩
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, fun _ => hy⟩
/-- 用结构映射定义 baseChangeToAffine。 -/ def baseChangeToAffine (σ : Type) : σ → AlgebraicClosure (FractionRing (MvPolynomial σ ℚ)) :=
  ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).comp (algebraMap (MvPolynomial σ ℚ) _)).toRatAlgHom ∘ X
/-- 证明代数无关性。 -/ theorem algebraicIndependent_33 (σ : Type) : AlgebraicIndependent ℚ (baseChangeToAffine σ) :=
  (algebraicIndependent_X σ ℚ).map'
    ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).injective.comp (IsFractionRing.injective _ _))
/-- 证明 aeval t P 非零。 -/ theorem mvPolyNeZero {σ Ω : Type} [Field Ω] [CharZero Ω] {t : σ → Ω} (ht : AlgebraicIndependent ℚ t)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h
  apply hP
  have h' : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  exact map_injective _ (algebraMap ℤ ℚ).injective_int ((ht h').trans (map_zero _).symm)
end HtTransferA
open HtTransferA in
/-- 证明条件 HeightTransferCond。 -/ theorem oneBoundBddDegree : HeightTransferCond := by
  intro injectiveAlgebraMap_27 σ γ ι κ κ' _ _ _ _ M g V Y _ hι hV hY hgen Ω _ _ _ t c hVc
  obtain ⟨μ, R, hμ, hNormBound_3, hR, hIndepE⟩ := injectiveAlgebraMap_27 γ ι κ Ω M g Y c hι hY
  have he := oneBound_215 M g
  have hB : ∀ i, BddDegA (arithmeticAux_13 M g) (mvPolyAux_887 V R μ i) := by
    rintro (i | r | _)
    · exact boundedDegreeRename (boundedDegree (gBound_5 M g) (hV i)) _
    · exact boundedDegreeRename (hR r.1 r.2).1 _
    · exact boundedDegree_59 he (boundedDegreeRename hμ _) _
  have hcard : card (γ ⊕ Unit) ≤ M + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  have aevalElim_16 : AevalElimCond (mvPolyAux_887 V R μ) t :=
    ⟨Sum.elim c fun _ => (aeval c μ)⁻¹, (aevalIff_60 V R μ t _).2
      ⟨hVc, fun r hr => (hR r hr).2, mul_inv_cancel₀ hNormBound_3⟩⟩
  obtain ⟨μs, hiEndNNReal, -, hμst, hRs, hS⟩ := injectiveAlgebraMap_27 σ (γ ⊕ Unit) _ Ω (M + 1) _ (mvPolyAux_887 V R μ) t hcard hB
  by_cases hex : ∃ r ∈ hiEndNNReal, r ≠ 0
  · obtain ⟨r, hr, hr0⟩ := hex
    exact Or.inl ⟨r, hr0, (hRs r hr).1, (hRs r hr).2⟩
  push Not at hex
  right
  have hμs : μs ≠ 0 := by
    rintro rfl
    simp at hμst
  have hgen' := algebraicIndependent_33 σ
  obtain ⟨y, hy⟩ := (hS _ (baseChangeToAffine σ) (mvPolyNeZero hgen' hμs)
    (fun r hr => by rw [hex r hr, map_zero])).2 aevalElim_16
  obtain ⟨hOneEq_21, natAddAux_5, hNormEqLtOfLeOfLt_5⟩ := (aevalIff_60 V R μ _ y).1 hy
  exact (hIndepE _ (y ∘ Sum.inl) (left_ne_zero_of_mul_eq_one hNormEqLtOfLeOfLt_5) natAddAux_5).1 (hgen _ _ _ hgen' hOneEq_21)
end Arithmetic.PolynomialElimination
end
end

end
