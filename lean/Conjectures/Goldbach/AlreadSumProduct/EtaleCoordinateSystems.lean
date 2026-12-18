import Conjectures.Goldbach.AlreadSumProduct.DegreeOneTransfer2
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent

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

/-! 在平展坐标下检验导子的相容性。对超越基构造并延拓对偶导子。通过子式控制切向量的高度。 -/

/- P.M66245 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 汇集 indep、base 等数据。 -/ structure Sized (g : ℕ) (X : FieldCharZeroCharZeroContractionData) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)
/-- 规定 S.card ≤ g 等条件。 -/ def FewOptimal (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, AlgOfSize g y x
variable (G : ℕ → ℕ)
/-- 要求存在 K 等，使所列约束同时成立。 -/ def CharZeroMvPolyCond_5 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), AevalPderivCond T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t
/-- 规定条件 AevalPderivCond T ρ w。 -/ def MvPolySpecialisesCond : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) → AevalPderivCond T ρ x → AevalPderivCond T ρ w
/-- 要求存在 X 等，使所列约束同时成立。 -/ def CharZeroMvPolyCond_17 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPIsLeft σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → S.CardAbs g → Tangent ρ x v → S.RelativeAt c (x ∘ .inl) →
    ∃ (X : FieldCharZeroCharZeroContractionData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized (G g) X (S.vEqAlgIndependent c' (x' ∘ .inl)) c' x' ∧ Specialises (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0
/-- 要求存在满足所列约束的 evalEqPoly。 -/ def ArithRelativeFormCond_2 : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ evalEqPoly : Basis σ K (Derivation ℚ K K), Tangent ρ x fun s l => evalEqPoly s (x l)
/-- 要求存在 h 使 BddDegA (G g) h。 -/ def FamGenCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.FamA g w →
  gen w = ⊤ → FewOptimal g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, BddDegA (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h ≠ 0 →
      ∃ z : PtA E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l
/-- 要求存在 𝒢 使 FewOptimal (G g) E.y 𝒢。 -/ def FamGenCond_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.FamA g w → FewOptimal g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, FewOptimal (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))
/-- 规定加入新坐标后的代数关系界。 -/ def DerivationSizedCond : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), Sized g X y c w → (∀ j, AlgOfSize g y (D (c j))) →
  (∀ i, AlgOfSize g y (D (X.T i))) → ∀ x, AlgOfSize g y x → AlgOfSize (G g) y (D x)
/-- 要求存在 ϑ 等，使所列约束同时成立。 -/ def SizedPolyCond : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), AlgOfSize (G g) y ϑ ∧ NatDegreeBddDegreeCond (G g) W ∧ W.Monic ∧
      evalDerivation c X.T ϑ W = 0 ∧ evalDerivation c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ DegreeEvalDerivationCond c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, AlgOfSize g' y x → ∃ q a, BddDegA (G g') q ∧ NatDegreeBddDegreeCond (G g') a ∧ derivationAux_2 c X.T q ≠ 0 ∧
        derivationAux_2 c X.T q * x = evalDerivation c X.T ϑ a
/-- 要求存在 P 使 BddDegA (G g) P。 -/ def SizedAlgOfSizeCond : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, AlgOfSize g y (η i) ∧ AlgOfSize g y (η' i)) → matrixDet_2 X.D η ≠ 0 → matrixDet_2 X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, BddDegA (G g) P ∧
      derivationAux_2 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      matrixDet_2 X.D η' * η' i₀ * derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(matrixDet_2 X.D η * η i₀ * derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))
/-- 要求存在 B' 等，使所列约束同时成立。 -/ def MatrixDetRootCond : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ matrixDet_2 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, matrixDet_2 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π
/-- 要求存在 Φ 等，使所列约束同时成立。 -/ def SizedCardCond_2 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : BinGauss γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      CardBddDegreeCond (G g) 𝓜 ∧ AlgOfSize (G g) y ϑ ∧ (∀ f, AlgOfSize (G g) y (v f)) ∧
      AevalCondIsUnitCond 𝓜 (evalEqZero_4 c) ∧ AevalCondIsUnitCond_2 𝓜 (evalEqZero_4 c) ∧
      derivationAux_2 c X.T 𝓜.dl ≠ 0 ∧ evalDerivation c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, derivationAux_2 c X.T 𝓜.dl * v f = evalDerivation c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.primrecGtUnpair2 β') * matrixDet_2 X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π
/-- 要求存在 𝒢 使 FewOptimal (G g) y 𝒢。 -/ def SizedCardCond : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : PtA X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          MvPolyAevalCond_2 (G g₁) (r * J) fun i => z.val (X.T i)
/-- 要求存在 k 等，使所列约束同时成立。 -/ def GenCharZeroCond : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, DerivationCharZeroTheory.ArithCond_47 X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (DerivationCharZeroTheory.matrixDet evalEqPoly u)
/-- 要求存在 S 使 FewOptimal (G g) E.y S。 -/ def FamAlgOfSizeCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.FamA g c → E.FamA g y → AlgOfSize g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, FewOptimal (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : PtA E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)
/-- 要求存在 ψ 等，使所列约束同时成立。 -/ def SizedCharZeroCond : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, matrixDet_2 evalEqPoly (u a) ≠ 0 ∧ AlgOfSize g y (ι (matrixDet_2 evalEqPoly (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), FewOptimal (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : PtA X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (matrixDet_2 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (matrixDet_2 evalEqPoly (u a)))) ≤ G g * m * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (matrixDet_2 evalEqPoly (u a)))) ≤ m * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))))
/-- 要求存在 𝒢 使 FewOptimal (G g) y 𝒢。 -/ def SizedCharZeroCond_2 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, matrixDet_2 evalEqPoly (u a) ≠ 0 ∧ AlgOfSize g y (ι (matrixDet_2 evalEqPoly (u a)))) →
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : PtA X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          infinitePlaceMult (fun β => z.val (ι (matrixDet_2 evalEqPoly (u β)))) (fun β i => z.val (ι (u β i))) a b →
          MvPolyAevalCond_2 (G g) (r * J) fun i => z.val (X.T i)
/-- 规定条件 CharZeroMvPolyCond_17 G'。 -/ def DualCondLiftCond_5 : Prop := DualCond_2 → CharZeroMvPolyCond_5 → MvPolySpecialisesCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  CharZeroMvPolyCond_17 G'
/-- 规定条件 ArithRelativeFormCond_2。 -/ def DualCondLiftCond_4 : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → ArithRelativeFormCond_2
/-- 规定条件 FamGenCond G'。 -/ def LiftCond_33 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamGenCond G'
/-- 规定条件 FamGenCond_2 G'。 -/ def LiftCond_52 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → NumFieldQuotOfSizeCond G → FamGenCond_2 G'
/-- 规定条件 DerivationSizedCond G'。 -/ def LiftCond_77 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationSizedCond G'
/-- 规定条件 SizedPolyCond G'。 -/ def LiftCond_29 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → SizedPolyCond G'
/-- 规定条件 SizedAlgOfSizeCond G'。 -/ def LiftCond_89 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → SizedAlgOfSizeCond G'
/-- 规定条件 MatrixDetRootCond。 -/ def LiftCond_74 : Prop := MatrixDetCond_12 → MatrixDetRootCond
/-- 规定条件 SizedCardCond_2 G'。 -/ def LiftCond_61 : Prop := CharZeroIntermediateFieldCond_8 → MvPolyPolyCond → ModelAevalCondCond → MatrixDetRootCond →
  ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationSizedCond G → SizedPolyCond G → SizedAlgOfSizeCond G → SizedCardCond_2 G'
/-- 规定条件 SizedCardCond G'。 -/ def LiftEffectiveFormCond : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → SizedCardCond_2 G → ModelIdealCond_2 G → SizedCardCond G'
/-- 规定条件 GenCharZeroCond。 -/ def LiftCond_59 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → GenCharZeroCond
/-- 规定条件 FamAlgOfSizeCond G'。 -/ def LiftCond_92 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamAlgOfSizeCond G'
/-- 规定条件 SizedCharZeroCond G'。 -/ def LiftCond_56 : Prop := GenCharZeroCond → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_22 → DerivationCharZeroTheory.CharZeroDerivationCond_11 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 →
  ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationSizedCond G → FamAlgOfSizeCond G → SizedCharZeroCond G'
/-- 规定条件 SizedCharZeroCond_2 G'。 -/ def LiftEffectiveFormCond_2 : Prop := CharZeroH.NumFieldAbsValCond_2 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamGenCond_2 G →
  SizedCharZeroCond G → SizedCardCond G → SizedCharZeroCond_2 G'
/-- 规定条件 MvPolyCardCond_22 G'。 -/ def EffectiveFormLiftCond_4 : Prop := ArithRelativeFormCond_2 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → MvPolyCardCond_9 G → CharZeroMvPolyCond_17 G →
  FamGenCond G → SizedCharZeroCond_2 G → MvPolyCardCond_22 G'
end Arithmetic.V.EffectiveForm.Field
end
end

/- P.M34581 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm.Field Arithmetic.V.valAuxL Arithmetic.V.MatrixLinearIndependentCondition
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_26 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, BddDegA g (ρ i)) → (∀ k, BddDegA g (p k) ∧ BddDegA g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDet_3 u v' (a w) ≠ 0) → (∀ w, matrixDet_3 u v' (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 要求存在 a 等，使所列约束同时成立。 -/ def SystemLeadCond_4 : Prop := ∀ (S : EquationSystem) (lead : S.B → S.σ), S.InlLeadCond_2 lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.InlLeadCond lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixLead lead x v (a w) ≠ 0) ∧ (∀ w, S.matrixLead lead x v (b w) ≠ 0) ∧
      logHeight (S.inlAux_3 v) ≤ infinitePlaceMult (S.matrixLead lead x v) (S.inlAux_8 lead x) a b +
        ∑ s, IsWeightedHomogLogHeightTheory.logHeightAux S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F
/-- 规定有界非零多项式关系的存在性。 -/ def SystemLeadCond : Prop := ∀ (S : EquationSystem) (lead : S.B → S.σ) (g : ℕ), S.InlLeadCond_2 lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.InlLeadCond lead x →
    (Exceptional g fun t : S.LeadInlCarrier lead => x (.inl t)) → S.Exceptional (G g) x
/-- 规定 NumFieldOrderReductionCond_2 的适用条件。 -/ def SystemLeadCond_5 : Prop := ∀ (S : EquationSystem) (lead : S.B → S.σ) (n : ℕ), S.InlLeadCond_2 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, IsWeightedHomogLogHeightTheory.MatDer S.β n (S.ρ i)) → S.NumFieldOrderReductionCond_2 lead (1 / (n + 1)) (G n) fun d => G (n + d)
/-- 规定条件 S.NumRk5 ε e C。 -/ def SystemLeadCond_6 : Prop := ∀ (S : EquationSystem) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.InlLeadCond_2 lead → S.NumFieldOrderReductionCond_2 lead ε e C) → S.NumRk5 ε e C
/-- 要求存在 M 等，使所列约束同时成立。 -/ def MvPolyCardCond_12 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ BddDegA g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ BddDegA (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)
/-- 限制 m * logHeight x 的上界。 -/ def MvPolyCardCond_20 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ BddDegA g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F
/-- 规定 evalEqPoly 的适用条件。 -/ def ArithEffectiveFormCond (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.evalEqPoly j (P.x (T i)) = if i = j then 1 else 0
/-- 要求存在满足条件的有限集 𝒢。 -/ def PairCardCond : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgIndependentAlgOfSize g P T → ArithEffectiveFormCond P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FewOptimal (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 要求存在 n 等，使所列约束同时成立。 -/ def PairQuotOfSizeCond : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f), f ≠ 0 → AlgIndependentAlgOfSize g P T → ArithEffectiveFormCond P T → DenBddDegreeCond g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ FewOptimal (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDet (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (valuationSubringAux_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
        NumFieldFinitePlaceValData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a)))
          (fun a i => z.val (u a i)) (AevalDegCond P fun b => z.val (P.x b)) valuationSubringAux_10 finitePlace_19
/-- 规定所列情形至少成立一种。 -/ def PairMvPolyCond_2 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), ArithEffectiveFormCond P T → AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 →
    (∀ i, BddDegA g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumVal y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 规定条件 MvPolyCardCond_4 G' (atSum G')。 -/ def LiftCond_13 : Prop := CharZeroH.NumFieldInfinitePlaceCond_2 → ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G → MvPolyCardCond_9 G → MvPolyCardCond_25 G →
  MvPolyCardCond_4 G' (atSum G')
/-- 规定条件 MvPolyCardCond_26 G'。 -/ def LiftCond_26 : Prop := ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G → MvPolyCardCond_4 G (atSum G) → MvPolyCardCond_26 G'
/-- 规定条件 SystemLeadCond_4 G'。 -/ def LiftCond_34 : Prop := ∀ G G', Lift G G' → SystemLeadCond_4 G'
/-- 规定条件 SystemLeadCond G'。 -/ def LiftCond_46 : Prop := ∀ G G', Lift G G' → SystemLeadCond G'
/-- 规定条件 SystemLeadCond_5 G'。 -/ def LiftCond_23 : Prop := SystemOrderReductionHypotheses → ∀ G G', Lift G G' → MvPolyCardCond_26 G → SystemLeadCond_4 G →
  SystemLeadCond G → SystemLeadCond_5 G'
/-- 规定 MvPolyCardCond_3 的适用条件。 -/ def LiftCond_27 : Prop := SystemLeadCond_6 → ∀ G G', Lift G G' → SystemLeadCond_5 G → IsWeightedHomogLogHeightTheory.MvPolyCardCond_3 G' (atSum G')
/-- 规定条件 NumFieldExceptionalCond G' (atSum G')。 -/ def LiftCond_22 : Prop := ∀ G G', Lift G G' → MvPolyCardCond_26 G → NumFieldExceptionalCond G' (atSum G')
/-- 规定条件 UnivGcdCond_2 G' G'。 -/ def LiftCond_94 : Prop := ∀ G G', Lift G G' → NumFieldExceptionalCond G (atSum G) → UnivGcdCond_2 G' G'
/-- 规定条件 MvPolyCardCond_12 G'。 -/ def LiftCond_44 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → MvPolyCardCond_12 G'
/-- 规定条件 MvPolyCardCond_20 G'。 -/ def LiftCond_48 : Prop := ∀ G G', Lift G G' → MvPolyCardCond_12 G → MvPolyCardCond_20 G'
/-- 规定条件 MvPolyIsHomogCond_11 G' (atSum G')。 -/ def LiftCond_28 : Prop := ∀ G G', Lift G G' → MvPolyCardCond_20 G → IsWeightedHomogLogHeightTheory.MvPolyCardCond_3 G (atSum G) →
  MvPolyIsHomogCond_11 G' (atSum G')
/-- 规定条件 PairCardCond G'。 -/ def LiftDualCondCond_2 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamGenCond_2 G → MvPolyCardCond_4 G (atSum G) →
  PairCardCond G'
/-- 规定条件 PairQuotOfSizeCond G'。 -/ def LiftDualCondCond_3 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → PairQuotOfSizeCond G'
/-- 规定条件 PairMvPolyCond_2 G'。 -/ def LiftDualCondCond : Prop := NumFieldFinitePlaceCond_3 → PairNumFieldCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamGenCond G →
  PairQuotOfSizeCond G → PairCardCond G → PairMvPolyCond_2 G'
/-- 规定条件 AbcStatementPairCond G (atSum G)。 -/ def DualCondCond : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → ∀ G, PairMvPolyCond_2 G → AbcStatementPairCond G (atSum G)
end Arithmetic.V.EffectiveForm.HeightBounds
end
end

/- P.M72369 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.RationalAbc
open Arithmetic.V.RationalAbc.ModularFormHeights (surjIffVal)
open Fintype (card)
/-- 规定 f⁻¹ ∈ z.A。 -/ def SubmonoidEtaleCoordinatesIsOpenData {K F : Type} [Field K] [Field F] (z : PtA K F) : Prop := ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A
/-- 规定 f ∈ z.A。 -/ def AlgOfSizeCond (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : PtA K F) : Prop :=
  ∀ f, AlgOfSize e y f → f ∈ z.A
/-- 汇集 γ、ι 等数据。 -/ structure EtaleCoord : Type 1 extends FieldCharZeroCharZeroContractionData where
  γ : Type
  ι : Type
  [primesAux_27 : Fintype γ]
  [primesAux_28 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : PtA K ℚ
  isLocal : SubmonoidEtaleCoordinatesIsOpenData z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType72369 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection72369Aux1Part0 : projectionType72369 @EtaleCoord.primesAux_27 := @EtaleCoord.primesAux_27
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection72369Aux1Part1 : projectionType72369 @EtaleCoord.primesAux_28 := @EtaleCoord.primesAux_28
/-- 用指数函数定义 bound。 -/ def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1
/-- 取值为 ∑ q ∈ E, Real.log (q : ℕ)。 -/ def mass (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)
namespace EtaleCoord
variable (X : EtaleCoord)
/-- 取值为 Sum.elim (X.c ∘ X.j) X.T。 -/ def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T
/-- 规定所给表示的规模界。 -/ def CardAbs (g : ℕ) : Prop := Sized g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w
/-- 规定所列各项积条件。 -/ def EtaleCoordinatesCond_2 (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i, ht (X.z.val (X.T i)) ≤ g * J
/-- 规定 N ≤ J 等条件。 -/ def CharZeroH (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J
/-- 规定 Exceptional 的适用条件。 -/ def SystemLeadCond_3 (e : ℕ) (r : ℝ) : Prop := Exceptional e (X.z.val ∘ X.y) ∨ MvPolyAevalCond_2 e r (X.z.val ∘ X.T)
/-- 规定 X.CardAbs g 等条件。 -/ def DisjointSubgroupEquivCond (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.CardAbs g ∧ X.EtaleCoordinatesCond_2 g J ∧ ∃ g' ≥ g, X.CharZeroH (G g') J ∧ ¬ X.SystemLeadCond_3 (G g) (J / (g' + 1))
/-- 规定 X.CardAbs g 等条件。 -/ def MidMask (g e : ℕ) (J : ℝ) : Prop := X.CardAbs g ∧ X.EtaleCoordinatesCond_2 g J ∧ X.CharZeroH e J ∧ AlgOfSizeCond e X.y X.z
/-- 规定 FewOptimal g X.y Φ 等条件。 -/ def CharZero2 (g : ℕ) (Φ : Finset X.K) : Prop :=
  FewOptimal g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ
/-- 规定所列各项条件。 -/ def LinearIndependentCond (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, AlgOfSize g X.y (v a (X.T i))
/-- 规定 X.LinearIndependentCond g v 等条件。 -/ def SubmodSpanCond_7 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.LinearIndependentCond g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)
/-- 规定 elimPadicNorm w (X.z.val f) = 1。 -/ def CharZero4 (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → elimPadicNorm w (X.z.val f) = 1
/-- 用商定义 row。 -/ def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)
open Classical in
/-- 用基数定义 matrixDet_6。 -/ def matrixDet_6 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  addLeCard (surjIffVal w) fun f : Φ => if X.CharZero4 E w f then X.row v f else 0
/-- 取值为 ∑ᶠ w, Real.log (X.matrixDet_6 E Φ v w)。 -/ def intE (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.matrixDet_6 E Φ v w)
/-- 取值为 X.intE E Φ X.D - X.intE E Φ v。 -/ def intCoeff (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.intE E Φ X.D - X.intE E Φ v
/-- 要求存在 e 使 e.det ≠ 0。 -/ def MatrixDetCond_6 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.CharZero4 E w f → ∀ a, elimPadicNorm w ((e *ᵥ X.row v f) a) ≤ bound Λ w
/-- 要求存在 θ 使 θ ≠ 0。 -/ def BoundMatrixDetCond (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.CharZero4 E w (f k) ∧ elimPadicNorm w (c k) ≤ bound (-Λ) w) ∧ matrixDet_2 v f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a
/-- 要求存在 b 等，使所列约束同时成立。 -/ def AlgIndependentCond (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ (∀ k, AlgOfSize g X.y (t k)) ∧
    ∀ a k, v a (t k) = 0
/-- 汇集 j、e 等数据。 -/ structure EtaleCoordinatesCoordConstPrimesData (X X' : EtaleCoord) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize g X.y x → AlgOfSize g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x
/-- 要求存在满足所列约束的 a。 -/ def EtaleCoordinatesCoordConstPrimesData.DerivationCond_7 {X X' : EtaleCoord} (ε : EtaleCoordinatesCoordConstPrimesData X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K, (∀ x ∈ X'.κ, u x = 0) →
    (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0
/-- 要求存在 X' 等，使所列约束同时成立。 -/ def EtaleCoordinatesDerivationCond_3 (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : EtaleCoord) (ε : EtaleCoordinatesCoordConstPrimesData X X') (g₁ : ℕ), ε.DerivationCond_7 ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.DisjointSubgroupEquivCond G g₁ J
end EtaleCoord
variable (G G' : ℕ → ℕ)
/-- 规定条件 X.DisjointSubgroupEquivCond G g₁ J。 -/ def EtaleCoordinatesValCond : Prop := ∀ (G G' : ℕ → ℕ) (X : EtaleCoord) (g g₁ k : ℕ) (J : ℝ), ValH G → g ≤ g₁ → g₁ ≤ G^[k] g →
  (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.DisjointSubgroupEquivCond G' g J → X.DisjointSubgroupEquivCond G g₁ J
/-- 逐一检验参数所需的条件。 -/ def DerivationValCond : Prop := ∀ (X : EtaleCoord) (g : ℕ) (J : ℝ), (X.DisjointSubgroupEquivCond G g J → X.MidMask g g J) ∧
  (X.MidMask g (G g) J → ∀ f, AlgOfSize g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g * J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))
/-- 规定 EtaleCoordinatesDerivationCond_3 的适用条件。 -/ def EtaleCoordinatesCardCond : Prop := ∀ (X : EtaleCoord) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.DisjointSubgroupEquivCond G' g J → X.EtaleCoordinatesDerivationCond_3 G ω g (G' g) J
/-- 规定 BoundMatrixDetCond 的适用条件。 -/ def SubmodCond_12 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.MidMask g (G g) J → X.CharZero2 g Φ → X.LinearIndependentCond g v →
    X.BoundMatrixDetCond E Φ v Λ ∨ X.MatrixDetCond_6 E Φ v (Λ + G g)
/-- 限制 X.intCoeff E Φ v 的上界。 -/ def DerivationCond_6 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.MidMask g (G g) J → X.CharZero2 g Φ → X.CharZero2 g Φ' → Φ ⊆ Φ' →
    X.LinearIndependentCond g v → X.intCoeff E Φ v ≤ X.intCoeff E Φ' v + G g
/-- 要求存在满足所列不等式的 X'。 -/ def EtaleCoordinatesPrimesCond_3 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.DisjointSubgroupEquivCond G' g J → X.CharZero2 g Φ → X.SubmodSpanCond_7 g v → -(g * J) ≤ Λ →
    X.BoundMatrixDetCond E Φ v Λ → ∃ (X' : EtaleCoord) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ g ≤ g₁ ∧ X'.DisjointSubgroupEquivCond G g₁ J ∧ X'.CharZero2 g₁ Φ' ∧ X'.SubmodSpanCond_7 g₁ v' ∧
        X.intCoeff E Φ v + min Λ (r * Λ) ≤ X'.intCoeff E Φ' v' + J / (g + 1)
/-- 规定条件 X.AlgIndependentCond (G g) v。 -/ def DerivationLamCond : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.MidMask g (G g) J → X.CharZero2 g Φ → X.SubmodSpanCond_7 g v →
    (∀ Φ', X.CharZero2 (G g) Φ' → Φ ⊆ Φ' → X.MatrixDetCond_6 E Φ' v (-(J / (g + 1)))) → X.AlgIndependentCond (G g) v
/-- 规定 X.intCoeff E Φ v ≤ mass E + J / (g + 1)。 -/ def DerivationCond_2 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.DisjointSubgroupEquivCond G g J → X.CharZero2 g Φ → X.LinearIndependentCond g v → X.AlgIndependentCond g v →
    X.intCoeff E Φ v ≤ mass E + J / (g + 1)
/-- 规定 X.intCoeff E Φ v ≤ mass E + J / (g + 1)。 -/ def EtaleCoordinatesPrimesCond_6 (n : ℕ) : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.DisjointSubgroupEquivCond G g J → X.CharZero2 g Φ → X.SubmodSpanCond_7 g v →
    X.intCoeff E Φ v ≤ mass E + J / (g + 1)
/-- 规定 MatrixDetCond_6 的适用条件。 -/ def CharZeroCond_6 (q : ℕ → Prop) : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  q X.s → X.DisjointSubgroupEquivCond G g J → X.CharZero2 g Φ → X.MatrixDetCond_6 E Φ X.D (mass E + J / (g + 1))
/-- 规定有界非零多项式关系的存在性。 -/ def MvPolyCardCond_13 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      Tangent ρ x v → G g ≤ ∑ l, ht (x l) → (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b → Exceptional (G g) (x ∘ .inl)
/-- 规定 Lift G G₁ 等条件。 -/ def LiftCond_17 (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'
/-- 取值为 jump^[4 * b + 8] G b。 -/ def lLeSr (G : ℕ → ℕ) (b : ℕ) : ℕ := jump^[4 * b + 8] G b
/-- 由 jump 构造 jumpBaseBound。 -/ def jumpBaseBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[9] (lLeSr (jump^[8] (baseBound B blockSize)))
/-- 规定条件 DerivationValCond G'。 -/ def FilterCondCond_2 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → NumFieldQuotOfSizeCond G → DerivationValCond G'
/-- 规定条件 EtaleCoordinatesPrimesCond_6 G' (n + 1)。 -/ def LiftCondSubmodCond_2 : Prop := EtaleCoordinatesValCond → ∀ n G G₁ H G', LiftCond_17 G G₁ H G' → DerivationValCond G → SubmodCond_12 G → DerivationCond_6 G →
  DerivationLamCond G → DerivationCond_2 G → EtaleCoordinatesPrimesCond_3 G H → EtaleCoordinatesPrimesCond_6 G n → EtaleCoordinatesPrimesCond_6 G' (n + 1)
/-- 规定条件 CharZeroCond_6 G' (· ≤ n)。 -/ def LiftCondSubmodCond : Prop := EtaleCoordinatesValCond → ContinuousDifferentiableAtCond.CharZeroIntermediateFieldCond_6 → ∀ n G G₁ H G', LiftCond_17 G G₁ H G' → DerivationValCond G →
  SubmodCond_12 G → EtaleCoordinatesPrimesCond_3 G H → EtaleCoordinatesPrimesCond_6 G n → CharZeroCond_6 G' (· ≤ n)
/-- 规定 ValH (lLeSr G) 等条件。 -/ def ValCondJumpCond_2 : Prop := EtaleCoordinatesValCond → ∀ G, ValH G → ValH (lLeSr G) ∧ (∀ b, G b ≤ lLeSr G b) ∧
  ((∀ n, CharZeroCond_6 (jump^[4 * n + 4] G) (· ≤ n)) → ChainValid (lLeSr G) fun G' => CharZeroCond_6 G' fun _ => True)
/-- 规定可计算性。 -/ def BlockSizeComputableCond_4 : Prop := ∀ B blockSize : ℕ → ℕ, Computable B → Computable blockSize → Computable (jumpBaseBound B blockSize)
/-- 规定条件 PairCond_3。 -/ def PairCondCond_4 : Prop := ∀ e C, PairMvPolyCond e C → PairCond_3
end Arithmetic.V.EffectiveLogDerivatives
end
end

/- P.M55377 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
variable (G G' : ℕ → ℕ)
/-- 用代入值定义 subst。 -/ def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f
/-- 要求存在 K' 等，使所列约束同时成立。 -/ def CharZeroPointCond : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι] (z : PtA K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → AevalPderivCond T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : PtA K' F), SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧ (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤
/-- 要求存在 ℓ 等，使所列约束同时成立。 -/ def CharZeroMvPolyCond_8 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), AevalPderivCond T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) → aeval (fun t : T => x t) μ = 0 →
    ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤ μ.totalDegree ∧
      AevalPderivCond (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x
/-- 规定所列各项条件。 -/ def HermiteH (X : EtaleCoord) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : MvPIsLeft (Fin X.s ⊕ τ)) (c : S.γ → ℚ) : Prop :=
  S.RelativeAt c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))
/-- 要求存在满足所列约束的 X'。 -/ def EtaleCoordinatesCardCond_3 : Prop := ∀ (X : EtaleCoord) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : MvPIsLeft (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.CardAbs g → card τ ≤ g → S.CardAbs g → HermiteH X ω S c →
    ∃ (X' : EtaleCoord) (ε : EtaleCoord.EtaleCoordinatesCoordConstPrimesData X X'), ε.DerivationCond_7 ω ∧ X'.CardAbs (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.EtaleCoordinatesCond_2 h J → (∀ t, ht (ω t) ≤ h * J) → X'.EtaleCoordinatesCond_2 h J) ∧
      ∀ e r, X'.SystemLeadCond_3 e r → Exceptional e (S.vEqAlgIndependent c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        MvPolyAevalCond_2 e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i
/-- 规定所列各项多项式取值条件。 -/ def EtaleCoordinatesCardCond_4 : Prop := ∀ (X : EtaleCoord) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : MvPIsLeft (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.CardAbs g → HermiteH X ω S c →
    (Exceptional g (S.vEqAlgIndependent c (Sum.elim (X.z.val ∘ X.T) ω)) → X.SystemLeadCond_3 g (G g * (1 + ∑ k, ht (c k))) ∨
      ∃ (S' : MvPIsLeft (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardAbs (G g) ∧ HermiteH X ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (MvPolyAevalCond_2 g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.SystemLeadCond_3 g r ∨
      ∃ (S' : MvPIsLeft (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardAbs (G g) ∧ HermiteH X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card
/-- 规定所列各项导子条件。 -/ def EtaleCoordinatesCardCond_5 : Prop := ∀ (X : EtaleCoord) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : MvPIsLeft (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.CardAbs g → X.EtaleCoordinatesCond_2 g J → card τ ≤ g → (∀ t, ht (ω t) ≤ g * J) → S.CardAbs g →
  HermiteH X ω S c → g ≤ g' → X.CharZeroH (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.SystemLeadCond_3 (G' g) (J / (g' + 1)) ∨ X.EtaleCoordinatesDerivationCond_3 G ω g (G' g) J ∨
      ∃ (S' : MvPIsLeft (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardAbs (G' g) ∧ HermiteH X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card
/-- 要求存在 a 使 a ≠ 0。 -/ def NumFieldMvPolyCond_40 : Prop := ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, BddDegA g (A m l)) →
  (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def NumFieldMvPolyCond_41 : Prop := ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), card ι ≤ g → (∀ i, BddDegA g (ρ i)) →
  AevalPderivCond T (fun i => subst p (ρ i)) x →
    ∀ l, MvPolyAevalCond_2 (G g) (G g * (1 + ∑ k, ht (p k))) fun o : Option T => o.elim (x l) fun t => x t
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def EtaleCoordinatesAlgCond : Prop := ∀ (X : EtaleCoord) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.MidMask g (G g) J →
  AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → MvPolyAevalCond_2 g r (X.z.val ∘ t) →
    MvPolyAevalCond_2 (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)
/-- 要求存在满足所列约束的 X。 -/ def EtaleCoordinatesCond_7 : Prop := ∃ X : EtaleCoord, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.DisjointSubgroupEquivCond G g J
/-- 规定条件 EtaleCoordinatesCardCond_3 G'。 -/ def DualCondLiftCond_3 : Prop := DualCond_2 → CharZeroPointCond → Field.MvPolySpecialisesCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  EtaleCoordinatesCardCond_3 G'
/-- 规定条件 EtaleCoordinatesCardCond_4 G'。 -/ def LiftCond_82 : Prop := CharZeroMvPolyCond_8 → ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G → EtaleCoordinatesCardCond_4 G'
/-- 规定条件 EtaleCoordinatesCardCond_5 G G'。 -/ def LiftCond_58 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → EtaleCoordinatesCardCond_3 G → EtaleCoordinatesCardCond_4 G → EtaleCoordinatesCardCond_5 G G'
/-- 规定条件 EtaleCoordinatesCardCond G G'。 -/ def LiftCond_9 : Prop := ∀ G H G', ClosedCondDimCond 1 H G' → EtaleCoordinatesCardCond_5 G H → EtaleCoordinatesCardCond G G'
/-- 规定条件 NumFieldMvPolyCond_40 G'。 -/ def LiftCond_12 : Prop := ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G → NumFieldMvPolyCond_40 G'
/-- 规定条件 NumFieldMvPolyCond_41 G'。 -/ def LiftCond_6 : Prop := ∀ G G', Lift G G' → NumFieldMvPolyCond_40 G → NumFieldMvPolyCond_41 G'
/-- 规定条件 EtaleCoordinatesAlgCond G'。 -/ def LiftCond_64 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → RationalAbc.ContinuousDifferentiableAtCond.CharZeroIntermediateFieldCond_6 → ∀ G G', Lift G G' →
  CardAbs.ColumnAxioms G → DerivationValCond G → NumFieldMvPolyCond_41 G → EtaleCoordinatesAlgCond G'
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end

/- P.M63776 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HtTransferA
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.SpaceAt Arithmetic.V.RationalAbc Arithmetic.V.RationalAbc.mvMat
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 规定 {f | AlgOfSize g E.y f}.Finite 等条件。 -/ def CharZeroAlgIndependent : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ), card E.τ ≤ g →
  {f | AlgOfSize g E.y f}.Finite ∧ {f | AlgOfSize g E.y f}.ncard ≤ G g
/-- 规定加入新坐标后的代数关系界。 -/ def PolyCardCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, AlgOfSize g E.y (P.coeff k)) → P.eval x = 0 → AlgOfSize (G g) E.y x
/-- 规定所列各项极小多项式条件。 -/ def FamAlgOfSizeCond_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.FamA g c →
  AlgOfSize g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, AlgOfSize (G g) E.y ((minpoly (gen c) x).coeff k : E.K)
/-- 规定条件 ValStrictCond O strict D f。 -/ def AlgOfSizeStrictCond (E : FieldCharZeroCharZeroQuotData) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, AlgOfSize g E.y f → ValStrictCond O strict D f
/-- 规定 AlgOfSizeStrictCond 的适用条件。 -/ def IsAlgClosedValSubringCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.FamA g c → ∀ strict D, AlgOfSizeStrictCond E O strict D (gen c) (G g) →
    AlgOfSizeStrictCond E O strict D {x | IsAlgebraic (gen c) x} g
/-- 要求存在 a 等，使所列约束同时成立。 -/ def IsAlgClosedFamCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.FamA g c → f ∈ gen c → f ≠ 0 → AlgOfSize g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ FewOptimal (G g) E.y R ∧
      AlgOfSize (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g
/-- 要求存在满足条件的导子 D'。 -/ def IsAlgClosedValSubringCond_4 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.FamA g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    AlgOfSizeStrictCond E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ AlgOfSizeStrictCond E O strict D' (gen c) g
/-- 要求存在满足条件的导子 D'。 -/ def IsAlgClosedValSubringCond_7 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.FamA g c → ∀ strict D, AlgOfSizeStrictCond E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ AlgOfSizeStrictCond E O strict D' Set.univ g
/-- 要求存在 N 使 0 < N。 -/ def FamValSubringCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.FamA g a → E.FamA g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : PtA E.K F) (w : AbsoluteValue F ℝ), AlgOfSizeCond (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ evalNeTop w (G g) * w (z.val (b k))
/-- 要求存在 τ 等，使所列约束同时成立。 -/ def EtaleCoordinatesDerivationCond_6 : Prop := ∀ (X : EtaleCoord) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.MidMask g (G g) J → ArithCond_45 X.κ D ξ → X.LinearIndependentCond g D → (∀ i, AlgOfSize g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ intermediateFieldAux_19 X.κ t ∧ AlgOfSize (G g) X.y (τ k)) ∧ 1 ≤ G g * elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) τ)) ∧
      ((∀ i, elimPadicNorm w (X.z.val (ξ i)) = 1) →
        1 < elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) τ)) ∨ ∀ k, elimPadicNorm w (X.z.val (τ k)) = 1)
/-- 规定 𝒯.κ = X.κ ∧ 𝒯.T = X.T。 -/ def ArithHeightTransferCond (X : EtaleCoord) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : TowerConstsAux X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T
/-- 要求存在 Φ 等，使所列约束同时成立。 -/ def EtaleCoordinatesCharZeroCond_3 : Prop := ∀ (X : EtaleCoord) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstsAux X.K K₁ X.s), X.CardAbs g → ArithHeightTransferCond X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ FewOptimal (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PtA K₁ F),
      AlgOfSizeCond (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) x →
      InfinitePlaceFinitePlaceCond N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)
/-- 要求存在 τ 使 j τ ≠ 0。 -/ def AbsValUpdateCond : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))
/-- 规定条件 CharZeroAlgIndependent G'。 -/ def LiftCond_25 : Prop := ∀ G G', Lift G G' → CharZeroAlgIndependent G'
/-- 规定条件 PolyCardCond G'。 -/ def LiftCond_7 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → PolyCardCond G'
/-- 规定条件 FamAlgOfSizeCond_2 G'。 -/ def LiftCond_67 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamAlgOfSizeCond_2 G'
/-- 规定条件 IsAlgClosedValSubringCond G'。 -/ def LiftCond_106 : Prop := CharZeroValSubringCond_2 → ValSubringMultisetCond → CharZeroIsAlgClosedCond_40 → ∀ G G', ClosedCondDimCond 1 G G' → CardAbs.ColumnAxioms G →
  PolyCardCond G → FamAlgOfSizeCond_2 G → IsAlgClosedValSubringCond G'
/-- 规定条件 IsAlgClosedFamCond G'。 -/ def LiftCond_75 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → PolyCardCond G → IsAlgClosedFamCond G'
/-- 规定条件 IsAlgClosedValSubringCond_4 G'。 -/ def LiftCond_123 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → CharZeroAlgIndependent G → PolyCardCond G →
  IsAlgClosedFamCond G → IsAlgClosedValSubringCond_4 G'
/-- 规定条件 IsAlgClosedValSubringCond_7 G'。 -/ def LiftProCond_2 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → IsAlgClosedValSubringCond G → IsAlgClosedValSubringCond_4 G → IsAlgClosedValSubringCond_7 G'
/-- 规定条件 FamValSubringCond G'。 -/ def LiftCond_30 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamAlgOfSizeCond G → FamValSubringCond G'
/-- 规定条件 EtaleCoordinatesDerivationCond_6 G'。 -/ def LiftCond_124 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroDerivationCond_2 → AbsValUpdateCond →
  ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → CharZeroAlgIndependent G → IsAlgClosedValSubringCond_7 G → FamValSubringCond G → EtaleCoordinatesDerivationCond_6 G'
/-- 规定条件 EtaleCoordinatesCharZeroCond_3 G'。 -/ def LiftCond_90 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroDerivationCond_2 → AbsValUpdateCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  CharZeroAlgIndependent G → IsAlgClosedValSubringCond G → FamValSubringCond G → EtaleCoordinatesCharZeroCond_3 G'
end Arithmetic.V.EffectiveLogDerivatives.HtTransferA
end
end

/- P.M00919 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
namespace LiftCond_12
/-- 用和定义 extendSingle。 -/ def extendSingle {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)
/-- 给出 φ (extendSingle e l₀ v d l) 的等价表达式。 -/ theorem extendSingleEq {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (extendSingle e l₀ v d l) = extendSingle e l₀ (φ ∘ v) (φ d) l := by
  unfold extendSingle
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]
/-- 给出 ∑ l, w l * extendSingle e l₀ v d l 的等价表达式。 -/ theorem extendSingleEqSum {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ} {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * extendSingle e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold extendSingle
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]
/-- 化简左端为 0。 -/ theorem extendSingleEqZero {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (hspanA : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * extendSingle e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := extendSingle e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have mulLeAdd : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [extendSingleEqSum he]
    have hvAux : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [hvAux]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ mulLeAdd i
  exact hle (hspanA m)
/-- 证明 e 单射。 -/ theorem injectiveAux_16 {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' hkkImpl
  by_contra hNeA
  exact h (Matrix.det_zero_of_column_eq hNeA fun i => by simp [hkkImpl])
/-- 选取 l₀ 使 l₀ ∉ Set.range e。 -/ theorem rangeNotMem {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (aevalElim_16 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := aevalElim_16
  by_contra hallAux
  push Not at hallAux
  have he := injectiveAux_16 M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (hallAux l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := hallAux l
    exact congrFun hz k)
/-- 证明 g * (g + g) ≤ G g。 -/ theorem addBound_40 {G : ℕ → ℕ} (hG : ValH G) (g : ℕ) : g * (g + g) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases g with _ | g
  · simp
  · calc (g + 1) * (g + 1 + (g + 1)) ≤ (g + 1 + 2) * ((g + 1 + 2) * (g + 1 + 2)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (g + 1 + 2) ^ 3 := by ring
      _ ≤ (g + 1 + 2) ^ (g + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
end LiftCond_12
open LiftCond_12 in
/-- 证明条件 LiftCond_12。 -/ theorem aevalHspan_2 : LiftCond_12 := by
  intro G G' hL hQ g F π μ ι _ _ _ _ p A hι hA aevalElim_16
  classical
  set M : μ → ι → F := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hdetAux, hspanA⟩ := CardAbs.MatrixMvPolyCond_2.matrixNeSubmod M
  have he := injectiveAux_16 M hdetAux
  obtain ⟨l₀, hl₀⟩ := rangeNotMem M hdetAux aevalElim_16
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    extendSingle e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* F := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] F).toRingHom
  have hmapAux : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = extendSingle e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [extendSingleEq]
    congr 1
    · funext k
      simp only [Function.comp_apply, hmapAux]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hmapAux]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (addBound_40 hL.1 g)
  have hbdAux : ∀ l, BddDegA (G g) (Q l) := by
    intro l
    have hdetP : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, BddDegA g (N i j)) →
        BddDegA (G g) N.det := fun N hN =>
      MvPolyBddDegreeCond.boundedDegree (by simpa using hsize) (MvPolyBddDegreeCond.boundedDegreeCard N hN)
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hNeA : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, extendSingle, Pi.add_apply, he.extend_apply, Pi.single_apply, hNeA, ↓reduceIte, add_zero]
      refine hdetP _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, extendSingle, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact MvPolyBddDegreeCond.boundedDegree_5 (hdetP _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact MvPolyBddDegreeCond.boundedDegreeMvPoly_3 _
  refine ⟨fun l => φ (Q l), ?_, fun l => ?_, fun m => ?_⟩
  · intro h0
    have h := congrFun h0 l₀
    rw [heval] at h
    simp only [extendSingle, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, neg_eq_zero] at h
    exact hdetAux h
  · have hq : QuotOfSize (G g) p (φ (Q l)) :=
      ⟨Q l, 1, hbdAux l, by simpa using MvPolyBddDegreeCond.boundedDegreeMvPoly_4 (σ := π) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow),
        by simp, by simp [φ]⟩
    have h1 := hQ (G g) F π p _ hq
    have hpos : 0 ≤ 1 + ∑ k, ht (p k) := by
      have : ∀ k, 0 ≤ ht (p k) := fun k => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k]
    have liftAux_38 : G (G g) ≤ G' g := by
      have h3 := CardAbs.MatrixMvPolyCond_2.leTransIterateAddApplyLe hL.1 g
      have hmono : G (G g) ≤ G (G (G g)) := hL.1.1 (CardAbs.MatrixMvPolyCond_2.addBound_9 hL.1 _)
      exact (hmono.trans h3).trans (hL.2 g)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    exact_mod_cast liftAux_38
  · have h := extendSingleEqZero M he l₀ hspanA m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end

/- P.M48761 -/
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
/-- 用行列式定义 mvPolyAux_159。 -/ def mvPolyAux_159 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
/-- 规定 aeval x (mvPolyAux_159 T ρ) 非零。 -/ def MvPolyAevalCond_20 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), AevalPderivCond T ρ x → aeval x (mvPolyAux_159 T ρ) ≠ 0
/-- 要求存在 q 使 q.IsPrime。 -/ def IsDomainMvPolyCond_2 : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A] (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) → mvPolyAux_159 T ρ ∉ P →
    ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0
/-- 要求存在 K' 等，使所列约束同时成立。 -/ def CharZeroPointCond_2 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι] (z : PtA K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : PtA K' F), SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤
/-- 规定 CharZeroPointCond 的适用条件。 -/ def ArithVariantsCond_16 : Prop := MvPolyAevalCond_20 → IsDomainMvPolyCond_2 → CharZeroPointCond_2 → TopologicalSpaceENNRealCond.CharZeroPointCond
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end

/- P.M50015 -/
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveLogDerivatives
namespace CharZeroPointCond_2
/-- 化简左端为 f a / f s。 -/ theorem isLocalizationEq {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R} [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]
variable {K F ι : Type} [Field K] [Field F] (z : PtA K F) (x : ι → F) (q : Ideal (MvPolynomial ι z.A))
/-- 用结构映射的取值定义 quotientToFraction。 -/ private def quotientToFraction {R : Type} [CommRing R] (I : Ideal R) : R →+* FractionRing (R ⧸ I) :=
  (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)
/-- 证明两组条件等价。 -/ private theorem quotientFractionZero {R : Type} [CommRing R] (I : Ideal R) (r : R) :
    quotientToFraction I r = 0 ↔ r ∈ I := by
  rw [quotientToFraction, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
/-- 取值为 quotientToFraction q。 -/ def mvPolyFractionRing_3 : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  quotientToFraction q
/-- 证明两组条件等价。 -/ theorem iffIdealQuotient (r : MvPolynomial ι z.A) : mvPolyFractionRing_3 z q r = 0 ↔ r ∈ q :=
  quotientFractionZero q r
/-- 证明条件 IsFractionRing z.A K。 -/ theorem isFractionRingField (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
variable {z q} in
/-- 证明单射性。 -/ theorem injectiveAux_75 {T : Finset ι} (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((mvPolyFractionRing_3 z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (iffIdealQuotient z q _).mp ha)
  exact C_eq_zero.mp h
variable [q.IsPrime]
section Field
variable [IsFractionRing z.A K] (hC : Function.Injective ((mvPolyFractionRing_3 z q).comp C))
/-- 取值为 IsFractionRing.lift hC。 -/ def toOverFunctionField : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC
/-- 给出 toOverFunctionField z q hC a 的等价表达式。 -/ theorem isFractionRingLiftAlgebraMapEq (a : z.A) : toOverFunctionField z q hC a = mvPolyFractionRing_3 z q (C a) :=
  IsFractionRing.lift_algebraMap hC a
/-- 化简左端为 mvPolyFractionRing_3 z q r。 -/ theorem evalEq_131 (r : MvPolynomial ι z.A) :
    eval₂ ((toOverFunctionField z q hC).comp z.A.subtype) (fun i => mvPolyFractionRing_3 z q (X i)) r = mvPolyFractionRing_3 z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [isFractionRingLiftAlgebraMapEq]) fun i => by simp) r
end Field
/-- 取值为 RingHom.ker (eval₂Hom z.φ x)。 -/ abbrev idealMvPoly_30 : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)
section Range
variable {R L E : Type} [CommRing R] [Field L] [Field E] (g : R →+* L) (f : R →+* E)
    (hle : RingHom.ker g ≤ RingHom.ker f)
/-- 用理想定义 pointOnImage。 -/ private def pointOnImage : PtA L E where
  A := g.range
  φ := (Ideal.Quotient.lift (RingHom.ker g) f fun _ h => RingHom.mem_ker.mp (hle h)).comp
    (RingHom.quotientKerEquivRange g).symm.toRingHom
/-- 证明 (pointOnImage g f hle).val (g r) = f r。 -/ private theorem pointImageEval (r : R) : (pointOnImage g f hle).val (g r) = f r := by
  have hr : g r ∈ (pointOnImage g f hle).A := ⟨r,rfl⟩
  simp only [PtA.val, hr, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange g).symm ⟨g r, hr⟩ = Ideal.Quotient.mk _ r := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ f (fun _ h => RingHom.mem_ker.mp (hle h))
    ((RingHom.quotientKerEquivRange g).symm ⟨g r, hr⟩) = _
  rw [h]
  rfl
end Range
section Generic
variable {R L E : Type} [CommRing R] [Field L] [Field E] (g : R →+* L) (f : R →+* E)
    (hle : RingHom.ker g ≤ RingHom.ker f)
/-- 将 ker_isPrime _ 作为可推断的实例。 -/ local instance kerPrime : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
include hle in
/-- 证明 (g s) 可逆。 -/ theorem isUnitAux_40 (s : (RingHom.ker f).primeCompl) : IsUnit (g s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hle (RingHom.mem_ker.mpr h))
/-- 证明 (f s) 可逆。 -/ theorem isUnitEval (s : (RingHom.ker f).primeCompl) : IsUnit (f s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)
/-- 取值为 IsLocalization.lift (isUnitAux_40 g f hle)。 -/ def localizationAtPrime_3 (hle : RingHom.ker g ≤ RingHom.ker f) : Localization.AtPrime (RingHom.ker f) →+* L :=
  IsLocalization.lift (isUnitAux_40 g f hle)
/-- 取值为 IsLocalization.lift (isUnitEval f)。 -/ def localizationAtPrime_2 : Localization.AtPrime (RingHom.ker f) →+* E :=
  IsLocalization.lift (isUnitEval f)
/-- 以 RingHom.ker (localizationAtPrime_2 f) 作为左端的上界。 -/ theorem ringHomBound_3 : RingHom.ker (localizationAtPrime_3 g f hle) ≤ RingHom.ker (localizationAtPrime_2 f) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker f).primeCompl l
  dsimp only at hl ⊢
  rw [RingHom.mem_ker, localizationAtPrime_3, isLocalizationEq, div_eq_zero_iff] at hl
  have ha : f a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hle (RingHom.mem_ker.mpr h))
    · exact absurd h (isUnitAux_40 g f hle s).ne_zero
  rw [RingHom.mem_ker, localizationAtPrime_2, isLocalizationEq, ha, zero_div]
/-- 由 pointOnImage 构造 pointFractionRing。 -/ def pointFractionRing (hle : RingHom.ker g ≤ RingHom.ker f) : PtA L E :=
  pointOnImage (localizationAtPrime_3 g f hle) (localizationAtPrime_2 f) (ringHomBound_3 g f hle)
/-- 证明左端属于 (pointFractionRing g f hle).A。 -/ theorem atPrimeMem (l : Localization.AtPrime (RingHom.ker f)) :
    localizationAtPrime_3 g f hle l ∈ (pointFractionRing g f hle).A := ⟨l, rfl⟩
/-- 化简左端为 localizationAtPrime_2 f l。 -/ theorem pointReduceDIteEq (l : Localization.AtPrime (RingHom.ker f)) :
    (pointFractionRing g f hle).val (localizationAtPrime_3 g f hle l) = localizationAtPrime_2 f l :=
  pointImageEval _ _ (ringHomBound_3 g f hle) l
/-- 证明条件 SubmonoidEtaleCoordinatesIsOpenData。 -/ theorem isLocalizationMk'Surjective : SubmonoidEtaleCoordinatesIsOpenData (pointFractionRing g f hle) := by
  rintro _ ⟨l, rfl⟩ hvAux
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker f).primeCompl l
  dsimp only at hvAux ⊢
  rw [pointReduceDIteEq, localizationAtPrime_2, isLocalizationEq, div_ne_zero_iff] at hvAux
  have ha : a ∈ (RingHom.ker f).primeCompl := fun h => hvAux.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : R) ⟨a, ha⟩, ?_⟩
  simp only [localizationAtPrime_3, isLocalizationEq, inv_div]
/-- 证明 g r ∈ (pointFractionRing g f hle).A 等条件。 -/ private theorem pointOnRing (r : R) : g r ∈ (pointFractionRing g f hle).A ∧ (pointFractionRing g f hle).val (g r) = f r := by
  have e : g r = localizationAtPrime_3 g f hle (algebraMap R (Localization.AtPrime (RingHom.ker f)) r) := by
    rw [localizationAtPrime_3, IsLocalization.lift_eq]
  rw [e]
  refine ⟨atPrimeMem g f hle _, ?_⟩
  rw [pointReduceDIteEq, localizationAtPrime_2, IsLocalization.lift_eq]
end Generic
end CharZeroPointCond_2
open CharZeroPointCond_2 in
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明条件 CharZeroPointCond_2。 -/ theorem injectiveFractionRing : CharZeroPointCond_2 := by
  intro K F ι _ _ _ _ _ z T x q hq hK hqPImpl hT
  have := hq
  have := isFractionRingField z hK
  have hC := injectiveAux_75 hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (toOverFunctionField z q hC).toAlgebra
  have htRank : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => mvPolyFractionRing_3 z q (X i)) r = mvPolyFractionRing_3 z q r := evalEq_131 z q hC
  have hle : RingHom.ker (mvPolyFractionRing_3 z q) ≤ RingHom.ker (eval₂Hom z.φ x) := by
    intro r hr
    exact hqPImpl ((iffIdealQuotient z q r).mp (RingHom.mem_ker.mp hr))
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (toOverFunctionField z q hC).toAlgebra,
    fun i => mvPolyFractionRing_3 z q (X i), pointFractionRing _ _ hle, isLocalizationMk'Surjective _ _ hle, fun f hf => ?_, fun i => ?_,
    fun r hr => by rw [htRank, iffIdealQuotient]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = mvPolyFractionRing_3 z q (C ⟨f, hf⟩) := isFractionRingLiftAlgebraMapEq z q hC ⟨f, hf⟩
    rw [e]
    simpa only [coe_eval₂Hom, eval₂_C, PtA.val, hf, ↓reduceDIte,
      (pointOnRing _ _ hle (C ⟨f,hf⟩)).1] using pointOnRing _ _ hle (C ⟨f,hf⟩)
  · have h := pointOnRing _ _ hle (X i)
    rw [coe_eval₂Hom, eval₂_X] at h
    exact h
  · have tower : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, isFractionRingLiftAlgebraMapEq,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((iffIdealQuotient z q _).mp ?_)
    rw [← hp, ← htRank, show (fun t : T => mvPolyFractionRing_3 z q (X (t : ι))) = (fun i => mvPolyFractionRing_3 z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, mvPolyFractionRing_3 z q r ∈ IntermediateField.adjoin K (Set.range fun i => mvPolyFractionRing_3 z q (X i)) := by
      intro r
      rw [← htRank]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end

/- P.M42100 -/
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial
namespace IsDomainMvPolyCond_2
variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)
/-- 由 sumCompl 构造 equivSumCompl。 -/ def equivSumCompl : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)
/-- 证明 equivSumCompl T j.1 = Sum.inl j。 -/ lemma inlEq_40 (j : {l // l ∉ T}) : equivSumCompl T j.1 = Sum.inl j := by
  simp [equivSumCompl, Equiv.sumCompl_symm_apply_of_neg, j.2]
/-- 证明 equivSumCompl T t.1 = Sum.inr t。 -/ lemma inrEq_24 (t : T) : equivSumCompl T t.1 = Sum.inr t := by
  simp [equivSumCompl, Equiv.sumCompl_symm_apply_of_pos, t.2]
/-- 用多元多项式定义 split。 -/ def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (equivSumCompl T)).trans (sumAlgEquiv A _ _)
/-- 证明 split T (rename Subtype.val f) = C f。 -/ lemma renameEq_10 (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, inrEq_24, sumAlgEquiv_X_inr]
  simpa using congr($h f)
/-- 给出 pderiv j (split T p) 的等价表达式。 -/ lemma pderivEq_10 (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← inlEq_40, pderiv_rename (equivSumCompl T).injective]
variable [Fintype ι] (ρ : ι → MvPolynomial ι A)
/-- 取值为 split T (ρ i)。 -/ def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)
/-- 用张成空间定义 mvPolyIdeal_4。 -/ abbrev mvPolyIdeal_4 := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span (Set.range (equations T ρ))
/-- 取值为 .naive id Function.injective_id。 -/ def mvPolyIntegralClosure : Algebra.PreSubmersivePresentation (MvPolynomial T A) (mvPolyIdeal_4 T ρ) {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id
/-- 给出 (mvPolyIntegralClosure T ρ).jacobian 的等价表达式。 -/ lemma jacobianEqIdeal :
    (mvPolyIntegralClosure T ρ).jacobian = Ideal.Quotient.mk _ (split T (mvPolyAux_159 T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (mvPolyIntegralClosure T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [mvPolyIntegralClosure, equations, pderivEq_10]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, mvPolyAux_159]
  exact congrArg (Ideal.Quotient.mk _) h.symm
/-- 用雅可比矩阵定义 localizationAwayAux。 -/ abbrev localizationAwayAux := Localization.Away (mvPolyIntegralClosure T ρ).jacobian
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明条件 Flat。 -/ private theorem flatJacobianLocalization {R B τ : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Finite τ] (P : Algebra.PreSubmersivePresentation R B τ τ) :
    Module.Flat R (Localization.Away P.jacobian) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway
      (Localization.Away P.jacobian) P.jacobian).comp P).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (Localization.Away P.jacobian)
      (⟨P.jacobian, 1, pow_one _⟩ : Submonoid.powers P.jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth R (Localization.Away P.jacobian) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _
/-- 给出 Flat 的实例。 -/ instance flat : Module.Flat (MvPolynomial T A) (localizationAwayAux T ρ) :=
  flatJacobianLocalization (mvPolyIntegralClosure T ρ)
/-- 选取 q 使 q ≤ I。 -/ private theorem primeUnderJacobian {R B τ : Type} [CommRing R] [IsDomain R] [CommRing B]
    [Algebra R B] [Finite τ] (P : Algebra.PreSubmersivePresentation R B τ τ)
    (I : Ideal B) (hI : I.IsPrime) (hJ : P.jacobian ∉ I) :
    ∃ q : Ideal B, q ≤ I ∧ q.IsPrime ∧ q.under R = ⊥ := by
  let C := Localization.Away P.jacobian
  have : Module.Flat R C := flatJacobianLocalization P
  have : Algebra.HasGoingDown R C := Algebra.HasGoingDown.of_flat
  have hd : Disjoint (Submonoid.powers P.jacobian : Set B) I := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hJ (hI.mem_of_pow_mem n h)
  let J := I.map (algebraMap B C)
  have hP : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ C I hI hd
  have hu : J.under B = I := IsLocalization.under_map_of_isPrime_disjoint _ C hI hd
  obtain ⟨Q, hq, hQ, h0⟩ : ∃ Q ≤ J, Q.IsPrime ∧ Q.under R = ⊥ := by
    by_cases h : J.under R = ⊥
    · exact ⟨J, le_rfl, hP, h⟩
    · obtain ⟨Q, hq, hQ, h0⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal R)) J (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, hq, hQ, h0.over.symm⟩
  refine ⟨Q.under B, ?_, inferInstance, ?_⟩
  · rw [← hu]
    exact Ideal.comap_mono hq
  · rw [Ideal.under_under, h0]
end IsDomainMvPolyCond_2
open IsDomainMvPolyCond_2 in
set_option synthInstance.maxHeartbeats 100000 in
/-- 证明条件 IsDomainMvPolyCond_2。 -/ theorem idealSpan_8 : IsDomainMvPolyCond_2 := by
  intro ι A _ _ _ _ T ρ P hP hρ hJA
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have hkerAux : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' : Ideal (mvPolyIdeal_4 T ρ) := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkerAux
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hkerAux]
  have hr : (mvPolyIntegralClosure T ρ).jacobian ∉ P'' := by
    rw [jacobianEqIdeal]
    intro h
    have h' : split T (mvPolyAux_159 T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact hJA (by simpa [P'] using h')
  obtain ⟨Q, hleAux, hQ, hQNeBot⟩ := primeUnderJacobian (mvPolyIntegralClosure T ρ) P'' hP'' hr
  let φ : MvPolynomial ι A →+* mvPolyIdeal_4 T ρ := (Ideal.Quotient.mk J).comp (split T).toRingHom
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := hleAux hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change Ideal.Quotient.mk J (split T (ρ i)) ∈ Q
    rw [h0]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (mvPolyIdeal_4 T ρ) f := by
      change Ideal.Quotient.mk J (split T (rename Subtype.val f)) = _
      rw [renameEq_10]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [hQNeBot, Ideal.mem_bot] at h2
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end

/- P.M34213 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open MvPolynomial Arithmetic.V.EffectiveForm
namespace CharZeroMvPolyCond_8
/-- 证明含和的等式。 -/ private lemma finsuppEqSum_2 {σ : Type} (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
/-- 估计 (pderiv i p).totalDegree + 1 的上界。 -/ private lemma mvPolyLtTotalDegree {σ R : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    rw [← finsuppEqSum_2]
    exact le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  have hpos : 1 ≤ p.totalDegree := le_trans (Nat.le_add_left 1 _) (key m hm)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega
/-- 选取 i 使 pderiv i p ≠ 0。 -/ private lemma aevalEqMvPoly_2 {σ F : Type} [Field F] [CharZero F] (p : MvPolynomial σ F)
    (h : p.totalDegree ≠ 0) : ∃ i, pderiv i p ≠ 0 := by
  classical
  have hNeA : ¬ ∀ m ∈ p.support, (m.sum fun _ e => e) = 0 :=
    fun H => h (Finset.sup_eq_bot_iff _ _ |>.2 H)
  push Not at hNeA
  obtain ⟨m, hm, hm0⟩ := hNeA
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! H
    exact hm0 (Finset.sum_eq_zero fun i _ => H i)
  refine ⟨i, fun h0 => ?_⟩
  have hc := congrArg (fun q : MvPolynomial σ F => q.coeff (m - Finsupp.single i 1)) h0
  rw [coeff_pderiv,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at hc
  exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))
/-- 证明 p.totalDegree 非零。 -/ private lemma totalDegreeNeZero {σ F : Type} [Field F] (y : σ → F) (p : MvPolynomial σ F) (hp : p ≠ 0)
    (hy : eval y p = 0) : p.totalDegree ≠ 0 := by
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, eval_C] at hy
  exact hp (by rw [h0, hy, C_0])
/-- 用代入值定义 mvPolyAux_404。 -/ private def mvPolyAux_404 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y : T → F) :
    MvPolynomial T F →ₐ[F] MvPolynomial T F :=
  aeval fun t => if (t : ι) ∈ T₀ then C (y t) else X t
/-- 分类得条件 pderiv。 -/ private lemma pderivEqMvPoly_8 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y : T → F)
    (k i : T) : pderiv k (mvPolyAux_404 T₀ y (X i)) = if (k : ι) ∈ T₀ then 0 else mvPolyAux_404 T₀ y (pderiv k (X i)) := by
  by_cases hik : i = k
  · subst hik
    by_cases hi : (i : ι) ∈ T₀
    · simp [mvPolyAux_404, hi]
    · simp [mvPolyAux_404, hi]
  · have hNeA : pderiv k (X i : MvPolynomial T F) = 0 := pderiv_X_of_ne hik
    by_cases hi : (i : ι) ∈ T₀
    · simp [mvPolyAux_404, hi, hNeA]
    · simp [mvPolyAux_404, hi, hNeA]
/-- 归纳得条件 pderiv。 -/ private lemma pderivEqMvPoly_11 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y : T → F)
    (k : T) (p : MvPolynomial T F) :
    pderiv k (mvPolyAux_404 T₀ y p) = if (k : ι) ∈ T₀ then 0 else mvPolyAux_404 T₀ y (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => split_ifs <;> simp [mvPolyAux_404]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]; split_ifs <;> simp
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, hp, pderivEqMvPoly_8, pderiv_mul, map_add, map_mul, map_mul]
    split_ifs <;> simp
/-- 证明 eval z (mvPolyAux_404 T₀ y p) = eval z p。 -/ private lemma evalEq_222 {ι F : Type} [DecidableEq ι] [Field F] (T₀ : Finset ι) {T : Finset ι} (y z : T → F)
    (hz : ∀ t : T, (t : ι) ∈ T₀ → z t = y t) (p : MvPolynomial T F) : eval z (mvPolyAux_404 T₀ y p) = eval z p := by
  rw [← coe_aeval_eq_eval]
  change (aeval z).comp (mvPolyAux_404 T₀ y) p = aeval z p
  refine DFunLike.congr_fun (algHom_ext fun t => ?_) p
  by_cases ht : (t : ι) ∈ T₀
  · simp [mvPolyAux_404, ht, hz t ht]
  · simp [mvPolyAux_404, ht]
/-- 选取 ℓ 等，使所列约束同时成立。 -/ private lemma evalEqTotalDegree_2 {ι F : Type} [DecidableEq ι] [Field F] [CharZero F] (T₀ : Finset ι) {T : Finset ι}
    (y : T → F) (n : ℕ) :
    ∀ p : MvPolynomial T F, p.totalDegree ≤ n → mvPolyAux_404 T₀ y p ≠ 0 → eval y p = 0 →
      ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length + 1 ≤ p.totalDegree ∧
        eval y (ℓ.foldr (fun i P => pderiv i P) p) = 0 ∧
        eval y (pderiv j (ℓ.foldr (fun i P => pderiv i P) p)) ≠ 0 := by
  induction n with
  | zero =>
    intro p hn hp hy
    have hp0 : p ≠ 0 := fun h => hp (by rw [h, map_zero])
    exact absurd (Nat.le_zero.1 hn) (totalDegreeNeZero y p hp0 hy)
  | succ n ih =>
    intro p hn hp hy
    have hp0 : p ≠ 0 := fun h => hp (by rw [h, map_zero])
    have hdegAux := totalDegreeNeZero y p hp0 hy
    by_cases hj : ∃ j : T, (j : ι) ∉ T₀ ∧ eval y (pderiv j p) ≠ 0
    · obtain ⟨j, hjT, hj⟩ := hj
      exact ⟨[], j, hjT, by simpa using Nat.one_le_iff_ne_zero.2 hdegAux, hy, hj⟩
    · push Not at hj
      have hqyImpl : eval y (mvPolyAux_404 T₀ y p) = 0 := by rw [evalEq_222 T₀ y y (fun _ _ => rfl)]; exact hy
      obtain ⟨i, hi⟩ := aevalEqMvPoly_2 _ (totalDegreeNeZero y _ hp hqyImpl)
      rw [pderivEqMvPoly_11] at hi
      split_ifs at hi with hiTImpl
      · exact absurd rfl hi
      have hi0Aux : pderiv i p ≠ 0 := fun h => hi (by rw [h, map_zero])
      have hlt := mvPolyLtTotalDegree p i hi0Aux
      obtain ⟨ℓ, j, hjT, hl, h1, h2⟩ := ih (pderiv i p) (by omega) hi (hj i hiTImpl)
      refine ⟨ℓ ++ [i], j, hjT, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simpa [List.foldr_append] using h1
      · simpa [List.foldr_append] using h2
/-- 给出 map 的计算公式。 -/ private lemma foldrEq_3 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : List σ)
    (p : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i P => pderiv i P) p) = ℓ.foldr (fun i P => pderiv i P) (map φ p) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, ← ih, pderiv_map]
/-- 证明条件 aeval。 -/ private lemma aevalEq_115 {ι R F : Type} [CommRing R] [CommRing F] [Algebra R F] [DecidableEq ι]
    {T : Finset ι} (P : MvPolynomial T R) (x : ι → F) (l : ι) :
    aeval x (pderiv l (rename Subtype.val P)) =
      if h : l ∈ T then aeval (fun t : T => x t) (pderiv ⟨l, h⟩ P) else 0 := by
  split_ifs with h
  · rw [show pderiv l (rename Subtype.val P) = rename Subtype.val (pderiv ⟨l, h⟩ P) from
      pderiv_rename Subtype.val_injective ⟨l, h⟩ P, aeval_rename]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hvAux
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hvAux)
    exact h t.2
end CharZeroMvPolyCond_8
open CharZeroMvPolyCond_8 in
/-- 证明条件 CharZeroMvPolyCond_8。 -/ theorem hxEval : CharZeroMvPolyCond_8 := by
  intro ι R F _ _ _ _ _ _ T T₀ ρ x μ hρ hμ hx
  obtain ⟨x', hHx, hx'⟩ := hμ
  have hy : eval (fun t : T => x t) (map (algebraMap R F) μ) = 0 := by rwa [eval_map, ← aeval_def]
  have hfz : mvPolyAux_404 T₀ (fun t : T => x t) (map (algebraMap R F) μ) ≠ 0 := by
    intro h
    apply hx'
    have := congrArg (eval x') h
    rwa [evalEq_222 T₀ _ x' hHx, map_zero, eval_map, ← aeval_def] at this
  obtain ⟨ℓ, j, hjT, hl, h1, h2⟩ :=
    evalEqTotalDegree_2 T₀ (fun t : T => x t) _ (map (algebraMap R F) μ) le_rfl hfz hy
  refine ⟨ℓ, j, hjT, ?_, ?_⟩
  · have : (map (algebraMap R F) μ).totalDegree ≤ μ.totalDegree := Finset.sup_mono (support_map_subset _ μ)
    omega
  have hP : aeval (fun t : T => x t) (ℓ.foldr (fun i P => pderiv i P) μ) = 0 := by
    rw [aeval_def, ← eval_map, foldrEq_3]
    exact h1
  have hdP : aeval (fun t : T => x t) (pderiv j (ℓ.foldr (fun i P => pderiv i P) μ)) ≠ 0 := by
    rw [aeval_def, ← eval_map, ← pderiv_map, foldrEq_3]
    exact h2
  obtain ⟨algMap148, algMap151⟩ := hρ
  constructor
  · intro i hi
    by_cases hij : i = j
    · rw [hij, Function.update_self, aeval_rename]
      exact hP
    · rw [Function.update_of_ne hij]
      exact algMap148 i fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩)
  · intro v hvAux hsum
    have hvj : v j = 0 := by
      have hj := hsum j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι)] at hj
      · simp only [aevalEq_115, j.2, ↓reduceDIte] at hj
        exact (mul_eq_zero.1 hj).resolve_right hdP
      · intro l _ hl
        rw [aevalEq_115]
        split_ifs with hLogBound_42
        · rw [hvAux l (Finset.mem_erase.2 ⟨hl, hLogBound_42⟩), zero_mul]
        · rw [mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by
      by_cases hlj : l = j
      · rw [hlj]
        exact hvj
      · exact hvAux l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    refine algMap151 v hvT fun i hi => ?_
    have hij : i ≠ j := fun h => hi (h ▸ j.2)
    have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
    rwa [Function.update_of_ne hij] at this
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end

/- P.M30096 -/
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
namespace ArithVariantsCond_16
/-- 化简左端为 aeval (Sum.elim (ψ ∘ c) y) f。 -/ theorem evalEqAeval_8 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]
/-- 给出 map 的计算公式。 -/ theorem aevalEq_166 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]
/-- 化简左端为 map ψ (mvPolyAux_159 T ρ)。 -/ theorem unfoldRingHomGt {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    mvPolyAux_159 T (fun i => map ψ (ρ i)) = map ψ (mvPolyAux_159 T ρ) := by
  unfold mvPolyAux_159
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map
end ArithVariantsCond_16
open ArithVariantsCond_16 in
/-- 证明条件 ArithVariantsCond_16。 -/ theorem hdownHlift : ArithVariantsCond_16 := by
  intro hdetAux hdownImpl hlift K F π ι _ _ _ _ _ z p T ρ x hp hclos het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let mvPolyAeval_75 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hvalAux : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, PtA.val, hp k]
  have hmapAux : (fun i => map z.φ (mvPolyAeval_75 i)) = fun i => TopologicalSpaceENNRealCond.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [mvPolyAeval_75, aevalEq_166, hvalAux, TopologicalSpaceENNRealCond.subst]
  have hComapAlgebraMap : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (mvPolyAeval_75 i) = aeval x (TopologicalSpaceENNRealCond.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hmapAux i, hComapAlgebraMap]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, mvPolyAeval_75 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hjacImpl : mvPolyAux_159 T mvPolyAeval_75 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hComapAlgebraMap, ← unfoldRingHomGt, hmapAux] at h
    exact hdetAux ι F F T _ x het h
  obtain ⟨q, hq, hqPImpl, hNormEq_4, hLogLePow_13⟩ := hdownImpl ι z.A T mvPolyAeval_75 P hPprime hmem hjacImpl
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzeroA, hind, hadj⟩ := hlift K F ι z T x q hq hclos hqPImpl hLogLePow_13
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzeroA (mvPolyAeval_75 i) (hNormEq_4 i hi)
  rwa [evalEqAeval_8] at h
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end

/- P.M61622 -/
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm
/-- 证明条件 MvPolyAevalCond_20。 -/ theorem matrixAeval_3 : MvPolyAevalCond_20 := by
  intro ι R F _ _ _ _ _ T ρ x hx hdetAux
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i))).symm.trans hdetAux
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have hvAux : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have mulLeAdd := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at mulLeAdd
    rw [← mulLeAdd]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun hvAux j
  simpa [v, j.2] using hj
end Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
end
end

/- P.M56805 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open Arithmetic.Variants.TupleHeightInequality.RenameSubfieldTheory
/-- 由 hdownHlift 推出 CharZeroPointCond。 -/ theorem hdownHliftIdealSpan : CharZeroPointCond :=
  hdownHlift matrixAeval_3 idealSpan_8 injectiveFractionRing
end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
end
end

end
