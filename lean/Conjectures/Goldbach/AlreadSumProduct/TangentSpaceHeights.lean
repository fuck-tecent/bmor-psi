import Conjectures.Goldbach.AlreadSumProduct.SizeArithmetic
import Conjectures.Goldbach.AlreadSumProduct.GrowthSteps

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

/-! 由切空间的基或低高度关系得到高度界。 -/

/- P.M04187 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.modularCard
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open AbcStatement (ht)
open Fintype (card)
section
variable {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ}
/-- 要求存在 B 使 (A.submatrix id B).det ≠ 0。 -/ def MatrixIsSymmHermiteHermiteData {ι : Type} {r : ℕ} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r) ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)
/-- 要求存在 r 等，使所列约束同时成立。 -/ def MatrixSubmatrixCond_2 (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (Γ : Matrix (Fin r) σ F) (m : 𝓞 F), (∀ z : σ → F, ∃ y y', z = y ᵥ* A.submatrix id .inl + y' ᵥ* Γ) ∧ m ≠ 0 ∧
    varLocalHeight m ≤ Λ ∧ (∀ w : FinitePlace F, MatrixIsSymmHermiteHermiteData x A (Γ * V) fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, MatrixIsSymmHermiteHermiteData x A (Γ * V) fun t => w t ≤ Real.exp Λ
/-- 规定所列各项指数函数条件。 -/ def InfinitePlaceExpCond {ι : Type} (N : ℕ) (Λ : ℝ) (x : ι → F) (Z : Matrix (Fin s) ι F) : Prop :=
  (∀ (w : InfinitePlace F) a l, w (Z a l / x l) ≤ Real.exp Λ) ∧ ∀ w : FinitePlace F,
    (w N ≠ 1 → ∀ a l, w (N * (Z a l / x l)) ≤ 1) ∧ (w N = 1 → ∀ q : ℕ, q.Prime → w q < 1 →
      ∃ (U : Matrix (Fin s) (Fin s) F) (a₀ : Option (Fin s)), w U.det = 1 ∧ ∀ a l,
        (some a ≠ a₀ → w ((U * Z) a l / x l) ≤ 1) ∧ w (q * ((U * Z) a l / x l)) ≤ 1 ∧
          (w (x l) = 1 → w (q * ((U * Z) a l / x l)) < 1))
end
/-- 规定所列情形至少成立一种。 -/ def NumFieldMvPolyCond_6 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ)
  (e : Fin s ↪ σ) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r + finrank ℚ F ≤ a → a ≤ L → 2 ≤ X →
  (∀ l, x l ≠ 0) → (∀ i, BddDegA (size L) (ρ i)) → Tangent ρ x V → A = A.submatrix id .inl * V →
  A.submatrix id (.inl ∘ e) = 1 → (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    MatDer X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
  let S := size (L + dimA a 4)
  Exceptional (2 ^ S) (x ∘ .inl) ∨ (∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatDer (X ^ 2 ^ S) S H ∧
    aeval (x ∘ .inl ∘ e) H = 0) ∨ MatrixSubmatrixCond_2 x V A (2 ^ S * Real.log X)
/-- 规定给定的矩阵界。 -/ def NumFieldMatrixCond_12 : Prop := ∀ (F σ ι : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (s N : ℕ)
  (Λ Λ' : ℝ) (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (C : Matrix (Fin s) (Fin s) F),
  0 < N → 0 ≤ Λ → 0 ≤ Λ' → A = A.submatrix id .inl * V → C.det ≠ 0 → MatrixSubmatrixCond_2 x V A Λ → InfinitePlaceExpCond N Λ' x (C * A) →
  ∀ (a : InfinitePlace F → σ → σ ⊕ ι) (b : FinitePlace F → σ → σ ⊕ ι), (∀ w, matrixDet_3 x V (a w) ≠ 0) →
    (∀ w, matrixDet_3 x V (b w) ≠ 0) → infinitePlaceMult (matrixDet_3 x V) (fun I s => x (I s)) a b ≤
      Real.log |(discr F : ℝ)| + finrank ℚ F * card σ * (Real.log N + Λ' + 2 * Λ + card σ)
section
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
/-- 规定 AlgebraicIndependent ℚ t 等条件。 -/ def AlgIndependentAlgebraMap_2 {K : Type} [Field K] [CharZero K] (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ c) t ϑ 𝒮.W ∧ 𝒮.Regular (algebraMap ℚ K ∘ c) t ϑ ∧
    𝒮.coordVar (algebraMap ℚ K ∘ c) t ϑ = ξ
/-- 规定 𝒮.AevalCoordCond ρ c t ϑ z 等条件。 -/ def ElimFinitePlaceCond {F : Type} [Field F] [NumberField F] (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (z : γ → F) (Λ : ℝ) : Prop := 𝒮.AevalCoordCond ρ c t ϑ z ∧ ∀ I v, 𝒮.adjugateEqPerm c t ϑ I ≠ 0 →
  (∀ j, 𝒮.valuationEq_9 c t ϑ (Sum.elim z v) (I j) = 0) → ∀ l,
    (∀ w : FinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) → w (𝒮.valuationEq_9 c t ϑ (Sum.elim z v) l) ≤ 1) ∧
    ∀ w : InfinitePlace F, (∀ I', w (𝒮.adjugateEqPerm c t ϑ I') ≤ w (𝒮.adjugateEqPerm c t ϑ I)) →
      w (𝒮.valuationEq_9 c t ϑ (Sum.elim z v) l) ≤ Real.exp Λ
/-- 要求存在 E 等，使所列约束同时成立。 -/ def NumFieldCardCond_42 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (N : ℕ) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (n : ℕ) (y : Finset E) (z : Fin (card σ) → γ → E), ∃ q t₀ germAux_16,
    𝒮.TotalDegreeRegularCond ρ (algebraMap ℚ E ∘ c) n z q t₀ germAux_16 ∧ finrank ℚ E ≤ N ∧ y.card ≤ N ∧ (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N ∧
      (∀ x ∈ y, ht x ≤ h) ∧ (∀ b k, z b k ∈ y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)
/-- 要求存在 E 等，使所列约束同时成立。 -/ def CharZeroRegularCond (c : γ → ℚ) (z : Fin (card σ) → γ → ℤ) : Prop := ∃ (E : Type) (_ : Field E) (_ : CharZero E)
  (t₀ : Fin s → E) (germAux_16 : E), 𝒮.Regular (algebraMap ℚ E ∘ c) t₀ germAux_16 ∧
    𝒮.ValEqElimCond (algebraMap ℚ E ∘ c) t₀ germAux_16 fun b k => (z b k : E)
end
/-- 规定 IsIntegral ℤ x 等条件。 -/ def IsIntegralExpCond {E : Type} [Field E] (b : ℝ) (x : E) : Prop := IsIntegral ℤ x ∧ ∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b
/-- 规定函数属于指定子环且规模受控。 -/ def CharZeroGermCond_10 : Prop := ∀ (F γ ι : Type) [Field F] [CharZero F] [Fintype γ] [Fintype ι] (𝒢 : Germ F) (a X L : ℕ)
  (c : γ → ℚ) (y : ι → 𝒢.K) (P : MvPolynomial (γ ⊕ ι) ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ a + 1 → card γ ≤ size L →
  (∀ k, ht (c k) ≤ size L * Real.log X) → (∀ l, 𝒢.CoeffEvalH X L (y l)) → BddDegA (size L) P →
    𝒢.CoeffEvalH X (L + dimA a 2) (derivationAux_2 (algebraMap ℚ 𝒢.K ∘ c) y P)
/-- 要求存在 γ 等，使所列约束同时成立。 -/ def CharZeroGermCond_14 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ)
  (e : Fin s ↪ σ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.MidMask a X L 2 → 𝒢.NormalizedUnitProximity a X L ξ →
  ξ ∘ .inl ∘ e = 𝒢.T ∘ j → ∃ (γ : Type) (_ : Fintype γ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
    𝒮.CardAbs 0 (size (L + 2 * dimA a 2)) ∧ (∀ k, ht (c k) ≤ size (L + 2 * dimA a 2) * Real.log X) ∧
      𝒢.CoeffEvalH X (L + 3 * dimA a 2) ϑ ∧ AlgIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ ∧ ∀ ρ, (∀ i, aeval ξ (ρ i) = 0) → 𝒮.IsAdmissible ρ c e
/-- 规定所列各项赋值条件。 -/ def CharZeroGermCond_13 : Prop := ∀ (F γ σ : Type) [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F)
  (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
  𝒢.MidMask a X L 3 → 𝒢.NormalizedUnitProximity a X L ξ → 𝒮.CardAbs 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) → 𝒢.CoeffEvalH X L ϑ →
  AlgIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ → let c' := algebraMap ℚ F ∘ c; let t := 𝒢.z.val ∘ 𝒢.T ∘ j
    𝒮.Regular c' t (𝒢.z.val ϑ) ∧ 𝒮.coordVar c' t (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ ∧
    (∀ i l, 𝒮.valuationEq_9 c' t (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l = 𝒢.mvPIffEval 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l)) ∧
    ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
      (𝒮.ValEqElimCond (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
        𝒮.ValEqElimCond c' t (𝒢.z.val ϑ) fun b k => (z b k : F)
/-- 规定 ValEqElimCond 的适用条件。 -/ def CharZeroCardCond_6 : Prop := ∀ (K γ σ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) (z : Fin (card σ) → γ → ℤ),
  AlgIndependentAlgebraMap_2 𝒮 c t ϑ ξ → CharZeroRegularCond 𝒮 c z → 𝒮.ValEqElimCond (algebraMap ℚ K ∘ c) t ϑ fun b k => (z b k : K)
/-- 规定 Exceptional 的适用条件。 -/ def NumFieldFinrankCond_216 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (x : σ → F) (ϑ : F),
  finrank ℚ F ≤ g → (card σ + r + 1) ^ (card σ + 1) ≤ a → 𝒮.CardAbs ρ g → 𝒮.IsAdmissible ρ c e →
  𝒮.Regular (algebraMap ℚ F ∘ c) (x ∘ e) ϑ → 𝒮.coordVar (algebraMap ℚ F ∘ c) (x ∘ e) ϑ ∘ .inl = x →
    Exceptional (2 ^ G g) x ∨ NumFieldCardCond_42 𝒮 ρ c (2 ^ G g) (2 ^ G g * (1 + ∑ k, ht (c k)))
/-- 要求存在 D 使 0 < D。 -/ def NumFieldFinrankCond_280 : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (h : ℝ) (y : Finset E),
  finrank ℚ E ≤ N → y.card ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) →
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ (N + 2) ^ 4 * h ∧ ∀ x ∈ y, IsIntegralExpCond ((N + 2) ^ 4 * h) (D * x)
/-- 要求存在 ω 等，使所列约束同时成立。 -/ def NumFieldCardCond_29 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E] (s r N : ℕ)
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (germAux_16 : E) (b : ℝ), 1 ≤ b →
  finrank ℚ E ≤ N → (∀ i k, IsIntegralExpCond b (z i k)) → 𝒮.ValEqElimCond c t₀ germAux_16 z →
    ∃ (ω : Fin (card σ) → E) (i : Fin (card σ) → Fin (card σ)) (z' : Fin (card σ) → γ → ℤ),
      (∀ p, IsIntegralExpCond (N * b) (ω p) ∧ ∀ k, (z' p k : ℚ) = Algebra.trace ℚ E (ω p * z (i p) k) ∧
        ht (z' p k : ℚ) ≤ (2 * N + 1) * b) ∧ 𝒮.ValEqElimCond c t₀ germAux_16 fun p k => (z' p k : E)
/-- 规定 ElimFinitePlaceCond 的适用条件。 -/ def NumFieldCardCond_30 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] (s r n N D : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (z : Fin (card σ) → γ → E) q t₀ germAux_16 (b : ℝ)
  (ω : E) (i : Fin (card σ)) (z' : γ → ℤ) (t : Fin s → F) (ϑ : F), 𝒮.TotalDegreeRegularCond ρ (algebraMap ℚ E ∘ c) n z q t₀ germAux_16 →
  finrank ℚ E ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ b → 0 < D → Real.log D ≤ b →
  (∀ I l k α, IsIntegralExpCond b (D * (q i I l k).coeff α)) → IsIntegralExpCond (N * b) ω →
  (∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * (D * z i k))) → 𝒮.Regular (algebraMap ℚ F ∘ c) t ϑ →
    ElimFinitePlaceCond 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z' k) ((3 * N + 3) * b)
/-- 要求存在满足所列约束的 z。 -/ def CardNumFieldCond_11 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r N : ℕ)
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ), 1 ≤ h → NumFieldCardCond_42 𝒮 ρ c N h → ∃ z : Fin (card σ) → γ → ℤ,
    (∀ b k, ht (z b k : ℚ) ≤ 3 * (N + 2) ^ 5 * h) ∧ CharZeroRegularCond 𝒮 c z ∧ ∀ (F : Type) [Field F] [NumberField F]
      (t : Fin s → F) (ϑ : F), 𝒮.Regular (algebraMap ℚ F ∘ c) t ϑ →
        ∀ b, ElimFinitePlaceCond 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z b k) (3 * (N + 2) ^ 5 * h)
/-- 规定条件 MatrixSubmatrixCond_2 x V A Λ。 -/ def NumFieldCardCond_34 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r : ℕ) (e : Fin s ↪ σ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ (c : γ → F) (t : Fin s → F) (ϑ : F) (z : Fin (card σ) → γ → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F) (Λ : ℝ), let x := 𝒮.coordVar c t ϑ
  0 ≤ Λ → (∀ l, x l ≠ 0) → Tangent ρ x V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i l, 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) → 𝒮.ValEqElimCond c t ϑ z →
  (∀ b, ElimFinitePlaceCond 𝒮 ρ c t ϑ (z b) Λ) → MatrixSubmatrixCond_2 x V A Λ
/-- 要求存在 𝒢 等，使所列约束同时成立。 -/ def CharZeroMvPolyCond_72 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ) (e : Fin s ↪ σ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r ≤ a → a ≤ L → 2 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i, MatDer X (size L) (ρ i)) → Tangent ρ x V → A = A.submatrix id .inl * V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    MatDer X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
    ∃ (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.NormalizedUnitProximity a X (L + dimA a 1) ξ ∧ 𝒢.z.val ∘ ξ = x ∧
      ξ ∘ .inl ∘ e = 𝒢.T ∘ j ∧ (∀ i, aeval ξ (ρ i) = 0) ∧ (𝒢.MidMask a X L 3 → ∀ i, 𝒢.mvPIffEval 𝒢.D ξ (j i) = A i)
/-- 规定条件 CharZeroGermCond_10。 -/ def VariantsHeightTransferCond_3 : Prop := CharZeroGermCond → CharZeroGermCond_10
/-- 规定条件 CharZeroGermCond_14。 -/ def VariantsHeightTransferCond : Prop := MonotoneCondCond → (∀ a, IsHomogGenCond_2 a (arithmeticAux a)^[729]) → CharZeroGermCond → InrInlCarrier → CharZeroGermCond_10 → CharZeroGermCond_14
/-- 规定条件 CharZeroGermCond_13。 -/ def VariantsHeightTransferCond_2 : Prop := Variants.TowerComparisons.SubEqCases.DerivationPolyCond → CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_10 → CharZeroGermCond_13
/-- 规定条件 NumFieldFinrankCond_216 a G'。 -/ def HeightTransferCond_57 : Prop := MonotoneCondCond → PolynomialElimination.HtTransferA → PolynomialElimination.EtaleCoordinatesDerivationCond_2 → ∀ a G G', MatIsSymmCases a G G' →
  CharZeroIsAlgClosedCond_54 a G → CardMvPolyCond_11 a G → CardMvPolyCond_9 a G → NumFieldFinrankCond_216 a G'
/-- 规定条件 CardNumFieldCond_11。 -/ def ArithCond_399 : Prop := NumFieldFinrankCond_280 → NumFieldCardCond_29 → NumFieldCardCond_30 → CardNumFieldCond_11
/-- 规定条件 CharZeroMvPolyCond_72。 -/ def ArithCond_391 : Prop := CharZeroGermCond → GermSizeCond → CharZeroGermCond_4 → CharZeroMvPolyCond_72
/-- 规定条件 NumFieldMvPolyCond_6。 -/ def ArithCond_71 : Prop := MonotoneCondCond → CharZeroGermCond → CharZeroMvPolyCond_72 → CharZeroGermCond_14 → CharZeroGermCond_13 → CharZeroCardCond_6 →
  (∀ a, NumFieldFinrankCond_216 a (arithmeticAux a)^[9 ^ 5]) → CardNumFieldCond_11 → NumFieldCardCond_34 → NumFieldMvPolyCond_6
/-- 规定条件 NumFieldMatrixCond_12。 -/ def ArithCond_55 : Prop := RationalAbc.mvMat.NumFieldFinitePlaceCond_4 → NumFieldMatrixCond_12
end Arithmetic.V.SharpForm
end
end

/- P.M22484 -/
section
namespace Arithmetic.V.SharpForm.ArithCond_55
open Matrix
variable {F : Type} [Field F]
/-- 用矩阵定义 detNeZero2。 -/ def detNeZero2 {ρ σ X : Type} (x : X → F) (R : Matrix ρ X F) (I : σ → X) : Matrix ρ σ F :=
  Matrix.of fun i t => R i (I t) / x (I t)
/-- 给出 detNeZero2 x (M * N) I 的等价表达式。 -/ private lemma mulEq_1357 {ρ τ σ X : Type} [Fintype τ] (x : X → F) (M : Matrix ρ τ F) (N : Matrix τ X F)
    (I : σ → X) : detNeZero2 x (M * N) I = M * detNeZero2 x N I := by
  ext i t
  simp [detNeZero2, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
/-- 证明 w M.det ≤ ∏ i, R i。 -/ theorem detLeProd {ι : Type} [Fintype ι] [DecidableEq ι] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (M : Matrix ι ι F) (R : ι → ℝ) (h : ∀ i j, w (M i j) ≤ R i) : w M.det ≤ ∏ i, R i := by
  rw [Matrix.det_apply]
  obtain ⟨p, -, hp⟩ := hw.finset_image_add_of_nonempty
    (fun p : Equiv.Perm ι => Equiv.Perm.sign p • ∏ i, M (p i) i) Finset.univ_nonempty
  refine hp.trans ?_
  have hs : w (Equiv.Perm.sign p • ∏ i, M (p i) i) = w (∏ i, M (p i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  rw [hs, map_prod]
  calc ∏ i, w (M (p i) i) ≤ ∏ i, R (p i) :=
        Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => h _ _
    _ = ∏ i, R i := Equiv.prod_comp p R
/-- 证明含矩阵的等式。 -/ theorem matrixEqDet_18 {σ X κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (x : X → F)
    (V : Matrix σ X F) (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F)
    (e : σ ≃ Fin s ⊕ κ) (I : σ → X) :
    ((detNeZero2 x ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) I).submatrix e id).det =
      D.det * (T.submatrix e id).det * Arithmetic.V.EffectiveForm.matrixDet_3 x V I := by
  have hsub : ∀ (A : Matrix (Fin s ⊕ κ) σ F) (C : Matrix σ σ F),
      (A * C).submatrix e id = A.submatrix e id * C := fun A C => by
    ext i j; simp [Matrix.mul_apply]
  rw [mulEq_1357, Matrix.mul_assoc, mulEq_1357, mulEq_1357, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsub,
    Matrix.det_mul, ← Matrix.submatrix_mul_equiv _ _ e e id, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  simp [Arithmetic.V.EffectiveForm.matrixDet_3, detNeZero2]
/-- 化简左端为 (D * (T.submatrix .inl id * V)) a。 -/ theorem matrixEqSubmatrix_4 {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F) (a : Fin s) :
    ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) (.inl a) = (D * (T.submatrix .inl id * V)) a := by
  rw [Matrix.mul_assoc (Matrix.fromBlocks D 0 0 1)]
  ext j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
/-- 证明含矩阵的等式。 -/ theorem matrixEqInr_4 {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F) (c : κ) :
    ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) (.inr c) =
      (T * V) (.inr c) + Y c ᵥ* (D * (T.submatrix .inl id * V)) := by
  rw [Matrix.mul_assoc (Matrix.fromBlocks D 0 0 1)]
  ext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, add_comm]
end Arithmetic.V.SharpForm.ArithCond_55
end

/- P.M14985 -/
section
namespace Arithmetic.V.SharpForm.ArithCond_55
open Matrix
/-- 选取 κ 等，使所列约束同时成立。 -/ theorem algIndepLeCard {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (P : Matrix (Fin s) σ F) (G : Matrix (Fin r) σ F) (hP : LinearIndependent F fun a => P a)
    (hspanA : ∀ z : σ → F, ∃ y y', z = y ᵥ* P + y' ᵥ* G) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (g : κ → Fin r) (e : σ ≃ Fin s ⊕ κ),
      ((Matrix.of (Sum.elim (fun a => P a) fun c => G (g c))).submatrix e id).det ≠ 0 := by
  classical
  set v : Fin s ⊕ Fin r → σ → F := Sum.elim (fun a => P a) fun c => G c with hvAux
  have hs : LinearIndepOn F v (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hP
  obtain ⟨b, -, hsbAux, hExistsLinearIndepOnExtensionSubset, hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  let κ : Type := {c : Fin r // Sum.inr c ∈ b}
  let f : Fin s ⊕ κ → Fin s ⊕ Fin r := Sum.map id Subtype.val
  have hf : Function.Injective f :=
    Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩
  have hrange : Set.range f = b := by
    ext x
    constructor
    · rintro ⟨a | c, rfl⟩
      · exact hsbAux ⟨a, rfl⟩
      · exact c.2
    · intro hx
      rcases x with a | c
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr ⟨c, hx⟩, rfl⟩
  set w : Fin s ⊕ κ → σ → F := Sum.elim (fun a => P a) fun c => G c.1 with hw
  have hwv : w = v ∘ f := by
    funext x
    rcases x with a | c <;> rfl
  have hli : LinearIndependent F w := by
    rw [hwv, ← linearIndepOn_range_iff hf, hrange]
    exact hb
  rw [← hrange, ← Set.range_comp, ← hwv] at hExistsLinearIndepOnExtensionSubset
  have htop : ⊤ ≤ Submodule.span F (Set.range w) := by
    intro z _
    obtain ⟨y, y', rfl⟩ := hspanA z
    rw [vecMul_eq_sum, vecMul_eq_sum]
    refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    · exact hExistsLinearIndepOnExtensionSubset ⟨Sum.inl i, Set.mem_univ _, rfl⟩
    · exact hExistsLinearIndepOnExtensionSubset ⟨Sum.inr i, Set.mem_univ _, rfl⟩
  have hcard : Fintype.card σ = Fintype.card (Fin s ⊕ κ) := by
    rw [← Module.finrank_fintype_fun_eq_card F, Module.finrank_eq_card_basis (Module.Basis.mk hli htop)]
  refine ⟨κ, inferInstance, inferInstance, Subtype.val, Fintype.equivOfCardEq hcard, ?_⟩
  have hunit : IsUnit ((Matrix.of w).submatrix (Fintype.equivOfCardEq hcard) id) := by
    rw [← linearIndependent_rows_iff_isUnit]
    exact hli.comp _ (Fintype.equivOfCardEq hcard).injective
  exact ((isUnit_iff_isUnit_det _).1 hunit).ne_zero
end Arithmetic.V.SharpForm.ArithCond_55
end

/- P.M87712 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Matrix Arithmetic.V.EffectiveForm
open Fintype (card)
namespace ArithCond_55
variable {F : Type} [Field F]
/-- 用矩阵定义 derivationIffSum。 -/ def derivationIffSum {σ X κ : Type} {s r : ℕ} (A : Matrix (Fin s) (σ ⊕ X) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) :
    Matrix (Fin s ⊕ κ) σ F :=
  Matrix.of (Sum.elim (fun a => A.submatrix id Sum.inl a) fun c => Γ (g c))
/-- 用矩阵定义 matrixAux_556。 -/ def matrixAux_556 {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (y : κ → Fin s → F) : Matrix (Fin s ⊕ κ) X F :=
  (Matrix.fromBlocks 1 0 (Matrix.of fun c => y c ᵥ* D⁻¹) 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
    ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)
section mvPIffEval
variable {σ ι κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} (V : Matrix σ (σ ⊕ ι) F)
  (A : Matrix (Fin s) (σ ⊕ ι) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) (D : Matrix (Fin s) (Fin s) F)
  (y : κ → Fin s → F)
/-- 化简左端为 (D * A) a。 -/ theorem matrixEqMul_94 (hA : A = A.submatrix id Sum.inl * V) (a : Fin s) :
    matrixAux_556 V (derivationIffSum A Γ g) D y (.inl a) = (D * A) a := by
  have h : (derivationIffSum A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  rw [matrixAux_556, matrixEqSubmatrix_4, h, ← hA]
/-- 化简左端为 (Γ * V) (g c) + y c ᵥ* A。 -/ theorem matrixEqAdd_26 (hA : A = A.submatrix id Sum.inl * V) (hD : D.det ≠ 0) (c : κ) :
    matrixAux_556 V (derivationIffSum A Γ g) D y (.inr c) = (Γ * V) (g c) + y c ᵥ* A := by
  have h : (derivationIffSum A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  have h2 : (derivationIffSum A Γ g * V) (.inr c) = (Γ * V) (g c) := by
    ext l
    simp [derivationIffSum, Matrix.mul_apply]
  rw [matrixAux_556, matrixEqInr_4, h, ← hA, h2]
  show (Γ * V) (g c) + (y c ᵥ* D⁻¹) ᵥ* (D * A) = _
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD.isUnit, Matrix.one_mul]
end mvPIffEval
/-- 证明 P 所需的性质。 -/ theorem submatrixAux_8 {σ X κ : Type} {s : ℕ} (x : X → F) (R : Matrix (Fin s ⊕ κ) X F)
    (e : σ ≃ Fin s ⊕ κ) (I : σ → X) (P : Fin s ⊕ κ → F → Prop)
    (h1 : ∀ a t, P (.inl a) (R (.inl a) (I t) / x (I t))) (h2 : ∀ c t, P (.inr c) (R (.inr c) (I t) / x (I t))) :
    ∀ i t, P (e i) ((detNeZero2 x R I).submatrix e id i t) := by
  intro i t
  show P (e i) (R (e i) (I t) / x (I t))
  generalize e i = j
  rcases j with a | c
  exacts [h1 a t, h2 c t]
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGt_3 {σ X : Type} [Fintype σ] {s : ℕ} (V : Matrix σ X F) (A₀ : Matrix (Fin s) σ F)
    (B : Fin s → X) (hB : ((A₀ * V).submatrix id B).det ≠ 0) : LinearIndependent F fun a => A₀ a := by
  have h1 : LinearIndependent F fun a => (A₀ * V).submatrix id B a :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hB.isUnit)
  refine LinearIndependent.of_comp ((LinearMap.funLeft F F B).comp (Matrix.vecMulLinear V)) ?_
  convert h1 using 1
  funext a j
  simp [Matrix.vecMulLinear, LinearMap.funLeft, Matrix.mul_apply, Matrix.vecMul, dotProduct]
/-- 选取满足所列约束的 y。 -/ theorem qEqNatDegree {X : Type} {s : ℕ} (A : Matrix (Fin s) X F) (B : Fin s → X)
    (hB : (A.submatrix id B).det ≠ 0) (ν : X → F) : ∃ y : Fin s → F, ∀ j, (ν + y ᵥ* A) (B j) = 0 := by
  refine ⟨-((ν ∘ B) ᵥ* (A.submatrix id B)⁻¹), fun j => ?_⟩
  have h : (ν ∘ B) ᵥ* (A.submatrix id B)⁻¹ ᵥ* A.submatrix id B = ν ∘ B := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB.isUnit, Matrix.vecMul_one]
  have h2 : ∀ z : Fin s → F, (z ᵥ* A) (B j) = (z ᵥ* A.submatrix id B) j := fun z => by
    simp [Matrix.vecMul, dotProduct]
  rw [Pi.add_apply, h2, Matrix.neg_vecMul, h]
  simp
/-- 证明 x (I t) 非零。 -/ theorem valueNeZero_16 {σ X : Type} [Fintype σ] [DecidableEq σ] {x : X → F} {V : Matrix σ X F} {I : σ → X}
    (h : matrixDet_3 x V I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold matrixDet_3
  exact Matrix.det_eq_zero_of_column_eq_zero t fun i => by simp [h0]
variable [NumberField F]
/-- 化简左端为 0。 -/ theorem infinitePlaceEqZero_3 (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hvAux : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hprodA := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hprodA
  have h := congrArg Real.log hprodA
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hvAux v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hvAux v) _).ne'
/-- 估计 Real.log (w M.det) 的上界。 -/ theorem logBound_681 (w : FinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (R : ι → ℝ)
    (hR : ∀ i, 0 < R i) (h : ∀ i j, w (M i j) ≤ R i) (hM : M.det ≠ 0) :
    Real.log (w M.det) ≤ ∑ i, Real.log (R i) := by
  have h1 : w M.det ≤ ∏ i, R i :=
    detLeProd w.1 (fun x y => FinitePlace.add_le w x y) M R h
  rw [← Real.log_prod (fun i _ => (hR i).ne')]
  exact Real.log_le_log (FinitePlace.pos_iff.mpr hM) h1
omit [NumberField F] in
/-- 估计 Real.log (v M.det) 的上界。 -/ theorem logBound_477 (v : InfinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (K : ℝ)
    (h : ∀ i j, v (M i j) ≤ Real.exp K) (hM : M.det ≠ 0) :
    Real.log (v M.det) ≤ Real.log (card ι).factorial + card ι * K := by
  have h1 : v M.det ≤ (card ι).factorial • Real.exp K ^ card ι := Matrix.det_le (abv := v.1) h
  rw [nsmul_eq_mul] at h1
  have hf : (0 : ℝ) < (card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 := Real.log_le_log (InfinitePlace.pos_iff.mpr hM) h1
  rwa [Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_exp] at h2
/-- 证明 w z ≤ (w c)⁻¹ * R。 -/ theorem mulBoundAux_277 (w : FinitePlace F) {c z : F} {R : ℝ} (hc : c ≠ 0) (h : w (c * z) ≤ R) :
    w z ≤ (w c)⁻¹ * R := by
  have hc' : 0 < w c := FinitePlace.pos_iff.mpr hc
  rw [map_mul] at h
  rw [inv_mul_eq_div, le_div_iff₀ hc', mul_comm]
  exact h
omit [NumberField F] in
/-- 以 L 作为有限和的上界。 -/ theorem sumLeL {s : ℕ} (a₀ : Option (Fin s)) {L : ℝ} (hL : 0 ≤ L) :
    ∑ a : Fin s, (if some a = a₀ then L else 0) ≤ L := by
  rcases a₀ with _ | a₁
  · simpa using hL
  · rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb]) (by simp)]
    simp
section maximalEqLog
variable {σ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} {x : σ ⊕ ι → F}
  {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Γ : Matrix (Fin r) σ F} {g : κ → Fin r}
  {e : σ ≃ Fin s ⊕ κ} {C : Matrix (Fin s) (Fin s) F}
omit [NumberField F] in
/-- 估计对数的上界。 -/ theorem logBound_359 (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((derivationIffSum A Γ g).submatrix e id).det ≠ 0) (v : InfinitePlace F) {Λ Λ' : ℝ} (hΛ : 0 ≤ Λ)
    (hValueNonneg_27 : 0 ≤ Λ') (hZImpl : ∀ a l, v ((C * A) a l / x l) ≤ Real.exp Λ')
    (hred : MatrixIsSymmHermiteHermiteData x A (Γ * V) fun t => v t ≤ Real.exp Λ) {I : σ → σ ⊕ ι} (hI : matrixDet_3 x V I ≠ 0) :
    Real.log (v (matrixDet_3 x V I)) + Real.log (v (C.det * ((derivationIffSum A Γ g).submatrix e id).det)) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') := by
  obtain ⟨B, hB, hred⟩ := hred
  choose y hy using fun c => qEqNatDegree A B hB ((Γ * V) (g c))
  have hM := matrixEqDet_18 x V (derivationIffSum A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) C y) I).submatrix e id).det = _ at hM
  have hb : ∀ i t, v ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) C y) I).submatrix e id i t) ≤ Real.exp (Λ + Λ') := by
    refine fun i t => submatrixAux_8 x _ e I (fun _ z => v z ≤ Real.exp (Λ + Λ')) (fun a t => ?_) (fun c t => ?_) i t
    · rw [matrixEqMul_94 V A Γ g C y hA]
      exact (hZImpl a (I t)).trans (Real.exp_le_exp.mpr (by linarith))
    · rw [matrixEqAdd_26 V A Γ g C y hA hC]
      exact (hred (g c) (y c) (hy c) (I t)).trans (Real.exp_le_exp.mpr (by linarith))
  have hNeA : ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := logBound_477 v _ (Λ + Λ') hb hNeA
  rw [hM, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (InfinitePlace.pos_iff.mpr hI).ne'] at h
  linarith
/-- 估计对数的上界。 -/ theorem logBound_500 (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((derivationIffSum A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {N : ℕ} (hN : (N : F) ≠ 0) {m : F}
    (hm : m ≠ 0) (hZImpl : ∀ a l, w (N * ((C * A) a l / x l)) ≤ 1) (hred : MatrixIsSymmHermiteHermiteData x A (Γ * V) fun t => w (m * t) ≤ 1)
    {I : σ → σ ⊕ ι} (hI : matrixDet_3 x V I ≠ 0) :
    Real.log (w (matrixDet_3 x V I)) + Real.log (w (C.det * ((derivationIffSum A Γ g).submatrix e id).det)) ≤
      -(s * Real.log (w (N : F))) - card κ * Real.log (w m) := by
  obtain ⟨B, hB, hred⟩ := hred
  choose y hy using fun c => qEqNatDegree A B hB ((Γ * V) (g c))
  have hM := matrixEqDet_18 x V (derivationIffSum A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) C y) I).submatrix e id).det = _ at hM
  have hN' : 0 < w (N : F) := FinitePlace.pos_iff.mpr hN
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have hb : ∀ i t, w ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) C y) I).submatrix e id i t) ≤
      Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => submatrixAux_8 x _ e I (fun j z => w z ≤ Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [matrixEqMul_94 V A Γ g C y hA]
      exact (mulBoundAux_277 w hN (hZImpl a (I t))).trans_eq (mul_one _)
    · simp only [Sum.elim_inr]
      rw [matrixEqAdd_26 V A Γ g C y hA hC]
      exact (mulBoundAux_277 w hm (hred (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have hNeA : ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := logBound_681 w _ _ (fun i => by rcases e i with a | c <;> simp [hN', hm']) hb hNeA
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [hM, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (FinitePlace.pos_iff.mpr hI).ne'] at h
  linarith
/-- 估计对数的上界。 -/ theorem logLeCard_12 (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((derivationIffSum A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {m : F} (hm : m ≠ 0)
    (hred : MatrixIsSymmHermiteHermiteData x A (Γ * V) fun t => w (m * t) ≤ 1) {q : ℕ} (hq : (q : F) ≠ 0) {rangeFilter MulNeZeroMapMulCond : ℝ} (cplx7 : 1 ≤ rangeFilter)
    (logAux_150 : Real.log (w (q : F))⁻¹ = MulNeZeroMapMulCond) (hLogBd45 : Real.log rangeFilter ≤ MulNeZeroMapMulCond) (hlt : ∀ z : F, w z < 1 → w z ≤ rangeFilter⁻¹)
    {U : Matrix (Fin s) (Fin s) F} {a₀ : Option (Fin s)} (hU : w U.det = 1)
    (hb : ∀ a l, (some a ≠ a₀ → w ((U * (C * A)) a l / x l) ≤ 1) ∧ w (q * ((U * (C * A)) a l / x l)) ≤ 1 ∧
      (w (x l) = 1 → w (q * ((U * (C * A)) a l / x l)) < 1))
    {I : σ → σ ⊕ ι} (hI : matrixDet_3 x V I ≠ 0) :
    Real.log (w (matrixDet_3 x V I)) + Real.log (w (C.det * ((derivationIffSum A Γ g).submatrix e id).det)) -
      (if ∃ t, w (x (I t)) ≠ 1 then Real.log rangeFilter else 0) ≤ -(card κ * Real.log (w m)) + (MulNeZeroMapMulCond - Real.log rangeFilter) := by
  obtain ⟨B, hB, hred⟩ := hred
  choose y hy using fun c => qEqNatDegree A B hB ((Γ * V) (g c))
  have hU0Aux : U.det ≠ 0 := fun h => by simp [h] at hU
  have boundAux_9 : (U * C).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hU0Aux hC
  have hM := matrixEqDet_18 x V (derivationIffSum A Γ g) (U * C) (Matrix.of fun c => y c ᵥ* (U * C)⁻¹) e I
  change ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) (U * C) y) I).submatrix e id).det = _ at hM
  have hq' : 0 < w (q : F) := FinitePlace.pos_iff.mpr hq
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have hRangeFilterEq_2 : 0 < rangeFilter := by linarith
  have hb' : ∀ i t, w ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) (U * C) y) I).submatrix e id i t) ≤
      Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then rangeFilter⁻¹ else 1) else 1)
        (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => submatrixAux_8 x _ e I (fun j z => w z ≤ Sum.elim (fun a => if some a = a₀ then
      (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then rangeFilter⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [matrixEqMul_94 V A Γ g (U * C) y hA, Matrix.mul_assoc]
      obtain ⟨h1, h2, h3⟩ := hb a (I t)
      split_ifs with ha hu
      · exact mulBoundAux_277 w hq (hlt _ (h3 (hu t)))
      · exact (mulBoundAux_277 w hq h2)
      · exact h1 ha
    · simp only [Sum.elim_inr]
      rw [matrixEqAdd_26 V A Γ g (U * C) y hA boundAux_9]
      exact (mulBoundAux_277 w hm (hred (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have hNeA : ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) (U * C) y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero boundAux_9 hT) hI
  have hpos : ∀ i, 0 < Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then rangeFilter⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) (e i) := by
    intro i
    rcases e i with a | c
    · simp only [Sum.elim_inl]
      split_ifs <;> positivity
    · simpa using hm'
  have h := logBound_681 w _ _ hpos hb' hNeA
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then rangeFilter⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hw : w ((detNeZero2 x (matrixAux_556 V (derivationIffSum A Γ g) (U * C) y) I).submatrix e id).det =
      w (C.det * ((derivationIffSum A Γ g).submatrix e id).det) * w (matrixDet_3 x V I) := by
    rw [hM, Matrix.det_mul]
    simp only [map_mul, hU, one_mul]
  rw [hw, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne' (FinitePlace.pos_iff.mpr hI).ne'] at h
  have hLogEqLogNonneg_79 : 0 ≤ Real.log rangeFilter := Real.log_nonneg cplx7
  have hLogEq_253 : ∀ a : Fin s, Real.log (if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then rangeFilter⁻¹ else 1) else 1) = if some a = a₀ then
        MulNeZeroMapMulCond + (if ∀ t, w (x (I t)) = 1 then -Real.log rangeFilter else 0) else 0 := by
    intro a
    split_ifs with ha hu
    · rw [Real.log_mul (inv_pos.mpr hq').ne' (inv_pos.mpr hRangeFilterEq_2).ne', logAux_150, Real.log_inv]
    · rw [mul_one, logAux_150, add_zero]
    · exact Real.log_one
  simp only [hLogEq_253] at h
  by_cases hu : ∀ t, w (x (I t)) = 1
  · have hs := sumLeL a₀ (L := MulNeZeroMapMulCond + -Real.log rangeFilter) (by linarith)
    simp only [hu, implies_true, ↓reduceIte] at h hs
    have rankOneAux : ¬ ∃ t, w (x (I t)) ≠ 1 := fun ⟨t, ht⟩ => ht (hu t)
    simp only [rankOneAux, ↓reduceIte]
    linarith
  · have hs := sumLeL a₀ (L := MulNeZeroMapMulCond + 0) (by linarith)
    simp only [hu, ↓reduceIte] at h hs
    have rankOneAux : ∃ t, w (x (I t)) ≠ 1 := by
      by_contra h'
      push Not at h'
      exact hu h'
    simp only [rankOneAux, ↓reduceIte]
    linarith
end maximalEqLog
end ArithCond_55
open ArithCond_55 in
/-- 证明条件 ArithCond_55。 -/ theorem hcompHspan : ArithCond_55 := by
  intro maximalEqLog F σ ι _ _ _ _ _ s N Λ Λ' x V A C hN hΛ hValueNonneg_27 hA hC hcomp valuationWithZero_4 a b ha hb
  obtain ⟨r, Γ, m, hspanA, hm0, hValSubring, hredW, hHspanHredW⟩ := hcomp
  obtain ⟨hSubmatrix_6, hPullEq_4⟩ := valuationWithZero_4
  obtain ⟨hPowEqMapPow, minAnalyticAt, hw, hD⟩ := maximalEqLog F
  have hli : LinearIndependent F fun a => A.submatrix id Sum.inl a := by
    obtain ⟨B, hB, -⟩ := hHspanHredW (Classical.arbitrary _)
    rw [hA] at hB
    exact linearIndependentGt_3 V _ B hB
  obtain ⟨κ, _, _, g, e, hT⟩ := algIndepLeCard (A.submatrix id Sum.inl) Γ hli hspanA
  change ((derivationIffSum A Γ g).submatrix e id).det ≠ 0 at hT
  obtain ⟨ψ, hDerivativeEqPow⟩ : ∃ ψ, ψ = C.det * ((derivationIffSum A Γ g).submatrix e id).det := ⟨_, rfl⟩
  have hψ : ψ ≠ 0 := hDerivativeEqPow ▸ mul_ne_zero hC hT
  have hm : (m : F) ≠ 0 := by simpa using hm0
  have inlInr : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hcard : (card σ : ℝ) = s + card κ := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hfin : ((Function.mulSupport fun w : FinitePlace F => w ψ) ∪
      (Function.mulSupport fun w : FinitePlace F => w (N : F)) ∪
      (Function.mulSupport fun w : FinitePlace F => w (m : F)) ∪
      ⋃ I : {I : σ → σ ⊕ ι // matrixDet_3 x V I ≠ 0},
        ((Function.mulSupport fun w : FinitePlace F => w (matrixDet_3 x V I.1)) ∪
          ⋃ t, Function.mulSupport fun w : FinitePlace F => w (x (I.1 t)))).Finite :=
    (((FinitePlace.hasFiniteMulSupport hψ).union (FinitePlace.hasFiniteMulSupport inlInr)).union
      (FinitePlace.hasFiniteMulSupport hm)).union (Set.finite_iUnion fun I =>
        (FinitePlace.hasFiniteMulSupport I.2).union
          (Set.finite_iUnion fun t => FinitePlace.hasFiniteMulSupport (valueNeZero_16 I.2 t)))
  have hout : ∀ w, w ∉ hfin.toFinset → w ψ = 1 ∧ w (N : F) = 1 ∧ w (m : F) = 1 ∧
      ∀ I, matrixDet_3 x V I ≠ 0 → w (matrixDet_3 x V I) = 1 ∧ ∀ t, w (x (I t)) = 1 := by
    intro w hw'
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw'
    exact ⟨hw'.1.1.1, hw'.1.1.2, hw'.1.2, fun I hI => ⟨(hw'.2 ⟨I, hI⟩).1, (hw'.2 ⟨I, hI⟩).2⟩⟩
  unfold Arithmetic.V.infinitePlaceMult
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw'
    by_contra hwS
    obtain ⟨-, -, -, hj⟩ := hout w hwS
    apply hw'
    obtain ⟨h1, h2⟩ := hj (b w) (hb w)
    simp [h1, h2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (matrixDet_3 x V (a v))) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ) := by
    intro v
    have h := logBound_359 hA hC hT v hΛ hValueNonneg_27 (hSubmatrix_6 v) (hHspanHredW v) (ha v)
    rw [← hDerivativeEqPow] at h
    linarith
  have hRepEqZero : ∀ w : FinitePlace F, Real.log (w (matrixDet_3 x V (b w))) -
      (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      -Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
        (if w (N : F) = 1 then minAnalyticAt w * Real.log (hPowEqMapPow w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
          else 0) := by
    intro w
    obtain ⟨hnpos, hvalAux, hnorm, hlt⟩ := hw w
    have hIdealEqBy_15 : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact w.maximalIdeal.ne_bot
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    by_cases hNBound_6 : w (N : F) = 1
    · have := Fact.mk (hPowEqMapPow w).2
      have hq : ((hPowEqMapPow w : ℕ) : F) ≠ 0 := by exact_mod_cast (hPowEqMapPow w).2.ne_zero
      have hwq : w ((hPowEqMapPow w : ℕ) : F) = (((hPowEqMapPow w : ℕ) : ℝ)⁻¹) ^ minAnalyticAt w := by
        have h := hvalAux ((hPowEqMapPow w : ℕ) : ℚ)
        rw [Rat.cast_natCast] at h
        rw [h, padicNorm.padicNorm_p_of_prime]
        push_cast
        rfl
      have hq1Aux : (1 : ℝ) < ((hPowEqMapPow w : ℕ) : ℝ) := by exact_mod_cast (hPowEqMapPow w).2.one_lt
      have hlt1 : w ((hPowEqMapPow w : ℕ) : F) < 1 := by
        rw [hwq]
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq1Aux) hnpos.ne'
      obtain ⟨U, a₀, hU, hbUImpl⟩ := (hPullEq_4 w).2 hNBound_6 (hPowEqMapPow w) (hPowEqMapPow w).2 hlt1
      have logAux_150 : Real.log (w ((hPowEqMapPow w : ℕ) : F))⁻¹ = minAnalyticAt w * Real.log (hPowEqMapPow w : ℕ) := by
        rw [hwq, ← inv_pow, inv_inv, Real.log_pow]
      have hLogBd45 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ minAnalyticAt w * Real.log (hPowEqMapPow w : ℕ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by linarith) (by exact_mod_cast hnorm)
      have h := logLeCard_12 hA hC hT w hm (hredW w) hq hIdealEqBy_15 logAux_150 hLogBd45 hlt hU hbUImpl (hb w)
      rw [← hDerivativeEqPow] at h
      simp only [hNBound_6, ↓reduceIte, Real.log_one]
      linarith
    · have h := logBound_500 hA hC hT w inlInr hm ((hPullEq_4 w).1 hNBound_6) (hredW w) (hb w)
      rw [← hDerivativeEqPow] at h
      have rankOneAux : 0 ≤ (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact Real.log_nonneg hIdealEqBy_15
        · exact le_rfl
      simp only [hNBound_6, ↓reduceIte]
      linarith
  set S := hfin.toFinset
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hHwEq := infinitePlaceEqZero_3 ψ hψ S fun w hw' => (hout w hw').1
  have coprimeCard := infinitePlaceEqZero_3 (N : F) inlInr S fun w hw' => (hout w hw').2.1
  have hpmAux := infinitePlaceEqZero_3 (m : F) hm S fun w hw' => (hout w hw').2.2.1
  simp only [InfinitePlace.map_natCast] at coprimeCard
  rw [← Finset.sum_mul, hmult] at coprimeCard
  have algMap147 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) ≤ finrank ℚ F * Λ := by
    rw [← hmult, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : v (m : F) ≤ max 1 (house (m : F)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_embedding_le_house _ _
    exact (Real.log_le_log (InfinitePlace.pos_iff.mpr hm) h1).trans hValSubring
  have hDS := hD (S.filter fun w => w (N : F) = 1)
  rw [Finset.sum_filter] at hDS
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (matrixDet_3 x V (a v))) ≤
      finrank ℚ F * (Real.log (card σ).factorial + card σ * (Λ + Λ')) -
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ S) => hRepEqZero w
  have h3 : ∑ w ∈ S, (-Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
      (if w (N : F) = 1 then minAnalyticAt w * Real.log (hPowEqMapPow w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        else 0)) = -∑ w ∈ S, Real.log (w ψ) - s * ∑ w ∈ S, Real.log (w (N : F)) -
      card κ * ∑ w ∈ S, Real.log (w (m : F)) + ∑ w ∈ S, (if w (N : F) = 1 then
        minAnalyticAt w * Real.log (hPowEqMapPow w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have hLogBound_38 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hfactImpl : Real.log (card σ).factorial ≤ card σ * card σ := by
    rcases Nat.eq_zero_or_pos (card σ) with h0 | hpos
    · simp [h0]
    · have hle : ((card σ).factorial : ℝ) ≤ (card σ : ℝ) ^ card σ := by
        exact_mod_cast Nat.factorial_le_pow (card σ)
      calc Real.log (card σ).factorial ≤ Real.log ((card σ : ℝ) ^ card σ) :=
            Real.log_le_log (by positivity) hle
        _ = card σ * Real.log (card σ) := Real.log_pow _ _
        _ ≤ card σ * card σ := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (Nat.cast_nonneg _)
  have hsN : (s : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(s * (finrank ℚ F * Real.log N)) := by
    rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
    ring
  have injRingHom : (card κ : ℝ) * ∑ w ∈ S, Real.log (w (m : F)) ≥ -(card κ * (finrank ℚ F * Λ)) := by
    rw [show ∑ w ∈ S, Real.log (w (m : F)) = -∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) by
      linarith]
    nlinarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hs : (s : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hk : (card κ : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have e1 : (finrank ℚ F : ℝ) * Real.log (card σ).factorial ≤ finrank ℚ F * (card σ * card σ) :=
    mul_le_mul_of_nonneg_left hfactImpl hd
  have e2 : (s : ℝ) * (finrank ℚ F * Real.log N) ≤ card σ * (finrank ℚ F * Real.log N) :=
    mul_le_mul_of_nonneg_right hs (mul_nonneg hd hLogBound_38)
  have e3A : (card κ : ℝ) * (finrank ℚ F * Λ) ≤ card σ * (finrank ℚ F * Λ) :=
    mul_le_mul_of_nonneg_right hk (mul_nonneg hd hΛ)
  have h4 := add_le_add h1 (h2.trans_eq h3)
  refine le_trans (le_of_eq ?_) (h4.trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · linarith
end Arithmetic.V.SharpForm
end
end

/- P.M12301 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Matrix Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.modularCard
open Fintype (card)
namespace NumFieldCardCond_34
variable {γ σ F : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field F] {s r : ℕ}
/-- 证明 varLocalHeight (1 : 𝓞 K) = 0。 -/ theorem endAux_5 (K : Type) [Field K] [NumberField K] : varLocalHeight (1 : 𝓞 K) = 0 := by
  have h := house_intCast (K := K) 1
  simp only [Int.cast_one, abs_one] at h
  unfold varLocalHeight
  simp [h]
omit [Fintype σ] [DecidableEq σ] in
/-- 选取满足所列约束的 D。 -/ theorem valuationEqEqSum_3 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → F, ∀ z, 𝒮.val5 c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => evalDerivation c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    evalDerivation c t ϑ (Polynomial.derivative f) *
      evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      evalDerivation c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [FldZeroZero.val5, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
omit [Fintype σ] [DecidableEq σ] in
/-- 选取满足所列约束的 L。 -/ theorem valuationEqEqSum (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → F, ∀ z, 𝒮.valuationEq_9 c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := valuationEqEqSum_3 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := valuationEqEqSum_3 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / evalDerivation c t ϑ (𝒮.A l) - D' k / evalDerivation c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [FldZeroZero.valuationEq_9, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
omit [Fintype σ] [DecidableEq σ] in
/-- 证明两侧 valuationEq_9 的值相同。 -/ theorem valuationEqEq_13 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F) (z : γ → F)
    (y : Fin s → F) (l : σ ⊕ Fin r) : 𝒮.valuationEq_9 c t ϑ (Sum.elim z y) l =
      𝒮.valuationEq_9 c t ϑ (Sum.elim z 0) l + ∑ j, y j * 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨L, hL⟩ := valuationEqEqSum 𝒮 c t ϑ l
  simp only [hL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_119 {ι : Type} [Fintype ι] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (w : ι → F) (z : ι → γ → F) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim (∑ b, w b • z b) 0) l =
      ∑ b, w b * 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) 0) l := by
  obtain ⟨L, hL⟩ := valuationEqEqSum 𝒮 c t ϑ l
  simp only [hL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
omit [Fintype γ] in
/-- 化简左端为 u。 -/ theorem inlEqU_2 {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} (hV : Tangent ρ x V) (u : σ ⊕ Fin r → F)
    (hu : ∀ i, ∑ l, aeval x (pderiv l (ρ i)) * u l = 0) : (fun i => u (.inl i)) ᵥ* V = u := by
  set d : σ ⊕ Fin r → F := u - (fun i => u (.inl i)) ᵥ* V with hd
  have transcendentalAlgebraMap_9 : ∀ i, d (.inl i) = 0 := by
    intro i
    simp only [hd, Pi.sub_apply, Matrix.vecMul, dotProduct, hV.2.2.1, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have hkerAux : ∀ i, ∑ l, aeval x (pderiv l (ρ i)) * d l = 0 := by
    intro i
    have hV' : ∑ l, aeval x (pderiv l (ρ i)) * ((fun j => u (.inl j)) ᵥ* V) l = 0 := by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h := hV.2.2.2 k i
      calc ∑ l, aeval x (pderiv l (ρ i)) * (u (.inl k) * V k l)
          = u (.inl k) * ∑ l, V k l * aeval x (pderiv l (ρ i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h, mul_zero]
    simp only [hd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hu i, hV', sub_self]
  have hDepPos_3 : (fun j => d (.inr j)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hV.2.1 ?_
    funext i
    have h := hkerAux i
    rw [Fintype.sum_sum_type] at h
    simp only [transcendentalAlgebraMap_9, mul_zero, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have hzeroA : d = 0 := by
    funext l
    rcases l with i | j
    · exact transcendentalAlgebraMap_9 i
    · exact congrFun hDepPos_3 j
  exact (sub_eq_zero.1 hzeroA).symm
/-- 给出 𝒮.adjugateEqPerm c t ϑ I 的等价表达式。 -/ theorem evalEq_15 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F) (x : σ ⊕ Fin r → F)
    (A : Matrix (Fin s) (σ ⊕ Fin r) F)
    (hA : ∀ i l, 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
  rw [← Matrix.det_mul_row]
  simp only [FldZeroZero.adjugateEqPerm]
  congr 1
  ext j i
  simp [hA, Matrix.submatrix, div_eq_inv_mul]
end NumFieldCardCond_34
open NumFieldCardCond_34 in
/-- 证明条件 NumFieldCardCond_34。 -/ theorem dsimpCoord : NumFieldCardCond_34 := by
  intro F γ σ _ _ _ _ _ s r e 𝒮 ρ c t ϑ z V A Λ
  dsimp only
  set x := 𝒮.coordVar c t ϑ
  intro hΛ hx hV he hA hspanA finsuppSingle_53
  let Γ : Matrix (Fin (card σ)) σ F :=
    Matrix.of fun b i => x (.inl i) * 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) 0) (.inl i)
  have hfieldImpl : ∀ b l, (Γ * V) b l = x l * 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) 0) l := by
    intro b l
    have h := inlEqU_2 hV (fun l => x l * 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) 0) l) (finsuppSingle_53 b).1
    rw [← congrFun h l]
    simp [Γ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hAx : ∀ j l, A j l = x l * 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
    intro j l
    rw [hA, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ b (y : Fin s → F) l,
      ((Γ * V) b + y ᵥ* A) l = x l * 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) y) l := by
    intro b y l
    rw [Pi.add_apply, hfieldImpl, valuationEqEq_13 𝒮 c t ϑ (z b) y, mul_add]
    simp only [Matrix.vecMul, dotProduct, hAx, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hI₀ : 𝒮.adjugateEqPerm c t ϑ (Sum.inl ∘ e) ≠ 0 := by
    rw [evalEq_15 𝒮 c t ϑ x A hA, he, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have hdetAux : ∀ I, 𝒮.adjugateEqPerm c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI hd =>
    hI (by rw [evalEq_15 𝒮 c t ϑ x A hA, hd, mul_zero])
  have hkill : ∀ b y (I : Fin s → σ ⊕ Fin r), (∀ j, ((Γ * V) b + y ᵥ* A) (I j) = 0) →
      ∀ j, 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) y) (I j) = 0 := fun b y I h j => by
    have h' := h j
    rw [hsplit] at h'
    exact (mul_eq_zero.1 h').resolve_left (hx _)
  have hquot : ∀ b y l, ((Γ * V) b + y ᵥ* A) l / x l = 𝒮.valuationEq_9 c t ϑ (Sum.elim (z b) y) l := fun b y l => by
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  refine ⟨card σ, Γ, 1, fun v => ?_, one_ne_zero, by rw [endAux_5]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · obtain ⟨y, y', hyyAux⟩ := hspanA fun i => v i / x (.inl i)
    refine ⟨y, y', funext fun i => ?_⟩
    have h := hyyAux i
    rw [valuationEqEq_13, valuationEqEq_119, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id, Γ, Matrix.of_apply, hAx,
      (add_mul), Finset.sum_mul]
    rw [add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨I, -, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image Finset.univ (fun I => w (𝒮.adjugateEqPerm c t ϑ I))
      ⟨_, Finset.mem_univ (Sum.inl ∘ e)⟩
    have hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0 := by
      intro hz
      have h := hIsMaximalEqIdeal_2 _ (Finset.mem_univ (Sum.inl ∘ e))
      rw [hz, map_zero] at h
      exact absurd (FinitePlace.pos_iff.2 hI₀) (not_lt.2 h)
    refine ⟨I, hdetAux I hI, fun b y hzeroA l => ?_⟩
    beta_reduce
    rw [h1, one_mul, hquot]
    exact ((finsuppSingle_53 b).2 I y hI (hkill b y I hzeroA) l).1 w fun I' => hIsMaximalEqIdeal_2 I' (Finset.mem_univ _)
  · obtain ⟨I, -, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image Finset.univ (fun I => w (𝒮.adjugateEqPerm c t ϑ I))
      ⟨_, Finset.mem_univ (Sum.inl ∘ e)⟩
    have hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0 := by
      intro hz
      have h := hIsMaximalEqIdeal_2 _ (Finset.mem_univ (Sum.inl ∘ e))
      rw [hz, map_zero] at h
      exact absurd (InfinitePlace.pos_iff.2 hI₀) (not_lt.2 h)
    refine ⟨I, hdetAux I hI, fun b y hzeroA l => ?_⟩
    beta_reduce
    rw [hquot]
    exact ((finsuppSingle_53 b).2 I y hI (hkill b y I hzeroA) l).2 w fun I' => hIsMaximalEqIdeal_2 I' (Finset.mem_univ _)
end Arithmetic.V.SharpForm
end
end

/- P.M70492 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V.SubIffFam
open AbcStatement (ht)
open Fintype (card)
namespace ArithCond_399
/-- 证明条件 ValEqElimCond。 -/ theorem mulGt_92 {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.ValEqElimCond c t ϑ z) : 𝒮.ValEqElimCond c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', hvAux⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact hvAux i
/-- 证明条件 IsIntegralExpCond b (0 : E)。 -/ theorem isIntegralZeroExpPos {E : Type} [Field E] (b : ℝ) : IsIntegralExpCond b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩
/-- 证明条件 ElimFinitePlaceCond。 -/ theorem expLeExp_2 {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : FldZeroZero γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : ElimFinitePlaceCond 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    ElimFinitePlaceCond 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI hvAux l => ⟨(h.2 I v hI hvAux l).1,
    fun w hw => ((h.2 I v hI hvAux l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩
/-- 以 3 * (N + 2) ^ 5 * h 作为左端的上界。 -/ theorem powBoundAux_342 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring
/-- 以 3 * (N + 2) ^ 5 * h 作为左端的上界。 -/ theorem powBoundAux_1165 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring
/-- 证明 1 ≤ ((N : ℝ) + 2) ^ 4 * h。 -/ theorem oneLeMax (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh
end ArithCond_399
open ArithCond_399 in
/-- 证明条件 ArithCond_399。 -/ theorem hzHspan : ArithCond_399 := by
  intro existsMemOfMeasureNeZeroOfAe argumentAux_38 naturalAux_50 γ σ _ _ _ s r N 𝒮 ρ c h hh sizeDim_6
  obtain ⟨E, _, _, n, y, z, q, t₀, germAux_16, hW, hE, hy, hn, hyh, hzy, hq⟩ := sizeDim_6
  obtain ⟨D, hD, hLogEqLogNonneg_3, hDy⟩ := existsMemOfMeasureNeZeroOfAe E N h y hE hy hh hyh
  have hb := oneLeMax N hh
  have listHeightLog : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', hspanA⟩ := argumentAux_38 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ germAux_16
    _ hb hE (fun i k => hDy _ (hzy i k)) (mulGt_92 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (powBoundAux_342 N listHeightLog), ⟨E, inferInstance, inferInstance, t₀, germAux_16,
    hW.2.1, hspanA⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, IsIntegralExpCond (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact isIntegralZeroExpPos _
    · exact hDy _ hmem
  exact expLeExp_2 (naturalAux_50 F γ σ E s r n N D 𝒮 ρ c z q t₀ germAux_16 _ (ω p) (i p) (z' p) t ϑ hW hE hn hb hD hLogEqLogNonneg_3
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (powBoundAux_1165 N listHeightLog)
end Arithmetic.V.SharpForm
end
end

/- P.M16000 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam.NumFieldIsIntegralCond
open NumberField Module MvPolynomial
open scoped Pointwise
open NumberField Module
/-- 证明 ‖x‖ ≤ 1 + ∑ k, ‖a k‖。 -/ theorem normLeSum_4 {K : Type} [NormedField K] {n : ℕ} (x : K) (a : Fin n → K)
    (h : x ^ n + ∑ k, a k * x ^ (k : ℕ) = 0) : ‖x‖ ≤ 1 + ∑ k, ‖a k‖ := by
  have hs : 0 ≤ ∑ k, ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  cases n with
  | zero => simp at h
  | succ n =>
    have hxn : ‖x‖ ^ n * ‖x‖ ≤ ‖x‖ ^ n * ∑ k, ‖a k‖ := by
      have e : x ^ (n + 1) = -∑ k, a k * x ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
      rw [← pow_succ, ← norm_pow, e, norm_neg, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx.le (Nat.lt_succ_iff.mp k.2)) (norm_nonneg _)
    have := le_of_mul_le_mul_left hxn (pow_pos (by linarith) n)
    linarith
/-- 证明 x 在整数环上整。 -/ theorem isIntegralAux_4 {E : Type} [Field E] {n : ℕ} (x : E) (e : Fin n → E) (he : ∀ k, IsIntegral ℤ (e k))
    (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral ℤ x := by
  let A := integralClosure ℤ E
  let f : Fin n → A := fun k => ⟨e k, he k⟩
  have hm : (Polynomial.X ^ n + ∑ k, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)
  refine isIntegral_trans (R := ℤ) (A := A) x ⟨_, hm, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, f] using h
/-- 选取满足条件的整数 m。 -/ theorem traceEq_28 {E : Type} [Field E] [NumberField E] {x : E} (hx : IsIntegral ℤ x) :
    ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ E x := by
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := E) hx)
  exact ⟨m, by simpa using hm⟩
/-- 证明给定的迹界。 -/ theorem traceLeFinrank {E : Type} [Field E] [NumberField E] (x : E) :
    |((Algebra.trace ℚ E x : ℚ) : ℝ)| ≤ ∑ τ : E →ₐ[ℚ] ℂ, ‖τ x‖ := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := x)
  have e : |((Algebra.trace ℚ E x : ℚ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.trace ℚ E x)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [e, h]
  exact norm_sum_le _ _
/-- 证明 ‖φ x‖ ≤ Height.mulHeight₁ x。 -/ theorem normLeHeight_4 {E : Type} [Field E] [NumberField E] (x : E) (φ : E →+* ℂ) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply]
  have hinf : ∀ v : InfinitePlace E, 1 ≤ max (v x) 1 ^ v.mult := fun v => one_le_pow₀ (le_max_right _ _)
  have hprodA : 1 ≤ ∏ v : InfinitePlace E, max (v x) 1 ^ v.mult := Finset.one_le_prod₀ fun v _ => hinf v
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace E, max (v x) 1 := one_le_finprod fun v => le_max_right _ _
  have hw : max (InfinitePlace.mk φ x) 1 ^ (InfinitePlace.mk φ).mult ≤
      ∏ v : InfinitePlace E, max (v x) 1 ^ v.mult := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (InfinitePlace.mk φ))]
    exact le_mul_of_one_le_right (zero_le_one.trans (hinf _)) (Finset.one_le_prod₀ fun v _ => hinf v)
  calc InfinitePlace.mk φ x ≤ max (InfinitePlace.mk φ x) 1 := le_max_left _ _
    _ ≤ max (InfinitePlace.mk φ x) 1 ^ (InfinitePlace.mk φ).mult :=
        le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero
    _ ≤ ∏ v : InfinitePlace E, max (v x) 1 ^ v.mult := hw
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hprodA) hfin
/-- 证明 padicNorm p (x.den : ℤ) = 1。 -/ theorem padicNormEqOne {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : padicNorm p x ≤ 1) : padicNorm p (x.den : ℤ) = 1 := by
  rw [padicNorm.int_eq_one_iff]
  intro hd
  have hnum : ¬ (p : ℤ) ∣ x.num := fun hn => by
    have := Nat.Coprime.coprime_dvd_left (Int.natCast_dvd_natCast.mp (by simpa using hd)) x.reduced.symm
    exact (Nat.Prime.one_lt (Fact.out : p.Prime)).ne' (Nat.Coprime.eq_one_of_dvd this
      (Int.natCast_dvd.mp hn))
  have e : padicNorm p x * padicNorm p (x.den : ℤ) = padicNorm p (x.num : ℤ) := by
    rw [← padicNorm.mul]; push_cast; rw [Rat.mul_den_eq_num]
  rw [(padicNorm.int_eq_one_iff _).2 hnum] at e
  have hlt := (padicNorm.int_lt_one_iff (p := p) _).2 hd
  have h0 : 0 ≤ padicNorm p x := padicNorm.nonneg _
  nlinarith [padicNorm.nonneg (p := p) (x.den : ℤ)]
open NumberField Module
/-- 选取 j 使 M ^ (j + 1) = M ^ j。 -/ theorem powEq_192 {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (M : Submodule K E) (h1 : (1 : E) ∈ M) : ∃ j ≤ finrank K E, M ^ (j + 1) = M ^ j := by
  by_contra hNeA
  push Not at hNeA
  have hle : ∀ j, M ^ j ≤ M ^ (j + 1) := fun j => by
    rw [pow_succ]
    conv_lhs => rw [← mul_one (M ^ j)]
    exact Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (Submodule.one_le.2 h1 hb)
  have key : ∀ j ≤ finrank K E, j + 1 ≤ finrank K ↥(M ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, Nat.zero_add, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro h0
      have : (1 : E) ∈ (1 : Submodule K E) := Submodule.one_le.1 le_rfl
      rw [h0, Submodule.mem_bot] at this
      exact one_ne_zero this
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have hlt : M ^ j < M ^ (j + 1) := lt_of_le_of_ne (hle j) (hNeA j (by omega)).symm
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (M ^ finrank K E)
  omega
/-- 归纳得 F * M ^ i ≤ F。 -/ theorem powLeF {K E : Type} [Field K] [Field E] [Algebra K E] {M F : Submodule K E} (h : F * M ≤ F) (i : ℕ) :
    F * M ^ i ≤ F := by
  induction i with
  | zero => rw [pow_zero, mul_one]
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (ih ha) hb).trans h
/-- 选取 ι 等，使所列约束同时成立。 -/ theorem algebraMapEq_154 {E : Type} [Field E] [NumberField E] (F : Submodule ℚ E) (srMvP : Set E)
    (hF : Submodule.span ℚ srMvP = F) (hinv : ∀ x ∈ F, x⁻¹ ∈ F) :
    ∃ (ι : Type) (_ : Fintype ι) (ω : ι → E) (β : ι → E), (∀ i, ω i ∈ srMvP) ∧
      ∀ x ∈ F, x = ∑ i, algebraMap ℚ E (Algebra.trace ℚ E (ω i * x)) * β i := by
  classical
  obtain ⟨t, htS, hspanA, hli⟩ := exists_linearIndependent ℚ srMvP
  have hfin : t.Finite := LinearIndependent.setFinite hli
  have : Fintype t := hfin.fintype
  let Φ : F →ₗ[ℚ] (t → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ E (i * x)
      map_add' := fun x y => by funext i; simp [mul_add]
      map_smul' := fun a x => by
        funext i
        simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_smul_comm, map_smul, smul_eq_mul] }
  have hvan : ∀ x : F, Φ x = 0 → ∀ f ∈ F, Algebra.trace ℚ E (f * x) = 0 := by
    intro x hx f hf
    rw [← hF, ← hspanA] at hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact congrFun hx ⟨f, hf⟩
    | zero => simp
    | add f g _ _ hf hg => rw [add_mul, map_add, hf, hg, add_zero]
    | smul a f _ hf => rw [smul_mul_assoc, map_smul, hf, smul_zero]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hValueNonneg_37 : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have := hvan x hx _ (hinv x x.2)
    rw [inv_mul_cancel₀ hValueNonneg_37, ← map_one (algebraMap ℚ E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at this
    exact finrank_pos.ne' this
  have hdim : finrank ℚ F = finrank ℚ (t → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, ← hF, ← hspanA]
    have := finrank_span_eq_card (R := ℚ) (b := ((↑) : t → E)) hli
    rwa [Subtype.range_coe] at this
  let e := Φ.linearEquivOfInjective hinj hdim
  refine ⟨↥t, inferInstance, fun i : t => (i : E), fun i : t => (e.symm (Pi.single i 1) : E), fun i => htS i.2, fun x hx => ?_⟩
  have key : e (∑ i : t, Algebra.trace ℚ E ((i : E) * x) • e.symm (Pi.single i 1)) = e ⟨x, hx⟩ := by
    rw [map_sum]
    funext j
    simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [LinearMap.linearEquivOfInjective_apply]
    rfl
  have h2 : ((∑ i : t, Algebra.trace ℚ E ((i : E) * x) • e.symm (Pi.single i 1) : F) : E) = x :=
    congrArg Subtype.val (e.injective key)
  conv_lhs => rw [← h2]
  simp [Algebra.smul_def]
open Module
/-- 选取满足所列约束的 e。 -/ theorem matE54 {K ι κ τ σ' : Type} [Field K] [Fintype σ'] [Fintype κ] [Fintype τ] {m : ℕ}
    (A : Matrix κ σ' K) (T : Matrix τ σ' K) (U : ι → κ → K) (z : Fin m → κ → K)
    (hz : ∀ b, z b ∈ Submodule.span K (Set.range U))
    (hspanA : ∀ v : σ' → K, ∃ (y : τ → K) (y' : Fin m → K), v = Matrix.vecMul (∑ b, y' b • z b) A + Matrix.vecMul y T) :
    ∃ e : Fin (Fintype.card σ') → Option ι, ∀ v : σ' → K, ∃ (y : τ → K) (y' : Fin (Fintype.card σ') → K),
      v = Matrix.vecMul (∑ b, y' b • (e b).elim 0 U) A + Matrix.vecMul y T := by
  classical
  let specA : (κ → K) →ₗ[K] (σ' → K) := Matrix.vecMulLinear A
  let R := LinearMap.range (Matrix.vecMulLinear T)
  let π := R.mkQ
  have numberFieldHouse_2 : ∀ y, π (Matrix.vecMul y T) = 0 := fun y =>
    (Submodule.Quotient.mk_eq_zero R).2 ⟨y, rfl⟩
  let X : Set ((σ' → K) ⧸ R) := Set.range fun i => π (specA (U i))
  have hX : Submodule.span K X = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨v, rfl⟩ := R.mkQ_surjective w
    obtain ⟨y, y', hvAux⟩ := hspanA v
    have hmem : ∑ b, y' b • z b ∈ Submodule.span K (Set.range U) :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hz b)
    have e1 : R.mkQ v = (π ∘ₗ specA) (∑ b, y' b • z b) := by
      rw [hvAux, map_add, numberFieldHouse_2, add_zero]
      rfl
    rw [e1]
    have := Submodule.mem_map_of_mem (f := π ∘ₗ specA) hmem
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  obtain ⟨t, htX, hspan', hli⟩ := exists_linearIndependent K X
  have hfin : t.Finite := LinearIndependent.setFinite hli
  have : Fintype t := hfin.fintype
  have hcard : Fintype.card t ≤ Fintype.card σ' := by
    have h1 : Fintype.card t ≤ finrank K ((σ' → K) ⧸ R) := by convert hli.fintype_card_le_finrank
    have h2 := Submodule.finrank_quotient_le R
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  have hMonomialE : ∀ x : t, ∃ i, π (specA (U i)) = x := fun x => htX x.2
  let e : Fin (Fintype.card σ') → Option ι := fun b =>
    if h : b.val < Fintype.card t then some (Classical.choose (hMonomialE ((Fintype.equivFin t).symm ⟨b, h⟩))) else none
  refine ⟨e, fun v => ?_⟩
  let g : Fin (Fintype.card σ') → (σ' → K) ⧸ R := fun b => π (specA ((e b).elim 0 U))
  have hg : Submodule.span K (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← hX, ← hspan']
    refine Submodule.span_le.2 fun x hx => Submodule.subset_span ?_
    let k := Fintype.equivFin t ⟨x, hx⟩
    refine ⟨⟨k, lt_of_lt_of_le k.2 hcard⟩, ?_⟩
    have hk : (k : ℕ) < Fintype.card t := k.2
    simp only [g, e, hk, ↓reduceDIte, Option.elim_some]
    rw [Classical.choose_spec (hMonomialE _)]
    simp [k]
  have hvAux : R.mkQ v ∈ Submodule.span K (Set.range g) := hg ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hvAux
  have hc' : π (v - specA (∑ b, c b • (e b).elim 0 U)) = 0 := by
    rw [map_sub, ← hc]
    simp [g, map_sum, map_smul]
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero R).1 hc'
  refine ⟨y, c, ?_⟩
  have hy' : Matrix.vecMul y T = v - Matrix.vecMul (∑ b, c b • (e b).elim 0 U) A := hy
  rw [hy']
  abel
open MvPolynomial
/-- 估计 P.support.card 的上界。 -/ theorem supportLeTotalDegree {E ι : Type} [CommRing E] [Fintype ι] {n : ℕ} (P : MvPolynomial ι E)
    (hP : P.totalDegree ≤ n) : P.support.card ≤ (n + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ α ∈ P.support, ∀ i, α i < n + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hα).trans ((degreeOf_le_totalDegree P i).trans hP))
  calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn (fun α i => ⟨min (α i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_univ _) (fun α hα β hβ h => by
            ext i
            have := congrArg Fin.val (congrFun h i)
            simp only at this
            rwa [min_eq_left (Nat.le_of_lt_succ (hle α hα i)), min_eq_left (Nat.le_of_lt_succ (hle β hβ i))] at this)
    _ = (n + 1) ^ Fintype.card ι := by simp
/-- 以 (n + 1) ^ Fintype.card ι * R 作为范数的上界。 -/ theorem aevalLeSupport {E ι : Type} [Field E] [CharZero E] [Fintype ι] {n : ℕ} (P : MvPolynomial ι E) (hP : P.totalDegree ≤ n)
    (y : Set E) (hy : ∀ α, P.coeff α ∈ insert 0 y) (τ : E →+* ℂ) {R : ℝ} (hR0Aux : 0 ≤ R) (hR : ∀ x ∈ y, ‖τ x‖ ≤ R)
    (ρ : ι → ℚ) (hρ : ∀ i, |(ρ i : ℝ)| ≤ 1) :
    ‖τ (aeval (fun i => algebraMap ℚ E (ρ i)) P)‖ ≤ (n + 1) ^ Fintype.card ι * R := by
  classical
  rw [aeval_def, eval₂_eq', Algebra.algebraMap_self, map_sum]
  calc ‖∑ α ∈ P.support, τ (RingHom.id E (P.coeff α) * ∏ i, algebraMap ℚ E (ρ i) ^ α i)‖
      ≤ ∑ α ∈ P.support, R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [map_mul, map_prod, norm_mul, norm_prod]
        have hc : ‖τ (P.coeff α)‖ ≤ R := by
          rcases hy α with h | h
          · rw [h, map_zero, norm_zero]; exact hR0Aux
          · exact hR _ h
        have hp : ∏ i, ‖τ (algebraMap ℚ E (ρ i) ^ α i)‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [map_pow, norm_pow, eq_ratCast, map_ratCast, Complex.norm_ratCast]
          exact pow_le_one₀ (abs_nonneg _) (hρ i)
        calc ‖τ (RingHom.id E (P.coeff α))‖ * ∏ i, ‖τ (algebraMap ℚ E (ρ i) ^ α i)‖ ≤ R * 1 :=
              mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) hR0Aux
          _ = R := mul_one R
    _ = P.support.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) ^ Fintype.card ι * R := by
        refine mul_le_mul_of_nonneg_right ?_ hR0Aux
        exact_mod_cast supportLeTotalDegree P hP
/-- 证明整性。 -/ theorem isIntegralGtAlgebraMap {E ι : Type} [Field E] [CharZero E] [Fintype ι] {n : ℕ} (P : MvPolynomial ι E) (hP : P.totalDegree ≤ n)
    (y : Set E) (hy : ∀ α, P.coeff α ∈ insert 0 y) (D : ℕ) (hD : ∀ x ∈ y, IsIntegral ℤ ((D : E) * x)) (ρ : ι → ℚ) :
    IsIntegral ℤ (((∏ i, (ρ i).den : ℕ) : E) ^ n * D * aeval (fun i => algebraMap ℚ E (ρ i)) P) := by
  classical
  rw [aeval_def, eval₂_eq', Algebra.algebraMap_self, Finset.mul_sum]
  refine IsIntegral.sum _ fun α hα => ?_
  have hPowBound_88 : ∀ i, α i ≤ n := fun i => (monomial_le_degreeOf i hα).trans ((degreeOf_le_totalDegree P i).trans hP)
  have hq : ((∏ i, (ρ i).den : ℕ) : ℚ) ^ n * ∏ i, ρ i ^ α i =
      ((∏ i, ((ρ i).den : ℤ) ^ (n - α i) * (ρ i).num ^ α i : ℤ) : ℚ) := by
    push_cast
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Rat.mul_den_eq_num, mul_pow, show ((ρ i).den : ℚ) ^ n = ((ρ i).den : ℚ) ^ (n - α i) * ((ρ i).den : ℚ) ^ α i by
      rw [← pow_add, Nat.sub_add_cancel (hPowBound_88 i)]]
    ring
  have hint : IsIntegral ℤ (((∏ i, (ρ i).den : ℕ) : E) ^ n * ∏ i, algebraMap ℚ E (ρ i) ^ α i) := by
    have := congrArg (algebraMap ℚ E) hq
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast] at this
    rw [this, ← eq_intCast (algebraMap ℤ E)]
    exact isIntegral_algebraMap
  have hc : IsIntegral ℤ ((D : E) * P.coeff α) := by
    rcases hy α with h | h
    · rw [h, mul_zero]; exact isIntegral_zero
    · exact hD _ h
  convert hint.mul hc using 1
  simp only [RingHom.id_apply]
  ring
/-- 逐一检验参数所需的条件。 -/ theorem normLeIsIntegral {E : Type} [Field E] [NumberField E] (Y : Set E) (D : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hY : ∀ x ∈ Y, (∀ τ : E →+* ℂ, ‖τ x‖ ≤ R) ∧ IsIntegral ℤ ((D : E) * x)) (j : ℕ) :
    ∀ w ∈ (insert 1 Y) ^ j, (∀ τ : E →+* ℂ, ‖τ w‖ ≤ R ^ j) ∧ IsIntegral ℤ ((D : E) ^ j * w) := by
  induction j with
  | zero =>
    intro w hw
    rw [pow_zero, Set.mem_one] at hw
    subst hw
    simp only [map_one, norm_one, pow_zero, le_refl, implies_true, mul_one, true_and]
    exact isIntegral_one
  | succ j ih =>
    intro w hw
    rw [pow_succ, Set.mem_mul] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    obtain ⟨ha1Aux, ha2Aux⟩ := ih a ha
    have hb' : (∀ τ : E →+* ℂ, ‖τ b‖ ≤ R) ∧ IsIntegral ℤ ((D : E) * b) := by
      rcases hb with rfl | hb
      · refine ⟨fun τ => by simpa using hR, ?_⟩
        have : IsIntegral ℤ (algebraMap ℤ E (D : ℤ)) := isIntegral_algebraMap
        simpa using this
      · exact hY b hb
    refine ⟨fun τ => ?_, ?_⟩
    · rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ha1Aux τ) (hb'.1 τ) (norm_nonneg _) (pow_nonneg (by linarith) _)
    · convert ha2Aux.mul hb'.2 using 1
      ring
/-- 给出 trace 的计算公式。 -/ theorem traceEq_45 {E κ : Type} [Field E] [NumberField E] [Fintype κ] (ω : E) (x : κ → E) (a : κ → ℚ) :
    Algebra.trace ℚ E (ω * ∑ k, x k * algebraMap ℚ E (a k)) = ∑ k, Algebra.trace ℚ E (ω * x k) * a k := by
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ω * (x k * algebraMap ℚ E (a k)) = a k • (ω * x k) by rw [Algebra.smul_def]; ring, map_smul,
    smul_eq_mul, mul_comm]
/-- 给出 Algebra.trace ℚ E ((m : E) * x) 的等价表达式。 -/ theorem traceEq_49 {E : Type} [Field E] [NumberField E] (m : ℕ) (x : E) :
    Algebra.trace ℚ E ((m : E) * x) = m * Algebra.trace ℚ E x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
end Arithmetic.V.SubIffFam.NumFieldIsIntegralCond
end
end

/- P.M26674 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V.SubIffFam
open AbcStatement (ht)
open Fintype (card)
open scoped Pointwise
namespace NumFieldCardCond_29
variable {γ σ : Type} {s r : ℕ}
/-- 给出 𝒮.val5 c t ϑ z f 的等价表达式。 -/ private theorem valuationEqEq_30 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.val5 c t ϑ z f = ∑ k, z k * 𝒮.val5 c t ϑ (Pi.single k 1) f := by
  classical
  simp only [FldZeroZero.val5, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
/-- 给出 𝒮.valuationEq_9 c t ϑ z l 的等价表达式。 -/ private theorem valuationEqEqElim [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ z l = ∑ k, z k * 𝒮.valuationEq_9 c t ϑ (Pi.single k 1) l := by
  simp only [FldZeroZero.valuationEq_9, valuationEqEq_30 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
/-- 给出 valuationEq_9 的计算公式。 -/ private theorem valuationEqEq_13 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.valuationEq_9 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [valuationEqEqElim, Fintype.sum_sum_type]
  rfl
/-- 证明 ht (m : ℚ) ≤ Real.log B。 -/ private theorem abcStatementLeLog (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm
/-- 以 (2 * N + 1) * b 作为对数的上界。 -/ private theorem logBound_137 {N : ℕ} {b : ℝ} (hN : (1 : ℝ) ≤ N) (hb : 1 ≤ b) :
    Real.log (N * (Real.exp (N * b) * Real.exp b)) ≤ (2 * N + 1) * b := by
  rw [← Real.exp_add, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith)
  nlinarith
end NumFieldCardCond_29
open NumFieldCardCond_29 in
/-- 证明条件 NumFieldCardCond_29。 -/ theorem unfoldFinrank_3 : NumFieldCardCond_29 := by
  intro γ σ E _ _ _ _ _ s r N 𝒮 c z t₀ germAux_16 b hb hd hz hspImpl
  classical
  unfold IsIntegralExpCond at hz ⊢
  have hd1Aux : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hd1Aux.trans hd
  have hR1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  set Y : Set E := Set.range fun p : Fin (card σ) × γ => z p.1 p.2
  have hY : ∀ x ∈ Y, (∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b) ∧ IsIntegral ℤ (((1 : ℕ) : E) * x) := by
    rintro x ⟨p, rfl⟩
    exact ⟨(hz p.1 p.2).2, by simpa using (hz p.1 p.2).1⟩
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, hjd, hj⟩ := NumFieldIsIntegralCond.powEq_192 M (Submodule.subset_span (Set.mem_insert _ _))
  have hAddLeN : j ≤ N := hjd.trans hd
  set F := M ^ j with hArgEq
  have hFLeM_2 : F * M ≤ F := by rw [hArgEq, ← pow_succ, hj]
  have logHeightAux_9 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    NumFieldIsIntegralCond.powLeF hFLeM_2 j (Submodule.mul_mem_mul ha hb)
  have hHouseEqHouseIntCast : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have iooCarrier_4 : ∀ i k, z i k ∈ F := fun i k => by
    have hmem : z i k ∈ Y := ⟨(i, k), rfl⟩
    simpa using hFLeM_2 (Submodule.mul_mem_mul hHouseEqHouseIntCast (Submodule.subset_span (Set.mem_insert_of_mem _ hmem)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => logHeightAux_9 _ ha _ hb
        one_mem' := hHouseEqHouseIntCast
      , add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a hHouseEqHouseIntCast }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, hLogHeightAeval, hrec⟩ := NumFieldIsIntegralCond.algebraMapEq_154 F _ (Submodule.span_pow _ j).symm hinv
  have hω : ∀ i, IsIntegral ℤ (ω i) ∧ ∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ Real.exp (N * b) := by
    intro i
    obtain ⟨h1Impl, h2'⟩ := NumFieldIsIntegralCond.normLeIsIntegral Y 1 hR1 hY j (ω i) (hLogHeightAeval i)
    refine ⟨by simpa using h2', fun τ => (h1Impl τ).trans ?_⟩
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hAddLeN) (by linarith))
  let φ : ℚ →+* E := algebraMap ℚ E
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have hzspan : ∀ i, z i ∈ Submodule.span E (Set.range U) := by
    intro i
    have e : z i = ∑ l, β l • U (l, i) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (iooCarrier_4 i k)]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, i), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.valuationEq_9 c t₀ germAux_16 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.valuationEq_9 c t₀ germAux_16 (Pi.single (.inr j) 1) (.inl i)
  have hMulNonneg_2 : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.valuationEq_9 c t₀ germAux_16 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [valuationEqEq_13]
    rfl
  obtain ⟨e, he⟩ := NumFieldIsIntegralCond.matE54 A T U z hzspan fun v => by
    obtain ⟨eisensteinSeriesUpperHalfPlane, y', hvAux⟩ := hspImpl v
    exact ⟨eisensteinSeriesUpperHalfPlane, y', funext fun i => by rw [hvAux i, hMulNonneg_2, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun p => (e p).elim 0 fun q => ω q.1
  let i' : Fin (card σ) → Fin (card σ) := fun p => (e p).elim p fun q => q.2
  have hUe : ∀ p, (e p).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' p * z (i' p) k)) := by
    intro p
    simp only [U, ω', i']
    cases e p <;> funext k <;> simp
  have hSc4 : ∀ p, IsIntegral ℤ (ω' p) ∧ ∀ τ : E →+* ℂ, ‖τ (ω' p)‖ ≤ Real.exp (N * b) := by
    intro p
    cases hp : e p with
    | none => simp [ω', hp, isIntegral_zero, (Real.exp_pos _).le]
    | some q => simpa [ω', hp] using hω q.1
  have hint : ∀ p k, ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ E (ω' p * z (i' p) k) := fun p k =>
    NumFieldIsIntegralCond.traceEq_28 ((hSc4 p).1.mul (hz _ k).1)
  choose z' hz' using hint
  refine ⟨ω', i', z', fun p => ⟨hSc4 p, fun k => ⟨hz' p k, ?_⟩⟩, ?_⟩
  ·
    have htrAux : |((Algebra.trace ℚ E (ω' p * z (i' p) k) : ℚ) : ℝ)| ≤ N * (Real.exp (N * b) * Real.exp b) := by
      refine (NumFieldIsIntegralCond.traceLeFinrank _).trans ?_
      calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (ω' p * z (i' p) k)‖ ≤ ∑ sumLeSum : E →ₐ[ℚ] ℂ, Real.exp (N * b) * Real.exp b :=
            Finset.sum_le_sum fun τ _ => by
              rw [map_mul, norm_mul]
              exact mul_le_mul ((hSc4 p).2 (τ : E →+* ℂ)) ((hz _ k).2 (τ : E →+* ℂ)) (norm_nonneg _)
                (Real.exp_pos _).le
        _ = finrank ℚ E * (Real.exp (N * b) * Real.exp b) := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
        _ ≤ N * (Real.exp (N * b) * Real.exp b) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    have hB : |((z' p k : ℤ) : ℝ)| ≤ N * (Real.exp (N * b) * Real.exp b) := by
      have h := congrArg (fun x : ℚ => (x : ℝ)) (hz' p k)
      push_cast at h
      rw [h]
      exact htrAux
    have hB1 : 1 ≤ (N : ℝ) * (Real.exp (N * b) * Real.exp b) :=
      one_le_mul_of_one_le_of_one_le hN1 (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hR1)
    exact (abcStatementLeLog _ hB1 hB).trans (logBound_137 hN1 hb)
  ·
    intro v
    obtain ⟨eisensteinSeriesUpperHalfPlane, y', hvAux⟩ := he v
    refine ⟨eisensteinSeriesUpperHalfPlane, y', fun i => ?_⟩
    have hsum : (∑ p, y' p • (e p).elim 0 U) = ∑ p, y' p • fun k => ((z' p k : ℤ) : E) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hUe]
      congr 1
      funext k
      rw [← hz' p k]
      simp [φ]
    rw [hvAux, hMulNonneg_2, ← hsum]
    rfl
end Arithmetic.V.SharpForm
end
end

/- P.M83399 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module
open AbcStatement (ht)
namespace NumFieldFinrankCond_280
/-- 证明 Height.mulHeight₁ x ≤ Real.exp (N * h)。 -/ theorem heightLeExp_3 {E : Type} [Field E] [NumberField E] {N : ℕ} {h : ℝ} (hd : finrank ℚ E ≤ N)
    (h0 : 0 ≤ h) {x : E} (hx : ht x ≤ h) : Height.mulHeight₁ x ≤ Real.exp (N * h) := by
  rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
  apply Real.exp_le_exp.2
  rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx
  have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) h0
  linarith
/-- 估计 Real.exp (N * h) ^ k 的上界。 -/ theorem expBound_63 {N k : ℕ} {h : ℝ} (h0 : 0 ≤ h) (hk : k ≤ N + 1) :
    Real.exp (N * h) ^ k ≤ Real.exp ((N + 2) ^ 4 * h) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn : k * N ≤ (N + 2) ^ 4 :=
    calc k * N ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (N + 2) ^ 2 := (sq _).symm
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hr : ((k * N : ℕ) : ℝ) ≤ ((N + 2) ^ 4 : ℕ) := by exact_mod_cast hn
  push_cast at hr
  calc (k : ℝ) * (N * h) = (k * N) * h := by ring
    _ ≤ (N + 2) ^ 4 * h := mul_le_mul_of_nonneg_right hr h0
end NumFieldFinrankCond_280
open NumFieldFinrankCond_280 in
/-- 证明条件 NumFieldFinrankCond_280。 -/ theorem expOneLeExp_2 : NumFieldFinrankCond_280 := by
  intro E _ _ N h y hd hy h1 hyh
  classical
  have h0 : (0 : ℝ) ≤ h := by linarith
  set R : ℝ := Real.exp (N * h) with hSmEqMaxSm
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := fun x hx => heightLeExp_3 hd h0 (hyh x hx)
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (Arithmetic.V.SubIffFam.NumFieldIsIntegralCond.normLeHeight_4 x τ).trans (hmul x hx)
  choose casesZero hCasesZeroNonneg casesZeroNumField casesZeroNumField_2 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D : ℕ := ∏ x ∈ y, casesZero x with den12
  have hD0 : 0 < D := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (hCasesZeroNonneg x)
  have hRMembership : (D : ℝ) ≤ R ^ N := by
    rw [den12, Nat.cast_prod]
    calc ∏ x ∈ y, (casesZero x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (casesZeroNumField x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  refine ⟨D, hD0, ?_, fun x hx => ⟨?_, fun τ => ?_⟩⟩
  ·
    have hNNRealEq : (0 : ℝ) < D := by exact_mod_cast hD0
    rw [← Real.exp_le_exp, Real.exp_log hNNRealEq]
    exact hRMembership.trans (expBound_63 h0 (by omega))
  ·
    rw [den12, ← Finset.mul_prod_erase y casesZero hx, Nat.cast_mul, mul_comm (casesZero x : E), mul_assoc]
    have hi : IsIntegral ℤ (((∏ x' ∈ y.erase x, casesZero x' : ℕ) : ℤ) : E) := isIntegral_algebraMap
    push_cast at hi ⊢
    exact hi.mul (casesZeroNumField_2 x)
  ·
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    calc (D : ℝ) * ‖τ x‖ ≤ R ^ N * R := mul_le_mul hRMembership (hconj x hx τ) (norm_nonneg _) (by positivity)
      _ = R ^ (N + 1) := (pow_succ R N).symm
      _ ≤ Real.exp ((N + 2) ^ 4 * h) := expBound_63 h0 le_rfl
end Arithmetic.V.SharpForm
end
end

end
