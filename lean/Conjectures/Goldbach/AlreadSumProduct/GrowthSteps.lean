import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes5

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

/-! 研究正则参数化在代入和求导下的变化。 -/

/- P.M09459 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
/-- 汇集 W、B 等数据。 -/ structure FldZeroZero (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic
namespace FldZeroZero
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)
/-- 规定 card γ ≤ g 等条件。 -/ def CardAbs (g : ℕ) : Prop := card γ ≤ g ∧ NatDegreeBddDegreeCond g 𝒮.W ∧ NatDegreeBddDegreeCond g 𝒮.B ∧ (∀ l, NatDegreeBddDegreeCond g (𝒮.A l)) ∧
  ∀ i, BddDegA g (ρ i)
/-- 用导子定义 coordVar。 -/ def coordVar (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := evalDerivation c t ϑ (𝒮.A l) / evalDerivation c t ϑ 𝒮.B
/-- 规定 evalDerivation c t ϑ 𝒮.W = 0 等条件。 -/ def Regular (t : Fin s → S) (ϑ : S) : Prop := evalDerivation c t ϑ 𝒮.W = 0 ∧ evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.coordVar c t ϑ l ≠ 0
/-- 用导数定义 val5。 -/ def val5 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalDerivation c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)
/-- 用导子定义 valuationEq_9。 -/ def valuationEq_9 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.val5 c t ϑ z (𝒮.A l) / evalDerivation c t ϑ (𝒮.A l) - 𝒮.val5 c t ϑ z 𝒮.B / evalDerivation c t ϑ 𝒮.B
/-- 用行列式定义 adjugateEqPerm。 -/ def adjugateEqPerm (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det
/-- 规定所列各项结构映射条件。 -/ def IsAdmissible (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.Regular (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.coordVar (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.coordVar (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j
/-- 规定左端为 0。 -/ def AevalCoordCond (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.coordVar c t ϑ) (pderiv l (ρ i)) *
  (𝒮.coordVar c t ϑ l * 𝒮.valuationEq_9 c t ϑ (Sum.elim z 0) l) = 0
/-- 要求存在满足所列约束的 y。 -/ def ValEqElimCond (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.valuationEq_9 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)
/-- 规定所列各项赋值条件。 -/ def TotalDegreeRegularCond (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (germAux_16 : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.Regular c t₀ germAux_16 ∧ 𝒮.ValEqElimCond c t₀ germAux_16 z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.Regular c' t ϑ → ∀ b, 𝒮.AevalCoordCond ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
      let v := 𝒮.valuationEq_9 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end FldZeroZero
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求存在 q 使 q.Monic。 -/ def CharZeroDenCond : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0
/-- 要求存在满足所列约束的 z。 -/ def CharZeroIsAlgClosedCond_54 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.CardAbs ρ g → 𝒮.IsAdmissible ρ c e → 𝒮.Regular c t ϑ → AlgebraicIndependent ℚ (𝒮.coordVar c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ germAux_16, 𝒮.TotalDegreeRegularCond ρ c (G g) z q t₀ germAux_16
/-- 要求存在 ι 等，使所列约束同时成立。 -/ def CardMvPolyCond_11 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.CardAbs ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, BddDegA (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ germAux_16, 𝒮.TotalDegreeRegularCond ρ c n z q t₀ germAux_16 → PolynomialElimination.AevalElimCond Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ germAux_16,
        𝒮.TotalDegreeRegularCond ρ c n z q t₀ germAux_16 ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)
/-- 要求存在 κ 等，使所列约束同时成立。 -/ def CardMvPolyCond_9 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.CardAbs ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, BddDegA (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.IsAdmissible ρ c e ∧ 𝒮.Regular c (x ∘ e) ϑ ∧ 𝒮.coordVar c (x ∘ e) ϑ ∘ .inl = x
/-- 要求存在满足所列约束的 z'。 -/ def NumFieldCardCond_21 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ germAux_16,
  𝒮.TotalDegreeRegularCond ρ (algebraMap ℚ E ∘ c) n z q t₀ germAux_16 → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.ValEqElimCond (algebraMap ℚ E ∘ c) t₀ germAux_16 (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.Regular c t ϑ → ∀ b, 𝒮.AevalCoordCond ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.adjugateEqPerm c t ϑ I ≠ 0 → (∀ I', elimPadicNorm w (𝒮.adjugateEqPerm c t ϑ I') ≤ elimPadicNorm w (𝒮.adjugateEqPerm c t ϑ I)) →
        (∀ j, 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          elimPadicNorm w (m₀ * 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1
/-- 规定所列各项赋值条件。 -/ def MvPolyCardCond_41 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.CardAbs g → 𝓛.RelativeAt x V A →
  let t := fun i => x (.inl (𝓛.e i))
  MvPolyAevalCond_2 (G g) (G g * 𝓛.height) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : FldZeroZero γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.CardAbs ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.height) ∧ 𝒮.IsAdmissible ρ c 𝓛.e ∧ 𝒮.Regular c t ϑ ∧ 𝒮.coordVar c t ϑ = x ∧
    QuotOfSize (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (germAux_16 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular (algebraMap ℚ E ∘ c) t₀ germAux_16 →
      𝒮.ValEqElimCond (algebraMap ℚ E ∘ c) t₀ germAux_16 (fun b k => (z b k : E)) →
        MvPolyAevalCond_2 (G g) (G g * (𝓛.height + |h|)) t ∨ 𝒮.ValEqElimCond c t ϑ fun b k => (z b k : ℚ)
/-- 规定条件 CharZeroDenCond a G'。 -/ def DenCond_3 : Prop := PolynomialElimination.InfiniteIsDomainCond → CardAbs.MvPolyAlgIndependent_2 →
  ∀ a G G', MatIsSymmCases a G G' → CharZeroDenCond a G'
/-- 规定条件 CharZeroIsAlgClosedCond_54 a G'。 -/ def DenCond_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 →
  ∀ a G G', MatIsSymmCases a G G' → CharZeroDenCond a G → CharZeroIsAlgClosedCond_54 a G'
/-- 规定 CardMvPolyCond_11 的适用条件。 -/ def HeightTransferCond_50 : Prop := ∀ a G G', MatIsSymmCases a G G' → CardMvPolyCond_11 a G' ∧ CardMvPolyCond_9 a G'
/-- 规定条件 MvPolyCardCond_41 a G'。 -/ def HeightTransferCond_2 : Prop := EffectiveLogDerivatives.TopologicalSpaceENNRealCond.CharZeroPointCond → ∀ a G G', MatIsSymmCases a G G' → NumFieldQuotOfSizeCond G →
  CharZeroMvPolyCond_4 a G → IsHomogGenCond_2 a G → PolyMvPolyCond_3 G → MvPolyCardCond_41 a G'
/-- 规定 NumFieldCardCond_3 的适用条件。 -/ def HeightTransferCond_4 : Prop := PolynomialElimination.HtTransferA → PolynomialElimination.EtaleCoordinatesDerivationCond_2 → NumFieldCardCond_21 → ∀ a G G', MatIsSymmCases a G G' →
  MvPolyCardCond_41 a G → CharZeroIsAlgClosedCond_54 a G → CardMvPolyCond_11 a G → CardMvPolyCond_9 a G →
  NumFieldCardCond_3 a G' fun g => 2 ^ G' g
end Arithmetic.V.SubIffFam
end
end

/- P.M86687 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
/-- 给出 D (evalDerivation c t ϑ f) 的等价表达式。 -/ def DerivationPolyCond : Prop := ∀ (γ σ S : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] (s r : ℕ)
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S)
  (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)), evalDerivation c t ϑ 𝒮.W = 0 →
  evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 → D (evalDerivation c t ϑ f) = 𝒮.val5 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) f
/-- 规定 f.eval₂ (aeval t).toRingHom ϑ = 0。 -/ def PolyMvPolyCond_22 : Prop := ∀ (κ : Type) [Field κ] (s : ℕ) (W f : Polynomial (MvPolynomial (Fin s) κ)), W.Monic →
  (∀ ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)), Polynomial.aeval ϑ W = 0 →
    Polynomial.aeval ϑ f = 0) →
  ∀ (S : Type) [Field S] [Algebra κ S] (t : Fin s → S) (ϑ : S), W.eval₂ (aeval t).toRingHom ϑ = 0 →
    f.eval₂ (aeval t).toRingHom ϑ = 0
/-- 要求存在 κ 等，使所列约束同时成立。 -/ def CharZeroIsAlgClosedCond_60 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), 𝒮.Regular c t ϑ →
  AlgebraicIndependent ℚ (𝒮.coordVar c t ϑ ∘ .inl) → ∃ (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ)
    (D : Fin (card σ) → Derivation ℚ κ κ), κ.FG ∧ 𝒮.ValEqElimCond c t ϑ fun b k => (D b ⟨c k, hc k⟩ : Ω)
/-- 规定 AevalCoordCond 的适用条件。 -/ def CharZeroIsAlgClosedCond_86 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ)
  (c : γ → Ω) (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → 𝒮.IsAdmissible ρ c e →
  ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular (algebraMap Ω S' ∘ c) t ϑ →
    𝒮.AevalCoordCond ρ (algebraMap Ω S' ∘ c) t ϑ fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求存在满足所列约束的 q。 -/ def CharZeroIsAlgClosedCond_42 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r g : ℕ) (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → Ω)
  (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → s ≤ card σ → card σ + r ≤ a →
  𝒮.CardAbs ρ g → ∃ q : (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin (G g) → MvPolynomial (Fin s → σ ⊕ Fin r) Ω,
    (∀ I l k, (q I l k).totalDegree ≤ G g) ∧
    ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap Ω S' ∘ c
      𝒮.Regular c' t ϑ → ∀ I y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
        let v := 𝒮.valuationEq_9 c' t ϑ (Sum.elim (fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)) y)
        (∀ j, v (I j) = 0) → ∀ l, v l ^ G g +
          ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (q I l k) * v l ^ (k : ℕ) = 0
/-- 规定条件 CharZeroIsAlgClosedCond_60。 -/ def ArithVariantsCond_49 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → DerivationPolyCond → CharZeroIsAlgClosedCond_60
/-- 规定条件 CharZeroIsAlgClosedCond_86。 -/ def ArithVariantsCond_42 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → DerivationPolyCond →
  PolyMvPolyCond_22 → CharZeroIsAlgClosedCond_86
/-- 规定条件 CharZeroIsAlgClosedCond_42 a G'。 -/ def ArithVariantsCond_47 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 →
  DerivationPolyCond → PolyMvPolyCond_22 → ∀ a G G', MatIsSymmCases a G G' → CharZeroDenCond a G → CharZeroIsAlgClosedCond_42 a G'
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M75169 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.LocLocalTensorTensorData
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)
omit [Fintype σ] [DecidableEq σ] in
/-- 选取满足所列约束的 β。 -/ theorem valuationEqEqSum (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.valuationEq_9 c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - evalDerivation c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      evalDerivation c t ϑ (𝒮.A l) - (e 𝒮.B m - evalDerivation c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      evalDerivation c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [FldZeroZero.valuationEq_9, FldZeroZero.val5, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_103 (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim z y) l - 𝒮.valuationEq_9 c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := valuationEqEqSum 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring
omit [Fintype σ] [DecidableEq σ] in
/-- 证明两侧 valuationEq_9 的值相同。 -/ theorem valuationEqEq_69 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim z y) l * 𝒮.adjugateEqPerm c t ϑ I -
        ∑ i, 𝒮.valuationEq_9 c t ϑ (Sum.elim z y) (I i) * 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) =
      𝒮.valuationEq_9 c t ϑ (Sum.elim z y') l * 𝒮.adjugateEqPerm c t ϑ I -
        ∑ i, 𝒮.valuationEq_9 c t ϑ (Sum.elim z y') (I i) * 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.valuationEq_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have hMatrixGt : 𝒮.adjugateEqPerm c t ϑ I = M.det := rfl
  have hupd : ∀ i, 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold FldZeroZero.adjugateEqPerm
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have hcrAux : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.valuationEq_9 c t ϑ (Sum.elim z y) l' =
      𝒮.valuationEq_9 c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← valuationEqEq_103 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [hupd, hMatrixGt, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← hcrAux, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring
omit [Fintype σ] [DecidableEq σ] in
/-- 证明两侧 valuationEq_9 的值相同。 -/ theorem valuationEqEq_130 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (hvAux : ∀ j, 𝒮.valuationEq_9 c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (Sum.elim z y) l * 𝒮.adjugateEqPerm c t ϑ I =
      𝒮.valuationEq_9 c t ϑ (Sum.elim z y') l * 𝒮.adjugateEqPerm c t ϑ I -
        ∑ i, 𝒮.valuationEq_9 c t ϑ (Sum.elim z y') (I i) * 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) := by
  rw [← valuationEqEq_69 𝒮 c t ϑ I z y y' l]
  simp [hvAux]
end Linear
section IsUnitSmallCond_4
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
  (mat23 : γ → k)
/-- 用多元多项式定义 subst。 -/ def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (mat23 g)) (fun i => X (some i)))) (X none)
/-- 由 elim 构造 val4。 -/ def val4 {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t
omit [Fintype γ] in
/-- 化简左端为 aeval (val4 t ϑ) (subst mat23 h)。 -/ theorem evalDerivationEqAeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (algebraMap k S ∘ mat23) t ϑ h = aeval (val4 t ϑ) (subst mat23 h) := by
  unfold evalDerivation val4 subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [derivationAux_2]
    · intro i; cases i <;> simp [derivationAux_2]
  · simp
/-- 用有限和定义 mvPolyAux_657。 -/ def mvPolyAux_657 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst mat23 (h.sum fun n b => Polynomial.monomial n (pderiv m b))
/-- 用导数定义 polynomialMvPoly_48。 -/ def polynomialMvPoly_48 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  mvPolyAux_657 mat23 ζ h * subst mat23 (Polynomial.derivative 𝒮.W) - subst mat23 (Polynomial.derivative h) * mvPolyAux_657 mat23 ζ 𝒮.W
/-- 将左端的有限和写成右端的代入值。 -/ theorem algebraMapEqAeval_37 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * evalDerivation (algebraMap k S ∘ mat23) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (val4 t ϑ) (mvPolyAux_657 mat23 ζ h) := by
  simp [mvPolyAux_657, map_sum, evalDerivationEqAeval]
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 val5 的计算公式。 -/ theorem valuationEqEqAeval_5 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (val4 t ϑ) (subst mat23 (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.val5 (algebraMap k S ∘ mat23) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (val4 t ϑ) (subst mat23 (Polynomial.derivative 𝒮.W)) = aeval (val4 t ϑ) (polynomialMvPoly_48 𝒮 mat23 ζ h) := by
  have e := algebraMapEqAeval_37 mat23 t ϑ ζ
  simp only [FldZeroZero.val5, evalDerivationEqAeval] at *
  rw [e, e, polynomialMvPoly_48, map_sub, map_mul, map_mul]
  field_simp
/-- 用导数定义 mvPolyAux_356。 -/ def mvPolyAux_356 : MvPolynomial (Option (Fin s)) k :=
  subst mat23 (Polynomial.derivative 𝒮.W) * subst mat23 𝒮.B * ∏ l, subst mat23 (𝒮.A l)
/-- 用有限积定义 polynomialMvPoly_24。 -/ def polynomialMvPoly_24 (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (polynomialMvPoly_48 𝒮 mat23 ζ (𝒮.A l) * subst mat23 𝒮.B - polynomialMvPoly_48 𝒮 mat23 ζ 𝒮.B * subst mat23 (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst mat23 (𝒮.A l')
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEqAeval_3 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 (algebraMap k S ∘ mat23) t ϑ (algebraMap k S ∘ ζ) l * aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) =
      aeval (val4 t ϑ) (polynomialMvPoly_24 𝒮 mat23 ζ l) := by
  have hprodA := Finset.mul_prod_erase Finset.univ (fun l => aeval (val4 t ϑ) (subst mat23 (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [mvPolyAux_356, map_mul, map_prod] at hP
  rw [← hprodA] at hP
  have hw : aeval (val4 t ϑ) (subst mat23 (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (val4 t ϑ) (subst mat23 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (val4 t ϑ) (subst mat23 (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := valuationEqEqAeval_5 𝒮 mat23 t ϑ ζ (𝒮.A l) hw
  have hB := valuationEqEqAeval_5 𝒮 mat23 t ϑ ζ 𝒮.B hw
  simp only [FldZeroZero.valuationEq_9, mvPolyAux_356, polynomialMvPoly_24, evalDerivationEqAeval, map_mul, map_sub, map_prod]
  rw [← hprodA, ← hA, ← hB]
  field_simp
/-- 用行列式定义 mvPolyAux_359。 -/ def mvPolyAux_359 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => polynomialMvPoly_24 𝒮 mat23 (Sum.elim 0 (Pi.single j 1)) (I i)).det
/-- 给出 adjugateEqPerm 的计算公式。 -/ theorem algebraMapEqAeval_9 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm (algebraMap k S ∘ mat23) t ϑ I * aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ^ s =
      aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (val4 t ϑ)) (mvPolyAux_356 𝒮 mat23) ^ s = (aeval (val4 t ϑ)) (mvPolyAux_356 𝒮 mat23) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [FldZeroZero.adjugateEqPerm, mvPolyAux_359, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, valuationEqEqAeval_3 𝒮 mat23 t ϑ _ hP]
/-- 用导子定义 mvPolyAux_352。 -/ def mvPolyAux_352 (derivationMvPoly : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  polynomialMvPoly_24 𝒮 mat23 (Sum.elim derivationMvPoly 0) l * mvPolyAux_359 𝒮 mat23 I -
    ∑ i, polynomialMvPoly_24 𝒮 mat23 (Sum.elim derivationMvPoly 0) (I i) * mvPolyAux_359 𝒮 mat23 (Function.update I i l)
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEqAeval_4 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (derivationMvPoly : γ → k)
    (hP : aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (hvAux : ∀ j, 𝒮.valuationEq_9 (algebraMap k S ∘ mat23) t ϑ (Sum.elim (algebraMap k S ∘ derivationMvPoly) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 (algebraMap k S ∘ mat23) t ϑ (Sum.elim (algebraMap k S ∘ derivationMvPoly) y) l *
        aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I) =
      aeval (val4 t ϑ) (mvPolyAux_352 𝒮 mat23 derivationMvPoly I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ derivationMvPoly) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim derivationMvPoly 0 := by
    funext x; cases x <;> simp
  have hC := valuationEqEq_130 𝒮 (algebraMap k S ∘ mat23) t ϑ I (algebraMap k S ∘ derivationMvPoly) y 0 hvAux l
  rw [hw0] at hC
  have hm := algebraMapEqAeval_9 𝒮 mat23 t ϑ hP
  have hn := valuationEqEqAeval_3 𝒮 mat23 t ϑ (Sum.elim derivationMvPoly 0) hP
  have hsum : ∑ i, aeval (val4 t ϑ) (polynomialMvPoly_24 𝒮 mat23 (Sum.elim derivationMvPoly 0) (I i)) *
      aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 (Function.update I i l)) =
      (aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ^ s * aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23)) *
        ∑ i, 𝒮.valuationEq_9 (algebraMap k S ∘ mat23) t ϑ (algebraMap k S ∘ Sum.elim derivationMvPoly 0) (I i) *
          𝒮.adjugateEqPerm (algebraMap k S ∘ mat23) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [mvPolyAux_352, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ^ s * aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23)) * hC
end IsUnitSmallCond_4
section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]
/-- 用有限和定义 evalNe2。 -/ def evalNe2 (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)
/-- 用有限和定义 domainGtForm。 -/ def domainGtForm (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), evalNe2 M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)
/-- 给出 φ (evalNe2 M p u d) 的等价表达式。 -/ theorem evalDistinctEq_10 (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (evalNe2 M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [evalNe2, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegAux : m.degree ≤ M := (le_totalDegree hm).trans hp
  have hprodA : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprodA, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel hdegAux, pow_add, Nat.add_sub_cancel]
  field_simp
/-- 给出 φ (domainGtForm Q N M num d) 的等价表达式。 -/ theorem numEqEval (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (domainGtForm Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), domainGtForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, evalDistinctEq_10 φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp
/-- 证明 ((p * q).coeff n).totalDegree ≤ a + b。 -/ theorem coeffLeAdd_13 {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))
/-- 以 ∑ j ∈ s, b j 作为系数的上界。 -/ theorem coeffLeSum_2 {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeffLeAdd_13 (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n
/-- 以 a 作为系数的上界。 -/ theorem polynomialLeA_4 {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp
/-- 证明所列各项首一多项式条件。 -/ theorem polynomialEqN {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega
omit [Algebra k S] in
/-- 给出 Q.eval₂ f x 的等价表达式。 -/ theorem evalEqCoeff_18 (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.LocLocalTensorTensorData
end
end

/- P.M11734 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
namespace DerivationPolyCond
variable {γ ι S : Type} [CommRing S] [Fintype γ] [Fintype ι]
/-- 给出 D (derivationAux_2 c x P) 的等价表达式。 -/ theorem wittVectorEqDerivation (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    D (derivationAux_2 c x P) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k * derivationAux_2 c x (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [derivationAux_2]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    have hX : ∀ j, derivationAux_2 c x (pderiv j (p * X k)) = derivationAux_2 c x (pderiv j p) * Sum.elim c x k +
        if j = k then derivationAux_2 c x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hj : j = k
      · subst hj; simp [derivationAux_2, add_comm, mul_comm]
      · simp [derivationAux_2, Ne.symm hj, hj, add_comm, mul_comm]
    simp only [hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, D.leibniz, h]
    have hk : D (derivationAux_2 c x (X k)) = Sum.elim (D ∘ c) (D ∘ x) k := by
      cases k <;> simp [derivationAux_2]
    have hk' : derivationAux_2 c x (X k) = Sum.elim c x k := by cases k <;> simp [derivationAux_2]
    rw [hk, hk', smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
/-- 给出 D (evalDerivation c x Θ a) 的等价表达式。 -/ theorem elimEq (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    D (evalDerivation c x Θ a) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k *
      evalDerivation c x Θ (a.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalDerivation c x Θ (Polynomial.derivative a) * D Θ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : ∀ k, (p + q).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        p.sum (fun n b => Polynomial.monomial n (pderiv k b)) + q.sum (fun n b => Polynomial.monomial n (pderiv k b)) :=
      fun k => Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n b b' => by simp)
    simp only [evalDerivation, Polynomial.eval₂_add, map_add, hs] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n b =>
    have hs : ∀ k, (Polynomial.monomial n b).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        Polynomial.monomial n (pderiv k b) := fun k => Polynomial.sum_monomial_index _ _ (by simp)
    simp only [evalDerivation, hs, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      D.leibniz, D.leibniz_pow, wittVectorEqDerivation, smul_eq_mul, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · ring
end DerivationPolyCond
/-- 证明条件 DerivationPolyCond。 -/ theorem hWKey : DerivationPolyCond := by
  intro γ σ S _ _ _ _ s r 𝒮 D c t ϑ f hW hW'
  have key := DerivationPolyCond.elimEq D c t ϑ 𝒮.W
  rw [hW, D.map_zero] at key
  have hθ : D ϑ = -(∑ k, Sum.elim (D ∘ c) (D ∘ t) k *
      evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
      evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) := by
    field_simp
    linear_combination -key
  rw [DerivationPolyCond.elimEq, hθ]
  simp only [FldZeroZero.val5]
  field_simp
  ring
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M16609 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
namespace CharZeroIsAlgClosedCond_60
variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r))
omit [Fintype γ] in
/-- 给出 φ (derivationAux_2 c x f) 的等价表达式。 -/ theorem wittVectorEqDerivation (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (derivationAux_2 c x f) = derivationAux_2 (φ ∘ c) (φ ∘ x) f := by
  unfold derivationAux_2
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)
omit [Fintype γ] in
/-- 给出 φ (evalDerivation c x Θ a) 的等价表达式。 -/ theorem elimEq (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (evalDerivation c x Θ a) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold evalDerivation
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (wittVectorEqDerivation φ c x)
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 φ (𝒮.valuationEq_9 c t ϑ z l) 的等价表达式。 -/ theorem valuationEqEq_23 (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.valuationEq_9 c t ϑ z l) = 𝒮.valuationEq_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [FldZeroZero.valuationEq_9, FldZeroZero.val5, map_sub, map_div₀, map_mul, map_sum, elimEq, Function.comp_apply]
/-- 用导数定义 sumPolyAux_2。 -/ def sumPolyAux_2 (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  evalDerivation c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - evalDerivation c t ϑ (Polynomial.derivative f) *
    evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 𝒮.val5 c t ϑ z f 的等价表达式。 -/ theorem valuationEqEq_30 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.val5 c t ϑ z f = ∑ k, z k * sumPolyAux_2 𝒮 c t ϑ k f := by
  simp only [FldZeroZero.val5, sumPolyAux_2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 𝒮.valuationEq_9 c t ϑ z l 的等价表达式。 -/ theorem valuationEqEqElim (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ z l = ∑ k, z k * (sumPolyAux_2 𝒮 c t ϑ k (𝒮.A l) / evalDerivation c t ϑ (𝒮.A l) -
      sumPolyAux_2 𝒮 c t ϑ k 𝒮.B / evalDerivation c t ϑ 𝒮.B) := by
  simp only [FldZeroZero.valuationEq_9, valuationEqEq_30, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEq_14 {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationEq_9 c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.valuationEq_9 c t ϑ (w b) l := by
  simp only [valuationEqEqElim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
/-- 给出 D 的计算公式。 -/ theorem coordEqValEq (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.coordVar c t ϑ l) / 𝒮.coordVar c t ϑ l = 𝒮.valuationEq_9 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : evalDerivation c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [FldZeroZero.coordVar, h0])
  have hA : evalDerivation c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [FldZeroZero.coordVar, h0])
  have hxl := hx l
  have key : 𝒮.coordVar c t ϑ l * evalDerivation c t ϑ 𝒮.B = evalDerivation c t ϑ (𝒮.A l) := by
    simp [FldZeroZero.coordVar, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [FldZeroZero.valuationEq_9, ← hWKey γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring
end CharZeroIsAlgClosedCond_60
/-- 证明条件 ArithVariantsCond_49。 -/ theorem dualIntermediateField_2 : ArithVariantsCond_49 := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have hValuePos_4 : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let sumSubtypeAddSumSubtype : κ := ⟨ϑ, hValuePos_4⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have hHbasis_9 : φ sumSubtypeAddSumSubtype = ϑ := rfl
  have hvalAux : ∀ f, φ (evalDerivation c' t' sumSubtypeAddSumSubtype f) = evalDerivation c t ϑ f := fun f => by
    rw [CharZeroIsAlgClosedCond_60.elimEq]; rfl
  have hcoord : ∀ l, φ (𝒮.coordVar c' t' sumSubtypeAddSumSubtype l) = 𝒮.coordVar c t ϑ l := fun l => by
    simp only [FldZeroZero.coordVar, map_div₀, hvalAux]
  obtain ⟨h1, h2, h3⟩ := hreg
  have hIdealEqBy_3 : 𝒮.Regular c' t' sumSubtypeAddSumSubtype := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [hvalAux, h1, map_zero]
    · rw [← hvalAux, h, map_zero]
    · rw [← hcoord, h, map_zero]
  let x : σ → κ := fun i => 𝒮.coordVar c' t' sumSubtypeAddSumSubtype (.inl i)
  have hAlgIndependentEqOfComp_2 : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact hcoord (.inl i))
  have hAlgIndependentEqExtend_2 : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := hAlgIndependentEqOfComp_2.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset hAlgIndependentEqExtend_2.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hIdealEqBy_3.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (hAlgIndependentEqOfComp_2.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, CharZeroIsAlgClosedCond_60.valuationEqEq_14]
  have honeA : ∀ b, 𝒮.valuationEq_9 c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← hHbasis_9, ← CharZeroIsAlgClosedCond_60.valuationEqEq_23]
    have h := CharZeroIsAlgClosedCond_60.coordEqValEq 𝒮 ((D b).restrictScalars ℤ) c' t' sumSubtypeAddSumSubtype hIdealEqBy_3 (.inl i)
    change (D b) (x i) / x i = 𝒮.valuationEq_9 c' t' sumSubtypeAddSumSubtype (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [honeA, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M67012 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
/-- 规定所列情形至少成立一种。 -/ def NumFieldPolyCond_17 : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → NatDegreeBddDegreeCond g W → NatDegreeBddDegreeCond g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → evalDerivation (algebraMap ℚ K ∘ c) T Θ W = 0 → MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ c) T Θ W →
  evalDerivation (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → evalDerivation c t ϑ W = 0 →
    MvPolyAevalCond_2 (G g) (G g * H) t ∨ evalDerivation c t ϑ f ≠ 0
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def MvPolyCharZeroCond_2 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.CardAbs ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.Regular c t ϑ → AlgebraicIndependent ℚ T → evalDerivation (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (germAux_16 : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular (algebraMap ℚ E ∘ c) t₀ germAux_16 →
    𝒮.ValEqElimCond (algebraMap ℚ E ∘ c) t₀ germAux_16 (fun b k => (z b k : E)) →
      MvPolyAevalCond_2 (G g) (G g * (H + |h|)) t ∨ 𝒮.ValEqElimCond c t ϑ fun b k => (z b k : ℚ)
/-- 规定条件 NumFieldPolyCond_17 G^[3]。 -/ def ArithVariantsCond_9 : Prop := ∀ a G, MonotoneCond a G → PolyMvPolyCond_3 G → NumFieldQuotOfSizeCond G → NumFieldPolyCond_17 G^[3]
/-- 规定条件 MvPolyCharZeroCond_2 a G^[6]。 -/ def MonotoneCondCond_11 : Prop := ∀ a G, MonotoneCond a G → NumFieldPolyCond_17 G^[3] → MvPolyCharZeroCond_2 a G^[6]
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M92642 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.UniformlyEncardCond_2
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
variable {τ K : Type} [Field K] {w : τ → K}
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize {g g' : ℕ} {x : K} (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hb0Aux, hab⟩ := hx
  exact ⟨a, b, MvPolyBddDegreeCond.boundedDegree h ha, MvPolyBddDegreeCond.boundedDegree h hb, hb0Aux, hab⟩
/-- 证明 (1 : MvPolynomial τ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_35 (g : ℕ) : BddDegA g (1 : MvPolynomial τ ℤ) := by
  have := MvPolyBddDegreeCond.boundedDegreeMvPoly_4 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeAeval {g : ℕ} {P : MvPolynomial τ ℤ} (hP : BddDegA g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, boundedDegreeMvPoly_35 g, by simp, by simp⟩
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_14 (i : τ) : QuotOfSize 1 w (w i) := by
  simpa using quotOfSizeAeval (w := w) (MvPolyBddDegreeCond.boundedDegreeMvPoly i)
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_5 (g : ℕ) : QuotOfSize g w (0 : K) := by
  simpa using quotOfSizeAeval (w := w) (MvPolyBddDegreeCond.boundedDegreeMvPoly_3 (σ := τ) g)
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_4 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, hb0Aux, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hab'⟩ := hy
  refine ⟨a * a', b * b', MvPolyBddDegreeCond.boundedDegree_3 ha ha', MvPolyBddDegreeCond.boundedDegree_3 hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0Aux hAlgebraMapNeMapNeZero
  · rw [map_mul, map_mul, ← hab, ← hab']; ring
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_17 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, hb0Aux, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hab'⟩ := hy
  have h1 := MvPolyBddDegreeCond.boundedDegree_3 ha hb'
  have h2 := MvPolyBddDegreeCond.boundedDegree_3 ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', MvPolyBddDegreeCond.boundedDegree_6 h1 h2,
    MvPolyBddDegreeCond.boundedDegree (Nat.le_succ _) (MvPolyBddDegreeCond.boundedDegree_3 hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0Aux hAlgebraMapNeMapNeZero
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_18 {g : ℕ} {x : K} (hx : QuotOfSize g w x) : QuotOfSize g w (-x) := by
  obtain ⟨a, b, ha, hb, hb0Aux, hab⟩ := hx
  exact ⟨-a, b, MvPolyBddDegreeCond.boundedDegree_5 ha, hb, hb0Aux, by rw [map_neg, ← hab]; ring⟩
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_3 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using quotOfSize_17 hx (quotOfSize_18 hy)
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_2 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) (hy0 : y ≠ 0) :
    QuotOfSize (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, hb0Aux, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hAlgebraMapNeMapNeZero, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero hAlgebraMapNeMapNeZero hy0
  refine ⟨a * b', b * a', MvPolyBddDegreeCond.boundedDegree_3 ha hb', MvPolyBddDegreeCond.boundedDegree_3 hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0Aux ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSize_12 {g : ℕ} {x : K} (hx : QuotOfSize g w x) (k : ℕ) : QuotOfSize (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, hb0Aux, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, MvPolyBddDegreeCond.boundedDegree_4 ha k, MvPolyBddDegreeCond.boundedDegree_4 hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ hb0Aux
  · rw [map_pow, map_pow, ← hab]; ring
/-- 归纳得有限和满足 QuotOfSize 条件。 -/ theorem quotOfSizeCard_2 {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, QuotOfSize g w (f i)) :
    QuotOfSize (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using quotOfSize_5 (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine quotOfSize (le_of_eq (by ring)) (quotOfSize_17 (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))
/-- 给出 Arithmetic.V.derivationAux_2 c t Q 的等价表达式。 -/ theorem arithmeticEqAeval {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : Arithmetic.V.derivationAux_2 c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [Arithmetic.V.derivationAux_2, aeval_def, algebraMap_int_eq]
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeArith_2 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : BddDegA m Q) : QuotOfSize m w (Arithmetic.V.derivationAux_2 c t Q) := by
  rw [arithmeticEqAeval c t φ hφ]
  exact quotOfSizeAeval (MvPolyBddDegreeCond.boundedDegreeRename hQ φ)
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeArith {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (hValuePos_4 : QuotOfSize m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : NatDegreeBddDegreeCond m P) :
    QuotOfSize ((m + 1) ^ 3) w (Arithmetic.V.evalDerivation c t ϑ P) := by
  unfold Arithmetic.V.evalDerivation
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine quotOfSize ?_ (quotOfSizeCard_2 (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact quotOfSize (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (quotOfSize_4 (quotOfSizeArith_2 c t φ hφ (hP.2 i)) (quotOfSize_12 hValuePos_4 i))
/-- 证明外层次数与各系数的规模界。 -/ theorem polynomialDerivative {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : NatDegreeBddDegreeCond m P) :
    NatDegreeBddDegreeCond (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine MvPolyBddDegreeCond.boundedDegree_3 (hP.2 _) (MvPolyBddDegreeCond.boundedDegreeMvPoly_4 ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact MvPolyBddDegreeCond.boundedDegreeMvPoly_3 _
/-- 化简左端为 pderiv k (P.coeff j)。 -/ theorem sumEqPderiv {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]
/-- 证明外层次数与各系数的规模界。 -/ theorem sumGtPoly {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : NatDegreeBddDegreeCond m P) : NatDegreeBddDegreeCond (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [sumEqPderiv, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [sumEqPderiv]
    exact MvPolyBddDegreeCond.boundedDegreeMvPoly_5 (hP.2 j) k
omit [Fintype σ] [DecidableEq σ] in
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeCard_11 (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, QuotOfSize 1 w (z k))
    (hValuePos_4 : QuotOfSize g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : NatDegreeBddDegreeCond g₀ f)
    (hW : NatDegreeBddDegreeCond g₀ 𝒮.W) (hPolyGtMap : Arithmetic.V.evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    QuotOfSize (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.val5 c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have hNNRealEq_4 : QuotOfSize (2 * g₀) w ϑ := quotOfSize (by omega) hValuePos_4
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBddDegreeCond g₀ h →
      QuotOfSize ((card γ + s) * (H + 2)) w
        (∑ k, z k * Arithmetic.V.evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := quotOfSizeCard_2 (g := 1 + H) Finset.univ _ fun k _ =>
      quotOfSize_4 (hz k) (quotOfSizeArith c t φ hφ hNNRealEq_4 (sumGtPoly k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact quotOfSize (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBddDegreeCond g₀ h →
      QuotOfSize H w (Arithmetic.V.evalDerivation c t ϑ (Polynomial.derivative h)) := fun h hh =>
    quotOfSizeArith c t φ hφ hNNRealEq_4 (polynomialDerivative hh)
  have key := quotOfSize_3 (hd f hf) (quotOfSize_2 (quotOfSize_4 (hE f hf) (hd _ hW)) (hE _ hW) hPolyGtMap)
  exact quotOfSize (le_of_eq (by ring)) key
omit [Fintype σ] [DecidableEq σ] in
/-- 证明分子分母的多项式规模界。 -/ theorem quotOfSizeCard_10 {τ : Type} (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : NatDegreeBddDegreeCond g₀ 𝒮.W) (hB : NatDegreeBddDegreeCond g₀ 𝒮.B)
    (hA : NatDegreeBddDegreeCond g₀ (𝒮.A l)) (hValuePos_4 : QuotOfSize g₀ w ϑ) (hreg : 𝒮.Regular c t ϑ) :
    QuotOfSize (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.valuationEq_9 c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, QuotOfSize 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using quotOfSize_14 (w := w) (ζ k)
    · exact quotOfSize_5 1
  have hcoord := hreg.2.2 l
  unfold FldZeroZero.coordVar at hcoord
  have hA0Aux : Arithmetic.V.evalDerivation c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hcoord; exact hcoord rfl
  have hB0 : Arithmetic.V.evalDerivation c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hcoord; exact hcoord rfl
  have hEAImpl := quotOfSize (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSizeArith c t φ hφ hValuePos_4 hA)
  have algebraMapAux_155 := quotOfSize (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSizeArith c t φ hφ hValuePos_4 hB)
  have hsA := quotOfSizeCard_11 𝒮 c t ϑ _ φ hφ hz hValuePos_4 hA hW hreg.2.1
  have hsB := quotOfSizeCard_11 𝒮 c t ϑ _ φ hφ hz hValuePos_4 hB hW hreg.2.1
  have key := quotOfSize_4 (quotOfSize_14 (w := w) i)
    (quotOfSize_3 (quotOfSize_2 hsA hEAImpl hA0Aux) (quotOfSize_2 hsB algebraMapAux_155 hB0))
  refine quotOfSize ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith
end Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.UniformlyEncardCond_2
end
end

/- P.M60015 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.FilterH
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Fintype (card)
open Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.LocLocalTensorTensorData
section hnotAux
/-- 给出 AlgebraicIndependent ℚ x 的充要条件。 -/ theorem algebraicIndependentIff_4 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h
/-- 给出 IsTranscendenceBasis ℚ x 的充要条件。 -/ theorem isTranscendenceBasisIff {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraicIndependentIff_4]
/-- 证明条件 IsAlgebraic。 -/ theorem isAlgGtAlgebraMap_2 {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ G) => p.coeff 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
end hnotAux
section FilterH
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (mat23 : γ → k)
/-- 用多元多项式定义 AlgClosureFractionRingCarrier。 -/ abbrev AlgClosureFractionRingCarrier (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))
/-- 用结构映射定义 algebraMapMvPoly_6。 -/ def algebraMapMvPoly_6 : Fin s → AlgClosureFractionRingCarrier k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)
/-- 选取满足条件的导子 δ。 -/ theorem algebraMapEq_479 (finrankAux_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5) (sumElimAux_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := isAlgGtAlgebraMap_2 (G : Set k) hG
  obtain ⟨t, realAux_49, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset realAux_49).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← isTranscendenceBasisIff] at hx
  obtain ⟨part, nonnegativeLeMax⟩ := finrankAux_22 K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using nonnegativeLeMax.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := sumElimAux_5 k ⊥ K t (↑) ((isTranscendenceBasisIff _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]
/-- 给出 valuationEq_9 的计算公式。 -/ theorem valuationEqEqCoord {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : FldZeroZero γ' s' (σ' ⊕ Fin r')) (optionEquivLeftAux_7 : DerivationPolyCond) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : evalDerivation c t ϑ 𝒯.W = 0) (hW' : evalDerivation c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : evalDerivation c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : evalDerivation c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.valuationEq_9 c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.coordVar c t ϑ l) / 𝒯.coordVar c t ϑ l := by
  unfold FldZeroZero.valuationEq_9 FldZeroZero.coordVar
  rw [← optionEquivLeftAux_7 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← optionEquivLeftAux_7 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
/-- 证明整性。 -/ theorem isIntegralAdjoin_52 {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h
/-- 证明整性。 -/ theorem isIntegralGtAeval_2 (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14) (optionEquivLeftAux_7 : DerivationPolyCond) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (val4 t ϑ) (subst mat23 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I') / aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I)))
      (aeval (val4 t ϑ) (mvPolyAux_352 𝒮 mat23 (fun g => D (mat23 g)) I l) /
        aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I)) := by
  classical
  have hP : aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [mvPolyAux_356, map_mul, map_prod] at hP'
  have hW' : evalDerivation (algebraMap k K ∘ mat23) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [evalDerivationEqAeval]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : evalDerivation (algebraMap k K ∘ mat23) t ϑ 𝒮.B ≠ 0 := by
    rw [evalDerivationEqAeval]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', evalDerivation (algebraMap k K ∘ mat23) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [evalDerivationEqAeval]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have hPolyGtMap : evalDerivation (algebraMap k K ∘ mat23) t ϑ 𝒮.W = 0 := by rw [evalDerivationEqAeval]; exact hW
  have hminAux : ∀ J, 𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ J * aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ^ s =
      aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 J) := fun J => algebraMapEqAeval_9 𝒮 mat23 t ϑ hP J
  have hmI : 𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← hminAux I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (mat23 g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (mat23 g)) 0 := by
    funext x; cases x <;> simp
  have diffExp : ∀ l', 𝒮.valuationEq_9 (algebraMap k K ∘ mat23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (mat23 g)) 0) l' *
      aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) = aeval (val4 t ϑ) (polynomialMvPoly_24 𝒮 mat23 (Sum.elim (fun g => D (mat23 g)) 0) l') := by
    intro l'; rw [← hz]; exact valuationEqEqAeval_3 𝒮 mat23 t ϑ _ hP l'
  have hV : aeval (val4 t ϑ) (mvPolyAux_352 𝒮 mat23 (fun g => D (mat23 g)) I l) /
      aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I) =
      (𝒮.valuationEq_9 (algebraMap k K ∘ mat23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (mat23 g)) 0) l *
          𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ I -
        ∑ i, 𝒮.valuationEq_9 (algebraMap k K ∘ mat23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (mat23 g)) 0) (I i) *
          𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ (Function.update I i l)) / 𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ I := by
    have hnum : aeval (val4 t ϑ) (mvPolyAux_352 𝒮 mat23 (fun g => D (mat23 g)) I l) =
        aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ^ (s + 1) *
        (𝒮.valuationEq_9 (algebraMap k K ∘ mat23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (mat23 g)) 0) l *
          𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ I -
        ∑ i, 𝒮.valuationEq_9 (algebraMap k K ∘ mat23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (mat23 g)) 0) (I i) *
          𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ (Function.update I i l)) := by
      simp only [mvPolyAux_352, map_sub, map_mul, map_sum, ← diffExp, ← hminAux]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I) =
        aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23) ^ (s + 1) * 𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ I := by
      rw [map_mul, ← hminAux]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I') / aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I)))
      (aeval (val4 t ϑ) (mvPolyAux_352 𝒮 mat23 (fun g => D (mat23 g)) I l) /
        aeval (val4 t ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I)) :=
    fun h => hnot (isIntegralAdjoin_52 κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have hAdjoinRange : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I') / aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, hAO, hAbsurdEq, hLe_84⟩ := hLog K κ' hfg _ hAdjoinRange _ hnot'
  have hpres : DerivationCharZeroTheory.ArithCond_47 κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, hAlgebraMapMemO_2⟩ := hLe_84 δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ mat23) =
      algebraMap k K ∘ fun g => D (mat23 g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.valuationEq_9 (algebraMap k K ∘ mat23) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (mat23 g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, valuationEqEqCoord 𝒮 optionEquivLeftAux_7 _ _ t ϑ hPolyGtMap hW' hB l' (hA l')]
    exact hAlgebraMapMemO_2 _
  apply hAbsurdEq
  rw [hV, valuationEqEq_69 𝒮 (algebraMap k K ∘ mat23) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self hmI, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ (Function.update I i l) / 𝒮.adjugateEqPerm (algebraMap k K ∘ mat23) t ϑ I =
        aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 (Function.update I i l)) / aeval (val4 t ϑ) (mvPolyAux_359 𝒮 mat23 I) := by
      rw [← hminAux, ← hminAux, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact hAO _ (Algebra.subset_adjoin ⟨_, rfl⟩)
/-- 用结构映射定义 intermediateFieldAux_96。 -/ abbrev intermediateFieldAux_96 (ϑ : AlgClosureFractionRingCarrier k s) : IntermediateField k (AlgClosureFractionRingCarrier k s) :=
  IntermediateField.adjoin k (Set.range algebraMapMvPoly_6 ∪ {ϑ})
/-- 用结构映射定义 intermediateFieldAux_106。 -/ def intermediateFieldAux_106 (ϑ : AlgClosureFractionRingCarrier k s) : Fin s → intermediateFieldAux_96 ϑ :=
  fun i => ⟨algebraMapMvPoly_6 i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩
/-- 由 subset_adjoin 构造 intermediateFieldAux_101。 -/ def intermediateFieldAux_101 (ϑ : AlgClosureFractionRingCarrier k s) : intermediateFieldAux_96 ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩
omit [CharZero k] in
/-- 化简左端为 val4 algebraMapMvPoly_6 ϑ。 -/ theorem intermediateFieldEqVal_2 (ϑ : AlgClosureFractionRingCarrier k s) :
    (intermediateFieldAux_96 ϑ).val ∘ val4 (intermediateFieldAux_106 ϑ) (intermediateFieldAux_101 ϑ) = val4 algebraMapMvPoly_6 ϑ := by
  funext o
  cases o <;> rfl
omit [CharZero k] in
/-- 化简左端为 aeval (val4 algebraMapMvPoly_6 ϑ) p。 -/ theorem intermediateFieldEqAeval_2 (ϑ : AlgClosureFractionRingCarrier k s) (p : MvPolynomial (Option (Fin s)) k) :
    (intermediateFieldAux_96 ϑ).val (aeval (val4 (intermediateFieldAux_106 ϑ) (intermediateFieldAux_101 ϑ)) p) = aeval (val4 algebraMapMvPoly_6 ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← intermediateFieldEqVal_2 ϑ]
  rfl
/-- 由 IntermediateField 构造 intermediateFieldAux_64。 -/ abbrev intermediateFieldAux_64 (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ
/-- 证明两组条件等价。 -/ theorem xMemIntermediateField_3 {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ intermediateFieldAux_64 (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]
/-- 证明关于给定对象的条件。 -/ theorem intermediateFieldIntermediateField_3 (ϑ : AlgClosureFractionRingCarrier k s) :
    (⊤ : IntermediateField (intermediateFieldAux_64 (k := k) (intermediateFieldAux_96 ϑ)) (intermediateFieldAux_96 ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (intermediateFieldAux_106 ϑ)) ∪ {intermediateFieldAux_101 ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (motive := fun y hy => (⟨y, hy⟩ : intermediateFieldAux_96 ϑ) ∈
    IntermediateField.adjoin (intermediateFieldAux_64 (k := k) (intermediateFieldAux_96 ϑ))
      (↑((Finset.univ.image (intermediateFieldAux_106 ϑ)) ∪ {intermediateFieldAux_101 ϑ}) : Set (intermediateFieldAux_96 ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [intermediateFieldAux_106])
    · exact IntermediateField.subset_adjoin _ _ (by simp [intermediateFieldAux_101])
  · intro a
    have hmem : (algebraMap k (intermediateFieldAux_96 ϑ) a) ∈ intermediateFieldAux_64 (k := k) (intermediateFieldAux_96 ϑ) :=
      (xMemIntermediateField_3 _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : intermediateFieldAux_64 (k := k) (intermediateFieldAux_96 ϑ))
  · intro y z hy hz pyA primrecGtEncode
    exact IntermediateField.add_mem _ pyA primrecGtEncode
  · intro y hy pyA
    exact IntermediateField.inv_mem _ pyA
  · intro y z hy hz pyA primrecGtEncode
    exact IntermediateField.mul_mem _ pyA primrecGtEncode
omit [CharZero k] in
/-- 证明整性。 -/ theorem isIntegralAdjoin_62 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl
/-- 证明整性。 -/ theorem isIntegralGtAeval (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14) (finrankAux_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5)
    (sumElimAux_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (optionEquivLeftAux_7 : DerivationPolyCond) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : AlgClosureFractionRingCarrier k s) (hW : aeval (val4 algebraMapMvPoly_6 ϑ) (subst mat23 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_359 𝒮 mat23 I') / aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_359 𝒮 mat23 I)))
      (aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_352 𝒮 mat23 (fun g => D (mat23 g)) I l) /
        aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I)) := by
  obtain ⟨δ, hδ⟩ := algebraMapEq_479 finrankAux_22 sumElimAux_5 hfg D (intermediateFieldAux_96 ϑ)
  have hW' : aeval (val4 (intermediateFieldAux_106 ϑ) (intermediateFieldAux_101 ϑ)) (subst mat23 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (intermediateFieldEqAeval_2 ϑ _).trans hW
  have hd' : aeval (val4 (intermediateFieldAux_106 ϑ) (intermediateFieldAux_101 ϑ)) (mvPolyAux_356 𝒮 mat23 * mvPolyAux_359 𝒮 mat23 I) ≠ 0 := by
    intro h
    apply hd
    rw [← intermediateFieldEqAeval_2, h]
    rfl
  have key := isIntegralGtAeval_2 𝒮 mat23 hLog optionEquivLeftAux_7 (intermediateFieldAux_64 (k := k) (intermediateFieldAux_96 ϑ)) xMemIntermediateField_3
    (intermediateFieldIntermediateField_3 ϑ) D δ hδ (intermediateFieldAux_106 ϑ) (intermediateFieldAux_101 ϑ) hW' I hd' l
  have hmapAux := isIntegralAdjoin_62 (intermediateFieldAux_96 ϑ).val _ key
  have hsetAux : (intermediateFieldAux_96 ϑ).val '' (Set.range fun I' =>
      aeval (val4 (intermediateFieldAux_106 ϑ) (intermediateFieldAux_101 ϑ)) (mvPolyAux_359 𝒮 mat23 I') /
        aeval (val4 (intermediateFieldAux_106 ϑ) (intermediateFieldAux_101 ϑ)) (mvPolyAux_359 𝒮 mat23 I)) =
      Set.range fun I' => aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_359 𝒮 mat23 I') / aeval (val4 algebraMapMvPoly_6 ϑ) (mvPolyAux_359 𝒮 mat23 I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, intermediateFieldEqAeval_2, intermediateFieldEqAeval_2]
  rw [hsetAux, map_div₀, intermediateFieldEqAeval_2, intermediateFieldEqAeval_2] at hmapAux
  exact hmapAux
end FilterH
end Arithmetic.Variants.TowerComparisons.SubEqCases.CharZeroIsAlgClosedCond_42.FilterH
end
end

/- P.M77571 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.DetMulRowPadicNormTheory
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
omit [Fintype σ] [DecidableEq σ] in
/-- 选取满足所列约束的 D。 -/ theorem valuationEqEqSum_3 {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.val5 c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => evalDerivation c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    evalDerivation c t ϑ (Polynomial.derivative f) * evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      evalDerivation c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [FldZeroZero.val5, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
omit [Fintype σ] [DecidableEq σ] in
/-- 选取满足所列约束的 L。 -/ theorem valuationEqEqSum {S : Type} [Field S] (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.valuationEq_9 c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := valuationEqEqSum_3 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := valuationEqEqSum_3 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / evalDerivation c t ϑ (𝒮.A l) - D' k / evalDerivation c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [FldZeroZero.valuationEq_9, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
omit [Fintype σ] [DecidableEq σ] in
/-- 给出 ∑ k, Sum.elim u y k * L k 的等价表达式。 -/ theorem elimEqInl_5 {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl
/-- 证明 elimPadicNorm w q 为正。 -/ theorem valuePos_44 (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < elimPadicNorm w q := by
  rcases w with _ | p
  · simpa [elimPadicNorm] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [elimPadicNorm, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm
/-- 证明 elimPadicNorm w 0 = 0。 -/ theorem valueEqZero_364 (w : Option Nat.Primes) : elimPadicNorm w 0 = 0 := by
  rcases w with _ | p <;> simp [elimPadicNorm]
/-- 证明条件 SubEqCases。 -/ theorem valuationEqGt_4 (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (isInt181 : 𝓛.RelativeAt x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : FldZeroZero γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (hcoord : 𝒮.coordVar c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.valuationEq_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (hspanA : 𝒮.ValEqElimCond c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.AevalCoordCond ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.adjugateEqPerm c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', elimPadicNorm w (𝒮.adjugateEqPerm c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          elimPadicNorm w (𝒮.adjugateEqPerm c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.valuationEq_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          elimPadicNorm w (m₀ * 𝒮.valuationEq_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.SubEqCases x A (fun b l => x l * 𝒮.valuationEq_9 c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => valuationEqEqSum 𝒮 c t ϑ l
  have hx := isInt181.ne_zero
  have hCoeffMemL : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, elimEqInl_5] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.valuationEq_9 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, elimEqInl_5, hCoeffMemL, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hMatrixGt : ∀ I, 𝒮.adjugateEqPerm c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [FldZeroZero.adjugateEqPerm]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.adjugateEqPerm c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have honeA : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, isInt181.existsSubmodSpan]
    rw [hMatrixGt, honeA, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun toSubmodAux => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hcoord] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [Arithmetic.V.derivationAux_2, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', hyyAux⟩ := hspanA fun i => toSubmodAux i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := hyyAux i
    rw [hL, elimEqInl_5, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, elimEqInl_5, hCoeffMemL, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image Finset.univ (fun I => elimPadicNorm w (𝒮.adjugateEqPerm c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0 := by
      intro hzeroA
      have h := hIsMaximalEqIdeal_2 (fun i => Sum.inl (𝓛.e i)) (Finset.mem_univ _)
      simp only [hzeroA, valueEqZero_364] at h
      exact absurd h (not_le.2 (valuePos_44 w hI₀))
    refine ⟨I, fun hdetAux => hI (by rw [hMatrixGt, hdetAux, mul_zero]), fun b y hzeroA l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => hIsMaximalEqIdeal_2 I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := hzeroA j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)
end Arithmetic.Variants.TowerComparisons.SubEqCases.NumFieldCardCond_3.DetMulRowPadicNormTheory
end
end

/- P.M23190 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
namespace FinsetProdPowSubTheory
/-- 化简左端为 aeval t (subst c f)。 -/ theorem derivationEqAeval_2 {γ ι S : Type} [CommRing S] [Algebra ℚ S] (c : γ → ℚ) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : derivationAux_2 (algebraMap ℚ S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [derivationAux_2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [derivationAux_2, subst] at hp ⊢ <;> rw [hp]
/-- 化简左端为 0。 -/ theorem derivationEqZero_2 {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} (hT : AlgebraicIndependent ℚ T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : derivationAux_2 (algebraMap ℚ K ∘ c) T f = 0) : derivationAux_2 (algebraMap ℚ S ∘ c) t f = 0 := by
  rw [derivationEqAeval_2] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]
/-- 证明 evalDerivation c t θ P = 0。 -/ theorem valueEqZero_291 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, derivationAux_2 c t (P.coeff k) = 0) : evalDerivation c t θ P = 0 := by
  rw [evalDerivation, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]
/-- 化简左端为 0。 -/ theorem algebraMapEqZero_22 {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hT : AlgebraicIndependent ℚ T) (hW : W.Monic)
    (hminAux : Arithmetic.V.MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ c) T ϑ W) (hPolyGtMap : evalDerivation (algebraMap ℚ K ∘ c) T ϑ W = 0)
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : evalDerivation (algebraMap ℚ K ∘ c) T ϑ P = 0) (t : ι → S) (θ : S)
    (hθ : evalDerivation (algebraMap ℚ S ∘ c) t θ W = 0) : evalDerivation (algebraMap ℚ S ∘ c) t θ P = 0 := by
  have hsplit := Polynomial.modByMonic_add_div P W
  have htRank : ∀ {R : Type} [CommRing R] (c' : γ → R) (t' : ι → R) (θ' : R), evalDerivation c' t' θ' W = 0 →
      evalDerivation c' t' θ' P = evalDerivation c' t' θ' (Polynomial.modByMonic P W) := by
    intro R _ c' t' θ' h0
    conv_lhs => rw [← hsplit]
    simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
    rw [h0, zero_mul, add_zero]
  have hR := hminAux (Polynomial.modByMonic P W) (Polynomial.degree_modByMonic_lt _ hW) (by rw [← htRank _ _ _ hPolyGtMap]; exact hP)
  rw [htRank _ _ _ hθ]
  exact valueEqZero_291 _ _ _ _ fun k => derivationEqZero_2 c hT t (hR k)
/-- 证明 (subst c q).totalDegree ≤ q.totalDegree。 -/ theorem totalDegreeBound_2 {γ ι F : Type} [CommRing F] (c : γ → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c q).totalDegree ≤ q.totalDegree := by
  have hf : ∀ i, (Sum.elim (fun k => C (c k)) X i : MvPolynomial ι F).totalDegree ≤ 1 := by
    rintro (k | k)
    · simp
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  unfold subst
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι F)) (q.coeff m) = C ((q.coeff m : F)) by simp, totalDegree_C, zero_add,
    Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (Sum.elim (fun k => C (c k)) X i ^ m i : MvPolynomial ι F).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ = m.degree := rfl
    _ ≤ q.totalDegree := le_totalDegree hm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond.LiftCond_6 in
/-- 证明条件 MvPolyAevalCond_2。 -/ theorem mapZeroOneLeTwoPow {γ K : Type} {s : ℕ} [Fintype γ] [Field K] [Algebra ℚ K] {G : ℕ → ℕ} (hQ : NumFieldQuotOfSizeCond G)
    (c : γ → ℚ) {T : Fin s → K} {q : MvPolynomial (γ ⊕ Fin s) ℤ} {N : ℕ} (hq : BddDegA N q)
    (hgen : derivationAux_2 (algebraMap ℚ K ∘ c) T q ≠ 0) {t : Fin s → ℚ} (hz : derivationAux_2 c t q = 0) :
    MvPolyAevalCond_2 N (G N * (1 + ∑ k, ht (c k))) t := by
  refine ⟨subst c q, fun h => hgen ?_, (totalDegreeBound_2 c q).trans hq.1, fun α => ?_, ?_⟩
  · rw [derivationEqAeval_2, h, map_zero]
  · rw [coeffEqAeval_2]
    refine hQ N ℚ γ c _ ⟨_, 1, boundedDegreeMvPoly_12 hq α, ?_, by simp, by simp⟩
    exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩
  · have := derivationEqAeval_2 (S := ℚ) c t q
    rw [← hz, ← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm
/-- 用有限和定义 domainGtForm。 -/ def domainGtForm {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (f : MvPolynomial ι ℤ) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  ∑ α ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff α)) * (∏ l ∈ α.support, A l ^ α l) *
    B ^ (f.totalDegree - α.degree)
/-- 证明两侧 evalDerivation 的值相同。 -/ theorem mvPolyEq_73 {γ ι S : Type} {s : ℕ} [Field S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : evalDerivation c t θ B ≠ 0) :
    evalDerivation c t θ (domainGtForm B A f) =
      evalDerivation c t θ B ^ f.totalDegree * aeval (fun l => evalDerivation c t θ (A l) / evalDerivation c t θ B) f := by
  simp only [domainGtForm, evalDerivation, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    div_pow, Finset.prod_div_distrib]
  simp only [evalDerivation] at hB
  rw [pow_sub₀ _ hB hle]
  simp only [derivationAux_2, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [Finset.prod_pow_eq_pow_sum]
  change _ = _ / _ ^ α.degree
  ring
/-- 证明条件 𝒮.IsAdmissible ρ c e。 -/ theorem isAdmissibleAux_9 {γ σ K : Type} [Fintype σ] [DecidableEq σ] {s r : ℕ} [Field K] [Algebra ℚ K]
    (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (x' : σ ⊕ Fin r → K) (sumSubtypeAddSumSubtype : K) (hT : AlgebraicIndependent ℚ fun j => x' (.inl (e j)))
    (hminAux : Arithmetic.V.MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.W)
    (hPolyGtMap : evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.W = 0)
    (hB : evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.B ≠ 0)
    (hA : ∀ l, evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.B * x' l =
      evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype (𝒮.A l))
    (hρ : ∀ i, aeval x' (ρ i) = 0) : 𝒮.IsAdmissible ρ c e := by
  intro S' _ _ t ϑ hreg
  obtain ⟨hW, -, hNeA⟩ := hreg
  have hBs : ∀ l, evalDerivation (algebraMap ℚ S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    hNeA l (by rw [FldZeroZero.coordVar, h, div_zero])
  have hx' : (fun l => evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype (𝒮.A l) /
      evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype (domainGtForm 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [mvPolyEq_73 _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := algebraMapEqZero_22 c hT 𝒮.monic hminAux hPolyGtMap hgen t ϑ hW
    rw [mvPolyEq_73 _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : evalDerivation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [derivationAux_2]
    have h := algebraMapEqZero_22 c hT 𝒮.monic hminAux hPolyGtMap hgen t ϑ hW
    simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [FldZeroZero.coordVar, div_eq_iff (hBs (.inl (e j))), evalDerivation, evalDerivation, sub_eq_zero.1 h]
    simp [derivationAux_2, mul_comm]
/-- 给出 f (derivationAux_2 c t P) 的等价表达式。 -/ theorem wittVectorEqDerivation {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : f (derivationAux_2 c t P) = derivationAux_2 (f ∘ c) (f ∘ t) P := by
  have h : f.comp (derivationAux_2 c t) = derivationAux_2 (f ∘ c) (f ∘ t) :=
    MvPolynomial.ringHom_ext (fun a => by simp [derivationAux_2]) (by rintro (k | k) <;> simp [derivationAux_2])
  exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* S => φ P) h
/-- 给出 f (evalDerivation c t θ P) 的等价表达式。 -/ theorem elimEq {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R) (θ : R)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : f (evalDerivation c t θ P) = evalDerivation (f ∘ c) (f ∘ t) (f θ) P := by
  rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => wittVectorEqDerivation f c t P
/-- 给出 subst c (pderiv (.inr l) P) 的等价表达式。 -/ theorem pderivEq_5 {γ ι F : Type} [CommRing F] (c : γ → F) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (pderiv (.inr l) P) = pderiv l (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k
    · simp [subst, Derivation.leibniz, hp, mul_comm]
    · simp only [subst] at *
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, Sum.elim_inr]
      by_cases h : k = l
      · subst h; simpa [mul_comm] using hp
      · simpa [h, Ne.symm h, mul_comm] using hp
/-- 证明条件 AevalPderivCond。 -/ theorem derivationPderivGt {γ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra ℚ K] (A : Subring K)
    (φ : A →+* ℚ) (c : γ → ℚ) (isAdicIdeal2 : γ → A) (hCNotMemAdjoin : ∀ k, (isAdicIdeal2 k : K) = algebraMap ℚ K (c k)) (hφc : ∀ k, φ (isAdicIdeal2 k) = c k)
    (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → ℚ) (sumSubtypeAddSumSubtype_2 : ∀ l, φ (xA l) = x l)
    (hzeroA : ∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0)
    (hx : AevalPderivCond T (fun i => subst c (ρ i)) x) : AevalPderivCond T (fun i => subst c (ρ i)) fun l => (xA l : K) := by
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => derivationAux_2 isAdicIdeal2 xA (pderiv (.inr l.1) (ρ i.1))
  have hvalAux : ∀ {S : Type} [Field S] [Algebra ℚ S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = derivationAux_2 (algebraMap ℚ S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [derivationEqAeval_2, pderivEq_5]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hvalAux, wittVectorEqDerivation]
    have e1 : (A.subtype ∘ isAdicIdeal2) = algebraMap ℚ K ∘ c := funext hCNotMemAdjoin
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hvalAux, wittVectorEqDerivation]
    have e1 : (φ ∘ isAdicIdeal2) = algebraMap ℚ ℚ ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext sumSubtypeAddSumSubtype_2
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → ℚ) (a : ι → ℚ),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have hFieldEqPow : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a hvT
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hvT i i.2, zero_mul]), zero_add]
  have hdetAux : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvAux, hJvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hv0Aux := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun hJvAux ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply hvAux; funext l
    simpa [dite_eq_right l.2] using congrFun hv0Aux l.1
  have hMapMatrixNeMatrix : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply hdetAux; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨hzeroA, fun v hvT hvAux => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hMapMatrixNeMatrix (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := hvAux i.1 i.2
    rw [hFieldEqPow v _ hvT] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact hvT l hl
  · exact congrFun hw ⟨l, hl⟩
end FinsetProdPowSubTheory
end Arithmetic.V.SubIffFam
end
end

/- P.M66545 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Fintype (card)
namespace InverseInverseMulCancelRightTheory
/-- 用多元多项式定义 matrixCard。 -/ def matrixCard {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ
/-- 由 trans 构造 vEqAlgIndependent。 -/ def vEqAlgIndependent {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩
/-- 规定 AevalPderivCond 的适用条件。 -/ def NumFieldRelativeInequalityAt_3 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.RelativeAt x V A → AevalPderivCond (Finset.univ.map (vEqAlgIndependent 𝓛)) (fun i => subst 𝓛.c (matrixCard 𝓛 i)) x
/-- 规定左端为 A i l / x l。 -/ def NumFieldRelativeInequalityAt_5 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : FldZeroZero γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.RelativeAt x V A → 𝒮.Regular c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coordVar c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), evalDerivation (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (evalDerivation (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => evalDerivation (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (evalDerivation (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, derivationAux_2 (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (matrixCard 𝓛 i)) = 0 ∨ i ∈ Set.range (vEqAlgIndependent 𝓛)) ∧
      ∀ i, y (vEqAlgIndependent 𝓛 i) = t i) →
  ∀ i l, 𝒮.valuationEq_9 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def MvPolyCardCond_29 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), MatIsSymmCases a G G' → NumFieldQuotOfSizeCond G → PolyMvPolyCond_3 G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : FldZeroZero γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (sumSubtypeAddSumSubtype : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.CardAbs ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → evalDerivation (algebraMap ℚ K ∘ c) T sumSubtypeAddSumSubtype 𝒮.W = 0 →
    Arithmetic.V.MvPolyPolyRootClsData.DegreeEvalDerivationCond (algebraMap ℚ K ∘ c) T sumSubtypeAddSumSubtype 𝒮.W → 𝒮.Regular c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (germAux_16 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular (algebraMap ℚ E ∘ c) t₀ germAux_16 →
      𝒮.ValEqElimCond (algebraMap ℚ E ∘ c) t₀ germAux_16 (fun b k => (z b k : E)) →
        MvPolyAevalCond_2 (G' g) (G' g * (H + |h|)) t ∨ 𝒮.ValEqElimCond c t ϑ fun b k => (z b k : ℚ)
end InverseInverseMulCancelRightTheory
end Arithmetic.V.SubIffFam
end
end

end
