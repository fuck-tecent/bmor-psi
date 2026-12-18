import Conjectures.Goldbach.AlreadSumProduct.UltrafilterFrames
import Conjectures.Goldbach.AlreadSumProduct.DegreeOneTransfer
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution2
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution3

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

/-! 按导子个数下降，估计导数矩阵的行空间。对超越基构造并延拓对偶导子。统一估计方程解与生成元的高度。 -/

/- P.M77135 -/
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 用多项式取值定义 evalEqZero_4。 -/ def evalEqZero_4 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)
/-- 由 elim 构造 elimAux_21。 -/ def elimAux_21 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v
/-- 规定 derivationAux_2 c x (a.coeff k) = 0。 -/ def DegreeEvalDerivationCond {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalDerivation c x ϑ a = 0 → ∀ k, derivationAux_2 c x (a.coeff k) = 0
/-- 规定所列各项导数条件。 -/ def EvalDerivationPolyCond {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : BinGauss γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, derivationAux_2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * derivationAux_2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * derivationAux_2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
/-- 规定 FiniteDimensional 的适用条件。 -/ def IntermediateFieldAdjoinCond_18 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K
/-- 要求存在 ϑ 等，使所列约束同时成立。 -/ def CharZeroFiniteDimensionalCond_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ evalDerivation c x ϑ W = 0 ∧
      evalDerivation c x ϑ (Polynomial.derivative W) ≠ 0 ∧ DegreeEvalDerivationCond c x ϑ W ∧
      ∀ y : K, ∃ q a, derivationAux_2 c x q ≠ 0 ∧ derivationAux_2 c x q * y = evalDerivation c x ϑ a
/-- 规定 derivationAux_2 c' x' f = 0。 -/ def CharZeroIntermediateFieldCond_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    AevalCond_2 (evalEqZero_4 c) c' → ∀ f, derivationAux_2 c x f = 0 → derivationAux_2 c' x' f = 0
/-- 规定 AevalCond_2 的适用条件。 -/ def MvPolyPolyCond : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → DegreeEvalDerivationCond c x ϑ W →
  evalDerivation c x ϑ W = 0 → (∀ f, derivationAux_2 c x dl * v f = evalDerivation c x ϑ (el f)) →
  (∀ f, derivationAux_2 c x f = 0 → derivationAux_2 c' x' f = 0) → IsUnit (derivationAux_2 c' x' dl) → evalDerivation c' x' Θ W = 0 →
  (∀ f, derivationAux_2 c' x' dl * v' f = evalDerivation c' x' Θ (el f)) →
    AevalCond_2 (evalEqZero_4 (elimAux_21 c x ϑ v)) (elimAux_21 c' x' Θ v')
/-- 规定 EvalDerivationPolyCond 的适用条件。 -/ def ModelAevalCondCond : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  AevalCond_2 (evalEqZero_4 (elimAux_21 c T ϑ v)) (elimAux_21 c' T' Θ v') → EvalDerivationPolyCond 𝓜 e c T ϑ v →
    EvalDerivationPolyCond 𝓜 e c' T' Θ v'
/-- 要求存在 P 使 aeval x P = 0。 -/ def CharZeroAlgIndependent_11 : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0
/-- 要求存在 q 使 q ≠ 0。 -/ def CharZeroMvPolyCond_51 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, derivationAux_2 c x P' = q * aeval x P ∧ ∀ i, derivationAux_2 c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)
/-- 要求存在满足所列不等条件的 P。 -/ def MinpolyNatDegreeCond_2 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    matrixDet_2 X.D η ≠ 0 → matrixDet_2 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      derivationAux_2 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      matrixDet_2 X.D η' * η' i₀ * derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(matrixDet_2 X.D η * η i₀ * derivationAux_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))
/-- 要求存在满足所列约束的 π。 -/ def MatrixDetCond_12 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0
/-- 要求存在 B' 等，使所列约束同时成立。 -/ def MinpolyNatDegreeCond : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ matrixDet_2 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, matrixDet_2 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π
/-- 要求存在 Φ 等，使所列约束同时成立。 -/ def HasBinModel : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : BinGauss γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), AevalCondIsUnitCond 𝓜 (evalEqZero_4 c) ∧ AevalCondIsUnitCond_2 𝓜 (evalEqZero_4 c) ∧
        derivationAux_2 c X.T 𝓜.dl ≠ 0 ∧ evalDerivation c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, derivationAux_2 c X.T 𝓜.dl * v f = evalDerivation c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.primrecGtUnpair2 β') * matrixDet_2 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π
/-- 规定条件 MinpolyNatDegreeCond_2。 -/ def MonotoneCondCond_7 : Prop := CharZeroAlgIndependent_11 → CharZeroMvPolyCond_51 → MinpolyNatDegreeCond_2
/-- 规定条件 MinpolyNatDegreeCond。 -/ def MonotoneCondCond_4 : Prop := MatrixDetCond_12 → MinpolyNatDegreeCond
/-- 规定条件 HasBinModel。 -/ def ArithCond_22 : Prop := IntermediateFieldAdjoinCond_18 → CharZeroFiniteDimensionalCond_12 → CharZeroIntermediateFieldCond_8 → MvPolyPolyCond →
  ModelAevalCondCond → MinpolyNatDegreeCond_2 → MinpolyNatDegreeCond → HasBinModel
/-- 规定条件 ArgCond_4。 -/ def ArgCondCond : Prop := HasBinModel → ArgCond_4
/-- 由 gate 推出 ArgCond_4。 -/ theorem gateModel (finite : IntermediateFieldAdjoinCond_18) (generator : CharZeroFiniteDimensionalCond_12) (free : CharZeroIntermediateFieldCond_8)
    (cover : MvPolyPolyCond) (identities : ModelAevalCondCond) (separable : CharZeroAlgIndependent_11)
    (integral : CharZeroMvPolyCond_51) (matrixAux_75 : MatrixDetCond_12) (exchange : MonotoneCondCond_7) (tree : MonotoneCondCond_4)
    (model : ArithCond_22) (gate : ArgCondCond) : ArgCond_4 :=
  gate (model finite generator free cover identities (exchange separable integral) (tree matrixAux_75))
end Arithmetic.V.MvPolyPolyRootClsData
end
end

/- P.M06292 -/
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
/-- 要求存在 N 等，使所列约束同时成立。 -/ def PolyMvPolyCond_20 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, derivationAux_2 c x dl * v f = evalDerivation c x Θ (el f)) →
      derivationAux_2 c x dl ^ N * aeval (elimAux_21 c x Θ v) g = evalDerivation c x Θ a
/-- 证明条件 PolyMvPolyCond_20 dl el (C n)。 -/ theorem polynomialEval_5 (n : ℤ) : PolyMvPolyCond_20 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalDerivation, Polynomial.eval₂_C]; simp [derivationAux_2]⟩
/-- 证明条件 PolyMvPolyCond_20 dl el (X n)。 -/ theorem polynomialDerivation (n : (γ ⊕ ι) ⊕ Option Φ) : PolyMvPolyCond_20 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [elimAux_21, evalDerivation, derivationAux_2]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [elimAux_21, evalDerivation]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hvAux => by simpa [elimAux_21] using hvAux f⟩
/-- 证明条件 PolyMvPolyCond_20 dl el (g + h)。 -/ theorem polynomialEval_8 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolyMvPolyCond_20 dl el g) (hh : PolyMvPolyCond_20 dl el h) :
    PolyMvPolyCond_20 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring
/-- 证明条件 PolyMvPolyCond_20 dl el (g * h)。 -/ theorem polynomialEval_4 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolyMvPolyCond_20 dl el g) (hh : PolyMvPolyCond_20 dl el h) :
    PolyMvPolyCond_20 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [evalDerivation, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring
/-- 证明条件 PolyMvPolyCond_20 dl el g。 -/ theorem mvPolyInductionOn_5 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : PolyMvPolyCond_20 dl el g :=
  MvPolynomial.induction_on g (polynomialEval_5 dl el) (fun _ _ => polynomialEval_8 dl el)
    (fun _ n hp => polynomialEval_4 dl el hp (polynomialDerivation dl el n))
/-- 化简左端为 evalDerivation c x Θ a。 -/ theorem convRhsPolyEq {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalDerivation c x Θ W = 0) :
    evalDerivation c x Θ (Polynomial.modByMonic a W) = evalDerivation c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]
/-- 证明 evalDerivation c x Θ r = 0。 -/ theorem valueEqZero_354 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, derivationAux_2 c x (r.coeff k) = 0) : evalDerivation c x Θ r = 0 := by
  have hmapAux : r.map (derivationAux_2 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [evalDerivation, ← Polynomial.eval_map, hmapAux, Polynomial.eval_zero]
/-- 证明条件 MvPolyPolyCond。 -/ theorem unfoldHunit : MvPolyPolyCond := by
  unfold MvPolyPolyCond AevalCond_2
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hminAux hValuePos_4 hvAux hrel hunit hΘ hv' g hg
  rw [evalEqZero_4, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := mvPolyInductionOn_5 dl el g
  have hK := ha K c x ϑ v hvAux
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : evalDerivation c x ϑ (Polynomial.modByMonic a W) = 0 := (convRhsPolyEq c x ϑ a W hValuePos_4).trans hK.symm
  have hcoefA := hminAux (Polynomial.modByMonic a W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : evalDerivation c' x' Θ (Polynomial.modByMonic a W) = 0 := valueEqZero_354 c' x' Θ _ fun k => hrel _ (hcoefA k)
  rw [convRhsPolyEq c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'
end Arithmetic.V.MvPolyPolyRootClsData
end
end

/- P.M30394 -/
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
/-- 证明 f = g。 -/ theorem fEqG_13 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h
/-- 用代入值定义 mvPolyAux_371。 -/ def mvPolyAux_371 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)
/-- 给出 derivationAux_2 c x f 的等价表达式。 -/ theorem derivationEqMvPoly_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x f = (mvPolyAux_371 γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : derivationAux_2 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (mvPolyAux_371 γ ι).toRingHom := by
    apply fEqG_13
    intro i
    cases i <;> simp [derivationAux_2, mvPolyAux_371]
  exact RingHom.congr_fun h f
/-- 证明条件 CharZeroIntermediateFieldCond_8。 -/ theorem unfoldMvPoly : CharZeroIntermediateFieldCond_8 := by
  unfold CharZeroIntermediateFieldCond_8
  intro K _ _ κ γ ι c x hc hx S _ c' x' hsatAux f hf
  set F := mvPolyAux_371 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply fEqG_13
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← derivationEqMvPoly_2]
    exact hf
  have hmapAux : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) hmapAux
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [derivationEqMvPoly_2, eval₂_eq_eval_map, ← hF]
  have hzeroA : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using hsatAux _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [hzeroA, map_zero]
end Arithmetic.V.MvPolyPolyRootClsData
end
end

/- P.M81460 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide
/-- 要求存在 c 使 0 ≤ padicValRat q (q * c)。 -/ def IdealAbsNormCond {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))
/-- 要求存在 S 等，使所列约束同时成立。 -/ def FinitePlaceInfinitePlaceCond {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ) (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, IdealAbsNormCond q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)
/-- 规定所列各项多项式取值条件。 -/ def EqnH {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0
/-- 规定给定约束下非零消失多项式的存在性。 -/ def MvPolyMatrixCond_11 (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, MatDer X g (ρ i) ∧ aeval x (ρ i) = 0) →
    aeval x (Arithmetic.V.SubIffFam.matrixDependent ρ) ≠ 0 → (∀ l, x l ≠ 0) → EqnH ρ x V → T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → FinitePlaceInfinitePlaceCond x V (J / k) → ValSMon κ m J fun i => x (.inl i)
/-- 取值为 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)。 -/ def arithmeticOne_2 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)
/-- 规定 MvPolyMatrixCond_11 的适用条件。 -/ def NumFieldRelativeInequalityAt : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  MvPolyMatrixCond_11 K k (2 ^ 2 ^ L) (2 ^ 2 ^ arithmeticOne_2 K k L) m ((m + 2) ^ 2 ^ 2 ^ arithmeticOne_2 K k L)
/-- 要求存在满足所列约束的 γ。 -/ def PowerSeriesCoeffCond_3 {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ) (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0
/-- 取值为 (d + 3).factorial ^ 6。 -/ def factorialAux_3 (d : ℕ) : ℕ := (d + 3).factorial ^ 6
/-- 要求存在 N 等，使所列约束同时成立。 -/ def SymbolBound : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialAux_3 d ∧
  (∀ i, MatDer 2 (factorialAux_3 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
    PowerSeriesCoeffCond_3 ξ (lmulCharpoly d x₀) v →
    FinitePlaceInfinitePlaceCond (fun i : {i // aeval (lmulCharpoly d x₀) (ξ i) ≠ 0} => aeval (lmulCharpoly d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (lmulCharpoly d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - factorialAux_3 d)
end Arithmetic.One
end
end

/- P.M95733 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.One Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]
/-- 规定 elim 的适用条件。 -/ def CoeffCond_6 (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, elimPadicNorm none (u l / x l) ≤ ε) fun q => IdealAbsNormCond q x u
/-- 要求存在 o 使 (Function.support o).Finite。 -/ def ComputableFactorialCond (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, CoeffCond_6 w 1 x ((C' * V + C * U) a)) → elimPadicNorm w C.det ≤ Real.exp (-o w)
/-- 限制 elimPadicNorm w (c ⬝ᵥ θ) 的上界。 -/ def PolyNatDegreeCond_2 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, CoeffCond_6 w 1 x (c ᵥ* V) → elimPadicNorm w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1
/-- 要求存在 θ 使 θ ≠ 0。 -/ def ArithDepthCond (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ PolyNatDegreeCond_2 x V ε θ
/-- 要求存在 e 使 e.det ≠ 0。 -/ def MatrixDetCond_3 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, CoeffCond_6 w ε x ((e * V) i)
/-- 用矩阵定义 matrixAux_80。 -/ def matrixAux_80 {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end
/-- 取值为 0。 -/ def matrixEmpty (ι : Type) : Matrix Empty ι ℚ := 0
/-- 规定所列各项系数条件。 -/ def PrimesMatrixCond_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, CoeffCond_6 w 1 x u ↔ ∀ l, elimPadicNorm w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (CoeffCond_6 w ε x u → ∀ l, (elimPadicNorm w (x l) ≤ 1 → elimPadicNorm w (u l) ≤ w.elim ε fun _ => 1) ∧
      elimPadicNorm w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, elimPadicNorm w (u l / x l) ≤ 1) → CoeffCond_6 w 1 x u)
/-- 要求存在 I 使 (matrixAux_80 x V I).det ≠ 0。 -/ def CharZeroValSubringCond_7 : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (matrixAux_80 x V I).det ≠ 0 ∧ ∀ a l, w (((matrixAux_80 x V I)⁻¹ * V) a l / x l) ≤ 1
/-- 规定所列各项阶乘条件。 -/ def MatrixCond_19 : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      ComputableFactorialCond (x' ∘ j) V U G → ComputableFactorialCond x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (ComputableFactorialCond x V (matrixEmpty ι) G ↔ G ≤ 0) ∧ (ComputableFactorialCond x (matrixEmpty ι) V G → FinitePlaceInfinitePlaceCond x V G)
/-- 规定 ComputableFactorialCond 的适用条件。 -/ def MatrixLinearIndependentCond_4 : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → ComputableFactorialCond x (fromRows V W) U G → ComputableFactorialCond x V W G' →
    ComputableFactorialCond x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)
/-- 规定 ComputableFactorialCond 的适用条件。 -/ def MatrixPrimesCond_2 : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', CoeffCond_6 w 1 x (c ᵥ* V + y ᵥ* U) → CoeffCond_6 w 1 x (c' ᵥ* V + y' ᵥ* U) →
    elimPadicNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → ComputableFactorialCond x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)
/-- 规定 ArithDepthCond 的适用条件。 -/ def SubmodCond_12 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → ArithDepthCond x V ε ∨ MatrixDetCond_3 x V (12 ^ card κ / ε)
/-- 估计对数高度的上界。 -/ def MatrixExpCond_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → PolyNatDegreeCond_2 x V (Real.exp Λ) θ → ¬ ComputableFactorialCond x (matrixEmpty ι) V G → ∀ I,
  (matrixAux_80 x V I).det ≠ 0 → logHeight ((matrixAux_80 x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2
/-- 要求存在满足条件的有限集 S。 -/ def PrimesPadicValRatCond : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)
/-- 规定条件 MatrixCond_19。 -/ def MatrixCondSubmodCond_2 : Prop := ModularFormHeights.NumFieldPlaceCond → MatrixCond_19
/-- 规定条件 MatrixLinearIndependentCond_4。 -/ def SubmodCondCond_34 : Prop := ModularFormHeights.NumFieldPlaceCond → PrimesMatrixCond_2 → MatrixLinearIndependentCond_4
/-- 规定条件 MatrixPrimesCond_2。 -/ def SubmodCondCond_37 : Prop := ModularFormHeights.NumFieldPlaceCond → MatrixPrimesCond_2
/-- 规定条件 SubmodCond_12。 -/ def LiftBoundCondCond : Prop := ModularFormHeights.NumFieldPlaceCond → PrimesMatrixCond_4 → PrimesMatrixCond_2 → CharZeroValSubringCond_7 → SubmodCond_12
/-- 规定条件 MatrixExpCond_3。 -/ def ArithDepthCond_2 : Prop := ModularFormHeights.NumFieldPlaceCond → PrimesMatrixCond_2 → MatrixExpCond_3
end Arithmetic.V.SharpForm
end
end

/- P.M59900 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
namespace ArithDepthCond_2
open Matrix Height Real Arithmetic.V.RationalAbc Arithmetic.V.RationalAbc.ModularFormHeights
open Fintype (card)
/-- 给出 elimPadicNorm w (r * s) 的等价表达式。 -/ theorem mulEq_181 (hP : NumFieldPlaceCond) (w : Option Nat.Primes) (r s : ℚ) :
    elimPadicNorm w (r * s) = elimPadicNorm w r * elimPadicNorm w s := by
  simp only [← hP.1]
  exact map_mul _ _ _
/-- 证明 elimPadicNorm w r 非负。 -/ theorem valueNonneg_92 (hP : NumFieldPlaceCond) (w : Option Nat.Primes) (r : ℚ) : 0 ≤ elimPadicNorm w r := by
  rw [← hP.1]
  exact (surjIffVal w).nonneg r
/-- 证明 elimPadicNorm w r 为正。 -/ theorem valuePos_44 (hP : NumFieldPlaceCond) (w : Option Nat.Primes) {r : ℚ} (hr : r ≠ 0) : 0 < elimPadicNorm w r := by
  rw [← hP.1]
  exact (surjIffVal w).pos hr
/-- 证明 elimPadicNorm w (-r) = elimPadicNorm w r。 -/ theorem mapNegEqMapEq (hP : NumFieldPlaceCond) (w : Option Nat.Primes) (r : ℚ) : elimPadicNorm w (-r) = elimPadicNorm w r := by
  rw [← hP.1, ← hP.1, map_neg_eq_map]
/-- 证明 elimPadicNorm w 0 = 0。 -/ theorem valueEqZero_364 (hP : NumFieldPlaceCond) (w : Option Nat.Primes) : elimPadicNorm w 0 = 0 := by
  rw [← hP.1]
  exact map_zero _
/-- 估计 elimPadicNorm w (x a) 的上界。 -/ theorem leCiSupFiniteRangeLe_5 {ι : Type} [Fintype ι] (w : Option Nat.Primes) (x : ι → ℚ) (a : ι) :
    elimPadicNorm w (x a) ≤ ⨆ b, elimPadicNorm w (x b) :=
  le_ciSup (f := fun b => elimPadicNorm w (x b)) (Set.finite_range fun b => elimPadicNorm w (x b)).bddAbove a
/-- 给出 ⨆ a, elimPadicNorm w (c * x a) 的等价表达式。 -/ theorem mulEq_1225 (hP : NumFieldPlaceCond) {ι : Type} [Fintype ι] (w : Option Nat.Primes) (c : ℚ) (x : ι → ℚ) :
    ⨆ a, elimPadicNorm w (c * x a) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
  simp_rw [mulEq_181 hP]
  exact (Real.mul_iSup_of_nonneg (valueNonneg_92 hP w c) _).symm
/-- 证明 ⨆ a, elimPadicNorm w (x a) 为正。 -/ theorem valuePos_263 (hP : NumFieldPlaceCond) {ι : Type} [Fintype ι] (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) :
    0 < ⨆ a, elimPadicNorm w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (valuePos_44 hP w ha).trans_le (leCiSupFiniteRangeLe_5 w x a)
/-- 选取 c 等，使所列约束同时成立。 -/ theorem univEqOne_11 {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with den12
  have hD : (D : ℚ) ≠ 0 := by
    rw [den12]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have hDivNeZeroDistinct : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp
/-- 化简左端为 1。 -/ theorem oneEq_249 {ι : Type} [Fintype ι] [Nonempty ι] (q : Nat.Primes) {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ⨆ a, elimPadicNorm (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, elimPadicNorm (some q) (y a : ℚ) ≤ 1 := fun a => by
    show ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle) ((le_of_eq ?_).trans (leCiSupFiniteRangeLe_5 (some q) (fun b => (y b : ℚ)) a))
  show (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp
/-- 化简左端为 log ((⨆ a, |y a| : ℤ) : ℝ)。 -/ theorem primesEqLog_3 {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, elimPadicNorm w (y a : ℚ)) = log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    show |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [oneEq_249 q hy, log_one]
/-- 证明集合的有限性。 -/ theorem supportGtLog_5 (hP : NumFieldPlaceCond) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => log (⨆ a, elimPadicNorm w (x a))).Finite := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyAux, hy⟩ := univEqOne_11 hx
  have hfin := (hP.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, elimPadicNorm (some q) (c * x a) = 1 := by
    rw [← oneEq_249 q hy]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, hcyAux]
    rfl
  rw [mulEq_1225 hP] at h1
  have hpos := valuePos_44 hP (some q) hc
  have hc1 : elimPadicNorm (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (elimPadicNorm (some q) c) 1 with h | h | h
    · exact absurd this (log_neg hpos h).ne
    · exact h
    · exact absurd this (log_pos h).ne'
  rw [hc1, one_mul] at h1
  show log (⨆ a, elimPadicNorm (some q) (x a)) = 0
  rw [h1, log_one]
/-- 化简左端为 logHeight x。 -/ theorem primesEqLogHeight (hP : NumFieldPlaceCond) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, elimPadicNorm w (x a)) = logHeight x := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyAux, hy⟩ := univEqOne_11 hx
  obtain ⟨hfin, hsum, -⟩ := hP.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [hcyAux]; rfl
  have hptAux : ∀ w : Option Nat.Primes,
      log (⨆ a, elimPadicNorm w (x a)) = log (⨆ a, elimPadicNorm w (y a : ℚ)) - log (elimPadicNorm w c) := by
    intro w
    have : ⨆ a, elimPadicNorm w (y a : ℚ) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
      rw [← mulEq_1225 hP]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, log_mul (valuePos_44 hP w hc).ne' (valuePos_263 hP w hx).ne']
    ring
  have hyneImpl : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [hptAux]
  rw [finsum_sub_distrib (supportGtLog_5 hP hyneImpl) hfin, hsum, sub_zero, primesEqLog_3 hy,
    ← logHeight_smul_eq_logHeight x hc, hcyAux, Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]
/-- 证明 v A.det ≤ s * ∏ j, m j。 -/ theorem detLeFactorial {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) {s : ℝ}
    (hs : ∀ (f : Equiv.Perm n → ℚ) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ s * M)
    (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ s * ∏ j, m j := by
  rw [Matrix.det_apply]
  refine hs _ _ (Finset.prod_nonneg fun j _ => hm j) fun σ => ?_
  have : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
  rw [this]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hA _ _
/-- 证明 v A.det ≤ (card n).factorial * ∏ j, m j。 -/ theorem detLeCard_16 {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) (A : Matrix n n ℚ)
    (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ (card n).factorial * ∏ j, m j := by
  refine detLeFactorial v (fun f M _ hf => ?_) A m hm hA
  calc v (∑ σ, f σ) ≤ ∑ σ, v (f σ) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _σ : Equiv.Perm n, M := Finset.sum_le_sum fun σ _ => hf σ
    _ = (card n).factorial * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
/-- 证明 v A.det ≤ ∏ j, m j。 -/ theorem detLeProd_6 {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ)
    (hvAux : IsNonarchimedean v) (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ ∏ j, m j := by
  have := detLeFactorial v (s := 1) (fun f M hM hf => by
    rw [one_mul]
    exact Finset.sum_induction f (fun y => v y ≤ M) (fun a b ha hb => (hvAux a b).trans (max_le ha hb))
      (by simpa using hM) fun σ _ => hf σ) A m hm hA
  rwa [one_mul] at this
/-- 证明 padicNorm q r ≤ 1。 -/ theorem padicNormLeOne (q : Nat.Primes) {r : ℚ} (h : 0 ≤ padicValRat q r) : padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast q.2.one_lt.le) (by omega)
/-- 证明 padicNorm q c ≤ q。 -/ theorem padicNormLeQ_3 (q : Nat.Primes) {c : ℚ} (h : 0 ≤ padicValRat q (q * c)) :
    padicNorm q c ≤ q := by
  have := Fact.mk q.2
  have h1 := padicNormLeOne q h
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at h1
  have hq : (0 : ℚ) < q := by exact_mod_cast q.2.pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at h1
/-- 估计 log (q : ℕ) 的上界。 -/ theorem logBound_490 (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : elimPadicNorm (some q) r ≠ 1) :
    log (q : ℕ) ≤ |log (elimPadicNorm (some q) r)| := by
  have hvAux : padicValRat q r ≠ 0 := by
    intro h0
    apply h1
    show ((padicNorm q r : ℚ) : ℝ) = 1
    rw [padicNorm.eq_zpow_of_nonzero hr, h0]
    simp
  have habs : elimPadicNorm (some q) r = ((q : ℕ) : ℝ) ^ (-padicValRat q r) := by
    show ((padicNorm q r : ℚ) : ℝ) = _
    rw [padicNorm.eq_zpow_of_nonzero hr]
    push_cast
    rfl
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hlq : 0 ≤ log (q : ℕ) := log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [habs, Real.log_zpow, abs_mul, abs_of_nonneg hlq]
  have : (1 : ℝ) ≤ |((-padicValRat q r : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (neg_ne_zero.mpr hvAux)
  nlinarith
/-- 给出 elimPadicNorm (some q) r 的等价表达式。 -/ theorem padicNormEq_2 (q : Nat.Primes) (r : ℚ) : elimPadicNorm (some q) r = ((padicNorm q r : ℚ) : ℝ) := rfl
/-- 反证得 padicValRat q r = 0。 -/ theorem padicValRatEqZero (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : elimPadicNorm (some q) r = 1) :
    padicValRat q r = 0 := by
  by_contra hvAux
  have := logBound_490 q hr (fun h => ?_)
  · rw [h1, log_one, abs_zero] at this
    exact absurd this (not_le.mpr (log_pos (by exact_mod_cast q.2.one_lt)))
  · rw [padicNormEq_2, padicNorm.eq_zpow_of_nonzero hr] at h
    have hq : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
    push_cast at h
    exact hvAux (neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').mp h))
/-- 用阶乘定义 logA。 -/ def logA (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ) (w : Option Nat.Primes) : ℝ :=
  w.elim (log (card κ).factorial + Λ) (fun _ => 0) + ∑ l, |log (elimPadicNorm w (x l))|
/-- 估计 elimPadicNorm w A.det 的上界。 -/ theorem detLeElim (hP : NumFieldPlaceCond) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {x : ι → ℚ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hx : ∀ l, x l ≠ 0) (I : κ → ι) (w : Option Nat.Primes) (R : Matrix κ ι ℚ)
    (hR : ∀ a, CoeffCond_6 w 1 x (R a)) (b : Option κ) (A : Matrix κ κ ℚ)
    (smSpan52 : ∀ a j, b ≠ some j → A a j = R a (I j) / x (I j))
    (hEq42 : ∀ a j, b = some j → elimPadicNorm w (A a j) ≤ w.elim (exp Λ) fun _ => 1) :
    elimPadicNorm w A.det ≤ exp (logA κ x Λ w) := by
  have hL0Aux : 0 ≤ ∑ l, |log (elimPadicNorm w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases w with _ | q
  · rw [← hP.1]
    have hdetAux := detLeCard_16 (surjIffVal none) A (fun j => if b = some j then exp Λ else 1)
      (fun j => by split_ifs <;> positivity) fun a j => by
        rw [hP.1]
        split_ifs with h
        · exact hEq42 a j h
        · rw [smSpan52 a j h]
          exact hR a (I j)
    have hprodA : ∏ j, (if b = some j then exp Λ else 1) ≤ exp Λ := by
      rcases b with _ | j0A
      · simp [one_le_exp hΛ]
      · simp [Finset.prod_ite_eq]
    calc surjIffVal none A.det ≤ _ := hdetAux
      _ ≤ (card κ).factorial * exp Λ := mul_le_mul_of_nonneg_left hprodA (by positivity)
      _ = exp (log (card κ).factorial + Λ) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ exp (logA κ x Λ none) := exp_le_exp.mpr (by simp only [logA, Option.elim]; linarith)
  · have := Fact.mk q.2
    have hR' : ∀ a, Arithmetic.One.IdealAbsNormCond q x (R a) := hR
    choose c hc using hR'
    have hq1Aux : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
    by_cases hgood : ∀ l, elimPadicNorm (some q) (x l) = 1
    · have hv0Aux : ∀ l, padicValRat q (x l) = 0 := fun l => padicValRatEqZero q (hx l) (hgood l)
      rw [← hP.1]
      have hdetAux := detLeProd_6 (surjIffVal (some q)) (hP.2.1 q) A (fun _ => 1) (fun _ => zero_le_one)
        fun a j => by
          rw [hP.1]
          by_cases h : b = some j
          · simpa using hEq42 a j h
          · rw [smSpan52 a j h, padicNormEq_2]
            have := padicNormLeOne q ((hc a).2 (I j))
            rw [hv0Aux, Int.cast_zero, mul_zero, sub_zero] at this
            exact_mod_cast this
      calc surjIffVal (some q) A.det ≤ _ := hdetAux
        _ = 1 := Finset.prod_const_one
        _ ≤ exp (logA κ x Λ (some q)) := one_le_exp (by simp only [logA, Option.elim]; linarith)
    · push Not at hgood
      obtain ⟨analyticAtA, hAlgNeZero⟩ := hgood
      set n : κ → ℚ := fun j => if b = some j then 0 else (padicValRat q (x (I j)) : ℚ) with hn
      set Z : Matrix κ κ ℚ := Matrix.of fun a j => A a j - c a * n j with hZImpl
      have hA : A = Z - replicateCol Unit c * -(replicateRow Unit n) := by
        ext a j
        simp [hZImpl, Matrix.mul_apply]
      have hdetAux : A.det = (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z).det := by
        rw [det_fromBlocks_one₁₁, ← hA]
      have hn1 : ∀ j, elimPadicNorm (some q) (n j) ≤ 1 := fun j => by
        by_cases h : b = some j
        · simp [hn, h, valueEqZero_364 hP]
        · simp only [hn, h, ite_false]
          rw [padicNormEq_2]
          exact_mod_cast padicNorm.of_int _
      have hZ1 : ∀ a j, elimPadicNorm (some q) (Z a j) ≤ 1 := fun a j => by
        by_cases h : b = some j
        · have : Z a j = A a j := by simp [hZImpl, hn, h]
          rw [this]
          simpa using hEq42 a j h
        · have : Z a j = R a (I j) / x (I j) - c a * padicValRat q (x (I j)) := by simp [hZImpl, hn, h, smSpan52 a j h]
          rw [this, padicNormEq_2]
          exact_mod_cast padicNormLeOne q ((hc a).2 (I j))
      have hc1 : ∀ a, elimPadicNorm (some q) (c a) ≤ (q : ℕ) := fun a => by
        rw [padicNormEq_2]
        exact_mod_cast padicNormLeQ_3 q (hc a).1
      rw [hdetAux, ← hP.1]
      have hb := detLeProd_6 (surjIffVal (some q)) (hP.2.1 q)
        (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z) (Sum.elim (fun _ => ((q : ℕ) : ℝ)) fun _ => 1)
        (by rintro (_ | _) <;> simp) fun a j => by
          rw [hP.1]
          rcases a with ⟨⟩ | a <;> rcases j with ⟨⟩ | j
          · simpa [padicNormEq_2] using hq1Aux
          · simpa [mapNegEqMapEq hP] using hn1 j
          · simpa using hc1 a
          · simpa using hZ1 a j
      calc _ ≤ _ := hb
        _ = ((q : ℕ) : ℝ) := by simp [Fintype.prod_sum_type]
        _ = exp (log (q : ℕ)) := (exp_log (by linarith)).symm
        _ ≤ exp (logA κ x Λ (some q)) := by
          refine exp_le_exp.mpr ((logBound_490 q (hx analyticAtA) hAlgNeZero).trans ?_)
          simp only [logA, Option.elim, zero_add]
          exact Finset.single_le_sum (f := fun l => |log (elimPadicNorm (some q) (x l))|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ analyticAtA)
/-- 证明所列各项对数高度条件。 -/ theorem supportLeLog_2 (hP : NumFieldPlaceCond) (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ)
    (hx : ∀ l, x l ≠ 0) : (Function.support (logA κ x Λ)).Finite ∧
      ∑ᶠ w, logA κ x Λ w ≤ log (card κ).factorial + Λ + 2 * ∑ l, logHeight₁ (x l) := by
  set f : Option Nat.Primes → ℝ := fun w => w.elim (log (card κ).factorial + Λ) (fun _ => 0) with hf
  have hfsImpl : (Function.support f).Finite := (Set.finite_singleton none).subset fun w hw => by
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hg : ∀ l, (Function.support fun w => |log (elimPadicNorm w (x l))|).Finite := fun l =>
    (hP.2.2 _ (hx l)).1.subset fun w hw => by simpa using hw
  have hgs : (Function.support fun w => ∑ l, |log (elimPadicNorm w (x l))|).Finite :=
    (Set.finite_iUnion hg).subset fun w hw => by
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hL : logA κ x Λ = fun w => f w + ∑ l, |log (elimPadicNorm w (x l))| := rfl
  refine ⟨hL ▸ (hfsImpl.union hgs).subset (Function.support_add _ _), ?_⟩
  rw [hL, finsum_add_distrib hfsImpl hgs, finsum_eq_single f none fun w hw => ?_, finsum_sum_comm _ _ fun l _ => hg l]
  · have : ∀ l, ∑ᶠ w, |log (elimPadicNorm w (x l))| ≤ 2 * logHeight₁ (x l) := fun l => by
      simpa [AbcStatement.ht, Module.finrank_self] using (hP.2.2 _ (hx l)).2.2
    rw [Finset.mul_sum]
    simp only [hf, Option.elim]
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => this l]
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl
/-- 证明 log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2。 -/ theorem logBd38 (n : ℕ) : log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc log (n.factorial : ℝ) ≤ log ((n : ℝ) ^ n) := log_le_log (by positivity) h1
    _ = n * log n := by rw [log_pow]
    _ ≤ n * n := mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 := by ring
/-- 证明条件 MatrixExpCond_3。 -/ theorem evalReflect (hP : NumFieldPlaceCond) : MatrixExpCond_3 := by
  intro ι κ _ _ _ x V θ G Λ hx hΛ hθ hG I hI
  set M := matrixAux_80 x V I with hM
  set y := M⁻¹ *ᵥ θ with hy
  have hMulVecEqZero : M *ᵥ y = θ := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hI), one_mulVec]
  have mulLeAdd : ∀ (C : Matrix κ κ ℚ) a, (C * V) a = C a ᵥ* V := fun C a => by
    ext l
    simp [Matrix.mul_apply, vecMul, dotProduct]
  have hValueNonneg_31 : ∀ C : Matrix κ κ ℚ, C * M = matrixAux_80 x (C * V) I := fun C => by
    ext a j
    simp [hM, matrixAux_80, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
  have hPowEqCoord : ∀ (C : Matrix κ κ ℚ) j, C.det * M.det * y j = ((C * M).updateCol j (C *ᵥ θ)).det := by
    intro C j
    have : C *ᵥ θ = (C * M) *ᵥ y := by rw [← mulVec_mulVec, hMulVecEqZero]
    rw [this, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      Pi.smul_apply, smul_eq_mul, det_mul]
  have hloc : ∀ w (C : Matrix κ κ ℚ), (∀ a, CoeffCond_6 w 1 x ((C * V) a)) → ∀ b : Option κ,
      elimPadicNorm w (C.det * M.det * b.elim 1 y) ≤ exp (logA κ x Λ w) := by
    intro w C hC b
    rcases b with _ | j
    · rw [Option.elim, mul_one, ← det_mul]
      exact detLeElim hP hΛ hx I w (C * V) hC none (C * M) (fun a j _ => by rw [hValueNonneg_31]; rfl)
        fun a j h => absurd h (by simp)
    · rw [Option.elim, hPowEqCoord]
      refine detLeElim hP hΛ hx I w (C * V) hC (some j) _ (fun a j' h => ?_) fun a j' h => ?_
      · rw [updateCol_ne fun e => h (by rw [e]), hValueNonneg_31]
        rfl
      · obtain rfl := Option.some.inj h
        rw [updateCol_self]
        exact hθ w (C a) (mulLeAdd C a ▸ hC a)
  obtain ⟨hFiniteDimensionalEqIntermediate, hLEqLog⟩ := supportLeLog_2 hP κ x Λ hx
  obtain ⟨hPadicNorm_9, hMvPolyEq_28, -⟩ := hP.2.2 _ hI
  have hd := fun w => valuePos_44 hP w hI
  have key : ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧
      ∑ᶠ w, o w = logHeight y - ∑ᶠ w, logA κ x Λ w ∧ ∀ w (C' : Matrix κ Empty ℚ) (C : Matrix κ κ ℚ),
        (∀ a, CoeffCond_6 w 1 x ((C' * matrixEmpty ι + C * V) a)) → elimPadicNorm w C.det ≤ exp (-o w) := by
    by_cases hy0 : y = 0
    · refine ⟨fun w => log (elimPadicNorm w M.det) - logA κ x Λ w, (hPadicNorm_9.union hFiniteDimensionalEqIntermediate).subset (Function.support_sub _ _),
        ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib hPadicNorm_9 hFiniteDimensionalEqIntermediate, hMvPolyEq_28, hy0, logHeight_zero]
      · simp only [matrixEmpty, Matrix.mul_zero, zero_add] at hC
        have h := hloc w C hC none
        simp only [Option.elim, mul_one, mulEq_181 hP] at h
        rw [neg_sub, exp_sub, exp_log (hd w), le_div_iff₀ (hd w)]
        exact h
    · have hs := fun w => valuePos_263 hP w hy0
      have hNeA : Nonempty κ := by
        obtain ⟨j, -⟩ := Function.ne_iff.mp hy0
        exact ⟨j⟩
      have hsfin := supportGtLog_5 hP hy0
      refine ⟨fun w => log (elimPadicNorm w M.det) + log (⨆ j, elimPadicNorm w (y j)) - logA κ x Λ w,
        ((hPadicNorm_9.union hsfin).union hFiniteDimensionalEqIntermediate).subset ((Function.support_sub _ _).trans
          (Set.union_subset_union_left _ (Function.support_add _ _))), ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib ((hPadicNorm_9.union hsfin).subset (Function.support_add _ _)) hFiniteDimensionalEqIntermediate,
          finsum_add_distrib hPadicNorm_9 hsfin, hMvPolyEq_28, zero_add, primesEqLogHeight hP hy0]
      · simp only [matrixEmpty, Matrix.mul_zero, zero_add] at hC
        have hpos := mul_pos (hd w) (hs w)
        rw [neg_sub, ← log_mul (hd w).ne' (hs w).ne', exp_sub, exp_log hpos, le_div_iff₀ hpos, ← mul_assoc,
          Real.mul_iSup_of_nonneg (mul_nonneg (valueNonneg_92 hP w _) (valueNonneg_92 hP w _))]
        refine ciSup_le fun j => ?_
        have := hloc w C hC (some j)
        simpa [Option.elim, mulEq_181 hP] using this
  obtain ⟨o, hSupportEqBy_7, hKey_12, hobAux⟩ := key
  have hlt : ∑ᶠ w, o w < G := lt_of_not_ge fun h => hG ⟨o, hSupportEqBy_7, h, hobAux⟩
  have hfactImpl := logBd38 (card κ)
  linarith
end ArithDepthCond_2
/-- 证明条件 ArithDepthCond_2。 -/ theorem evalReflect_2 : ArithDepthCond_2 := fun hP _ => ArithDepthCond_2.evalReflect hP
end Arithmetic.V.SharpForm
end
end

/- P.M37089 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.CutWt.MatrixLinearIndependentCond_4
open Matrix Arithmetic.V.RationalAbc Arithmetic.V.SharpForm
open Fintype (card)
/-- 要求存在 e 等，使所列约束同时成立。 -/ def AbsValMatrixCond_9 : Prop := ∀ (F ι β : Type) [Field F] [Fintype ι] [Fintype β] [DecidableEq ι]
  [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F), A.rank = card β →
    ∃ (e : β ↪ ι) (Λ : Matrix ι β F), (A.submatrix e id).det ≠ 0 ∧ A = Λ * A.submatrix e id ∧
      ∀ i j, w (Λ i j) ≤ 1
/-- 规定所列各项秩条件。 -/ def MatrixRankCond_2 : Prop := ∀ (F μ β : Type) [Field F] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β], (∀ (A : Matrix (μ ⊕ β) μ F) (B : Matrix (μ ⊕ β) β F), B.rank < card β →
    (fromCols A B).det = 0) ∧
  ∀ (A : Matrix (μ ⊕ β) μ F) (B Λ : Matrix (μ ⊕ β) β F) (e : β ↪ μ ⊕ β)
    (σ : μ ≃ {i // i ∉ Set.range e}), B = Λ * B.submatrix e id →
    ∃ s : F, s ^ 2 = 1 ∧ (fromCols A B).det =
      s * (B.submatrix e id).det * ((A - Λ * A.submatrix e id).submatrix (fun k ↦ (σ k).1) id).det
/-- 规定 CoeffCond_6 的适用条件。 -/ def PrimesCoeffCondCond_2 : Prop := ∀ (ι β : Type) [Fintype β] (w : Option Nat.Primes) (x u : ι → ℚ)
  (v : β → ι → ℚ) (c : β → ℚ), CoeffCond_6 w 1 x u → (∀ j, CoeffCond_6 w 1 x (v j)) →
    (∀ j, elimPadicNorm w (c j) ≤ 1) →
      CoeffCond_6 w 1 x (w.elim ((card β + 1 : ℚ)⁻¹) (fun _ ↦ 1) • (u - ∑ j, c j • v j))
/-- 限制 elimPadicNorm w C.det 的上界。 -/ def MatrixPrimesCond : Prop := ∀ (ι κ μ β : Type) [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ)
  (w : Option Nat.Primes) (b₁ b₂ : ℝ),
  (∀ (C' : Matrix β (κ ⊕ μ) ℚ) (C : Matrix β β ℚ),
    (∀ a, CoeffCond_6 w 1 x ((C' * fromRows V W + C * U) a)) → elimPadicNorm w C.det ≤ b₁) →
  (∀ (C' : Matrix μ κ ℚ) (C : Matrix μ μ ℚ),
    (∀ a, CoeffCond_6 w 1 x ((C' * V + C * W) a)) → elimPadicNorm w C.det ≤ b₂) →
  ∀ (C' : Matrix (μ ⊕ β) κ ℚ) (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ),
    (∀ a, CoeffCond_6 w 1 x ((C' * V + C * fromRows W U) a)) →
      elimPadicNorm w C.det ≤ w.elim ((card β + 1 : ℝ) ^ card μ) (fun _ ↦ 1) * b₁ * b₂
/-- 规定条件 MatrixPrimesCond。 -/ def ArithCutOutInWeightCond : Prop := ModularFormHeights.NumFieldPlaceCond → AbsValMatrixCond_9 → MatrixRankCond_2 → PrimesCoeffCondCond_2 → MatrixPrimesCond
end Arithmetic.V.SharpForm.CutWt.MatrixLinearIndependentCond_4
end
end

/- P.M84125 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix
open Fintype (card)
namespace SubmodCondCond_34
/-- 选取满足所列约束的 e。 -/ theorem submatrixBound_4 {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq β] (f : AbsoluteValue ℚ ℝ)
    (N : Matrix (μ ⊕ β) β ℚ) :
    ∃ e : β → μ ⊕ β, ∀ g : β → μ ⊕ β, f (N.submatrix g id).det ≤ f (N.submatrix e id).det := by
  classical
  have : Nonempty (β → μ ⊕ β) := ⟨Sum.inr⟩
  exact Finite.exists_max fun g : β → μ ⊕ β => f (N.submatrix g id).det
/-- 选取满足所列不等条件的 g。 -/ theorem aevalNeZero_2 {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ) (hC : C.det ≠ 0) :
    ∃ g : β → μ ⊕ β, ((C.submatrix id Sum.inr).submatrix g id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  set N := C.submatrix id Sum.inr
  set R : Matrix β (μ ⊕ β) ℚ := C⁻¹.submatrix Sum.inr id
  have h1 : R * N = 1 := by
    have h := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC)
    ext i j
    have hij := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
    simpa [R, N, Matrix.mul_apply, Matrix.one_apply] using hij
  have mulLeAdd : R * N = fun k => ∑ a, R k a • N a := by
    ext k j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h2 : (R * N).det = 0 := by
    rw [mulLeAdd]
    change Matrix.detRowAlternating.toMultilinearMap (fun k => ∑ a, R k a • N a) = 0
    rw [MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [MultilinearMap.map_smul_univ]
    change (∏ k, R k (g k)) • (N.submatrix g id).det = 0
    rw [hc g, smul_zero]
  rw [h1, Matrix.det_one] at h2
  exact one_ne_zero h2
/-- 以 1 作为左端的上界。 -/ theorem submatrixLeOne_2 {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (f : AbsoluteValue ℚ ℝ) (N : Matrix (μ ⊕ β) β ℚ) (e : β → μ ⊕ β) (hNeA : (N.submatrix e id).det ≠ 0)
    (hmax : ∀ g : β → μ ⊕ β, f (N.submatrix g id).det ≤ f (N.submatrix e id).det) (i : μ ⊕ β) (j : β) :
    f ((N i ᵥ* (N.submatrix e id)⁻¹) j) ≤ 1 := by
  set t := N i ᵥ* (N.submatrix e id)⁻¹
  have ht : t ᵥ* N.submatrix e id = N i := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNeA), Matrix.vecMul_one]
  have hupd : N.submatrix (Function.update e j i) id = (N.submatrix e id).updateRow j (N i) := by
    ext a b
    by_cases hab : a = j
    · subst hab; simp
    · simp [Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hdetAux : (N.submatrix (Function.update e j i) id).det = t j * (N.submatrix e id).det := by
    rw [hupd, ← ht, Matrix.vecMul_eq_sum, Matrix.det_updateRow_sum, smul_eq_mul]
  have hpos : 0 < f (N.submatrix e id).det := f.pos hNeA
  have := hmax (Function.update e j i)
  rw [hdetAux, map_mul] at this
  exact (mul_le_iff_le_one_left hpos).mp this
/-- 选取满足所列约束的 τ。 -/ theorem atTop2 {μ β : Type} [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (e : β → μ ⊕ β) (he : Function.Injective e) : ∃ τ : Equiv.Perm (μ ⊕ β), ∀ j, τ (Sum.inr j) = e j := by
  classical
  have hcard : card {a // a ∉ Set.range e} = card μ := by
    rw [Fintype.card_subtype_compl, Fintype.card_sum, Set.card_range_of_injective he]
    omega
  refine ⟨((Equiv.sumCongr (Fintype.equivOfCardEq hcard).symm (Equiv.ofInjective e he)).trans
    (Equiv.sumComm _ _)).trans (Equiv.sumCompl (· ∈ Set.range e)), fun j => ?_⟩
  simp [Equiv.sumCompl]
/-- 证明条件 B (s⁻¹ • (u - ∑ j, t j • v j))。 -/ theorem matrixVecMulLinearApply {ι β : Type} [Fintype ι] [Fintype β] (f : AbsoluteValue ℚ ℝ) (s : ℚ)
    (hs : ∀ (a : ℚ) (b t : β → ℚ), f a ≤ 1 → (∀ j, f (b j) ≤ 1) → (∀ j, f (t j) ≤ 1) →
      f (s⁻¹ * (a - ∑ j, t j * b j)) ≤ 1)
    (B : (ι → ℚ) → Prop) (M : Matrix ι ι ℚ) (hB : ∀ u, B u ↔ ∀ l, f ((u ᵥ* M) l) ≤ 1)
    (u : ι → ℚ) (v : β → ι → ℚ) (t : β → ℚ) (hu : B u) (hvAux : ∀ j, B (v j)) (ht : ∀ j, f (t j) ≤ 1) :
    B (s⁻¹ • (u - ∑ j, t j • v j)) := by
  rw [hB] at hu ⊢
  intro l
  have h : (s⁻¹ • (u - ∑ j, t j • v j)) ᵥ* M = s⁻¹ • (u ᵥ* M - ∑ j, t j • (v j ᵥ* M)) := by
    simp only [← Matrix.vecMulLinear_apply, map_smul, map_sub, map_sum]
  rw [h]
  simpa [Finset.sum_apply, smul_eq_mul] using hs _ _ _ (hu l) (fun j => (hB _).mp (hvAux j) l) ht
/-- 给出 C * fromRows W U 的等价表达式。 -/ theorem fromRowsEqSubmatrix {m ι μ β : Type} [Fintype μ] [Fintype β] (C : Matrix m (μ ⊕ β) ℚ) (W : Matrix μ ι ℚ)
    (U : Matrix β ι ℚ) : C * fromRows W U = C.submatrix id Sum.inl * W + C.submatrix id Sum.inr * U := by
  ext a l
  simp [Matrix.mul_apply, Fintype.sum_sum_type]
/-- 分类得 f C.det ≤ f s ^ card μ * A₂ * A₁。 -/ theorem valuationBound_19 {ι κ μ β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
    (f : AbsoluteValue ℚ ℝ) (s : ℚ) (hs0 : s ≠ 0)
    (hs : ∀ (a : ℚ) (b t : β → ℚ), f a ≤ 1 → (∀ j, f (b j) ≤ 1) → (∀ j, f (t j) ≤ 1) →
      f (s⁻¹ * (a - ∑ j, t j * b j)) ≤ 1)
    (B : (ι → ℚ) → Prop) (M : Matrix ι ι ℚ) (hB : ∀ u, B u ↔ ∀ l, f ((u ᵥ* M) l) ≤ 1)
    (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (A₁ A₂ : ℝ) (hValueNonneg_60 : 0 ≤ A₁) (hValueNonneg_76 : 0 ≤ A₂)
    (h₁ : ∀ (D' : Matrix β (κ ⊕ μ) ℚ) (D : Matrix β β ℚ), (∀ a, B ((D' * fromRows V W + D * U) a)) →
      f D.det ≤ A₁)
    (h₂ : ∀ (E' : Matrix μ κ ℚ) (E : Matrix μ μ ℚ), (∀ a, B ((E' * V + E * W) a)) → f E.det ≤ A₂)
    (C' : Matrix (μ ⊕ β) κ ℚ) (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ) (hC : ∀ a, B ((C' * V + C * fromRows W U) a)) :
    f C.det ≤ f s ^ card μ * A₂ * A₁ := by
  classical
  by_cases hC0Aux : C.det = 0
  · rw [hC0Aux, map_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (f.nonneg s) _) hValueNonneg_76) hValueNonneg_60
  set N := C.submatrix id Sum.inr with hN
  set genCl := C.submatrix id Sum.inl with hClosureMembership
  obtain ⟨g, hg⟩ := aevalNeZero_2 C hC0Aux
  obtain ⟨e, he⟩ := submatrixBound_4 f N
  have hNe : (N.submatrix e id).det ≠ 0 := by
    intro h0
    apply hg
    have := he g
    rw [h0, map_zero] at this
    exact f.eq_zero.mp (le_antisymm this (f.nonneg _))
  have hinj : Function.Injective e := by
    intro j j' hjj
    by_contra hNeA
    exact hNe (Matrix.det_zero_of_row_eq hNeA (by ext b; simp [hjj]))
  obtain ⟨τ, hτ⟩ := atTop2 e hinj
  set σ : μ → μ ⊕ β := fun k => τ (Sum.inl k) with hσ
  set Ne := N.submatrix e id with hEvalEq_32
  set T : Matrix μ β ℚ := N.submatrix σ id * Ne⁻¹ with hT'
  have hT : T * Ne = N.submatrix σ id := by
    rw [hT', Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNe), Matrix.mul_one]
  set A := genCl.submatrix σ id - T * genCl.submatrix e id with hA
  have hdetAux : f C.det = f A.det * f Ne.det := by
    have hY : C.submatrix τ id = fromBlocks (genCl.submatrix σ id) (N.submatrix σ id) (genCl.submatrix e id) Ne := by
      ext (k | j) (k' | j') <;> simp [hσ, hτ, hClosureMembership, hN, hEvalEq_32]
    have hLogBound_48 : fromBlocks (1 : Matrix μ μ ℚ) (-T) 0 (1 : Matrix β β ℚ) * C.submatrix τ id =
        fromBlocks A 0 (genCl.submatrix e id) Ne := by
      rw [hY, Matrix.fromBlocks_multiply]
      simp [hA, hT, sub_eq_add_neg]
    have h := congrArg Matrix.det hLogBound_48
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_permute,
      Matrix.det_one, Matrix.det_one, one_mul, one_mul] at h
    have hsg : f ((Equiv.Perm.sign τ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h' | h' <;> simp [h']
    rw [← map_mul, ← h, map_mul, hsg, one_mul]
  set R := C' * V + C * fromRows W U with hR'
  have hR : R = C' * V + genCl * W + N * U := by rw [hR', fromRowsEqSubmatrix, add_assoc]
  have arithmeticCond_166 : ∀ {ρ : Type} (p : ρ → μ ⊕ β), R.submatrix p id =
      C'.submatrix p id * V + genCl.submatrix p id * W + N.submatrix p id * U := by
    intro ρ p
    rw [hR]
    ext a l
    simp [Matrix.mul_apply]
  have hA₁ : f Ne.det ≤ A₁ := by
    refine h₁ (fromCols (C'.submatrix e id) (genCl.submatrix e id)) Ne fun a => ?_
    have : fromCols (C'.submatrix e id) (genCl.submatrix e id) * fromRows V W + Ne * U = R.submatrix e id := by
      rw [Matrix.fromCols_mul_fromRows, arithmeticCond_166, hEvalEq_32]
    rw [this]
    exact hC (e a)
  have hA₂ : f A.det ≤ f s ^ card μ * A₂ := by
    have hE : (s⁻¹ • (C'.submatrix σ id - T * C'.submatrix e id)) * V + (s⁻¹ • A) * W =
        s⁻¹ • (R.submatrix σ id - T * R.submatrix e id) := by
      rw [arithmeticCond_166, arithmeticCond_166, ← hT]
      simp only [hA, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc, smul_sub, smul_add]
      abel
    have hball := h₂ _ _ fun k => by
      rw [hE]
      have hk : (s⁻¹ • (R.submatrix σ id - T * R.submatrix e id)) k =
          s⁻¹ • (R (σ k) - ∑ j, T k j • R (e j)) := by
        ext l
        simp [Matrix.mul_apply, Finset.sum_apply]
      rw [hk]
      refine matrixVecMulLinearApply f s hs B M hB _ _ _ (hC _) (fun j => hC _) fun j => ?_
      exact submatrixLeOne_2 f N e hNe he (σ k) j
    rw [Matrix.det_smul, map_mul, map_pow, map_inv₀] at hball
    have hfsImpl : 0 < f s := f.pos hs0
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos hfsImpl _)] at hball
    exact hball
  rw [hdetAux]
  calc f A.det * f Ne.det ≤ (f s ^ card μ * A₂) * A₁ :=
        mul_le_mul hA₂ hA₁ (f.nonneg _) (mul_nonneg (pow_nonneg (f.nonneg s) _) hValueNonneg_76)
    _ = f s ^ card μ * A₂ * A₁ := rfl
/-- 用基数定义 evalIff。 -/ def evalIff (β : Type) [Fintype β] (w : Option Nat.Primes) : ℚ := w.elim ((card β : ℚ) + 1) fun _ => 1
/-- 用对数定义 logA。 -/ def logA (μ β : Type) [Fintype μ] [Fintype β] (w : Option Nat.Primes) : ℝ :=
  w.elim ((card μ : ℝ) * Real.log ((card β : ℝ) + 1)) fun _ => 0
/-- 证明 evalIff β w 非零。 -/ theorem denNeZero_4 (β : Type) [Fintype β] (w : Option Nat.Primes) : evalIff β w ≠ 0 := by
  cases w with
  | none => simp only [evalIff, Option.elim]; positivity
  | some q => simp [evalIff]
/-- 化简左端为 Real.exp (logA μ β w)。 -/ theorem evalIffEqExp (hP : RationalAbc.ModularFormHeights.NumFieldPlaceCond) (μ β : Type) [Fintype μ] [Fintype β] (w : Option Nat.Primes) :
    RationalAbc.ModularFormHeights.surjIffVal w (evalIff β w) ^ card μ = Real.exp (logA μ β w) := by
  rw [hP.1]
  cases w with
  | none =>
    have h : (0 : ℝ) < (card β : ℝ) + 1 := by positivity
    simp only [evalIff, logA, RationalAbc.elimPadicNorm, Option.elim]
    rw [Real.exp_nat_mul, Real.exp_log h]
    push_cast
    rw [abs_of_pos h]
  | some q => simp [evalIff, logA, RationalAbc.elimPadicNorm]
/-- 证明 f (∑ j, b j) ≤ 1。 -/ theorem sumLeOne {β : Type} [Fintype β] (f : AbsoluteValue ℚ ℝ) (hf : IsNonarchimedean f) (b : β → ℚ)
    (hb : ∀ j, f (b j) ≤ 1) : f (∑ j, b j) ≤ 1 :=
  Finset.sum_induction b (fun y => f y ≤ 1) (fun y z hy hz => (hf y z).trans (max_le hy hz))
    (by simp) fun j _ => hb j
/-- 以 1 作为左端的上界。 -/ theorem evalIffLeOne (hP : RationalAbc.ModularFormHeights.NumFieldPlaceCond) (β : Type) [Fintype β] (w : Option Nat.Primes) (a : ℚ) (b t : β → ℚ)
    (ha : RationalAbc.ModularFormHeights.surjIffVal w a ≤ 1) (hb : ∀ j, RationalAbc.ModularFormHeights.surjIffVal w (b j) ≤ 1) (ht : ∀ j, RationalAbc.ModularFormHeights.surjIffVal w (t j) ≤ 1) :
    RationalAbc.ModularFormHeights.surjIffVal w ((evalIff β w)⁻¹ * (a - ∑ j, t j * b j)) ≤ 1 := by
  have htbAux : ∀ j, RationalAbc.ModularFormHeights.surjIffVal w (t j * b j) ≤ 1 := fun j => by
    rw [map_mul]
    calc RationalAbc.ModularFormHeights.surjIffVal w (t j) * RationalAbc.ModularFormHeights.surjIffVal w (b j) ≤ 1 * 1 :=
          mul_le_mul (ht j) (hb j) ((RationalAbc.ModularFormHeights.surjIffVal w).nonneg _) zero_le_one
      _ = 1 := one_mul 1
  cases w with
  | none =>
    set f := RationalAbc.ModularFormHeights.surjIffVal none
    have hs : f (evalIff β none) = (card β : ℝ) + 1 := by
      rw [hP.1]
      simp only [evalIff, RationalAbc.elimPadicNorm, Option.elim]
      push_cast
      exact abs_of_pos (by positivity)
    have hsum : f (∑ j, t j * b j) ≤ card β :=
      (f.sum_le _ _).trans ((Finset.sum_le_sum fun j _ => htbAux j).trans (by simp))
    have hab : f (a - ∑ j, t j * b j) ≤ (card β : ℝ) + 1 := by
      rw [sub_eq_add_neg]
      refine (f.add_le _ _).trans ?_
      rw [f.map_neg]
      linarith
    rw [map_mul, map_inv₀, hs, inv_mul_le_iff₀ (by positivity)]
    linarith
  | some q =>
    have hf := hP.2.1 q
    simp only [evalIff, Option.elim, inv_one, one_mul]
    rw [sub_eq_add_neg]
    refine (hf _ _).trans (max_le ha ?_)
    rw [(RationalAbc.ModularFormHeights.surjIffVal (some q)).map_neg]
    exact sumLeOne _ hf _ htbAux
end SubmodCondCond_34
open SubmodCondCond_34 in
/-- 证明条件 SubmodCondCond_34。 -/ theorem hGHo : SubmodCondCond_34 := by
  intro hP hB ι κ μ β _ _ _ _ _ _ x V W U G G' hx _ hG hG'
  classical
  obtain ⟨o, ho, hMapRingHomEq, h₁⟩ := hG
  obtain ⟨o', ho', hHoHG, h₂⟩ := hG'
  obtain ⟨⟨M, -, hM⟩, -⟩ := hB ι x hx
  have hPowLeJ_5 : (Function.support (logA μ β)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    cases w with
    | none => rfl
    | some q => exact absurd rfl hw
  have hIsOpenEq : (Function.support fun w => o w + o' w).Finite :=
    (ho.union ho').subset (Function.support_add _ _)
  refine ⟨fun w => o w + o' w - logA μ β w, (hIsOpenEq.union hPowLeJ_5).subset (Function.support_sub _ _), ?_, ?_⟩
  · rw [finsum_sub_distrib hIsOpenEq hPowLeJ_5, finsum_add_distrib ho ho',
      finsum_eq_single (logA μ β) none fun w hw => by cases w with | none => exact absurd rfl hw | some q => rfl]
    have diffExp : Real.log ((card β : ℝ) + 1) ≤ card β := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (card β : ℝ) + 1 by positivity)
      linarith
    have hμ : (card μ : ℝ) * Real.log ((card β : ℝ) + 1) ≤ card μ * card β :=
      mul_le_mul_of_nonneg_left diffExp (Nat.cast_nonneg _)
    simp only [logA, Option.elim]
    push_cast
    have h0 : (0 : ℝ) ≤ card κ := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ card μ := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ card β := Nat.cast_nonneg _
    nlinarith
  · intro w C' C hC
    have key := valuationBound_19 (RationalAbc.ModularFormHeights.surjIffVal w) (evalIff β w) (denNeZero_4 β w) (evalIffLeOne hP β w) (CoeffCond_6 w 1 x) (M w)
      (fun u => by rw [(hM w).2 u]; simp only [hP.1]) V W U (Real.exp (-o w)) (Real.exp (-o' w))
      (Real.exp_pos _).le (Real.exp_pos _).le (fun D' D h => (hP.1 w _).le.trans (h₁ w D' D h))
      (fun E' E h => (hP.1 w _).le.trans (h₂ w E' E h)) C' C hC
    rw [evalIffEqExp hP, hP.1] at key
    refine key.trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
end Arithmetic.V.SharpForm
end
end

/- P.M48273 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.CutWt.MatrixLinearIndependentCond_4
open Matrix Module
namespace AbsValMatrixCond_9
variable {F ι β : Type} [Field F]
/-- 选取 f 使 (A.submatrix f id).det ≠ 0。 -/ theorem submatrixNeZero [Fintype ι] [Fintype β] [DecidableEq β] (A : Matrix ι β F)
    (hA : A.rank = Fintype.card β) : ∃ f : β → ι, (A.submatrix f id).det ≠ 0 := by
  have htop : Submodule.span F (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_row, hA, Module.finrank_fintype_fun_eq_card])
  obtain ⟨κ, a, -, hspanA, hli⟩ := exists_linearIndependent' F A.row
  let b : Basis κ F (β → F) := Basis.mk hli (hspanA.trans htop).ge
  let e : κ ≃ β := b.indexEquiv (Pi.basisFun F β)
  refine ⟨a ∘ e.symm, ?_⟩
  have linearIndependentAux_54 : LinearIndependent F fun i => (A.submatrix (a ∘ e.symm) id) i :=
    hli.comp e.symm e.symm.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp linearIndependentAux_54)).ne_zero
/-- 证明 f 单射。 -/ theorem injectiveAux_16 [Fintype β] [DecidableEq β] (A : Matrix ι β F) (f : β → ι)
    (hf : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro j k hjk
  by_contra hNeA
  exact hf (det_zero_of_row_eq hNeA (by ext l; simp [hjk]))
/-- 给出 (A * M⁻¹) i j 的等价表达式。 -/ theorem mulEqUpdateRow [Fintype β] [DecidableEq β] (A : Matrix ι β F) (M : Matrix β β F) (i : ι) (j : β) :
    (A * M⁻¹) i j = (M.updateRow j (A i)).det / M.det := by
  have h1 : (A * M.adjugate) i j = (M.updateRow j (A i)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1, div_eq_inv_mul]
/-- 证明 w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1。 -/ theorem submatrixLeOne_3 [Fintype β] [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F) (f : β → ι)
    (hmax : ∀ g : β → ι, w (A.submatrix g id).det ≤ w (A.submatrix f id).det)
    (hNeA : (A.submatrix f id).det ≠ 0) (i : ι) (j : β) : w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1 := by
  have hupAux : (A.submatrix f id).updateRow j (A i) = A.submatrix (Function.update f j i) id := by
    ext k l
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [mulEqUpdateRow, map_div₀, hupAux, div_le_one (w.pos hNeA)]
  exact hmax _
end AbsValMatrixCond_9
open AbsValMatrixCond_9 in
/-- 证明条件 AbsValMatrixCond_9。 -/ theorem existsMaxSubmatrix_2 : AbsValMatrixCond_9 := by
  intro F ι β _ _ _ _ _ w A hA
  obtain ⟨f₀, hf₀⟩ := submatrixNeZero A hA
  have : Nonempty (β → ι) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : β → ι => w (A.submatrix f id).det
  have hNeA : (A.submatrix f id).det ≠ 0 := w.pos_iff.mp ((w.pos hf₀).trans_le (hf f₀))
  refine ⟨⟨f, injectiveAux_16 A f hNeA⟩, A * (A.submatrix f id)⁻¹, hNeA, ?_,
    submatrixLeOne_3 w A f hf hNeA⟩
  change A = A * (A.submatrix f id)⁻¹ * A.submatrix f id
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNeA), Matrix.mul_one]
end Arithmetic.V.SharpForm.CutWt.MatrixLinearIndependentCond_4
end
end

/- P.M78175 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.One Arithmetic.V.RationalAbc
namespace PrimesMatrixCond_2
section Norms
variable {q : ℕ} [Fact q.Prime]
/-- 证明两组条件等价。 -/ theorem padicValRatIffPadicNorm (r : ℚ) : 0 ≤ padicValRat q r ↔ padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    have hq : (1 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
    rw [zpow_le_one_iff_right₀ hq]
    omega
/-- 证明 padicNorm q (a + b) ≤ 1。 -/ theorem padicNormLeOne_3 {a b : ℚ} (ha : padicNorm q a ≤ 1) (hb : padicNorm q b ≤ 1) :
    padicNorm q (a + b) ≤ 1 :=
  padicNorm.nonarchimedean.trans (max_le ha hb)
/-- 证明 padicNorm q (a - b) ≤ 1。 -/ theorem padicNormLeOne_13 {a b : ℚ} (ha : padicNorm q a ≤ 1) (hb : padicNorm q b ≤ 1) :
    padicNorm q (a - b) ≤ 1 :=
  padicNorm.sub.trans (max_le ha hb)
/-- 证明 padicNorm q (a * b) ≤ 1。 -/ theorem padicNormLeOne_4 {a b : ℚ} (ha : padicNorm q a ≤ 1) (hb : padicNorm q b ≤ 1) :
    padicNorm q (a * b) ≤ 1 := by
  rw [padicNorm.mul]
  nlinarith [padicNorm.nonneg (p := q) a, padicNorm.nonneg (p := q) b]
/-- 证明两组条件等价。 -/ theorem padicNormIff_4 {ι : Type} (x u : ι → ℚ) : IdealAbsNormCond q x u ↔ ∃ c : ℚ, padicNorm q (q * c) ≤ 1 ∧
    ∀ l, padicNorm q (u l / x l - c * padicValRat q (x l)) ≤ 1 := by
  simp only [IdealAbsNormCond, padicValRatIffPadicNorm]
/-- 证明 padicNorm q c ≤ q。 -/ theorem padicNormLeQ {c : ℚ} (hc : padicNorm q (q * c) ≤ 1) : padicNorm q c ≤ q := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at hc
  have hq : (0 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at hc
/-- 证明两组条件等价。 -/ theorem iffPadicNorm (r : ℚ) : (r : ℝ) ≤ 1 ↔ r ≤ 1 :=
  ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
end Norms
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 用矩阵定义 matrixAux_703。 -/ def matrixAux_703 (x : ι → ℚ) (s : ℚ) (a : ι → ℚ) (k : ι) : Matrix ι ι ℚ :=
  Matrix.of fun j l => if l = k then (if j = k then s / x k else 0)
    else (if j = l then 1 / x l else 0) - (if j = k then a l / x k else 0)
/-- 证明关于矩阵的条件。 -/ theorem matrixEqMul_81 (x : ι → ℚ) (s : ℚ) (a : ι → ℚ) (k : ι) (u : ι → ℚ) (l : ι) :
    (u ᵥ* matrixAux_703 x s a k) l = if l = k then s * (u k / x k) else u l / x l - a l * (u k / x k) := by
  simp only [vecMul, dotProduct, matrixAux_703, of_apply]
  split_ifs with h
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
/-- 证明 (matrixAux_703 x s a k).det 非零。 -/ theorem matrixNeZero_74 {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) {s : ℚ} (hs : s ≠ 0) (a : ι → ℚ) (k : ι) :
    (matrixAux_703 x s a k).det ≠ 0 := by
  intro h
  obtain ⟨u, hu, h0⟩ := exists_vecMul_eq_zero_iff.mpr h
  have hk : u k = 0 := by
    have := congrFun h0 k
    rw [matrixEqMul_81] at this
    simp only [↓reduceIte] at this
    simpa [hs, hx k] using this
  refine hu (funext fun l => ?_)
  have := congrFun h0 l
  rw [matrixEqMul_81] at this
  split_ifs at this with hl
  · rw [hl, hk]; rfl
  · simpa [hk, hx l] using this
/-- 按构造子分别给出 primesMatrix_7 的值。 -/ def primesMatrix_7 (x : ι → ℚ) : Option Nat.Primes → Matrix ι ι ℚ
  | none => diagonal fun l => 1 / x l
  | some q => if h : ∃ k, ¬ ((q : ℕ) : ℤ) ∣ padicValRat q (x k) then
      matrixAux_703 x q (fun l => (padicValRat q (x l) : ℚ) / padicValRat q (x h.choose)) h.choose
    else diagonal fun l => 1 / x l
/-- 证明 (primesMatrix_7 x w).det 非零。 -/ theorem primesMatrixNeZero {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) (w : Option Nat.Primes) : (primesMatrix_7 x w).det ≠ 0 := by
  have hd : (diagonal fun l => 1 / x l).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => one_div_ne_zero (hx l)
  cases w with
  | none => exact hd
  | some q =>
    simp only [primesMatrix_7]
    split_ifs
    · exact matrixNeZero_74 hx (by exact_mod_cast q.2.ne_zero) _ _
    · exact hd
/-- 证明左端属于 (r.num.natAbs * r.den).primeFactors。 -/ theorem numMembership {r : ℚ} (hr : r ≠ 0) {q : Nat.Primes} (h : padicValRat q r ≠ 0) :
    (q : ℕ) ∈ (r.num.natAbs * r.den).primeFactors := by
  have hn : r.num.natAbs ≠ 0 := by simpa using hr
  rw [Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hn r.den_ne_zero)]
  refine ⟨q.2, ?_⟩
  by_contra hq
  apply h
  have h1 : ¬ (q : ℕ) ∣ r.num.natAbs := fun h' => hq (h'.mul_right _)
  have h2 : ¬ (q : ℕ) ∣ r.den := fun h' => hq (h'.mul_left _)
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd]),
    padicValNat.eq_zero_of_not_dvd h2]
  rfl
/-- 证明集合的有限性。 -/ theorem rangePrimesMatrix {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) : (Set.range (primesMatrix_7 x)).Finite := by
  set S : Set Nat.Primes := {q | ∃ k, padicValRat q (x k) ≠ 0}
  have hS : S.Finite := by
    simp only [S, Set.ofPred_exists]
    refine Set.finite_iUnion fun k => ?_
    refine ((Finset.finite_toSet ((x k).num.natAbs * (x k).den).primeFactors).preimage
      Subtype.coe_injective.injOn).subset fun q hq => ?_
    exact numMembership (hx k) hq
  refine ((hS.image fun q => primesMatrix_7 x (some q)).insert (diagonal fun l => 1 / x l)).subset ?_
  rintro _ ⟨w, rfl⟩
  cases w with
  | none => exact Set.mem_insert _ _
  | some q =>
    by_cases hq : q ∈ S
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
    · refine Set.mem_insert_iff.mpr (Or.inl ?_)
      simp only [S, Set.mem_ofPred_eq, not_exists, not_not] at hq
      simp [primesMatrix_7, hq]
/-- 证明两组条件等价。 -/ theorem padicNormIff_2 (x : ι → ℚ) (q : Nat.Primes) (u : ι → ℚ) :
    IdealAbsNormCond q x u ↔ ∀ l, padicNorm q ((u ᵥ* primesMatrix_7 x (some q)) l) ≤ 1 := by
  have := Fact.mk q.2
  rw [padicNormIff_4]
  simp only [primesMatrix_7]
  split_ifs with h
  · set k := h.choose
    have hk : padicNorm q (padicValRat q (x k) : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr h.choose_spec
    have hk0Aux : (padicValRat q (x k) : ℚ) ≠ 0 := fun h0 => by simp [h0] at hk
    have hpq : padicNorm q (q : ℚ) ≤ 1 := by
      rw [padicNorm.padicNorm_p_of_prime]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast q.2.one_lt.le)
    have infPlace41 (l : ι) : padicNorm q ((padicValRat q (x l) : ℚ) / padicValRat q (x k)) ≤ 1 := by
      rw [padicNorm.div, hk, div_one]
      exact padicNorm.of_int _
    simp_rw [matrixEqMul_81]
    constructor
    · rintro ⟨c, hc, hl⟩ l
      split_ifs with hlk
      · have e : (q : ℚ) * (u k / x k) = q * (u k / x k - c * padicValRat q (x k)) +
            q * c * padicValRat q (x k) := by ring
        rw [e]
        exact padicNormLeOne_3 (padicNormLeOne_4 hpq (hl k)) (padicNormLeOne_4 hc (padicNorm.of_int _))
      · have e : u l / x l - (padicValRat q (x l) : ℚ) / padicValRat q (x k) * (u k / x k) =
            (u l / x l - c * padicValRat q (x l)) -
              (padicValRat q (x l) : ℚ) / padicValRat q (x k) * (u k / x k - c * padicValRat q (x k)) := by
          field_simp
          ring
        rw [e]
        exact padicNormLeOne_13 (hl l) (padicNormLeOne_4 (infPlace41 l) (hl k))
    · intro H
      refine ⟨u k / x k / padicValRat q (x k), ?_, fun l => ?_⟩
      · have := H k
        simp only [↓reduceIte] at this
        rw [← mul_div_assoc, padicNorm.div, hk, div_one]
        exact this
      · by_cases hlk : l = k
        · rw [hlk, div_mul_cancel₀ _ hk0Aux, sub_self]
          simp
        · have := H l
          simp only [hlk, ↓reduceIte] at this
          rwa [show u k / x k / padicValRat q (x k) * padicValRat q (x l) =
            (padicValRat q (x l) : ℚ) / padicValRat q (x k) * (u k / x k) by ring]
  · simp only [not_exists, not_not] at h
    simp_rw [vecMul_diagonal, mul_one_div]
    constructor
    · rintro ⟨c, hc, hl⟩ l
      obtain ⟨m, hm⟩ := h l
      have e : u l / x l = (u l / x l - c * padicValRat q (x l)) + q * c * m := by
        rw [hm]
        push_cast
        ring
      rw [e]
      exact padicNormLeOne_3 (hl l) (padicNormLeOne_4 hc (padicNorm.of_int _))
    · intro H
      exact ⟨0, by simp, fun l => by simpa using H l⟩
omit [Fintype ι] [DecidableEq ι] in
/-- 证明所列各项商条件。 -/ theorem padicNormBound_3 {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) (q : Nat.Primes) {u : ι → ℚ} (hu : IdealAbsNormCond q x u)
    (l : ι) : (padicNorm q (x l) ≤ 1 → padicNorm q (u l) ≤ 1) ∧ padicNorm q (u l / x l) ≤ q := by
  have := Fact.mk q.2
  obtain ⟨c, hc, hl⟩ := (padicNormIff_4 x u).mp hu
  have hq1Aux : (1 : ℚ) ≤ q := by exact_mod_cast q.2.one_lt.le
  refine ⟨fun hxl => ?_, ?_⟩
  · have hq0Aux : (q : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    have e : u l = (u l / x l - c     * padicValRat q (x l)) * x l +
        q * c * padicValRat q (x l)   * (x l / q) := by
      field_simp [hx l]
      ring
    rw [e]
    refine padicNormLeOne_3 (padicNormLeOne_4           (hl l) hxl) ?_
    by_cases hvAux : padicValRat q (x l) = 0
    · simp [hvAux]
    · refine padicNormLeOne_4 (padicNormLeOne_4         hc (padicNorm.of_int _)) ?_
      have h0 := (padicValRatIffPadicNorm             (x l)).mpr hxl
      rw [← padicValRatIffPadicNorm,                  padicValRat.div (hx l) hq0Aux, padicValRat.self q.2.one_lt]
      omega
  · have e : u l / x l = (u l / x l - c * padicValRat q (x l)) + c * padicValRat q (x l) := by ring
    rw [e]
    refine padicNorm.nonarchimedean.trans (max_le ((hl l).trans hq1Aux) ?_)
    rw [padicNorm.mul]
    calc padicNorm q c * padicNorm q (padicValRat q (x l) : ℚ) ≤ q * 1 :=
          mul_le_mul (padicNormLeQ hc) (padicNorm.of_int _) (padicNorm.nonneg _) (by                 positivity)
      _ = q := mul_one _
end PrimesMatrixCond_2
open PrimesMatrixCond_2 in
/-- 证明条件 PrimesMatrixCond_2。 -/ theorem vecMulDiagonalMulOneDiv : PrimesMatrixCond_2 := by
  intro ι _ _ x hx
  refine ⟨⟨primesMatrix_7 x, rangePrimesMatrix hx, fun w => ⟨primesMatrixNeZero hx w, fun u => ?_⟩⟩,
    fun w ε u => ⟨fun hu l => ?_, fun h => ?_⟩⟩
  · cases w with
    | none =>
      show (∀ l, elimPadicNorm none (u l / x l) ≤ 1) ↔ _
      simp only [primesMatrix_7, vecMul_diagonal, mul_one_div]
    | some q =>
      show IdealAbsNormCond q x u ↔ _
      rw [padicNormIff_2 x]
      simp only [elimPadicNorm, Option.elim, iffPadicNorm]
  · cases w with
    | none =>
      have hl : elimPadicNorm none (u l / x l) ≤ ε := hu l
      refine ⟨fun hxl => ?_, hl⟩
      simp only [elimPadicNorm, Option.elim] at hl hxl ⊢
      have e : (u l : ℝ) = ((u l / x l : ℚ) : ℝ) * x l := by
        push_cast
        field_simp [hx l]
      rw [e, abs_mul]
      calc |((u l / x l : ℚ) : ℝ)| * |(x l : ℝ)| ≤ ε * 1 :=
            mul_le_mul hl hxl (abs_nonneg _) ((abs_nonneg _).trans hl)
        _ = ε := mul_one ε
    | some q =>
      obtain ⟨h1, h2⟩ := padicNormBound_3 hx q hu l
      simp only [elimPadicNorm, Option.elim, iffPadicNorm]
      exact ⟨h1, by exact_mod_cast h2⟩
  · cases w with
    | none => exact h
    | some q =>
      show IdealAbsNormCond q x u
      have := Fact.mk q.2
      refine (padicNormIff_4 x u).mpr ⟨0, by simp, fun l => ?_⟩
      have := h l
      simp only [elimPadicNorm, Option.elim, iffPadicNorm] at this
      simpa using this
end Arithmetic.V.SharpForm
end
end

/- P.M34742 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.RationalAbc
open Fintype (card)
namespace LiftBoundCondCond
variable {ι κ : Type} [Fintype κ] [DecidableEq κ]
/-- 给出 (c ᵥ* matrixAux_80 x V I) b 的等价表达式。 -/ theorem matrixEq_1128 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* matrixAux_80 x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [matrixAux_80, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]
/-- 给出 (c ᵥ* V) l / x l 的等价表达式。 -/ theorem lamGtEncodeBound (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (matrixAux_80 x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* matrixAux_80 x V I) b * (((matrixAux_80 x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* matrixAux_80 x V I) ᵥ* ((matrixAux_80 x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]
/-- 给出 c ⬝ᵥ θ 的等价表达式。 -/ theorem sumEq_183 (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]
/-- 给出 (Lᵀ * e) a b 的等价表达式。 -/ theorem mulEq_874 (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [Matrix.mul_apply, vecMul, dotProduct, mul_comm]
/-- 给出 (eᵀ * V) b 的等价表达式。 -/ theorem mulEq_1569 (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [Matrix.mul_apply, vecMul, dotProduct]
/-- 证明 padicNorm q (∑ b, y b * z b) ≤ 1。 -/ theorem padicNormLeOne_6 (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)
/-- 估计 |((∑ b, y b * z b : ℚ) : ℝ)| 的上界。 -/ theorem cardAbsSumLeSumAbs (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]
/-- 给出 elimPadicNorm (some q) z 的等价表达式。 -/ theorem padicNormEq_2 (q : Nat.Primes) (z : ℚ) : elimPadicNorm (some q) z = (padicNorm q z : ℝ) := rfl
/-- 证明两组条件等价。 -/ theorem padicNormIff_3 (q : Nat.Primes) (z : ℚ) : elimPadicNorm (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [padicNormEq_2, ← Rat.cast_one, Rat.cast_le]
/-- 由定义得 elimPadicNorm none z = |(z : ℝ)|。 -/ theorem padicNormEq (z : ℚ) : elimPadicNorm none z = |(z : ℝ)| := rfl
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentRow_6 {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [Matrix.mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)
/-- 证明 (card κ : ℝ) ≤ 2 ^ card κ。 -/ theorem cardBound_274 : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le
end LiftBoundCondCond
open LiftBoundCondCond in
/-- 证明条件 LiftBoundCondCond。 -/ theorem shortPrimes : LiftBoundCondCond := by
  intro maximalEqLog short shortAux_8 powMemO ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, hByEq_104, hM⟩, -⟩ := shortAux_8 ι x hx
  have hplAux : ∀ w (z : ℚ), ModularFormHeights.surjIffVal w z = elimPadicNorm w z := maximalEqLog.1
  choose I hI hIntegrableGt_2 using fun q : Nat.Primes => powMemO ℚ ι κ (ModularFormHeights.surjIffVal (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (linearIndependentRow_6 hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, hPadicNorm_8⟩ := powMemO ℚ ι κ (ModularFormHeights.surjIffVal none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => matrixAux_80 (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := matrixAux_80 x V I₀ with hnGe
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), CoeffCond_6 (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [padicNormIff_3, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, matrixEq_1128, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), lamGtEncodeBound _ _ _ (hI q)]
      refine padicNormLeOne_6 q _ _ h fun b => ?_
      have := hIntegrableGt_2 q b l
      rwa [hplAux, padicNormIff_3] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((hByEq_104.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (matrixAux_80 (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, hValuePos_26, torsionPoints_35, hToNNRealEqNNReal⟩ | ⟨e, he0, heq, torsionPoints_2⟩
  · left
    refine ⟨θ, hValuePos_26, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [sumEq_183 L₀ hI₀, padicNormEq]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [hnGe, matrixEq_1128]
        exact hc (I₀ b)
      refine (cardAbsSumLeSumAbs _ _ zero_le_one hc' hToNNRealEqNNReal).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right cardBound_274 hε'.le
        _ = ε := by field_simp
    · show elimPadicNorm (some q) (c ⬝ᵥ θ) ≤ 1
      rw [sumEq_183 (L q) (hI q), padicNormIff_3]
      exact padicNormLeOne_6 q _ _ ((hball q c).1 hc) (torsionPoints_35 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [mulEq_1569]
    rcases w with _ | q
    · intro l
      rw [padicNormEq, lamGtEncodeBound x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← mulEq_874]; exact torsionPoints_2 k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := hPadicNorm_8 k l
        rwa [hplAux, padicNormEq] at this
      refine (cardAbsSumLeSumAbs _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact cardBound_274
        _ = 12 ^ card κ / ε := by rw [h12]
    · show CoeffCond_6 (some q) 1 x _
      rw [hball]
      intro k
      rw [← mulEq_874]
      exact heq q k b
end Arithmetic.V.SharpForm
end
end

/- P.M88243 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.RationalAbc
open Fintype (card)
namespace SubmodCondCond_37
/-- 用阶乘定义 elimFactorial。 -/ def elimFactorial (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1
/-- 证明 elimFactorial n w 为正。 -/ theorem elimFactorialPos (n : ℕ) (w : Option Nat.Primes) : 0 < elimFactorial n w := by
  cases w <;> simp [elimFactorial, Nat.factorial_pos]
/-- 证明 Real.log (elimFactorial n (some q)) = 0。 -/ theorem logEqZero_15 (n : ℕ) (q : Nat.Primes) : Real.log (elimFactorial n (some q)) = 0 := by
  simp [elimFactorial]
/-- 证明 A M.det ≤ X ^ card β。 -/ theorem detLeCard_20 {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
    (hA : IsNonarchimedean A) {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, A (M i j) ≤ X) :
    A M.det ≤ X ^ card β := by
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := hA.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm β => Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  rw [A.map_units_int_smul, A.map_prod]
  calc ∏ i, A (M (σ i) i) ≤ ∏ _i : β, X := by
        gcongr with i
        exact hX _ _
    _ = X ^ card β := by simp
/-- 估计 elimPadicNorm w M.det 的上界。 -/ theorem detLeElimFactorial (hP : ModularFormHeights.NumFieldPlaceCond) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, elimPadicNorm w (M i j) ≤ X) :
    elimPadicNorm w M.det ≤ elimFactorial (card β) w * X ^ card β := by
  have hX' : ∀ i j, ModularFormHeights.surjIffVal w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [elimFactorial, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [elimFactorial] using detLeCard_20 (hP.2.1 q) hX'
/-- 给出 (C' * V + C * U) a 的等价表达式。 -/ theorem addEq_713 {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
/-- 给出 (C * B * Cᵀ) a a' 的等价表达式。 -/ theorem mulEq_897 {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
/-- 估计行列式的上界。 -/ theorem detLeElimFactorial_2 (hP : ModularFormHeights.NumFieldPlaceCond) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', CoeffCond_6 w 1 x (c ᵥ* V + y ᵥ* U) → CoeffCond_6 w 1 x (c' ᵥ* V + y' ᵥ* U) →
      elimPadicNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, CoeffCond_6 w 1 x ((C' * V + C * U) a)) :
    elimPadicNorm w C.det ^ 2 * elimPadicNorm w B.det ≤ elimFactorial (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', elimPadicNorm w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [mulEq_897]
    exact hs _ _ _ _ (addEq_713 V U C' C a ▸ hC a) (addEq_713 V U C' C a' ▸ hC a')
  have h := detLeElimFactorial hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h
end SubmodCondCond_37
open SubmodCondCond_37 in
/-- 证明条件 SubmodCondCond_37。 -/ theorem hboundCard : SubmodCondCond_37 := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, hL0Aux, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (elimPadicNorm w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (elimFactorial n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (logEqZero_15 n q) hw
  have hRangeEq_19 : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact logEqZero_15 n q]
    simp [K, elimFactorial]
  have hfactImpl : Real.log n.factorial ≤ 2 * n ^ 2 := by
    calc Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
      _ = n * Real.log n := Real.log_pow _ _
      _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg
      _ ≤ 2 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨fun w => -1 / 2 * (n * b w - L w + K w), ?_, ?_, ?_⟩
  · refine ((hb.union hL).union hK).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [L, h.1.1, h.1.2, h.2])
  · have hnb : (Function.support fun w => (n : ℝ) * b w).Finite :=
      hb.subset fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact right_ne_zero_of_mul hw
    have hSupportEq_27 : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib hSupportEq_27 hK, finsum_sub_distrib hnb hL, ← mul_finsum, hL0Aux, hRangeEq_19]
    nlinarith
  · intro w C' C hC
    show elimPadicNorm w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (elimPadicNorm w B.det) + Real.log (elimFactorial n w))))
    by_cases hC0Aux : C.det = 0
    · rw [hC0Aux, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < elimPadicNorm w C.det := by rw [← hP.1]; exact (ModularFormHeights.surjIffVal w).pos hC0Aux
    have hE : 0 < elimPadicNorm w B.det := by rw [← hP.1]; exact (ModularFormHeights.surjIffVal w).pos hB
    have hk := elimFactorialPos n w
    have diffExp := Real.log_le_log (by positivity) (detLeElimFactorial_2 hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at diffExp
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at diffExp
    calc elimPadicNorm w C.det = Real.exp (Real.log (elimPadicNorm w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at diffExp ⊢; linarith)
end Arithmetic.V.SharpForm
end
end

/- P.M51183 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.One Arithmetic.V.RationalAbc
namespace MatrixCondSubmodCond_2
/-- 证明条件 CoeffCond_6 w ε (x ∘ j) (u ∘ j)。 -/ theorem coeffCond_36 {ι ι' : Type} {w : Option Nat.Primes} {ε : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : CoeffCond_6 w ε x u) : CoeffCond_6 w ε (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩
/-- 给出 elimPadicNorm w (a * b) 的等价表达式。 -/ theorem mulEq_181 (bGt : ModularFormHeights.NumFieldPlaceCond) (w : Option Nat.Primes) (a b : ℚ) :
    elimPadicNorm w (a * b) = elimPadicNorm w a * elimPadicNorm w b := by
  rw [← bGt.1, ← bGt.1, ← bGt.1, map_mul]
/-- 证明 elimPadicNorm w a 为正。 -/ theorem valuePos_44 (bGt : ModularFormHeights.NumFieldPlaceCond) (w : Option Nat.Primes) {a : ℚ} (ha : a ≠ 0) : 0 < elimPadicNorm w a := by
  rw [← bGt.1]
  exact (ModularFormHeights.surjIffVal w).pos ha
/-- 证明 elimPadicNorm w 1 = 1。 -/ theorem oneEq_62 (w : Option Nat.Primes) : elimPadicNorm w 1 = 1 := by
  cases w <;> simp [elimPadicNorm]
/-- 证明条件 ComputableFactorialCond x' V' U' G'。 -/ theorem bGtDet (bGt : ModularFormHeights.NumFieldPlaceCond) {ι ι' κ κ' β β' : Type} [Fintype κ] [Fintype κ'] [Fintype β]
    [Fintype β'] [DecidableEq β] [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ)
    (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ) (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ)
    (R : Matrix β' β' ℚ) (e : β' ≃ β) {G G' : ℝ} (hG : G' ≤ G) (hV : V'.submatrix id j = P * V)
    (hU : U'.submatrix id j = Q * V + R * U.submatrix e id) (hR : R.det ≠ 0) (h : ComputableFactorialCond (x' ∘ j) V U G) :
    ComputableFactorialCond x' V' U' G' := by
  obtain ⟨o, ho, hG0Aux, hC⟩ := h
  obtain ⟨hfin, hsum, -⟩ := bGt.2.2 R.det hR
  refine ⟨fun w => o w + Real.log (elimPadicNorm w R.det), (ho.union hfin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hfin, hsum, add_zero]
    linarith
  intro w C' C hball
  have hM : (C' * V' + C * U').submatrix id j = (C' * P + C * Q) * V + (C * R) * U.submatrix e id := by
    have h1 : (C' * V' + C * U').submatrix id j = C' * V'.submatrix id j + C * U'.submatrix id j := rfl
    rw [h1, hV, hU]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hE : (C * R).submatrix e.symm e.symm * U = ((C * R) * U.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv (C * R) (U.submatrix e id) e.symm e.symm id]
    congr 1
    ext b l
    simp
  have key : ∀ b, CoeffCond_6 w 1 (x' ∘ j)
      (((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b) := by
    intro b
    have hb := coeffCond_36 j (hball (e.symm b))
    have mulLeAdd : ((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b =
        (C' * V' + C * U') (e.symm b) ∘ j := by
      rw [hE]
      change (((C' * P + C * Q) * V + (C * R) * U.submatrix e id).submatrix e.symm id) b = _
      rw [← hM]
      rfl
    rw [mulLeAdd]
    exact hb
  have hdetAux := hC w _ _ key
  rw [det_submatrix_equiv_self, det_mul, mulEq_181 bGt] at hdetAux
  have hpos := valuePos_44 bGt w hR
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hdetAux
/-- 证明两组条件等价。 -/ theorem iffElimDetIsEmpty {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ) :
    ComputableFactorialCond x V (matrixEmpty ι) G ↔ G ≤ 0 := by
  constructor
  · rintro ⟨o, ho, hG, hC⟩
    have hle : ∀ w, o w ≤ 0 := fun w => by
      have h1 := hC w 0 1 (fun a => a.elim)
      rw [det_isEmpty, oneEq_62, Real.one_le_exp_iff] at h1
      linarith
    rw [finsum_eq_sum_of_support_subset o ho.coe_toFinset.symm.subset] at hG
    exact hG.trans (Finset.sum_nonpos fun w _ => hle w)
  · intro hG
    refine ⟨0, by simp, by simpa using hG, fun w C' C _ => ?_⟩
    rw [det_isEmpty, oneEq_62]
    simp
/-- 证明条件 FinitePlaceInfinitePlaceCond x V G。 -/ theorem supportPrimes_2 {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ)
    (h : ComputableFactorialCond x (matrixEmpty ι) V G) : FinitePlaceInfinitePlaceCond x V G := by
  obtain ⟨o, ho, hG, hC⟩ := h
  have hfin : (Function.support fun q : Nat.Primes => o (some q)).Finite :=
    ho.preimage (Option.some_injective _).injOn
  have diffExp : ∀ q : Nat.Primes, 0 < Real.log (q : ℕ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hrows : ∀ (C : Matrix κ κ ℚ) a, ((0 : Matrix κ Empty ℚ) * matrixEmpty ι + C * V) a = (C * V) a := by
    intro C a
    simp
  refine ⟨hfin.toFinset, fun q => o (some q) / Real.log (q : ℕ), o none, fun q hq => ?_, ?_,
    fun C hC0Aux => ⟨fun q hq => ?_, fun hq => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]
  · rw [finsum_option hfin] at hG
    rw [Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ (diffExp q).ne',
      ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
    linarith
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h1 := hC (some q) 0 C fun a => by rw [hrows]; exact hq a
    change ((padicNorm q C.det : ℚ) : ℝ) ≤ _ at h1
    rw [padicNorm.eq_zpow_of_nonzero hC0Aux, Rat.cast_zpow, Rat.cast_natCast] at h1
    have hq0Aux : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h2 := Real.log_le_log (zpow_pos hq0Aux _) h1
    rw [Real.log_zpow, Real.log_exp] at h2
    rw [div_le_iff₀ (diffExp q)]
    push_cast at h2
    linarith
  · have h1 := hC none 0 C fun a l => by
      rw [hrows]
      change |(((C * V) a l / x l : ℚ) : ℝ)| ≤ 1
      exact_mod_cast hq a l
    change |((C.det : ℚ) : ℝ)| ≤ _ at h1
    have hpos : 0 < |((C.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hC0Aux)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_exp] at h2
    linarith
end MatrixCondSubmodCond_2
open MatrixCondSubmodCond_2 in
/-- 证明条件 MatrixCondSubmodCond_2。 -/ theorem bGt_5 : MatrixCondSubmodCond_2 := by
  intro bGt
  refine ⟨?_, fun ι κ _ _ x V G => ⟨iffElimDetIsEmpty x V G, supportPrimes_2 x V G⟩⟩
  intro ι ι' κ κ' β β' _ _ _ _ _ _ x' j V U V' U' P Q R e G G' hG hV hU hR h
  exact bGtDet bGt x' j V U V' U' P Q R e hG hV hU hR h
end Arithmetic.V.SharpForm
end
end

end
