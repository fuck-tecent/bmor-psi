import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M42999 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
namespace Arithmetic.E.ValMvP
/-- 由postCarrier_2推出PostCarrier。 -/
theorem bGt : PostCarrier :=
  postCarrier_2 wordFin matrixDet_16 hsSub_2 boundCondLogRel
      unfoldAct
    hnLog logLogNatCastNonneg_2 valueNonnegDegBound subBoundSub hUUnfold unfoldBoundCond
        submonoidAux_19
    submHN_3
end Arithmetic.E.ValMvP
end

/- P.M17668 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 由RingHom.ker构造evalEqZero_4。 -/
def evalEqZero_4 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)
/-- 逐点定义elimAux_21。 -/
def elimAux_21 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v
/-- 要求系数为零。 -/
def DegreeEvalDerivationCond {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalOver c x ϑ a = 0 → ∀ k, evalAt c x (a.coeff k) = 0
/-- 要求evalAt为零。 -/
def CharZeroIntermediateFieldCond_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    AevalCond_2 (evalEqZero_4 c) c' → ∀ f, evalAt c x f = 0 → evalAt c' x' f = 0
/-- 要求AevalCond_2。 -/
def MvPolyPolyCond : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → DegreeEvalDerivationCond c x ϑ W →
  evalOver c x ϑ W = 0 → (∀ f, evalAt c x dl * v f = evalOver c x ϑ (el f)) →
  (∀ f, evalAt c x f = 0 → evalAt c' x' f = 0) → IsUnit (evalAt c' x' dl) → evalOver c' x' Θ W = 0 →
  (∀ f, evalAt c' x' dl * v' f = evalOver c' x' Θ (el f)) →
    AevalCond_2 (evalEqZero_4 (elimAux_21 c x ϑ v)) (elimAux_21 c' x' Θ v')
end Arithmetic.V.MvPolyPolyRootClsData
end
end
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
/-- 由ringHom_ext推出两项恒等式。 -/
theorem fEqG_13 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h
/-- 逐点定义mvPolyAux_371。 -/
def mvPolyAux_371 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)
/-- 化简后证明evalAt恒等式。 -/
theorem derivationEqMvPoly_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x f = (mvPolyAux_371 γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : evalAt c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (mvPolyAux_371 γ ι).toRingHom := by
    apply fEqG_13
    intro i
    cases i <;> simp [evalAt, mvPolyAux_371]
  exact RingHom.congr_fun h f
/-- 用外延性验证该结论。 -/
theorem unfoldMvPoly : CharZeroIntermediateFieldCond_8 := by
  unfold CharZeroIntermediateFieldCond_8
  intro K _ _ κ γ ι c x hc hx S _ c' x' hsatAux f hf
  set F := mvPolyAux_371 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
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
section
noncomputable section
namespace Arithmetic.V.MvPolyPolyRootClsData
open MvPolynomial
variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
/-- 要求所需的N存在。 -/
def PolyMvPolyCond_20 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, evalAt c x dl * v f = evalOver c x Θ (el f)) →
      evalAt c x dl ^ N * aeval (elimAux_21 c x Θ v) g = evalOver c x Θ a
/-- 改写后证明PolyMvPolyCond_20。 -/
theorem polynomialEval_5 (n : ℤ) : PolyMvPolyCond_20 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalOver, Polynomial.eval₂_C]; simp [evalAt]⟩
/-- 化简后证明PolyMvPolyCond_20。 -/
theorem polynomialDerivation (n : (γ ⊕ ι) ⊕ Option Φ) : PolyMvPolyCond_20 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [elimAux_21, evalOver, evalAt]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [elimAux_21, evalOver]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hvAux => by simpa [elimAux_21] using hvAux f⟩
/-- 整理多项式得PolyMvPolyCond_20。 -/
theorem polynomialEval_8 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolyMvPolyCond_20 dl el g)
    (hh : PolyMvPolyCond_20 dl el h) :
    PolyMvPolyCond_20 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [evalOver, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring
/-- 整理多项式得PolyMvPolyCond_20。 -/
theorem polynomialEval_4 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolyMvPolyCond_20 dl el g)
    (hh : PolyMvPolyCond_20 dl el h) :
    PolyMvPolyCond_20 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hvAux => ?_⟩
  have h1 := ha S c x Θ v hvAux
  have h2 := hb S c x Θ v hvAux
  simp only [evalOver, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring
/-- 由induction_on推出PolyMvPolyCond_20。 -/
theorem mvPolyInductionOn_5 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : PolyMvPolyCond_20 dl el g :=
  MvPolynomial.induction_on g (polynomialEval_5 dl el) (fun _ _ => polynomialEval_8 dl el)
    (fun _ n hp => polynomialEval_4 dl el hp (polynomialDerivation dl el n))
/-- 改写后证明evalOver恒等式。 -/
theorem convRhsPolyEq {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalOver c x Θ W = 0) :
    evalOver c x Θ (Polynomial.modByMonic a W) = evalOver c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalOver, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]
/-- 用外延性验证evalOver为零。 -/
theorem valueEqZero_354 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, evalAt c x (r.coeff k) = 0) :
        evalOver c x Θ r = 0 := by
  have hmapAux : r.map (evalAt c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [evalOver, ← Polynomial.eval_map, hmapAux, Polynomial.eval_zero]
/-- 改写后证明MvPolyPolyCond。 -/
theorem unfoldHunit : MvPolyPolyCond := by
  unfold MvPolyPolyCond AevalCond_2
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hminAux hValuePos_4 hvAux hrel hunit hΘ hv' g hg
  rw [evalEqZero_4, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := mvPolyInductionOn_5 dl el g
  have hK := ha K c x ϑ v hvAux
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : evalOver c x ϑ (Polynomial.modByMonic a W) = 0 := (convRhsPolyEq c x ϑ a W hValuePos_4).trans hK.symm
  have hcoefCore := hminAux (Polynomial.modByMonic a W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : evalOver c' x' Θ (Polynomial.modByMonic a W) = 0 := valueEqZero_354 c' x' Θ _ fun k => hrel _ (hcoefCore k)
  rw [convRhsPolyEq c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'
end Arithmetic.V.MvPolyPolyRootClsData
end
end
end

/- P.M19029 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 汇集indep、base等数据。 -/
structure SizedCore (g : ℕ) (X : DifferentialFieldData) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSizeCore g y (c j)) ∧ (∀ l, AlgOfSizeCore g y (w l)) ∧ ∀ i, AlgOfSizeCore g y (X.T i)
variable (G : ℕ → ℕ)
end Arithmetic.V.EffectiveForm.Field
end
end
end

/- P.M35784 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open MvPolynomial NumberField Module Height Arithmetic.V modularCard
open AbcStatement (ht)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.FinitePlaceCore (FrameTopSideSideData PrimeWittVectorCond_4)
open Arithmetic.V.CharZeroH (Frames evalIff AevalElimCond_2 CharZeroAlgebraicIndependent_2 DominatesCore)
/-- 取对数定义logFinrank。 -/
def logFinrank (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (1 + Real.log (finrank ℚ F)) ^ B + logRootDiscriminant F
/-- 要求所需的u存在。 -/
def NumberFieldFinitePlaceCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ localHeight u ≤
      3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * cfAux_2 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
/-- 要求所需的u存在。 -/
def NumberFieldInfinitePlaceCond_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ),
    (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * cfAux_2 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3
/-- 要求所需的S存在。 -/
def MatFld : Prop := ∀ (X : DifferentialFieldData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJacobian X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ,
          ∀ (F : Type) [Field F] [NumberField F] (z : Specialization X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → logFinrank B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ placeSum (fun β => z.val (logJacobian X.D (ξ β)))
            (fun β i => z.val (ξ β i)) a b →
        MvPolyAevalCond_2 e (c * J) fun i => z.val (X.T i)
section Descent
variable {P : AbcStatement.Pair} (𝒰 : Frames P)
end Descent
/-- 要求秩恒等式。 -/
def NumberFieldLogFinrankCond : Prop := ∀ (F : Type) [Field F] [NumberField F], logFinrank 1 F = cfAux_2 F ∧
  ∀ B : ℕ, 1 ≤ logFinrank B F ∧ sizeMvPoly B F = B * logFinrank B F ∧ ∀ B', B ≤ B' → logFinrank B F ≤
      logFinrank B' F
/-- 要求该结论。 -/
def SideCond : Prop := NumberFieldFractionalIdealCond_2 → NumberFieldFinitePlaceCond_2
/-- 要求该结论。 -/
def TaylorExpansionCond_2 : Prop := NumberFieldFractionalIdealCond → NumberFieldInfinitePlaceCond_13
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open AbcStatement (ht)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize SubmDenCond MvPDen MvPolyHomogCond_5)
/-- 汇集logA、small等数据。 -/
structure NumberFieldDenMvPolyMonData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  logA : logFinrank B F ≤ ρ * J
  small : ∀ g, localHeight (c g) ≤ ρ * J
  size : ∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : evalAt c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evalAt c (z ∘ .inl) den * z (.inr l) = evalAt c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ normFinrank M ≤ k * J
/-- 要求所需的ρ存在。 -/
def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k < p → IsUnit (s M) →
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmDenCond p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的a存在。 -/
def NumberFieldCond_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 →
    2 * cfAux_2 F ≤ X →
  ∃ a : 𝓞 F, localHeight a ≤ X + 1 ∧ X - 1 ≤ normFinrank (1 + a * g)
/-- 要求所需的δ存在。 -/
def NumberFieldTraceCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ localHeight δ ≤
    3 * cfAux_2 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x
/-- 由Fin构造ArithCarrier_2。 -/
abbrev ArithCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool
/-- 定义mvPolyAux_28的取值规则。 -/
def mvPolyAux_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))
/-- 定义inrInl_5的取值规则。 -/
def inrInl_5 {α β μ : Type} (u : α) : ℕ → ArithCarrier_2 α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)
/-- 定义arithAllDegreesForm_11的取值规则。 -/
def arithAllDegreesForm_11 (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G
/-- 要求所需的n存在。 -/
def NumberFieldInfinitePlaceCond_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F)
    (ν : ℝ),
  ∑ i, ht (z i) + 2 * cfAux_2 F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ localHeight (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ localHeight (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * cfAux_2 F)
/-- 要求所需的y存在。 -/
def NumberFieldCardCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, localHeight (y f) ≤ (Fintype.card φ + 2) * cfAux_2 F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')
/-- 要求所需的g存在。 -/
def NumberFieldUnivCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ localHeight M ≤ 4 * cfAux_2 F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), localHeight a ≤ ∑ f,
        ht (x f) + (Fintype.card φ + 5) * cfAux_2 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1
/-- 要求所需的N存在。 -/
def NumRk10 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfAux_2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ localHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ localHeight (w f s i) ≤ ν) ∧
      (∀ f, localHeight (y f) ≤ ν' ∧ localHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ localHeight U ≤
          N * J ∧ M ≠ 0 ∧
      localHeight M ≤ N * cfAux_2 F ∧ localHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + N * cfAux_2 F
/-- 要求NumberFieldCond_5。 -/
def ProCondBirationalDataCond : Prop := NumberFieldFractionalIdealCond_2 → NumberFieldCond_5
/-- 要求该结论。 -/
def ProCond_4 : Prop := NumberFieldFractionalIdealCond → NumberFieldTraceCond_2
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_61 : Prop := NumberFieldFractionalIdealCond → NumberFieldInfinitePlaceCond_5
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_70 : Prop := NumberFieldFractionalIdealCond_2 → NumberFieldCardCond_10
/-- 要求NumberFieldUnivCond。 -/
def ArithAllDegreesFormCond_76 : Prop := NumberFieldFractionalIdealCond_2 → NumberFieldFractionalIdealCond → NumberFieldUnivCond
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
end

/- P.M94870 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.CardLeIndep
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.CosDist
open Arithmetic.V.CosDist.ZModPointsCond (surjIffVal)
open Fintype (card)
/-- 要求属于z.A。 -/
def SubmonoidEtaleCoordinatesIsOpenData {K F : Type} [Field K] [Field F] (z : Specialization K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A
/-- 汇集γ、ι等数据。 -/
structure EtaleCoordinates : Type 1 extends DifferentialFieldData where
  γ : Type
  ι : Type
  [primesAux_27 : Fintype γ]
  [primesAux_28 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : Specialization K ℚ
  isLocal : SubmonoidEtaleCoordinatesIsOpenData z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A
/-- 给出Fintype的实例。 -/
instance (obj : EtaleCoordinates) : Fintype obj.γ := obj.primesAux_27
/-- 给出Fintype的实例。 -/
instance (obj : EtaleCoordinates) : Fintype obj.ι := obj.primesAux_28
namespace EtaleCoordinates
variable (X : EtaleCoordinates)
/-- 取y为Sum.elim (X.c ∘ X.j) X.T。 -/
def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T
/-- 要求SizedCore。 -/
def CardAbs (g : ℕ) : Prop := SizedCore g X.toDifferentialFieldData X.y X.c X.w
/-- 逐点定义row。 -/
def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)
end EtaleCoordinates
variable (G G' : ℕ → ℕ)
end Arithmetic.V.CardLeIndep
end
end
section
noncomputable section
namespace Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
variable (G G' : ℕ → ℕ)
/-- 逐点定义subst。 -/
def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f
/-- 要求所需的K'存在。 -/
def CharZeroPointCond : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : Specialization K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → AevalPderivCond T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Specialization K' F), SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤
end Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond
end
end
end

/- P.M72980 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
namespace Arithmetic.V.EffectiveForm
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
/-- 由hij推出该结论。 -/
theorem ChainValid.at {i : ℕ} (h : ChainValid G^[99 ^ i] P) (hG : ValH G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.degreeErrorLeDiscriminant hij)
/-- 由h'推出ChainValid。 -/
theorem ChainValid.next {i : ℕ} (h : ChainValid G^[99 ^ i] P) (hG : ValH G) (hi : i ≤ 99 := by norm_num) :
    ChainValid (jumpCore G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.powLeJump hi b).trans (h' b)
end Arithmetic.V.EffectiveForm
end
end

/- P.M07615 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.LangCore
open AbcStatement NumberField Height MvPolynomial Module
variable (G : ℕ → ℕ)
/-- 要求ht的上界。 -/
def NumberFieldPolyCond : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), PolyDegreeBound g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))
/-- 要求NumberFieldPolyCond。 -/
def LangCond : Prop := ∀ G G', Lift G G' → NumberFieldQuotOfSizeCond G → NumberFieldPolyCond G'
end Arithmetic.V.EffectiveForm.LangCore
end
end
end

/- P.M18404 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open AbcStatement (ht)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize SubmDenCond MvPDen MvPolyHomogCond_5)
open Arithmetic.V.FinitePlaceCore (FrameTopSideSideData PrimeWittVectorCond_4)
open Arithmetic.V.EffectiveForm (BddDegA CardBoundedDegreeCond NumberFieldQuotOfSizeCond)
open Fintype (card)
/-- 要求MvPolyAevalCond_2。 -/
def NumberFieldInfinitePlaceCond_3 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logFinrank B F ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → evalAt c t 𝒜.D ≠ 0 → evalOver c t ϑ 𝒜.W = 0 → (∀ f, evalOver c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalOver c t ϑ (𝒜.z (b w) i) / evalAt c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalOver c t ϑ (𝒜.z (a v) i) / evalAt c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ infinitePlaceMult_2 (fun f => evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b →
    MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
variable (G : ℕ → ℕ)
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_5 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → BddDegA g den →
      (∀ l, BddDegA g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k < p → IsUnit (s M) →
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmDenCond p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_6 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
      (∀ l, BddDegA g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ)
      (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittField p), k < p → IsUnit (s M) →
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的C存在。 -/
def CardNumberFieldCond_3 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
      (∀ i, localHeight (y i) ≤ Y) →
    L + Y + C * cfAux_2 F ≤ Real.log w →
        (∀ c : μ → 𝓞 F, (∀ i, localHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      localHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * cfAux_2 F ∧
      localHeight (t b) ≤ 2 * Real.log w ∧ localHeight (v b i) ≤ 2 * Real.log w
/-- 要求所需的c₀存在。 -/
def PrimeDenCond : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittField p)) (num : β → MvPolynomial α (WittField p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        SubmDenCond p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : ArithCarrier_2 α β μ → WittField p,
      SubmSubfieldSubfieldCond p n 3 k' x (mvPolyAux_28 den num e E mon) (inrInl_5 u) (arithAllDegreesForm_11 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0
/-- 要求所需的N存在。 -/
def CardNumberFieldCond : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ),
    card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfAux_2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ localHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ localHeight (w f s i) ≤ ν) ∧
      (∀ f, localHeight (y f) ≤ ν' ∧ localHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ localHeight U ≤
          N * J ∧ M ≠ 0 ∧
      localHeight M ≤ N * cfAux_2 F ∧ localHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + N * cfAux_2 F
/-- 要求该结论。 -/
def IdealMvPolyCond_9 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.CharZeroMvPolyCond_2 I → UniformlyEncardCond.MvPolyAevalCond_6 E τ →
      UniformlyEncardCond.ElimInrH 𝒜 M τ ℬ →
    NumberFieldInfinitePlaceCond_3 ℬ I e B δ C r ρ → NumberFieldInfinitePlaceCond_3 𝒜 I e B δ C r ρ
/-- 要求DenMvPolyCond_6。 -/
def EffectiveFormLiftCond_3 : Prop := NumberFieldLogFinrankCond → ∀ G G', EffectiveForm.Lift G G' → EffectiveForm.MatFld.PrimeCharPCond_23 G →
  EffectiveForm.MatFld.MvPolyBoundedDegreeCond_2 G → DenMvPolyCond_5 G → DenMvPolyCond_6 G'
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
end
end

/- P.M12534 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.EffectiveCaseTorsionCond
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
namespace MvPolyHomogCond_11
/-- 以求和定义l1Aux。 -/
def l1Aux {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 化简后证明l1Aux恒等式。 -/
theorem coeffEq_7 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    l1Aux P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
/-- 改写后证明和式的上界。 -/
theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) : l1Aux (P + Q) ≤
    l1Aux P + l1Aux Q := by
  classical
  rw [coeffEq_7 (P + Q) _ support_add, coeffEq_7 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeffEq_7 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 用归纳法证明和式的上界。 -/
theorem supportBound_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Aux (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Aux (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Aux]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明l1Aux恒等式。 -/
theorem monomialEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : l1Aux (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, l1Aux]
  · simp [l1Aux, support_monomial, hc]
/-- 化简后证明l1Aux恒等式。 -/
theorem supportEq_4 {σ : Type} (P : MvPolynomial σ ℤ) : l1Aux (-P) = l1Aux P := by
  simp [l1Aux, support_neg]
/-- 改写后证明l1Aux的上界。 -/
theorem renameBound {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : l1Aux (rename e P) ≤
    l1Aux P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, monomialEqNatAbs]
/-- 由trans推出BddDegA。 -/
theorem boundedDegreeRename {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : BddDegA g P) :
    BddDegA g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (renameBound e P).trans h.2⟩
/-- 由totalDegree_neg推出BddDegA。 -/
theorem boundedDegree_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) : BddDegA g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (supportEq_4 P).le.trans h.2⟩
end MvPolyHomogCond_11
end Arithmetic.V.EffectiveForm.EffectiveCaseTorsionCond
end
end
end

/- P.M96875 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open NumberField Module modularCard
namespace ProCondBirationalDataCond
/-- 改写后证明logRootDiscriminant非负。 -/
theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeMul_8 (F : Type) [Field F] [NumberField F] :
    Real.log (3 * finrankExp F) ≤ 2 * cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL := valueNonneg_11 F
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h6Aux : Real.log 6 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_one_gt_d9]
  have e : 3 * finrankExp F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by
    unfold finrankExp; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  unfold cfAux_2
  push_cast
  nlinarith [mul_nonneg hl hL]
/-- 由线性关系推出和式的上界。 -/
theorem addLeNorm {z : ℂ} {c r : ℝ} (hc : 0 ≤ c) (h : ‖(c : ℂ) - z‖ ≤ r) :
    1 + c - r ≤ ‖1 + z‖ ∧ ‖z‖ ≤ c + r := by
  constructor
  · have h1 : c - z.re ≤ ‖(c : ℂ) - z‖ := by
      have := Complex.re_le_norm ((c : ℂ) - z)
      simpa using this
    have h2 : (1 + z).re ≤ ‖1 + z‖ := Complex.re_le_norm _
    simp at h2
    linarith
  · calc ‖z‖ = ‖(c : ℂ) - ((c : ℂ) - z)‖ := by ring_nf
      _ ≤ ‖(c : ℂ)‖ + ‖(c : ℂ) - z‖ := norm_sub_le _ _
      _ ≤ c + r := by rw [Complex.norm_real, Real.norm_of_nonneg hc]; linarith
/-- 分情形证明差恒等式。 -/
theorem mixedEmbeddingEqEmbedding {F : Type} [Field F] [NumberField F] (c : InfinitePlace F → ℝ) (b : F)
    (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w
        (((fun v => c v.1, fun v => (c v.1 : ℂ)) :
            mixedEmbedding.mixedSpace F) - mixedEmbedding F b) =
      ‖(c w : ℂ) - w.embedding b‖ := by
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp only [Prod.fst_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isReal]
    rw [← InfinitePlace.embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
  · rw [InfinitePlace.not_isReal_iff_isComplex] at hw
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp only [Prod.snd_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isComplex]
/-- 改写后证明所需的a存在。 -/
theorem genEqEval {F : Type} [Field F] [NumberField F] (hcov : NumberFieldFractionalIdealCond_2) {g : 𝓞 F}
    (hg : g ≠ 0) (t : ℝ) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F,
      ‖((t * w (g : F) : ℝ) : ℂ) - w.embedding ((a * g : 𝓞 F) : F)‖ ≤
          finrankExp F * w (g : F) := by
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (g : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hg'
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F,
      w (g : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨u, hu, aevalAux_80⟩ := hcov F I (fun w => w (g : F)) hI0 hN hnorm
    (fun v => t * v.1 (g : F), fun v => ((t * v.1 (g : F) : ℝ) : ℂ))
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [mixedEmbeddingEqEmbedding (fun v => t * v (g : F))] at h
  simpa [Algebra.smul_def] using h
end ProCondBirationalDataCond
open ProCondBirationalDataCond in
/-- 由多项式不等式推出该结论。 -/
theorem hgFinrankExp : ProCondBirationalDataCond := by
  intro hcov F _ _ g X hg hX
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  have hμ : 0 < finrankExp F := by
    unfold finrankExp
    have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  have hfe : 0 ≤ cfAux_2 F := by
    unfold cfAux_2
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg hd
    have := valueNonneg_11 F
    positivity
  have h3μ : 3 * finrankExp F ≤ Real.exp X := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExp F)]
    exact Real.exp_le_exp.mpr ((logLeMul_8 F).trans hX)
  have hE := Real.exp_pos X
  obtain ⟨a, ha⟩ := genEqEval hcov hg (Real.exp X)
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hb : ∀ w : InfinitePlace F, Real.exp X / 2 * w (g : F) ≤ w ((1 + a * g : 𝓞 F) : F) ∧
      w (a : F) ≤ Real.exp (X + 1) := by
    intro w
    have hw := hN w
    obtain ⟨h1, h2⟩ := addLeNorm (by positivity) (ha w)
    have e1 : ((1 + a * g : 𝓞 F) : F) = 1 + ((a * g : 𝓞 F) : F) := by push_cast; ring
    have hm : ‖w.embedding ((a * g : 𝓞 F) : F)‖ = w (a : F) * w (g : F) := by
      rw [InfinitePlace.norm_embedding_eq]; push_cast; rw [map_mul]
    constructor
    · rw [← InfinitePlace.norm_embedding_eq w ((1 + a * g : 𝓞 F) : F), e1, map_add, map_one]
      nlinarith
    · rw [hm] at h2
      have h4 : w (a : F) ≤ Real.exp X + finrankExp F := by
        rw [← mul_le_mul_iff_of_pos_right hw]; linarith
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨a, ?_, ?_⟩
  ·
    have hX1 : 0 ≤ X + 1 := by linarith
    show Real.log (max 1 (house ((a : 𝓞 F) : F))) ≤ X + 1
    rw [← Real.log_exp (X + 1)]
    refine Real.log_le_log (by positivity) (max_le (Real.one_le_exp hX1) ?_)
    show ‖canonicalEmbedding F (a : F)‖ ≤ _
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact (hb _).2
  ·
    have key : ∀ x : 𝓞 F, ∏ w : InfinitePlace F,
        w (x : F) ^ w.mult = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
      intro x
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast; rfl
    have hK : 0 < Real.exp X / 2 := by positivity
    have hprodA : (Real.exp X / 2) ^ finrank ℚ F * |((Algebra.norm ℤ g : ℤ) : ℝ)| ≤
        |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| := by
      rw [← key, ← key, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
      simp_rw [← mul_pow]
      gcongr with w
      exact (hb w).1
    have hg1 : (1 : ℝ) ≤ |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hg)
    have hpowA : 0 < (Real.exp X / 2) ^ finrank ℚ F := by positivity
    have hle : (Real.exp X / 2) ^ finrank ℚ F ≤ max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| :=
      le_max_of_le_right (by nlinarith)
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have diffExp := Real.log_le_log hpowA hle
    rw [Real.log_pow, Real.log_div hE.ne' two_ne_zero, Real.log_exp] at diffExp
    show X - 1 ≤ Real.log (max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)|) / finrank ℚ F
    rw [le_div_iff₀ hd]
    have h2 : (X - 1) * finrank ℚ F ≤ finrank ℚ F * (X - Real.log 2) := by
      nlinarith [Real.log_two_lt_d9]
    linarith
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open NumberField Height Module
open AbcStatement (ht)
open scoped nonZeroDivisors
namespace TaylorExpansionCond_2
/-- 分情形证明乘积至多为一。 -/
theorem prodLeOne_2 {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a,
    f a ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _
  · rw [finprod_of_infinite_mulSupport hf]
/-- 改写后证明至多为一。 -/
theorem oneBound_9 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal v) x
/-- 由线性关系推出商的上界。 -/
theorem logBound_115 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {m : ℕ} (hm : 0 < m)
    (ha : ∀ w : InfinitePlace F, w (a : F) ≤ m) : ht ((a : F) / m) ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hm0 : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : ![(a : F), (m : F)] ≠ 0 := fun h => hm0 (by simpa using congrFun h 1)
  have hSumNonnegEq : ∀ w : InfinitePlace F, 0 ≤ ⨆ i, w (![(a : F), (m : F)] i) := fun w =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hinf : ∀ w : InfinitePlace F, (⨆ i, w (![(a : F), (m : F)] i)) ≤ m := fun w =>
    ciSup_le fun i => by fin_cases i <;> simp [ha w, InfinitePlace.map_natCast]
  have hToAffineEqSubset : ∀ v : FinitePlace F, 0 ≤ ⨆ i, v (![(a : F), (m : F)] i) := fun v =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hfin : ∀ v : FinitePlace F, (⨆ i, v (![(a : F), (m : F)] i)) ≤ 1 := fun v =>
    ciSup_le fun i => by
      fin_cases i
      · exact oneBound_9 v a
      · simpa using oneBound_9 v (m : 𝓞 F)
  have hH : mulHeight ![(a : F), (m : F)] ≤ (m : ℝ) ^ finrank ℚ F := by
    rw [NumberField.mulHeight_eq hx, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    calc _ ≤ (∏ w : InfinitePlace F, (m : ℝ) ^ w.mult) * 1 :=
          mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hSumNonnegEq w) _)
            fun w _ => pow_le_pow_left₀ (hSumNonnegEq w) (hinf w) _) (prodLeOne_2 hToAffineEqSubset hfin)
            (finprod_nonneg hToAffineEqSubset) (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := mul_one _
  have diffExp : logHeight₁ ((a : F) / m) ≤ finrank ℚ F * Real.log m := by
    rw [logHeight₁_div_eq_logHeight, logHeight_eq_log_mulHeight, ← Real.log_pow]
    exact Real.log_le_log (mulHeight_pos _) hH
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  linarith
end TaylorExpansionCond_2
open TaylorExpansionCond_2 in
/-- 清分母后证明该结论。 -/
theorem finrankInfinitePlace : TaylorExpansionCond_2 := by
  intro hB F _ _ n hn
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  set M : ℝ := (∑ w : InfinitePlace F, w.mult * n w) / d with infinitePlaceMult_12
  set μ : ℝ := finrankExp F with finrankExp_4
  have hd1Core : 1 ≤ d := by
    have : 1 ≤ finrank ℚ F := Module.finrank_pos
    rw [hSubEqD]
    exact_mod_cast this
  have hd0Aux : 0 < d := by linarith
  have hLogEqBy : 0 ≤ Real.log d := Real.log_nonneg hd1Core
  have hD : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have hLogEq_173 : Real.log μ = Real.log 2 + 2 * Real.log d + logRootDiscriminant F := by
    rw [finrankExp_4, finrankExp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hμ0 : 0 < μ := by rw [finrankExp_4, finrankExp]; positivity
  have hμ1 : 1 ≤ μ := by
    have : 0 ≤ Real.log μ := by rw [hLogEq_173]; have :=
                                  Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    rwa [Real.log_nonneg_iff hμ0] at this
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = d := by
    rw [hSubEqD]; exact_mod_cast InfinitePlace.sum_mult_eq
  have hM0Aux : 0 ≤ M := div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (Nat.cast_nonneg _) (hn w)) hd0Aux.le
  have hnorm : ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    have h : ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult = 1 := by
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
      rw [Real.exp_eq_one_iff]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, infinitePlaceMult_12]
      field_simp
      ring
    rw [h]; simp
  obtain ⟨u₁, hu₁, hu⟩ := hB F 1 (fun w => Real.exp (M - n w)) one_ne_zero
      (fun _ => Real.exp_pos _) hnorm
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu₁
  set m : ℕ := ⌈3 * μ * Real.exp (M + 1)⌉₊
  have hExpEqLeCeil_4 : 3 * μ * Real.exp (M + 1) ≤ m := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 3 * μ * Real.exp (M + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hExpEqLeCeil_4
  have hm_pos : 0 < m := by exact_mod_cast hm0
  have hSingleEqFinsupp : 1 ≤ μ * Real.exp (M + 1) := by
    have : 1 ≤ Real.exp (M + 1) := Real.one_le_exp (by linarith)
    nlinarith
  have hLogEqBy_152 : Real.log 3 + Real.log μ + (M + 1) ≤ Real.log m := by
    have h := Real.log_le_log (by positivity) hExpEqLeCeil_4
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
  have hLogEqBy_176 : Real.log m ≤ Real.log 4 + Real.log μ + (M + 1) := by
    have h4 : (m : ℝ) ≤ 4 * μ * Real.exp (M + 1) := by nlinarith
    have h := Real.log_le_log hm0 h4
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
  have hLogEqBy_4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hLog3 := Real.log_two_lt_d9
  refine ⟨(algebraMap (𝓞 F) F a) / m, ?_, fun w => ?_⟩
  ·
    have ha : ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F a) ≤ m := by
      intro w
      refine (hu w).2.trans (le_trans ?_ hExpEqLeCeil_4)
      have : Real.exp (M - n w) ≤ Real.exp (M + 1) := Real.exp_le_exp.2 (by linarith [hn w])
      change 3 * μ * Real.exp (M - n w) ≤ _
      gcongr
    have hFinrankEq := logBound_115 a hm_pos ha
    have hE : 1 + Real.log d + logRootDiscriminant F ≤ cfAux_2 F := by
      unfold cfAux_2
      nlinarith [mul_nonneg hLogEqBy hD]
    exact hFinrankEq.trans (by linarith)
  ·
    have hAlgebraMapEq_131 : 0 < w (algebraMap (𝓞 F) F a) :=
      lt_of_lt_of_le (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
    have hLogEqBy_170 : Real.log μ + (M - n w) ≤ Real.log (w (algebraMap (𝓞 F) F a)) := by
      have h := Real.log_le_log (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
      change Real.log (μ * Real.exp (M - n w)) ≤ _ at h
      rwa [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have hLogEqBy_133 : Real.log (w (algebraMap (𝓞 F) F a)) ≤ Real.log 3 + Real.log μ + (M - n w) := by
      have h := Real.log_le_log hAlgebraMapEq_131 (hu w).2
      change _ ≤ Real.log (3 * μ * Real.exp (M - n w)) at h
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
    rw [map_div₀, InfinitePlace.map_natCast, Real.log_div hAlgebraMapEq_131.ne' hm0.ne']
    constructor <;> linarith
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
noncomputable section
namespace Arithmetic.VariantsCore.BelowCond
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
  Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open AbcStatement (ht)
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (SubmDenCond)
/-- 要求所需的t存在。 -/
def CardNumberFieldCond_3 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
      (∀ i, localHeight (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * cfAux_2 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, localHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      localHeight (t b * y i + (w : 𝓞 F) * v b i) ≤
               Real.log w - L + 20 * (Fintype.card μ + 1) * cfAux_2 F ∧
      localHeight (t b) ≤ 2 * Real.log w ∧ localHeight (v b i) ≤ 2 * Real.log w
/-- 用幂运算定义cardMax。 -/
def cardMax (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊
/-- 要求所需的n存在。 -/
def CardNumberFieldCond : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfAux_2 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ localHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ localHeight (w f s i) ≤ ν) ∧
      (∀ f, localHeight (y f) ≤ ν' ∧ localHeight (g f) ≤ cardMax ζ φ A C * J) ∧ ν ≤ cardMax ζ φ A C * J ∧
      ν' ≤ cardMax ζ φ A C * J ∧ U ≠ 0 ∧ localHeight U ≤ cardMax ζ φ A C * J ∧ M ≠ 0 ∧
      localHeight M ≤ cardMax ζ φ A C * cfAux_2 F ∧ localHeight μ ≤ cardMax ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + cardMax ζ φ A C * cfAux_2 F
/-- 要求该结论。 -/
def EffectiveFormLiftCond_5 : Prop := NumberFieldTraceCond_2 → NumberFieldInfinitePlaceCond → CardNumberFieldCond_3
/-- 要求CardNumberFieldCond。 -/
def EffectiveFormLiftCond_2 : Prop := NumberFieldInfinitePlaceCond_5 → NumberFieldCardCond_10 → NumberFieldUnivCond → CardNumberFieldCond
end Arithmetic.VariantsCore.BelowCond
end
noncomputable section
namespace Arithmetic.VariantsCore.BelowCond
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
  Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (SubmDenCond)
/-- 要求系数为零。 -/
def PrimeDenCond_6 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittField p)) (num : β → MvPolynomial α (WittField p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        SubmDenCond p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x :
        ArithCarrier_2 α β μ → WittField p,
      SubmSubfieldSubfieldCond p n 3 k' x (mvPolyAux_28 den num e E mon) (inrInl_5 u) (arithAllDegreesForm_11 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0
/-- 要求PrimeDenCond_6。 -/
def ArithVariantsCond_17 : Prop := BallEtaleSizedIteratesData → PrimeDenCond_6
end Arithmetic.VariantsCore.BelowCond
end
end

/- P.M82247 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.VariantsCore.BelowCond
namespace EffectiveFormLiftCond_5
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.modularCard
open scoped ComplexConjugate InnerProductSpace
variable {F : Type} [Field F] [NumberField F] {μ : Type} [Fintype μ]
/-- 逐点定义algebraMapEq_9。 -/
def algebraMapEq_9 : (μ → 𝓞 F) →+ EuclideanSpace ℂ (μ × (F →+* ℂ)) where
  toFun x := WithLp.toLp 2 fun p => p.2 (x p.1 : F)
  map_zero' := by ext p; simp
  map_add' x y := by ext p; simp
omit [Fintype μ] in
/-- 由定义得algebraMapEq_9恒等式。 -/
theorem aevalEq_204 (x : μ → 𝓞 F) (p : μ × (F →+* ℂ)) : (algebraMapEq_9 x).ofLp p = p.2 (x p.1 : F) := rfl
/-- 逐点定义euclideanSpace_4。 -/
def euclideanSpace_4 (m : μ → F) : EuclideanSpace ℂ (μ × (F →+* ℂ)) :=
  WithLp.toLp 2 fun p => conj (p.2 (m p.1))
/-- 改写后证明Algebra.trace恒等式。 -/
theorem sumEqTrace (z : F) : ∑ σ : F →+* ℂ, σ z = ((Algebra.trace ℚ F z : ℚ) : ℂ) := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := z)
  rw [← eq_ratCast (algebraMap ℚ ℂ), h]
  exact ((RingHom.equivRatAlgHom F ℂ).sum_comp (fun τ => τ z)).symm ▸ rfl
/-- 化简后证明algebraMapEq_9恒等式。 -/
theorem conjEq_11 (a x : μ → 𝓞 F) :
    ⟪algebraMapEq_9 a, algebraMapEq_9 x⟫_ℂ = ∑ p : μ × (F →+* ℂ), conj (p.2 (a p.1 : F)) * p.2 (x p.1 : F) := by
  simp [PiLp.inner_apply, aevalEq_204, mul_comm]
/-- 改写后证明conj恒等式。 -/
theorem conjEq_10 (a x : μ → 𝓞 F) : conj ⟪algebraMapEq_9 a, algebraMapEq_9 x⟫_ℂ = ⟪algebraMapEq_9 a, algebraMapEq_9 x⟫_ℂ := by
  rw [conjEq_11, map_sum]
  let e : μ × (F →+* ℂ) ≃ μ × (F →+* ℂ) :=
    Equiv.prodCongr (Equiv.refl μ) (Function.Involutive.toPerm ComplexEmbedding.conjugate fun σ =>
        star_star σ)
  refine Fintype.sum_equiv e _ _ fun p => ?_
  show conj (conj (p.2 (a p.1 : F)) * p.2 (x p.1 : F)) =
    conj ((ComplexEmbedding.conjugate p.2) (a p.1 : F)) * (ComplexEmbedding.conjugate p.2)
        (x p.1 : F)
  rw [ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.conjugate_coe_eq, map_mul,
      Complex.conj_conj]
/-- 改写后证明euclideanSpace_4恒等式。 -/
theorem euclideanSpaceEqTrace (m : μ → F) (x : μ → 𝓞 F) :
    ⟪euclideanSpace_4 m, algebraMapEq_9 x⟫_ℂ = ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℂ) := by
  simp only [PiLp.inner_apply, euclideanSpace_4, aevalEq_204, RCLike.inner_apply, Complex.conj_conj,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sumEqTrace]
  simp [mul_comm]
variable [DecidableEq μ]
/-- 改写后证明conj。 -/
theorem singleEqConj (v : EuclideanSpace ℂ (μ × (F →+* ℂ))) (b : μ) (a : 𝓞 F) :
    ⟪v, algebraMapEq_9 (Pi.single b a)⟫_ℂ = ∑ τ : F →+* ℂ, conj (v.ofLp (b, τ)) * τ (a : F) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp [aevalEq_204, mul_comm]
  · intro b' _ hb
    simp [aevalEq_204, hb]
  · simp
/-- 用外延性验证两项为零。 -/
theorem vEqZero_20 (v : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (h : ∀ x : μ → 𝓞 F, ⟪v, algebraMapEq_9 x⟫_ℂ = 0) : v = 0 := by
  classical
  ext ⟨b, σ⟩
  let g : ((F →+* ℂ) → ℂ) →ₗ[ℂ] ℂ := ∑ τ, conj (v.ofLp (b, τ)) • LinearMap.proj τ
  have hg : g = 0 := (canonicalEmbedding.latticeBasis F).ext fun i => by
    have := h (Pi.single b (RingOfIntegers.basis F i))
    rw [singleEqConj] at this
    simpa [g, integralBasis_apply] using this
  have := congrArg (fun f => f (Pi.single σ 1)) hg
  simpa [g, Pi.single_apply] using this
/-- 组合各分量定义iffLinIndepSubm。 -/
def iffLinIndepSubm (y : μ → 𝓞 F) (w : ℕ) : Submodule ℤ (μ → 𝓞 F) := {
  carrier := {x | ∃ (t : 𝓞 F) (v : μ → 𝓞 F), x = t • y + (w : 𝓞 F) • v}, add_mem' := by
    rintro _ _ ⟨t, v, rfl⟩ ⟨t', v', rfl⟩
    exact ⟨t + t', v + v', by rw [add_smul, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨t, v, rfl⟩
    exact ⟨c • t, c • v, by rw [smul_add, smul_assoc, smul_comm c (w : 𝓞 F) v]⟩ }
/-- 逐点定义basisFree。 -/
def basisFree : Basis ((_ : μ) × Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ (μ → 𝓞 F) :=
  Pi.basis fun _ => RingOfIntegers.basis F
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtBasisFree : LinearIndependent ℝ fun j =>
    algebraMapEq_9 (basisFree (F := F) (μ := μ) j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨b, i⟩
  have hb : ∑ i, ((g ⟨b, i⟩ : ℝ) : ℂ) • canonicalEmbedding.latticeBasis F i = 0 := by
    funext σ
    have := congrArg (fun z : EuclideanSpace ℂ (μ × (F →+* ℂ)) => z.ofLp (b, σ)) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, aevalEq_204,
        basisFree,
      Pi.basis_apply, Fintype.sum_sigma, PiLp.zero_apply] at this
    rw [Finset.sum_eq_single b] at this
    · simpa [integralBasis_apply, Complex.real_smul] using this
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp
  have := (Fintype.linearIndependent_iff.mp
      (canonicalEmbedding.latticeBasis F).linearIndependent) _ hb i
  exact_mod_cast this
/-- 整理多项式得LinearIndependent。 -/
theorem linearIndependentGt_6 {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : Basis ι ℤ (μ → 𝓞 F)) :
    LinearIndependent ℝ fun i => algebraMapEq_9 (β i) := by
  classical
  set s := basisFree (F := F) (μ := μ)
  have hP : ∀ i, algebraMapEq_9 (β i) = ∑ j, ((s.repr (β i) j : ℤ) : ℝ) • algebraMapEq_9 (s j) := by
    intro i
    conv_lhs => rw [← s.sum_repr (β i)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  simp_rw [hP, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h0 := Fintype.linearIndependent_iff.mp linearIndependentGtBasisFree _ hg
  have hQP : ∀ i, ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * (s.repr (β i) j : ℝ) = if i₀ =
      i then 1 else 0 := by
    intro i
    have := congrFun (congrFun (Basis.toMatrix_mul_toMatrix_flip β s) i₀) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Basis.toMatrix_apply] at this
    exact_mod_cast this
  calc g i₀ = ∑ i, g i * (if i₀ = i then 1 else 0) := by simp
    _ = ∑ i, g i * ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * (s.repr (β i) j : ℝ) := by simp_rw [hQP]
    _ = ∑ j, ((β.repr (s j) i₀ : ℤ) : ℝ) * ∑ i, g i * (s.repr (β i) j : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h0]
/-- 逐点验证所需的k存在。 -/
theorem cardBound_166 (y : μ → 𝓞 F) (w : ℕ) : ∃ (k : ℕ) (bN : Basis (Fin k) ℤ (iffLinIndepSubm y w)),
    LinearIndependent ℝ (fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)) ∧ k ≤ Fintype.card μ * finrank ℚ F := by
  classical
  obtain ⟨k, snf⟩ := Submodule.smithNormalForm (basisFree (F := F) (μ := μ)) (iffLinIndepSubm y w)
  refine ⟨k, snf.bN, ?_, ?_⟩
  · have ha : ∀ i, snf.a i ≠ 0 := fun i h => snf.bN.ne_zero i (by
      rw [← Submodule.coe_eq_zero, snf.snf i, h, zero_smul])
    have hM := (linearIndependentGt_6 snf.bM).comp snf.f snf.f.injective
    have := hM.units_smul fun i => Units.mk0 ((snf.a i : ℝ)) (by exact_mod_cast ha i)
    convert this using 1
    funext i
    rw [snf.snf i, map_zsmul]
    show _ = (Units.mk0 ((snf.a i : ℝ)) _ : ℝˣ) • algebraMapEq_9 (snf.bM (snf.f i))
    rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]
  · have h := Fintype.card_le_of_embedding snf.f
    simp only [Fintype.card_fin, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
        smul_eq_mul] at h
    rwa [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank] at h
omit [Fintype μ] [DecidableEq μ] in
/-- 改写后证明Submodule.span恒等式。 -/
theorem toIntLinearMapEq (y : μ → 𝓞 F) (w : ℕ) {k : ℕ} (bN : Basis (Fin k) ℤ (iffLinIndepSubm y w)) :
    Submodule.span ℤ (Set.range fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)) =
        (iffLinIndepSubm y w).map algebraMapEq_9.toIntLinearMap := by
  have : (Set.range fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)) =
      algebraMapEq_9.toIntLinearMap '' ((iffLinIndepSubm y w).subtype '' Set.range bN) := by
    rw [← Set.range_comp, ← Set.range_comp]; rfl
  rw [this, Submodule.span_image, Submodule.span_image, bN.span_eq, Submodule.map_top,
      Submodule.range_subtype]
/-- 改写后证明范数的上界。 -/
theorem normLeExp_18 (x : 𝓞 F) (σ : F →+* ℂ) : ‖σ (x : F)‖ ≤ Real.exp (localHeight x) := by
  rw [localHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (norm_embedding_le_house _ σ).trans (le_max_right _ _)
/-- 改写后证明localHeight的上界。 -/
theorem logBound_74 (x : 𝓞 F) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ σ : F →+* ℂ, ‖σ (x : F)‖ ≤ Real.exp T) : localHeight x ≤ T := by
  have hh : house (x : F) ≤ Real.exp T := (canonicalEmbedding.norm_le_iff _ _).mpr h
  rw [localHeight, ← Real.log_exp T]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hT) hh)
omit [DecidableEq μ] in
/-- 改写后证明re恒等式。 -/
theorem piLpInnerApplyEq (u v : EuclideanSpace ℂ (μ × (F →+* ℂ))) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => ClosedSubmodule.inner_real_eq_re_inner _ _
omit [DecidableEq μ] in
/-- 用归纳法证明conj恒等式。 -/
theorem conjSubm {z : EuclideanSpace ℂ (μ × (F →+* ℂ))}
    (hz : z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ)))) (x : μ → 𝓞 F) :
    conj ⟪z, algebraMapEq_9 x⟫_ℂ = ⟪z, algebraMapEq_9 x⟫_ℂ := by
  induction hz using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact conjEq_10 a x
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [inner_add_left, map_add, h1, h2]
  | smul r _ _ h => rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r, inner_smul_left, map_mul, h]; simp
/-- 用外延性验证所需的m存在。 -/
theorem euclideanSpaceTrace (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) (z : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (hz : z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ))))
    (hSpanGtWithLp : ∀ x ∈ iffLinIndepSubm y w, ∃ q : ℤ, ⟪z, algebraMapEq_9 x⟫_ℝ = q) :
    ∃ m : μ → F, z = euclideanSpace_4 m ∧ (∀ b (a : 𝓞 F), ∃ q : ℤ,
        Algebra.trace ℚ F ((w : F) * m b * a) = q) ∧
      ∀ t : 𝓞 F, ∃ q : ℤ, Algebra.trace ℚ F ((∑ b, m b * y b) * t) = q := by
  classical
  set ringOfIntegersBasis_4 := RingOfIntegers.basis F
  set D := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)
  have hmem : ∀ b i, (w : 𝓞 F) • (Pi.single b (ringOfIntegersBasis_4 i) : μ → 𝓞 F) ∈ iffLinIndepSubm y w :=
    fun b i => ⟨0, Pi.single b (ringOfIntegersBasis_4 i), by simp⟩
  choose q hq using fun b i => hSpanGtWithLp _ (hmem b i)
  set m : μ → F := fun b => ∑ i, ((q b i : ℚ) / w) • D i
  have hbasis : ∀ b i, ((Algebra.trace ℚ F (m b * ringOfIntegersBasis_4 i) : ℚ) : ℝ) = ⟪z,
      algebraMapEq_9 (Pi.single b (ringOfIntegersBasis_4 i))⟫_ℝ := by
    intro b i
    have h1 := hq b i
    rw [Nat.cast_smul_eq_nsmul (𝓞 F), map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        real_inner_smul_right] at h1
    have h2 : Algebra.trace ℚ F (m b * ringOfIntegersBasis_4 i) = (q b i : ℚ) / w := by
      have hB : ((ringOfIntegersBasis_4 i : 𝓞 F) : F) = integralBasis F i := by rw [integralBasis_apply]
      rw [hB, Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, ← Algebra.traceForm_apply, D,
          LinearMap.BilinForm.apply_dualBasis_left,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h2]
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    push_cast
    rw [← h1]
    field_simp
  let L1 : (μ → 𝓞 F) →+ ℝ := AddMonoidHom.mk' (fun x => ⟪z, algebraMapEq_9 x⟫_ℝ) fun a c => by
    rw [map_add, inner_add_right]
  let L2 : (μ → 𝓞 F) →+ ℝ := AddMonoidHom.mk'
      (fun x => ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℝ))
    fun a c => by simp [mul_add, Finset.sum_add_distrib]
  have hL : L1.toIntLinearMap = L2.toIntLinearMap := basisFree.ext fun j => by
    obtain ⟨b, i⟩ := j
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, L1, L2, basisFree,
        Pi.basis_apply]
    rw [← hbasis b i, Finset.sum_eq_single b]
    · simp [ringOfIntegersBasis_4]
    · intro b' _ hb'
      simp [hb']
    · simp
  have hallAux : ∀ x : μ → 𝓞 F, ⟪z, algebraMapEq_9 x⟫_ℝ = ∑ b, ((Algebra.trace ℚ F (m b * x b) : ℚ) : ℝ) :=
    fun x => LinearMap.congr_fun hL x
  refine ⟨m, ?_, ?_, ?_⟩
  · refine sub_eq_zero.mp (vEqZero_20 _ fun x => ?_)
    rw [inner_sub_left, euclideanSpaceEqTrace]
    apply Complex.ext
    · rw [Complex.sub_re, ← piLpInnerApplyEq, hallAux x, Complex.re_sum]
      simp
    · rw [Complex.sub_im, (Complex.conj_eq_iff_im.mp (conjSubm hz x)), Complex.im_sum]
      simp
  · intro b a
    obtain ⟨q', hq'⟩ := hSpanGtWithLp _ (⟨0, Pi.single b a, by simp⟩ :
        (w : 𝓞 F) • Pi.single b a ∈ iffLinIndepSubm y w)
    refine ⟨q', ?_⟩
    rw [hallAux, Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)] at hq'
    have e : (w : F) * m b * a = m b * (((w : 𝓞 F) • Pi.single b a : μ → 𝓞 F) b : 𝓞 F) := by
      simp; ring
    rw [e]
    exact_mod_cast hq'
  · intro t
    obtain ⟨q', hq'⟩ := hSpanGtWithLp _ (⟨t, 0, by simp⟩ : t • y ∈ iffLinIndepSubm y w)
    refine ⟨q', ?_⟩
    rw [hallAux] at hq'
    have : ((Algebra.trace ℚ F ((∑ b, m b * y b) * t) : ℚ) : ℝ) = ((q' : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, ← hq', Finset.sum_mul, map_sum]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [show ((t • y) b : F) = (t : F) * y b by simp]; ring_nf
    exact_mod_cast this
/-- 用反证法证明指数至少为一。 -/
theorem oneLeNorm_2 (δ : 𝓞 F) (hValueNonneg : δ ≠ 0) (hδ : localHeight δ ≤ 3 * cfAux_2 F)
    (traceAux_6 : ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F,
        (x' : F) = δ * x)
    (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) {L Y : ℝ} (hL : 0 ≤ L) (hY : ∀ i, localHeight (y i) ≤ Y)
    (hwk : (Fintype.card μ : ℝ) * Real.exp (L + Y) < w)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, localHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0)
    (z : EuclideanSpace ℂ (μ × (F →+* ℂ)))
    (hz : z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ))))
    (hSpanGtWithLp : ∀ x ∈ iffLinIndepSubm y w, ∃ q : ℤ, ⟪z, algebraMapEq_9 x⟫_ℝ = q) (hz0Aux : z ≠ 0) :
    1 ≤ w * Real.exp (3 * cfAux_2 F - L) * ‖z‖ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, rfl, hM, hN⟩ := euclideanSpaceTrace y hw z hz hSpanGtWithLp
  set r := ‖euclideanSpace_4 m‖
  have hm : ∀ b (σ : F →+* ℂ), ‖σ (m b)‖ ≤ r := fun b σ =>
    calc ‖σ (m b)‖ = ‖(euclideanSpace_4 m).ofLp (b, σ)‖ := by simp [euclideanSpace_4]
      _ ≤ r := PiLp.norm_apply_le _ _
  set e := Real.exp (3 * cfAux_2 F)
  have hNormEqExpLeExp : ∀ σ : F →+* ℂ, ‖σ (δ : F)‖ ≤ e :=
      fun σ => (normLeExp_18 δ σ).trans (Real.exp_le_exp.mpr hδ)
  have hPosIffNeZero : (0 : ℝ) < w := by exact_mod_cast hw
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hr : 0 ≤ r := norm_nonneg _
  have hExpEqBy_6 : w * e * r < Real.exp L := by
    have h1 : Real.exp (3 * cfAux_2 F - L) = e / Real.exp L := Real.exp_sub _ _
    rw [h1] at hlt
    have h2 : (w : ℝ) * e * r = w * (e / Real.exp L) * r * Real.exp L := by field_simp
    rw [h2]
    nlinarith [Real.exp_pos L]
  choose c hc using fun b => traceAux_6 _ (hM b)
  obtain ⟨n, hn⟩ := traceAux_6 _ hN
  have hCardEq_20 : ∀ σ : F →+* ℂ, ‖σ (n : F)‖ ≤ e * (Fintype.card μ * (r * Real.exp Y)) := fun σ => by
    rw [hn, map_mul, norm_mul, map_sum]
    refine mul_le_mul (hNormEqExpLeExp σ) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) he
    calc ∑ b, ‖σ (m b * y b)‖ ≤ ∑ _b : μ, r * Real.exp Y := Finset.sum_le_sum fun b _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (hm b σ) ((normLeExp_18 (y b) σ).trans (Real.exp_le_exp.mpr (hY b)))
              (norm_nonneg _) hr
      _ = Fintype.card μ * (r * Real.exp Y) := by simp [Finset.sum_const, Finset.card_univ]
  have finsuppSingle_53 : e * (Fintype.card μ * (r * Real.exp Y)) < 1 := by
    have hk : (0 : ℝ) ≤ Fintype.card μ := Nat.cast_nonneg _
    have h3 : w * (e * (Fintype.card μ * (r * Real.exp Y))) ≤
        Fintype.card μ * Real.exp (L + Y) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExpEqBy_6.le (Real.exp_pos Y).le) hk
      nlinarith
    by_contra h4
    rw [not_lt] at h4
    nlinarith
  have hn0Aux : n = 0 := by
    by_contra h
    have h1 := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe n)
      (fun h' => h ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mp h'))
    have h2 : house (n : F) ≤ e * (Fintype.card μ * (r * Real.exp Y)) :=
      (canonicalEmbedding.norm_le_iff _ _).mpr hCardEq_20
    linarith
  have hc0 : c = 0 := by
    refine hrel c (fun b => logBound_74 (c b) hL fun σ => ?_) ?_
    · rw [hc, map_mul, map_mul, norm_mul, norm_mul, map_natCast, Complex.norm_natCast]
      calc ‖σ (δ : F)‖ * (w * ‖σ (m b)‖) ≤ e * (w * r) :=
            mul_le_mul (hNormEqExpLeExp σ) (mul_le_mul_of_nonneg_left (hm b σ) hPosIffNeZero.le) (by positivity) he
        _ ≤ Real.exp L := by nlinarith
    · have : ((∑ b, c b * y b : 𝓞 F) : F) = 0 := by
        push_cast
        simp_rw [hc]
        calc ∑ b, (δ : F) * (w * m b) * y b = w * ((δ : F) * ∑ b, m b * y b) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := by rw [← hn, hn0Aux]; simp
      exact_mod_cast this
  have hm0 : m = 0 := funext fun b => by
    have h := hc b
    rw [hc0] at h
    have hLe_2 : (δ : F) ≠ 0 := by exact_mod_cast hValueNonneg
    have hw' : (w : F) ≠ 0 := by exact_mod_cast hw.ne'
    have h2 : (δ : F) * ((w : F) * m b) = 0 := by rw [← h]; simp
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hLe_2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hw'
    exact h4
  apply hz0Aux
  rw [hm0]
  ext p
  simp [euclideanSpace_4]
/-- 分情形证明所需的x存在。 -/
theorem existsIsUnitEval [Nonempty μ] (y : μ → 𝓞 F) {w : ℕ} (hw : 0 < w) {ρ : ℝ} (hρ : 0 < ρ)
    (hSpanGtWithLp : ∀ z ∈ Submodule.span ℝ (Set.range (algebraMapEq_9 (F := F) (μ := μ))), z ≠ 0 →
      (∀ x ∈ iffLinIndepSubm y w, ∃ q : ℤ, ⟪z, algebraMapEq_9 x⟫_ℝ = q) → 1 ≤ ρ * ‖z‖) :
    ∃ x : μ → μ → 𝓞 F, (∀ b, x b ∈ iffLinIndepSubm y w) ∧ (Matrix.of x).det ≠ 0 ∧ ∀ b i (σ : F →+* ℂ),
      ‖σ (x b i : F)‖ ≤ (2 * Fintype.card μ + 1) *
          ((Fintype.card μ * finrank ℚ F : ℕ) ^ 2 * ρ) := by
  classical
  set n := Fintype.card μ * finrank ℚ F
  have hk : 1 ≤ Fintype.card μ := Fintype.card_pos
  have hn : 1 ≤ n := Nat.mul_le_mul hk Module.finrank_pos
  obtain ⟨k, bN, hind, hknAux⟩ := cardBound_166 y w
  set bv : Fin k → EuclideanSpace ℂ (μ × (F →+* ℂ)) := fun i => algebraMapEq_9 (bN i : μ → 𝓞 F)
  have hspanA := toIntLinearMapEq y w bN
  have hSubmEq_31 : ∀ x ∈ iffLinIndepSubm y w, algebraMapEq_9 x ∈ Submodule.span ℤ (Set.range bv) := fun x hx => by
    rw [hspanA]; exact ⟨x, hx, rfl⟩
  have hcov := spanLeMul bv hind ρ fun z hz hz0Aux distMvPoly =>
    hSpanGtWithLp z (Submodule.span_mono (Set.range_subset_iff.mpr fun i =>
        Set.mem_range_self (bN i : μ → 𝓞 F)) hz) hz0Aux
      fun x hx => distMvPoly _ (hSubmEq_31 x hx)
  set R : ℝ := (n : ℝ) ^ 2 * ρ
  have hR : 0 < R := by positivity
  have hValueEqZero_15 : (k : ℝ) * √k * ρ / 2 ≤ R := by
    have h2 : (k : ℝ) ≤ n := by exact_mod_cast hknAux
    have h1 : √(k : ℝ) ≤ n := by
      rw [show (n : ℝ) = √((n : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    have : (k : ℝ) * √k ≤ n * n := mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by positivity)
    simp only [R]; nlinarith
  set T : ℝ := 2 * Fintype.card μ * R
  have hX : ∀ b : μ, T • algebraMapEq_9 (Pi.single b (1 : 𝓞 F)) ∈ Submodule.span ℝ (Set.range bv) :=
      fun b => by
    have h1 : algebraMapEq_9 ((w : 𝓞 F) • Pi.single b (1 : 𝓞 F)) ∈ Submodule.span ℝ (Set.range bv) :=
      Submodule.span_le_restrictScalars ℤ ℝ _ (hSubmEq_31 _ ⟨0, Pi.single b 1, by simp⟩)
    have h2 : algebraMapEq_9 ((w : 𝓞 F) • Pi.single b (1 : 𝓞 F)) =
        (w : ℝ) • algebraMapEq_9 (Pi.single b (1 : 𝓞 F)) := by
      rw [Nat.cast_smul_eq_nsmul (𝓞 F), map_nsmul, Nat.cast_smul_eq_nsmul ℝ]
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    have := Submodule.smul_mem _ (T / w) h1
    rwa [h2, smul_smul, div_mul_cancel₀ _ hw'] at this
  choose u hu hdist using fun b => hcov _ (hX b)
  have hu' : ∀ b, ∃ x ∈ iffLinIndepSubm y w, algebraMapEq_9 x = u b := fun b => by
    have := hu b; rw [hspanA] at this; exact this
  choose x hx hxu using hu'
  have hcoord : ∀ b i (σ : F →+* ℂ), ‖σ (x b i : F) - (if i = b then (T : ℂ) else 0)‖ ≤ R := by
    intro b i σ
    have h1 := PiLp.norm_apply_le (T • algebraMapEq_9 (Pi.single b (1 : 𝓞 F)) - u b) (i, σ)
    have hd := hdist b
    rw [← hxu b] at h1 hd
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) (h1.trans (hd.trans hValueEqZero_15))
    congr 1
    by_cases h : i = b
    · subst h; simp [aevalEq_204, Complex.real_smul]
    · simp [aevalEq_204, h]
  refine ⟨x, hx, ?_, fun b i σ => ?_⟩
  · intro hdetAux
    obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    set ψ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    have h0 : ((Matrix.of x).map ψ).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetAux, map_zero]
    refine det_ne_zero_of_sum_row_lt_diag (fun b => ?_) h0
    have hdiag : T - R ≤ ‖((Matrix.of x).map ψ) b b‖ := by
      have h1 := hcoord b b σ
      simp only [ite_true] at h1
      have h2 := norm_sub_norm_le (T : ℂ) (σ (x b b : F))
      rw [norm_sub_rev] at h2
      have hT : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [Matrix.map_apply, Matrix.of_apply, ψ, RingHom.coe_comp, Function.comp_apply]
      linarith
    have hoff : ∑ j ∈ Finset.univ.erase b, ‖((Matrix.of x).map ψ) b j‖ ≤
        ((Finset.univ.erase b).card : ℝ) * R := by
      calc _ ≤ ∑ _j ∈ Finset.univ.erase b, R := Finset.sum_le_sum fun j hj => by
            have h1 := hcoord b j σ
            simp only [Finset.ne_of_mem_erase hj, ite_false, sub_zero] at h1
            simpa [ψ] using h1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase b).card : ℝ) + 1 = Fintype.card μ := by
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ b)
    have : ((Finset.univ.erase b).card : ℝ) * R < T - R := by simp only [T]; nlinarith
    linarith
  · have h1 := hcoord b i σ
    have h2 := norm_sub_norm_le (σ (x b i : F)) (if i = b then (T : ℂ) else 0)
    have h3 : ‖(if i = b then (T : ℂ) else 0)‖ ≤ T := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp; positivity
    have : (2 * Fintype.card μ + 1 : ℝ) * R = T + R := by simp only [T]; ring
    rw [this]
    linarith
/-- 由多项式不等式推出对数非负。 -/
theorem logNonneg_50 : 0 ≤ Real.log (finrank ℚ F) ∧ 0 ≤ logRootDiscriminant F ∧
    1 + Real.log (finrank ℚ F) ≤ cfAux_2 F := by
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have hr : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  refine ⟨ha, hr, ?_⟩
  unfold cfAux_2
  nlinarith
/-- 由多项式不等式推出维数的上界。 -/
theorem finrankExpLeExp_2 : finrankExp F ≤ Real.exp (3 * cfAux_2 F) := by
  obtain ⟨ha, hr, _⟩ := logNonneg_50 (F := F)
  have hd : (finrank ℚ F : ℝ) = Real.exp (Real.log (finrank ℚ F)) :=
    (Real.exp_log (by exact_mod_cast Module.finrank_pos)).symm
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc finrankExp F = 2 * Real.exp (2 * Real.log (finrank ℚ F) + logRootDiscriminant F) := by
        rw [finrankExp, Real.exp_add, show 2 * Real.log (finrank ℚ F) = Real.log (finrank ℚ F) +
          Real.log (finrank ℚ F) by ring, Real.exp_add, ← hd]; ring
    _ ≤ Real.exp 1 * Real.exp (2 * Real.log (finrank ℚ F) + logRootDiscriminant F) := by gcongr
    _ ≤ Real.exp (3 * cfAux_2 F) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        unfold cfAux_2
        nlinarith
/-- 由多项式不等式推出指数的上界。 -/
theorem finrankLeExp_4 (k : ℕ) :
    (2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * Real.exp (3 * cfAux_2 F) ≤
      Real.exp (20 * (k + 1) * cfAux_2 F) := by
  obtain ⟨ha, hr, he⟩ := logNonneg_50 (F := F)
  have h1 : (2 * k + 1 : ℝ) ≤ Real.exp (2 * k) := by linarith [Real.add_one_le_exp (2 * (k : ℝ))]
  have h2 : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have h3 : (finrank ℚ F : ℝ) ≤ Real.exp (cfAux_2 F) := by
    rw [← Real.exp_log (show (0 : ℝ) < finrank ℚ F by exact_mod_cast Module.finrank_pos)]
    exact Real.exp_le_exp.mpr (by linarith)
  have h4 : ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * k + 2 * cfAux_2 F) := by
    rw [show 2 * (k : ℝ) + 2 * cfAux_2 F =
        (k + cfAux_2 F) + (k + cfAux_2 F) by ring, Real.exp_add,
      Real.exp_add, sq]
    push_cast
    have := mul_le_mul h2 h3 (Nat.cast_nonneg _) (Real.exp_pos _).le
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ _)]
  calc (2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * Real.exp (3 * cfAux_2 F)
      ≤ Real.exp (2 * k) * Real.exp (2 * k + 2 * cfAux_2 F) * Real.exp
          (3 * cfAux_2 F) := by gcongr
    _ = Real.exp (4 * k + 5 * cfAux_2 F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (20 * (k + 1) * cfAux_2 F) := Real.exp_le_exp.mpr (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
end EffectiveFormLiftCond_5
open EffectiveFormLiftCond_5 NumberField Module Arithmetic.AllDegreesForm Arithmetic.modularCard in
/-- 用外延性验证该结论。 -/
theorem isEmptyOrNonemptyIsEmptyElim : EffectiveFormLiftCond_5 := by
  intro hsdCore hsr μ _ _ F _ _ y w L Y hL hY hw hrel
  classical
  rcases isEmpty_or_nonempty μ with hμ | hμ
  · exact ⟨0, 0, by simp, fun b => isEmptyElim b⟩
  obtain ⟨δ, hValueNonneg, hδ, traceAux_6⟩ := hsdCore F
  obtain ⟨-, -, hfe⟩ := logNonneg_50 (F := F)
  have hLeTransEq_62 : 1 ≤ cfAux_2 F := le_trans (by linarith [(logNonneg_50 (F := F)).1]) hfe
  set k := Fintype.card μ
  set K : ℝ := 20 * (k + 1) * cfAux_2 F
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK : 20 ≤ K := by simp only [K]; nlinarith
  have hY0Aux : 0 ≤ Y := (Real.log_nonneg (le_max_left _ _)).trans (hY (Classical.arbitrary μ))
  have hPosIffNeZero : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; nlinarith
  have hLogLeR : (0 : ℝ) < w := by exact_mod_cast hPosIffNeZero
  have hExpEqExpLog_2 : Real.exp (L + Y + K) ≤ w := by
    rw [← Real.exp_log hLogLeR]; exact Real.exp_le_exp.mpr hw
  have hExpEqExpLeExp_2 : Real.exp K ≤ w := (Real.exp_le_exp.mpr (by linarith)).trans hExpEqExpLog_2
  have complexAux_8 : (k : ℝ) * Real.exp (L + Y) < w := by
    have : (k : ℝ) < Real.exp K := by
      linarith [Real.add_one_le_exp (k : ℝ),
          Real.exp_le_exp.mpr (show (k : ℝ) ≤ K by simp only [K]; nlinarith)]
    calc (k : ℝ) * Real.exp (L + Y) < Real.exp K * Real.exp (L + Y) :=
          mul_lt_mul_of_pos_right this (Real.exp_pos _)
      _ = Real.exp (L + Y + K) := by rw [← Real.exp_add]; ring_nf
      _ ≤ w := hExpEqExpLog_2
  set ρ := (w : ℝ) * Real.exp (3 * cfAux_2 F - L)
  have hρ : 0 < ρ := by positivity
  obtain ⟨x, hx, hdetAux, aevalAux_84⟩ := existsIsUnitEval y hPosIffNeZero hρ fun z hz hz0Aux distMvPoly =>
    oneLeNorm_2 δ hValueNonneg hδ traceAux_6 y hPosIffNeZero hL hY complexAux_8 hrel z hz distMvPoly hz0Aux
  set B := (2 * (k : ℝ) + 1) * (((k * finrank ℚ F : ℕ) : ℝ) ^ 2 * ρ)
  have hB : B ≤ w * Real.exp (K - L) := by
    have h := finrankLeExp_4 (F := F) k
    have : B = w * Real.exp (- L) * ((2 * k + 1) * ((k * finrank ℚ F : ℕ) : ℝ) ^ 2 *
        Real.exp (3 * cfAux_2 F)) := by
      simp only [B, ρ, sub_eq_add_neg, Real.exp_add]; ring
    rw [this, sub_eq_add_neg, Real.exp_add]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ w * Real.exp (-L))
    linarith
  have hcR := finrankExpLeExp_2 (F := F)
  have hFinrankExpEqUnfold : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  have hExpEqExpLeExp_4 : Real.exp (3 * cfAux_2 F) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by simp only [K]; nlinarith)
  choose t v hxv using hx
  choose c hc using fun b => hsr F (t b) (w : 𝓞 F) (by exact_mod_cast hPosIffNeZero.ne')
  have mulLeAdd : ∀ b i, (t b - c b * w) * y i + (w : 𝓞 F) * (v b i + c b * y i) = x b i := by
    intro b i; rw [hxv b]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hww : Real.exp (2 * Real.log w) = w * w := by rw [two_mul, Real.exp_add, Real.exp_log hLogLeR]
  have ht : ∀ b (σ : F →+* ℂ), ‖σ ((t b - c b * w : 𝓞 F) : F)‖ ≤ finrankExp F * w := fun b σ => by
    have h := hc b (InfinitePlace.mk σ)
    rw [InfinitePlace.apply, InfinitePlace.apply] at h
    simpa using h
  refine ⟨fun b => t b - c b * w, fun b i => v b i + c b * y i, ?_, fun b i => ⟨?_, ?_, ?_⟩⟩
  · have hM : (Matrix.of fun b i => (t b - c b * (w : 𝓞 F)) * y i + (w : 𝓞 F) *
        (v b i + c b * y i)) =
        Matrix.of x := Matrix.ext fun b i => mulLeAdd b i
    exact hM ▸ hdetAux
  · rw [mulLeAdd]
    refine logBound_74 _ (by linarith) fun σ => (aevalAux_84 b i σ).trans ?_
    rw [show Real.log w - L + K = Real.log w + (K - L) by ring, Real.exp_add, Real.exp_log hLogLeR]
    exact hB
  · refine logBound_74 _ (by linarith) fun σ => (ht b σ).trans ?_
    rw [hww]
    exact mul_le_mul_of_nonneg_right (hcR.trans (hExpEqExpLeExp_4.trans hExpEqExpLeExp_2)) hLogLeR.le
  · refine logBound_74 _ (by linarith) fun σ => ?_
    rw [hww]
    have hvAux : (w : F) * ((v b i + c b * y i : 𝓞 F) : F) =
        (x b i : F) - ((t b - c b * w : 𝓞 F) : F) * y i := by
      rw [← mulLeAdd b i]; push_cast; ring
    have h1 : (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ ≤ B + finrankExp F * w * Real.exp Y :=
      calc (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ =
            ‖σ ((w : F) * ((v b i + c b * y i : 𝓞 F) : F))‖ := by
            rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
        _ = ‖σ (x b i : F) - σ ((t b - c b * w : 𝓞 F) : F) * σ (y i : F)‖ := by
          rw [hvAux, map_sub, map_mul]
        _ ≤ ‖σ (x b i : F)‖ + ‖σ ((t b - c b * w : 𝓞 F) : F)‖ * ‖σ (y i : F)‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ B + finrankExp F * w * Real.exp Y :=
            (add_le_add) (aevalAux_84 b i σ) (mul_le_mul (ht b σ)
              ((normLeExp_18 (y i) σ).trans (Real.exp_le_exp.mpr (hY i))) (norm_nonneg _)
                  (mul_nonneg hFinrankExpEqUnfold hLogLeR.le))
    have hKL : Real.exp (K - L) ≤ w := (Real.exp_le_exp.mpr (by linarith)).trans hExpEqExpLeExp_2
    have hcY : finrankExp F * Real.exp Y ≤ w := by
      calc finrankExp F * Real.exp Y ≤ Real.exp K * Real.exp (L + Y) :=
            mul_le_mul (hcR.trans hExpEqExpLeExp_4) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (Real.exp_pos _).le
        _ = Real.exp (L + Y + K) := by rw [← Real.exp_add]; ring_nf
        _ ≤ w := hExpEqExpLog_2
    have h2 : (w : ℝ) * ‖σ ((v b i + c b * y i : 𝓞 F) : F)‖ ≤ w * (2 * w) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 hLogLeR
    have hw2Core : (2 : ℝ) ≤ w := by linarith [Real.add_one_le_exp K]
    nlinarith
end Arithmetic.VariantsCore.BelowCond
end
end

/- P.M21112 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open NumberField Module Arithmetic.AllDegreesForm
open AbcStatement (ht)
open Arithmetic.modularCard (localHeight)
open scoped nonZeroDivisors
namespace ArithAllDegreesFormCond_76
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出localHeight的上界。 -/
theorem logBound_46 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ v : InfinitePlace F, v (x : F) ≤ B) :
    localHeight x ≤ Real.log B := by
  unfold localHeight
  refine Real.log_le_log (by positivity) (max_le hB ?_)
  rw [house, pi_norm_le_iff_of_nonneg (by linarith)]
  intro φ
  rw [canonicalEmbedding.apply_at]
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)
/-- 改写后证明至多为一。 -/
theorem oneBound_9 (w : FinitePlace F) (t : 𝓞 F) : w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t
/-- 逐点定义elimAux_89。 -/
def elimAux_89 {φ : Type} (x : φ → F) : Option φ → F := fun i => i.elim 1 x
/-- 整理多项式得所需的n存在。 -/
theorem aevalEq_49 {φ : Type} [Fintype φ] (x : φ → F) :
    ∃ (n : ℕ) (y : Option φ → 𝓞 F), n ≠ 0 ∧ ∀ i, (y i : F) = n * elimAux_89 x i := by
  classical
  choose m hm _ hmi using fun f => exists_nat_le_mulHeight₁ (x f)
  have hnatCore : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  have hint : ∀ i, IsIntegral ℤ (((∏ f, m f : ℕ) : F) * elimAux_89 x i) := by
    intro i
    rcases i with _ | f
    · simpa [elimAux_89] using hnatCore (∏ f, m f)
    · have hsplit : ((∏ f, m f : ℕ) : F) * elimAux_89 x (some f) =
          ((∏ g ∈ Finset.univ.erase f, m g : ℕ) : F) * (m f * x f) := by
        rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ f)]
        simp only [elimAux_89, Option.elim, Nat.cast_mul]
        ring
      rw [hsplit]
      exact (hnatCore _).mul (hmi f)
  exact ⟨∏ f, m f, fun i => ⟨_, hint i⟩,
    Finset.prod_ne_zero_iff.mpr fun f _ => hm f, fun i => rfl⟩
/-- 逐点验证Height.mulHeight的上界。 -/
theorem heightBound_17 {φ : Type} [Fintype φ] (x : φ → F) :
    Height.mulHeight (elimAux_89 x) ≤ ∏ f, Height.mulHeight₁ (x f) := by
  classical
  have hx : ∀ f, (![x f, 1] : Fin 2 → F) ≠ 0 := fun f h => by simpa using congrFun h 1
  rw [Finset.prod_congr rfl fun f _ => Height.mulHeight₁_eq_mulHeight (x f),
      ← Height.mulHeight_fun_prod_eq hx]
  let selA : Option φ → φ → Fin 2 := fun i => i.elim (fun _ => 1) fun f g => if g = f then 0 else 1
  have : elimAux_89 x = (fun I : φ → Fin 2 => ∏ a, (![x a, 1] : Fin 2 → F) (I a)) ∘ selA := by
    funext i
    rcases i with _ | f
    · simp [elimAux_89, selA]
    · simp only [elimAux_89, Option.elim, Function.comp, selA]
      rw [Finset.prod_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
      simp
  rw [this]
  exact Height.mulHeight_comp_le _ _
/-- 逐点验证所需的K存在。 -/
theorem fractionalIdealEq_7 {φ : Type} [Fintype φ] (x : φ → F) : ∃ K : FractionalIdeal (𝓞 F)⁰ F,
    K ≠ 0 ∧ 1 ∈ K ∧
    (∀ f, x f ∈ K) ∧ (∀ k ∈ K, ∃ a : Option φ → 𝓞 F, k = a none + ∑ f, (a (some f) : F) * x f) ∧
    1 ≤ ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) ∧
    ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) * ∏ v : InfinitePlace F,
        (⨆ i, v (elimAux_89 x i)) ^ v.mult =
      Height.mulHeight (elimAux_89 x) := by
  classical
  obtain ⟨n, y, hn, hy⟩ := aevalEq_49 x
  have hAddBound_16 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hyneCore : (fun i => (y i : F)) ≠ 0 :=
      fun h => hAddBound_16 (by simpa [hy, elimAux_89] using congrFun h none)
  have hy_ne : y ≠ 0 := fun h => hyneCore (by funext i; simp [h])
  set S := Ideal.span (Set.range y) with hSdef
  have hy0 : y none = (n : 𝓞 F) := RingOfIntegers.ext (by rw [hy]; simp [elimAux_89])
  have hnS : (n : 𝓞 F) ∈ S := hy0 ▸ Ideal.subset_span ⟨none, rfl⟩
  have hS : S ≠ ⊥ := fun h => hAddBound_16 (by
    have h0 : (n : 𝓞 F) = 0 := by simpa [h] using hnS
    simpa using congrArg (fun t : 𝓞 F => (t : F)) h0)
  set K : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (S : FractionalIdeal (𝓞 F)⁰ F)
    with hLogEq_4
  have hmem : ∀ k, k ∈ K ↔ ∃ t ∈ S, k = (n : F)⁻¹ * algebraMap (𝓞 F) F t := by
    intro k
    rw [hLogEq_4, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have hSPos : 0 < Ideal.absNorm S := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hSLeMul : Ideal.absNorm S ≤ n ^ finrank ℚ F := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    refine Nat.le_of_dvd ?_ (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_le.mpr (by simpa using hnS)))
    rw [Ideal.absNorm_span_natCast]
    positivity
  have hK : FractionalIdeal.absNorm K = ((n : ℚ)⁻¹) ^ finrank ℚ F * Ideal.absNorm S := by
    have h1 : ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) := by simp
    rw [hLogEq_4, map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, h1,
      Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]
  have hFractionalIdealEqFinrank : ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) =
      (n : ℝ) ^ finrank ℚ F / Ideal.absNorm S := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [map_inv₀, hK]
    push_cast
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLogEq_4]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hAddBound_16))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hS)
  · exact (hmem 1).mpr ⟨_, hnS, by simp [hAddBound_16]⟩
  · intro f
    refine (hmem _).mpr ⟨y (some f), Ideal.subset_span ⟨some f, rfl⟩, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap, hy]
    simp [elimAux_89, hAddBound_16]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := (hmem k).mp hk
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine ⟨c, ?_⟩
    rw [map_sum]
    simp only [map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, hy, Fintype.sum_option, elimAux_89, Option.elim]
    field_simp
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [hFractionalIdealEqFinrank, le_div_iff₀ (by exact_mod_cast hSPos), one_mul]
    exact_mod_cast hSLeMul
  · have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy_ne
    have hfunCore : (n : F) • elimAux_89 x = fun i => ((y i : 𝓞 F) : F) := funext fun i => by simp [hy]
    rw [← Height.mulHeight_smul_eq_mulHeight (elimAux_89 x) hAddBound_16, hfunCore, NumberField.mulHeight_eq hyneCore]
    have hsup : ∀ v : InfinitePlace F, (⨆ i, v (y i : F)) = n * ⨆ i, v (elimAux_89 x i) := by
      intro v
      simp_rw [hy, map_mul]
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp
    simp_rw [hsup, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hFractionalIdealEqFinrank]
    have hSR : (0 : ℝ) < Ideal.absNorm S := by exact_mod_cast hSPos
    have hfin' : ∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F) = (Ideal.absNorm S : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hfin
    rw [hfin']
    field_simp
/-- 整理多项式得对数恒等式。 -/
theorem logEq_110 : Real.log (finrankExp F) =
    Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finrankExp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring
/-- 由div_nonneg推出logRootDiscriminant非负。 -/
theorem valueNonneg_11 : 0 ≤ logRootDiscriminant F := by
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 验证对数的上界。 -/
theorem logBound_431 : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤ cfAux_2 F := le_rfl
/-- 改写后证明维数为正。 -/
theorem valuePos_38 : 0 < finrankExp F := by
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finrankExp]
  positivity
/-- 由多项式不等式推出指数的上界。 -/
theorem expStrictBound_10 : (9 : ℝ) < Real.exp 3 ∧ (36 : ℝ) < Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3, h4]
  constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3,
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 4]
/-- 由线性关系推出对数的上界。 -/
theorem logLeMul_16 : Real.log (9 * finrankExp F ^ 2) ≤ 4 * cfAux_2 F := by
  have hc := valuePos_38 (F := F)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, logEq_110]
  have pointsAux_13 : Real.log 9 + 2 * Real.log 2 < 4 := by
    rw [show Real.log 9 + 2 * Real.log 2 = Real.log 36 by
      rw [show (36 : ℝ) = 9 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                                         Real.log_pow]; push_cast; ring]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_10.2
  have := logBound_431 (F := F)
  push_cast
  linarith [valueNonneg_11 (F := F)]
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeAdd_18 (k : ℕ) : Real.log ((9 + k) * finrankExp F) ≤ (k + 5) * cfAux_2 F := by
  have hc := valuePos_38 (F := F)
  rw [Real.log_mul (by positivity) hc.ne', logEq_110]
  have hk : Real.log (9 + k) ≤ Real.log 9 + k := by
    calc Real.log (9 + k) ≤ Real.log (9 * (1 + k)) :=
          Real.log_le_log (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      _ = Real.log 9 + Real.log (1 + k) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 9 + k := by linarith [Real.log_le_sub_one_of_pos
                                 (by positivity : (0 : ℝ) < 1 + k)]
  have h9Aux : Real.log 9 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_10.1
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE := logBound_431 (F := F)
  have hE1 : 1 ≤ cfAux_2 F := by
    linarith [Real.log_natCast_nonneg (finrank ℚ F), valueNonneg_11 (F := F)]
  have : (k : ℝ) + 3 ≤ (k + 3) * cfAux_2 F := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith [valueNonneg_11 (F := F)]
/-- 化简后证明差的上界。 -/
theorem subLeMax (v : InfinitePlace F) (a b : F) : v (a - b) ≤ v a + v b := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _
/-- 化简后证明和式的上界。 -/
theorem sumBound_80 {φ : Type} [Fintype φ] (v : InfinitePlace F) (z : φ → F) : v (∑ f, z f) ≤ ∑ f,
    v (z f) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sum]
  exact norm_sum_le _ _
/-- 由多项式不等式推出维数至少为一。 -/
theorem oneBound_102 : 1 ≤ finrankExp F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp valueNonneg_11
  rw [finrankExp]
  nlinarith [one_le_pow₀ (n := 2) hd]
/-- 改写后证明乘积恒等式。 -/
theorem heightEqExp {φ : Type} [Fintype φ] (x : φ → F) :
    ∏ f, Height.mulHeight₁ (x f) = Real.exp (finrank ℚ F * ∑ f, ht (x f)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [AbcStatement.ht, mul_div_cancel₀ _ hd, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 (x : F) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
end ArithAllDegreesFormCond_76
open ArithAllDegreesFormCond_76 in
/-- 清分母后证明该结论。 -/
theorem hcoverFractionalIdeal : ArithAllDegreesFormCond_76 := by
  intro hcover hbal_2 F _ _ φ _ x
  classical
  obtain ⟨K, hK0, h1K, hxK, hrep, hN1, wittVector_115⟩ := fractionalIdealEq_7 x
  set FderivCond : ℝ := ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) with fderivCondFractionalIdeal
  set H := ∑ f, ht (x f) with hP3
  set c := finrankExp F with hCEqAdd
  set m : InfinitePlace F → ℝ := fun v => ⨆ i, v (elimAux_89 x i) with hMEqAdd
  have hc : 0 < c := valuePos_38
  have hd : 0 < finrank ℚ F := finrank_pos
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun f _ => valNonneg2 (x f)
  have hm1 : ∀ v, 1 ≤ m v := fun v => Finite.le_ciSup_of_le none (by simp [elimAux_89])
  have hmxCore : ∀ v f, v (x f) ≤ m v := fun v f => Finite.le_ciSup_of_le (some f) le_rfl
  have hP1 : 1 ≤ ∏ v : InfinitePlace F, m v ^ v.mult := by
    exact Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hm1 v)
  have hInfinitePlaceEqBy_2 : FderivCond * ∏ v : InfinitePlace F, m v ^ v.mult ≤ Real.exp (finrank ℚ F * H) := by
    rw [wittVector_115, ← heightEqExp]
    exact heightBound_17 x
  have hIdealDistinct_3 : 0 ≤ FderivCond := by linarith
  have hIdealEqPosOfNeZero_2 : FderivCond ≤ Real.exp (finrank ℚ F * H) := le_trans (le_mul_of_one_le_right hIdealDistinct_3 hP1) hInfinitePlaceEqBy_2
  set s : ℝ := FderivCond ^ ((finrank ℚ F : ℝ)⁻¹) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have realAux_43 : s ≤ Real.exp H := by
    calc s ≤ Real.exp (finrank ℚ F * H) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow hIdealDistinct_3 hIdealEqPosOfNeZero_2 (by positivity)
      _ = Real.exp H := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have hInfinitePlaceEq_13 : ∏ _v : InfinitePlace F, s ^ _v.mult = FderivCond := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hsdef,
        Real.rpow_inv_natCast_pow hIdealDistinct_3 hd.ne']
  have hI0 : K⁻¹ ≠ 0 := inv_ne_zero hK0
  have hI : ∀ z ∈ K⁻¹, ∀ k ∈ K, ∃ t : 𝓞 F, (t : F) = z * k := fun z hz k hk => by
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff hK0).mp hz k hk)
    exact ⟨t, ht⟩
  obtain ⟨u, hIntegerEq_2, hu⟩ := hbal_2 F K⁻¹ (fun _ => s) hI0 (fun _ => by positivity) hInfinitePlaceEq_13.symm.le
  obtain ⟨U, hU⟩ := hI u hIntegerEq_2 1 h1K
  rw [mul_one] at hU
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hU0Aux : U ≠ 0 := by
    rintro rfl
    have := (hu v₀).1
    simp only [← hU, map_zero] at this
    nlinarith
  have independentAux_3 : (U : F) ≠ 0 := by exact_mod_cast hU0Aux
  have hJ0Aux : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr independentAux_3) hK0
  have hKn : FractionalIdeal.absNorm K ≠ 0 := by rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
  have hIdealEq_28 : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K) :
      ℚ) : ℝ) ≤
      ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
    have hFractionalIdealEq : FderivCond = (((FractionalIdeal.absNorm K : ℚ) : ℝ))⁻¹ := by
      rw [fderivCondFractionalIdeal, map_inv₀]; push_cast; rfl
    have hCoefficientNormEqMulPos : (0 : ℝ) < ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
      have := FractionalIdeal.absNorm_nonneg K
      exact_mod_cast lt_of_le_of_ne this (Ne.symm hKn)
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F), Rat.cast_mul,
        ← InfinitePlace.prod_eq_abs_norm]
    calc (∏ v : InfinitePlace F, v (U : F) ^ v.mult) * ((FractionalIdeal.absNorm K : ℚ) : ℝ)
        ≤ (∏ v : InfinitePlace F, (3 * c * s) ^ v.mult) *
            ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
          gcongr with v
          rw [hU]
          exact (hu v).2
      _ = ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
          simp_rw [mul_pow (3 * c) s]
          rw [Finset.prod_mul_distrib, hInfinitePlaceEq_13, hFractionalIdealEq, mul_assoc, inv_mul_cancel₀ hCoefficientNormEqMulPos.ne', mul_one]
  obtain ⟨Mf, hMJ, hM⟩ := hbal_2 F _ (fun _ => 3 * c) hJ0Aux (fun _ => by positivity) hIdealEq_28
  obtain ⟨k, hKBound, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hMJ
  obtain ⟨M, hMk⟩ := hI u hIntegerEq_2 k hKBound
  rw [← hU] at hMk
  obtain ⟨a, rfl⟩ := hrep k hKBound
  set N : InfinitePlace F → ℝ := fun v => Real.exp H / m v with hXEq_2
  have hNpos : ∀ v, 0 < N v := fun v => div_pos (Real.exp_pos _) (by linarith [hm1 v])
  have hInfinitePlaceEqBy : FderivCond ≤ ∏ v : InfinitePlace F, N v ^ v.mult := by
    have hP0 : 0 < ∏ v : InfinitePlace F, m v ^ v.mult := by linarith
    simp_rw [hXEq_2, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
        ← Real.exp_nat_mul,
      le_div_iff₀ hP0]
    exact hInfinitePlaceEqBy_2
  choose isUnitMemMaximalIdeal hcoverHNpos huf using fun f => hcover F K⁻¹ N hI0 hNpos hInfinitePlaceEqBy
      (mixedEmbedding F (a (some f) : F))
  choose t₀ ht₀ using fun f => hI (isUnitMemMaximalIdeal f) (hcoverHNpos f) 1 h1K
  choose t ht using fun f => hI (isUnitMemMaximalIdeal f) (hcoverHNpos f) (x f) (hxK f)
  set g : φ → 𝓞 F := fun f => a (some f) - t₀ f with hgdef
  set μ : 𝓞 F := a none + ∑ f, t f with fractionalIdeal_5
  have hg : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ c * N v := by
    intro v f
    have := huf f v
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at this
    simpa [hgdef, ht₀] using this
  have hgx : ∀ (v : InfinitePlace F) f, v ((g f : F) * x f) ≤ c * Real.exp H := by
    intro v f
    rw [map_mul]
    calc v (g f : F) * v (x f) ≤ c * N v * m v :=
          mul_le_mul (hg v f) (hmxCore v f) (by positivity) (mul_pos hc (hNpos v)).le
      _ = c * Real.exp H := by
          rw [hXEq_2]
          field_simp [(by linarith [hm1 v] : m v ≠ 0)]
  have heq : (M : F) = U * (∑ f, (g f : F) * x f + μ) := by
    rw [hMk, fractionalIdeal_5, hgdef]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ht₀, ht, mul_one]
    ring
  have hu' : ∀ v : InfinitePlace F, c * s ≤ v (U : F) ∧ v (U : F) ≤ 3 * c * s := fun v => hU ▸ hu v
  have hM' : ∀ v : InfinitePlace F, c * (3 * c) ≤ v (M : F) ∧ v (M : F) ≤ 3 * c * (3 * c) :=
      fun v => hMk ▸ hM v
  have hc1 : 1 ≤ c := oneBound_102
  have heH : 1 ≤ Real.exp H := Real.one_le_exp hH0
  set B : ℝ := (9 + Fintype.card φ) * c * Real.exp H with hBdefCore
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 9 + Fintype.card φ := by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
    rw [hBdefCore]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hLogBound_43 : Real.log B ≤ H + (Fintype.card φ + 5) * cfAux_2 F := by
    rw [hBdefCore, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [logLeAdd_18 (F := F) (Fintype.card φ)]
  have hCBd2 : c * Real.exp H ≤ B := by
    rw [hBdefCore, mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
        (by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)])
  have hPolyEq_2 : ∀ v : InfinitePlace F, v (U : F) ≤ B := fun v => by
    rw [hBdefCore]
    calc v (U : F) ≤ 3 * c * s := (hu' v).2
      _ ≤ 3 * c * Real.exp H := by gcongr
      _ ≤ _ := by gcongr; linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  have hgB : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ B := fun v f => by
    refine (hg v f).trans (le_trans ?_ hCBd2)
    rw [hXEq_2]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (hm1 v)) hc.le
  have hμB : ∀ v : InfinitePlace F, v (μ : F) ≤ B := fun v => by
    have hμ : (μ : F) = M / U - ∑ f, (g f : F) * x f := by
      rw [heq]
      field_simp
      ring
    have hvU : 0 < v (U : F) := by nlinarith [(hu' v).1]
    calc v (μ : F) ≤ v ((M : F) / U) + v (∑ f, (g f : F) * x f) := by
          rw [hμ]; exact subLeMax _ _ _
      _ ≤ 9 * c + Fintype.card φ * (c * Real.exp H) := by
        gcongr
        · rw [map_div₀, div_le_iff₀ hvU]
          nlinarith [(hu' v).1, (hM' v).2]
        · calc v (∑ f, (g f : F) * x f) ≤ ∑ f, v ((g f : F) * x f) := sumBound_80 _ _
            _ ≤ ∑ _f : φ, c * Real.exp H := Finset.sum_le_sum fun f _ => hgx v f
            _ = _ := by simp
      _ ≤ B := by
        rw [hBdefCore]
        nlinarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  refine ⟨g, U, M, μ, hU0Aux, ?_, ?_, ?_, heq, ?_⟩
  · rintro rfl
    have := (hM' v₀).1
    simp only [map_zero] at this
    nlinarith
  · refine (logBound_46 (B := 9 * c ^ 2) (by nlinarith) fun v => ?_).trans logLeMul_16
    nlinarith [(hM' v).2]
  · intro z hz
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hz
    refine le_trans (logBound_46 hB1 fun v => ?_) hLogBound_43
    rcases hz with rfl | rfl | ⟨f, rfl⟩
    · exact hPolyEq_2 v
    · exact hμB v
    · exact hgB v f
  · intro w f
    obtain ⟨r, hr⟩ := hI u hIntegerEq_2 (x f) (hxK f)
    rw [hU, ← hr]
    exact oneBound_9 w r
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
end

/- P.M75867 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF Module
namespace ToRealInvInvNeTop
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FMS.{0} ℚ)
/-- 取LeftMulMatrixCarrier为n → M.W。 -/
def LeftMulMatrixCarrier (_b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ) : Type := n → M.W
/-- 给出AddCommGroup的实例。 -/
instance : AddCommGroup (LeftMulMatrixCarrier b M) := inferInstanceAs (AddCommGroup (n → M.W))
/-- 给出Module的实例。 -/
instance : Module ℚ (LeftMulMatrixCarrier b M) := inferInstanceAs (Module ℚ (n → M.W))
/-- 由arActA构造endAux_14。 -/
def endAux_14 : 𝔽 →+* Module.End ℚ (LeftMulMatrixCarrier b M) where
  toFun a := arAct M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, arActEqMap]; rfl
  map_mul' a c := by rw [map_mul, arAct12]; rfl
  map_zero' := by rw [map_zero, arEqZero2]; rfl
  map_add' a c := by rw [map_add, arAct26]; rfl
/-- 给出Module的实例。 -/
instance : Module 𝔽 (LeftMulMatrixCarrier b M) := Module.compHom _ (endAux_14 b M)
/-- 给出IsScalarTower的实例。 -/
instance : IsScalarTower ℚ 𝔽 (LeftMulMatrixCarrier b M) :=
  ⟨fun q a w => by
    change (arAct M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (arAct M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, arAct22]
    rfl⟩
variable {ι κ : Type}
/-- 逐点定义mat137。 -/
def mat137 (y : ι → LeftMulMatrixCarrier b M) : ι × n → M.W := fun p => y p.1 p.2
/-- 逐点定义leftMulMatrixAux。 -/
def leftMulMatrixAux (x : ι × n → M.W) : ι → LeftMulMatrixCarrier b M := fun i k => x (i, k)
/-- 由leftMulMatrixAux构造toFunMapAdd_9。 -/
def toFunMapAdd_9 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → LeftMulMatrixCarrier b M) where
  toFun := leftMulMatrixAux b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- 由A.restrictScalars构造submAux_197。 -/
def submAux_197 (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (toFunMapAdd_9 b M ι)
/-- 由定义得属于submAux_197。 -/
theorem submIff_27 {A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} {x : ι × n → M.W} :
    x ∈ submAux_197 b M A ↔ leftMulMatrixAux b M x ∈ A := Iff.rfl
/-- 逐点验证mat137恒等式。 -/
theorem matrixEqArithAction_3 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → LeftMulMatrixCarrier b M) :
    mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) = arAct M.W (funcGtCardEq b t) (mat137 b M y) := by
  funext p
  calc mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : LeftMulMatrixCarrier b M) := rfl
    _ = ∑ i, ∑ l, funcGtCardEq b t p (i, l) • mat137 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : LeftMulMatrixCarrier b M))
        Finset.univ).trans rfl
    _ = arAct M.W (funcGtCardEq b t) (mat137 b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => funcGtCardEq b t p q • mat137 b M y q).symm.trans rfl
/-- 由hy推出submAux_197的上界。 -/
theorem submIff_19 {A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} : submAux_197 b M A ≤ submAux_197 b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (mat137 b M y) hy, fun h _ hx => h hx⟩
/-- 逐点验证submAux_197恒等式。 -/
theorem botEq_14 : submAux_197 b M (⊥ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊥ := by
  ext x
  rw [submIff_27, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl
/-- 由eq_top_iff.2推出submAux_197恒等式。 -/
theorem topEq_16 : submAux_197 b M (⊤ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top
/-- 用外延性验证交恒等式。 -/
theorem submEq_33 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (A ⊓ B) = submAux_197 b M A ⊓ submAux_197 b M B := by
  ext x
  exact Iff.rfl
/-- 用外延性验证并恒等式。 -/
theorem submEq_39 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (A ⊔ B) = submAux_197 b M A ⊔ submAux_197 b M B := by
  ext x
  rw [submIff_27, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨mat137 b M y, hy, mat137 b M z, hz, congrArg (mat137 b M) e⟩
  · rintro ⟨u, hu, v, hvAux, rfl⟩
    exact ⟨leftMulMatrixAux b M u, hu, leftMulMatrixAux b M v, hvAux, rfl⟩
/-- 用外延性验证submAux_197恒等式。 -/
theorem submEq_43 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (A.map (arAct (LeftMulMatrixCarrier b M) t)) =
        (submAux_197 b M A).map (arAct M.W (funcGtCardEq b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨mat137 b M y, hy, ?_⟩
    rw [← matrixEqArithAction_3, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨leftMulMatrixAux b M z, hz, congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M z))⟩
/-- 用外延性验证submAux_197恒等式。 -/
theorem submEq_38 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → LeftMulMatrixCarrier b M)) :
    submAux_197 b M (B.comap (arAct (LeftMulMatrixCarrier b M) t)) =
        (submAux_197 b M B).comap (arAct M.W (funcGtCardEq b t)) := by
  ext x
  have e := congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)
/-- 组合各分量定义submAux_455。 -/
def submAux_455 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → LeftMulMatrixCarrier b M) := {
  carrier := {y | mat137 b M y ∈ S}, add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← matrixEqArithAction_3, actE, arEqEval] at h
    exact h }
/-- 用外延性验证submAux_197恒等式。 -/
theorem submEqS_3 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        submAux_197 b M (submAux_455 b M S hS) = S := by
  ext x
  exact Iff.rfl
/-- 改写后证明SmBotInfBotMem。 -/
theorem rangeGt : SmBotInfBotMem 𝔽 (LeftMulMatrixCarrier b M) fun ι => {A | submAux_197 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change submAux_197 b M ⊥ ∈ M.D (ι × n)
    rw [botEq_14]
    exact M.bot_mem _
  inf_mem hA hB := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_33]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_39]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_43]
    exact M.map_mem _ hA
  aMemComap t _ hB := by
    change submAux_197 b M _ ∈ M.D _
    rw [submEq_38]
    exact M.comap_mem _ hB
/-- 逐点定义submSystem_9。 -/
def submSystem_9 : SMS.{0} 𝔽 := SMS.srMap (LeftMulMatrixCarrier b M) (fun ι => {A | submAux_197 b M A ∈ M.D (ι × n)})
    (rangeGt b M)
/-- 取subAux_151为⟨submAux_197 b M A.1, A.2⟩。 -/
def subAux_151 (A : (submSystem_9 b M).Sub ι) : M.Sub (ι × n) := ⟨submAux_197 b M A.1, A.2⟩
variable [Fintype ι] [Fintype κ]
/-- 由submIff_19推出subAux_151的上界。 -/
theorem iffSubmIff_2 {A B : (submSystem_9 b M).Sub ι} : subAux_151 b M A ≤ subAux_151 b M B ↔
    A ≤ B :=
  submIff_19 b M
/-- 由iffSubmIff_2推出Monotone。 -/
theorem monotoneAux_47 : Monotone (subAux_151 b M (ι := ι)) :=
  fun _ _ h => (iffSubmIff_2 b M).2 h
/-- 用外延性验证并恒等式。 -/
theorem subtypeSubmEqEq_7 (A B : (submSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊔ B) = subAux_151 b M A ⊔ subAux_151 b M B :=
        Subtype.ext (submEq_39 b M A.1 B.1)
/-- 用外延性验证交恒等式。 -/
theorem subtypeSubmEqEq_8 (A B : (submSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊓ B) = subAux_151 b M A ⊓ subAux_151 b M B :=
        Subtype.ext (submEq_33 b M A.1 B.1)
/-- 用外延性验证subAux_151恒等式。 -/
theorem submSystemEqBot_4 : subAux_151 b M (⊥ : (submSystem_9 b M).Sub ι) = ⊥ :=
  Subtype.ext (botEq_14 b M)
/-- 用外延性验证subAux_151恒等式。 -/
theorem submSystemEqTop_2 : subAux_151 b M (⊤ : (submSystem_9 b M).Sub ι) = ⊤ :=
  Subtype.ext (topEq_16 b M)
/-- 用外延性验证subAux_151恒等式。 -/
theorem subtypeSubmEqEq_6 (t : Matrix κ ι 𝔽) (A : (submSystem_9 b M).Sub ι) :
    subAux_151 b M (A.map t) = (subAux_151 b M A).map (funcGtCardEq b t) :=
        Subtype.ext (submEq_43 b M t A.1)
/-- 用外延性验证subAux_151恒等式。 -/
theorem comapSubmEq_73 (t : Matrix κ ι 𝔽) (B : (submSystem_9 b M).Sub κ) :
    subAux_151 b M (B.comap t) = (subAux_151 b M B).comap (funcGtCardEq b t) :=
        Subtype.ext (submEq_38 b M t B.1)
/-- 改写后证明submAux_197的上界。 -/
theorem submBound_55 [DecidableEq ι] (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) (a : 𝔽) :
    (submAux_197 b M A).map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ submAux_197 b M A := by
  rw [← submEq_43]
  refine (submIff_19 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [actE, arEqEval]
  exact A.smul_mem a hy
/-- 由submBound_55推出subAux_151的上界。 -/
theorem matrixBound_203 [DecidableEq ι] (A : (submSystem_9 b M).Sub ι) (a : 𝔽) :
    (subAux_151 b M A).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ subAux_151 b M A :=
  submBound_55 b M A.1 a
/-- 用外延性验证所需的S'存在。 -/
theorem sEq_52 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', subAux_151 b M S' = S :=
  ⟨⟨submAux_455 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (submEqS_3 b M S.1 hS)) S.2⟩,
    Subtype.ext (submEqS_3 b M S.1 hS)⟩
/-- 改写后证明B.map的上界。 -/
theorem bBound_15 {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.relBd2 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toMSys.relE (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toMSys.relBd B fun x hx => hA k ⟨x, hx, rfl⟩)
/-- 由sEq_52推出所需的B'存在。 -/
theorem bEq_21 {A : ℕ → (submSystem_9 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (subAux_151 b M (A k)) B + M.rel B (subAux_151 b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', subAux_151 b M B' = B := by
  classical
  exact sEq_52 b M B fun a =>
      bBound_15 M (fun k => matrixBound_203 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
/-- 由2推出基数非零。 -/
theorem cardNeZero_10 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
include b in
omit [DecidableEq n] in
/-- 由index_nonempty推出基数不等。 -/
theorem cardDistinct_2 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)
variable (n) in
omit [DecidableEq n] in
/-- 改写后证明上确界不等。 -/
theorem eNNRealMulISupNe {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (cardNeZero_10 n)])
/-- 由Fintype.card构造cardRel。 -/
def cardRel (A B : (submSystem_9 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M A) (subAux_151 b M B)
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明SMSMap2。 -/
theorem towGt : SMSMap2 (submSystem_9 b M) fun A B => cardRel b M A B where
  relEqZero h := by rw [cardRel, M.rel_eq_zero_of_le ((iffSubmIff_2 b M).2 h), mul_zero]
  hRelE A B := by rw [cardRel, cardRel, subtypeSubmEqEq_8, M.rel_inf]
  rel_add h h' := by
    rw [cardRel, cardRel, cardRel,
        M.rel_add ((iffSubmIff_2 b M).2 h) ((iffSubmIff_2 b M).2 h'),
      mul_add]
  rel_map t A B := by rw [cardRel, cardRel, subtypeSubmEqEq_7, subtypeSubmEqEq_6, comapSubmEq_73,
                        M.rel_map]
/-- 逐点定义submSystemCardRel。 -/
def submSystemCardRel : MSys.{0} 𝔽 := MSys.srMap (submSystem_9 b M) (fun A B => cardRel b M A B)
    (towGt b M)
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明StrictMap2。 -/
theorem strictMulEqZero : StrictMap2 (submSystemCardRel b M) where
  strict h := (iffSubmIff_2 b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (cardNeZero_10 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => subAux_151 b M (A k))
            ((monotoneAux_47 b M).comp mono)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A k)) (subAux_151 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => subAux_151 b M (A k))
          ((monotoneAux_47 b M).comp_antitone anti)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A 0)) (subAux_151 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (cardDistinct_2 b) (FMS.relNe _ _)
/-- 由FMS.srMap构造leftMulMatrixAux_2。 -/
def leftMulMatrixAux_2 : FMS.{0} 𝔽 := FMS.srMap (submSystemCardRel b M) (strictMulEqZero b M)
omit [Fintype κ] in
/-- 改写后证明秩恒等式。 -/
theorem cardEq_110 (S : (leftMulMatrixAux_2 b M).Sub ι) :
    FMS.rank (subAux_151 b M S) = Fintype.card n * FMS.rank S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M S) (subAux_151 b M ⊥)).toReal
  rw [submSystemEqBot_4, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl
/-- 由toFun构造toFunMapSup。 -/
def toFunMapSup : BasisBoundedLatticeHomSubActData b M (leftMulMatrixAux_2 b M) where
  e _ _ :=
    { toFun := subAux_151 b M
      map_sup' := subtypeSubmEqEq_7 b M
      map_inf' := subtypeSubmEqEq_8 b M
      map_top' := submSystemEqTop_2 b M
      map_bot' := submSystemEqBot_4 b M }
  logAbs S := cardEq_110 b M S
  map t S := subtypeSubmEqEq_6 b M t S
  comap t S := comapSubmEq_73 b M t S
  gEqInl S hS := sEq_52 b M S hS
end ToRealInvInvNeTop
open ToRealInvInvNeTop in
/-- 由toFunMapSup推出BasisCond。 -/
theorem basisCond : BasisCond :=
  fun _ _ _ _ _ _ b M => ⟨leftMulMatrixAux_2 b M, ⟨toFunMapSup b M⟩⟩
end Arithmetic.AllDegreesForm
end
end
