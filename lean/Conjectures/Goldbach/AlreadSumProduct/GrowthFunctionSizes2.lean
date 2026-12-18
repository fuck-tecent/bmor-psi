import Conjectures.Goldbach.AlreadSumProduct.LocalValuationBounds
import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes
import Conjectures.Goldbach.AlreadSumProduct.WittTaylorExpansion2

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

/-! 用增长函数约束多项式的次数和系数。在正特征下检验一次转移所需的代换。把一次转移的条件化为整环上的关系。 -/

/- P.M26415 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open MvPolynomial
namespace AlgNumbersPlaceCond_4
/-- 证明 derivationAux_2 c x (X v) = Sum.elim c x v。 -/ theorem derivationEqElim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    derivationAux_2 c x (X v) = Sum.elim c x v := by
  simp [derivationAux_2]
/-- 证明 derivationAux_2 c x (C a) = a。 -/ theorem derivationEqMvPoly {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    derivationAux_2 c x (C a) = a := by
  simp [derivationAux_2]
/-- 选取满足条件的自然数 K₀。 -/ theorem evalDistinct_8 {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          derivationAux_2 c' x Q = (c' none * x (.inl none)) ^ K * derivationAux_2 c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, derivationEqElim, derivationEqMvPoly, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨midCl, hKpAux⟩ := hp
    obtain ⟨sa37, hKq⟩ := hq
    refine ⟨max midCl sa37, fun K hK => ?_⟩
    obtain ⟨ToRToREqCond, hQp⟩ := hKpAux K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := hKq K ((le_max_right _ _).trans hK)
    refine ⟨ToRToREqCond + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hx]
      ring
/-- 选取满足条件的自然数 K₀。 -/ theorem inlEq_69 {γ ι φ κ : Type} [Fintype κ] (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, derivationAux_2 c' x (Q k) = (c' none * x (.inl none)) ^ K * derivationAux_2 c t (P k) := by
  choose K₀ hK₀ using fun k => evalDistinct_8 (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩
/-- 给出 evalDerivation c t Θ q 的等价表达式。 -/ theorem derivationEq_10 {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCond γ ι ζ φ) (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : evalDerivation c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c t Θ q = derivationAux_2 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = derivationAux_2 c t (-𝒜.W.coeff 0) := by
    rw [evalDerivation, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, evalDerivation, Polynomial.eval₂_at_apply]
/-- 证明两组条件等价。 -/ theorem mulIff_6 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u) (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn
/-- 证明两组条件等价。 -/ theorem mulIffAdd {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d) (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mulIff_6 hd hus hn]
  constructor <;> intro h <;> linear_combination -h
end AlgNumbersPlaceCond_4
open AlgNumbersPlaceCond_4 in
/-- 证明条件 NatDegreeDenCond。 -/ theorem evalDistinctEval : NatDegreeDenCond := by
  intro γ ι ζ φ _ _ 𝒜 A e hW
  classical
  obtain ⟨K₁, h₁⟩ := evalDistinct_8 (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := evalDistinct_8 (φ := φ) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0))
  obtain ⟨K₃, h₃⟩ := inlEq_69 (φ := φ) fun f => (𝒜.β f).eval (-𝒜.W.coeff 0)
  obtain ⟨mvP61, h₄⟩ := inlEq_69 (φ := φ) fun singleMembership : φ × ζ =>
    (𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)
  obtain ⟨icoAux_12, h₅⟩ := inlEq_69 (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)
  set K := K₁ + K₂ + K₃ + mvP61 + icoAux_12 with hK
  obtain ⟨mkSingle, hD⟩ := h₁ K (by omega)
  obtain ⟨polynomialMvPoly_6, hP⟩ := h₂ K (by omega)
  obtain ⟨mvPolyAux_1023, hB⟩ := h₃ K (by omega)
  obtain ⟨subringZMod, hZImpl⟩ := h₄ K (by omega)
  obtain ⟨optionAux_2, hE⟩ := h₅ K (by omega)
  let varX : Option γ ⊕ LeadInlCarrier ι φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ := X
  refine ⟨(varX (.inl none) * varX (.inr (.inl none))) ^ (K + 1) *
      (varX (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        varX (.inr (.inr (.inr 0))) * varX (.inr (.inr (.inr 1))) *
        ∑ f, varX (.inr (.inr (.inl (f, 2)))) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f),
    varX (.inl none) * varX (.inr (.inl none)) * polynomialMvPoly_6 * mkSingle * (∏ f, mvPolyAux_1023 f) *
      (∏ f, (varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
      varX (.inr (.inr (.inr 0))) * (varX (.inl none) * varX (.inr (.inl none))) ^ K * varX (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      ((varX (.inl none) * varX (.inr (.inl none))) ^ (K + 1) *
        (varX (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
          (∏ f, (varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
          varX (.inr (.inr (.inr 1)))) *
        (varX (.inr (.inr (.inr 1))) *
            ∑ f, varX (.inr (.inr (.inl (f, 2)))) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f -
          varX (.inr (.inr (.inr 0))) *
            ∑ f, varX (.inr (.inr (.inl (f, 3)))) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ A * optionAux_2 f))
      fun inlInr_146 => (varX (.inl none) * varX (.inr (.inl none))) ^ (K + 1) *
        (varX (.inr (.inl none)) ^ A * (∏ f, mvPolyAux_1023 f) *
          (∏ f, (varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
          varX (.inr (.inr (.inr 0))) * varX (.inr (.inr (.inr 1))) *
          ∑ f, varX (.inr (.inr (.inl (f, 2)))) * varX (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f) *
        (varX (.inr (LeadInlCarrier.polynomialMvPoly_5 inlInr_146.1 inlInr_146.2.1)) * subringZMod (inlInr_146.1, inlInr_146.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · dsimp only [varX] at hu
    simp only [map_mul, map_pow, derivationEqElim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · dsimp only [varX]
    have oneLeExpExp := derivationEq_10 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, derivationAux_2 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f s)) ^ A * optionAux_2 f) =
        (c' none * x (.inl none)) ^ K *
          inrInl_2 A x (derivationAux_2 c t 𝒜.D) (fun f => derivationAux_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, derivationEqElim, Sum.elim_inr, hE R c' x c t hc hx, map_prod, inrInl_2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [oneLeExpExp, map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIff_6 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (mulIff_6 hu hD' (by ring)).mpr (hs f s i)
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M64382 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier.ArithCond_3
open APF APF.PPM.WCP MvPolynomial NumberField Height Module AbcStatement V V.FinitePlaceCoreTheory V.EffectiveForm V.EffectiveForm.Field V.EffectiveForm.MatFld
open APF.ResGeo (PFC)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 要求存在 ρ 使 1 ≤ G g * ρ。 -/ def IdealMvPolyCond_106 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolyCond_2 I →
    PrimeWittVectorCond_39 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
/-- 要求存在满足所列约束的 D'。 -/ def ModelIdealCond_20 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → CardBddDegreeCond g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (PFC p), AevalCond_2 I c → SubfieldSubmodDepCond 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → psIdl (PFC p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ smDep p _ _ 1 e ∧ ∀ f, R i f ∈ smDep p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
          WittTaylorExpansion.IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (PFC p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ i, ev (PFC p) _ T (A i) * q i
/-- 要求存在 Φ 等，使所列约束同时成立。 -/ def SizedModelCond : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), Sized g X y c w → FewOptimal g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : BinGauss γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (hvAux : ∀ f, v f ∈ A), CardBddDegreeCond (G g) 𝓜 ∧ AlgOfSize (G g) y ϑ ∧ (∀ f, AlgOfSize (G g) y (v f)) ∧
      AevalCondIsUnitCond 𝓜 (MvPolyPolyRootClsData.evalEqZero_4 c) ∧ AevalCondIsUnitCond_2 𝓜 (MvPolyPolyRootClsData.evalEqZero_4 c) ∧ WittTaylorExpansion.IsPointAux 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), AevalCond_2 (MvPolyPolyRootClsData.evalEqZero_4 c) c' →
        WittTaylorExpansion.IsPointAux 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, hvAux f⟩ = v' f
/-- 规定所列各项维特向量条件。 -/ def PrimeWittVectorCond_43 (X : FieldCharZeroCharZeroContractionData) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (PFC p),
    ∃ (m : ℕ) (R : Fin m → ψ → psIdl (PFC p) fun _ : ζ => n), (∀ i f, R i f ∈ smDep p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PFC p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (PFC p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = mvPolyIteratedPreimage (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (PFC p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)
/-- 要求存在 𝒢' 使 FewOptimal (G g) y 𝒢'。 -/ def SizedCardCond_3 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), Sized g X y c w → n + k + card ψ + card ζ ≤ g → FewOptimal g y S → FewOptimal g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ AlgOfSize g y (β f) ∧ ∀ j, AlgOfSize g y (z f j)) → 0 < n → PrimeWittVectorCond_43 X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, FewOptimal (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : PtA X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ infinitePlaceMult_2 (fun f => x.val (β f)) a b → MvPolyAevalCond_2 (G g₁) (r * J) fun i => x.val (X.T i)
/-- 要求存在满足所列约束的 c。 -/ def PrimeCharPCond_209 : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      UniformlyEncardCond.submodAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)
/-- 要求存在满足所列约束的 k'。 -/ def PrimeSubfieldCond_42 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : psIdl (PFC p) fun _ : η => n), R ∈ smDep p _ _ 1 k → ∃ R' : psIdl (PFC p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ smDep p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, mvPolyIteratedPreimage ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (PFC p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'
/-- 规定加入新坐标后的代数关系界。 -/ def FiniteDimensionalSizedCond_2 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), Sized g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → AlgOfSize g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, AlgOfSize g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, AlgOfSize (G g) y (a j)
/-- 规定所列各项结构映射条件。 -/ def FiniteDimensionalSizedCond : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  Sized g X y c w → card μ ≤ g → (∀ i, AlgOfSize g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, AlgOfSize (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, AlgOfSize (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, FewOptimal (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : PtA L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)
/-- 要求存在满足所列约束的 k'。 -/ def IdealMvPolyCond_117 : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : FieldCharZeroCharZeroContractionData) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), Sized g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → BddDegreeCond_2 g 𝒜 →
    (∀ j, AlgOfSize g y (c j)) → (∀ l, AlgOfSize g (algebraMap X.K L ∘ y) (t l)) → AlgOfSize g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.CharZeroMvPolyCond_2 I → PrimeWittVectorCond_30 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → AevalCond_2 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => evalDerivation c' t ϑ (𝒜.β f) / derivationAux_2 c' t 𝒜.D
    evalDerivation c' t ϑ 𝒜.W = 0 → derivationAux_2 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → EtaleCoord X.K L d fun f i => evalDerivation c' t ϑ (𝒜.z f i) / derivationAux_2 c' t 𝒜.D, (∀ j, (κ j).expBd β (n * k) ≠ 0) →
      (∀ j i, AlgOfSize g y ((κ j).tower i)) → ∃ k' ≤ G g, ∃ S 𝒢, FewOptimal (G g) y S ∧ FewOptimal (G g) y 𝒢 ∧
        PrimeWittVectorCond_43 X S 𝒢 (fun j => (κ j).mvP4 β (n * k) (n ^ 3 * k)) (fun j => (κ j).tower) n k'
/-- 要求存在满足所列约束的 C。 -/ def NumFieldFinrankCond_103 : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)
/-- 要求存在满足所列约束的 C'。 -/ def CardNumFieldCond_13 : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → EtaleCoord E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).expBd β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).tower i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).tower i) ≤ 1) ∧
      infinitePlaceMult_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ infinitePlaceMult_2 (fun j => (κ j).mvP4 β N M) (fun _ => 0) b'
/-- 要求存在满足所列约束的 C。 -/ def NumFieldFinrankCond_349 : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)
/-- 规定所列各项多项式取值条件。 -/ def NumFieldCardCond_39 : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPIsLeft σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.CardAbs g → S.RelativeAt c t →
  (Exceptional g (S.vEqAlgIndependent c t) → ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (MvPolyAevalCond_2 g r fun i : S.T => t i) → ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card
/-- 规定 Exceptional 的适用条件。 -/ def ArithSubmodMatrixCond_2 : Prop := ∀ G G', ClosedCondDimCond 2 G G' → NumFieldCardCond_39 G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : MvPIsLeft τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.CardAbs g →
      S.RelativeAt c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      Exceptional (G g) (S.vEqAlgIndependent c' y) ∨ MvPolyAevalCond_2 (G g) (r * J) fun i : S.T => y i
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def NumFieldFinrankCond_292 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationAux_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b →
      MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
/-- 要求存在满足所列约束的 s。 -/ def MvPolyBddDegreeCond_31 (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, BddDegA g f) ∧ I = Ideal.span s
/-- 要求存在 ρ 使 1 ≤ G g * ρ。 -/ def IdealMvPolyCond_102 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.CharZeroMvPolyCond_2 I →
    PrimeWittVectorCond_30 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 → MvPolyBddDegreeCond_31 g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumFieldFinrankCond_292 𝒜 I d e (n ^ 3 * k) δ C r ρ good
/-- 规定条件 IdealMvPolyCond_106 G' (· = 1)。 -/ def LiftCond_250 : Prop := ∀ G G', Lift G G' → DenMvPolyCond_7 G → CardNumFieldCond G → NatDegreeCardCond G →
  MvPolyBddDegreeCond_2 G → NumFieldQuotOfSizeCond G → IdealMvPolyCond_106 G' (· = 1)
/-- 规定 IdealMvPolyCond_106 的适用条件。 -/ def LiftCond_239 : Prop := ∀ G G', Lift G G' → PrimeCharPCond_120 G → MvPolyBddDegreeCond_5 G → MvPolyNatDegreeCond G →
  IdealMvPolyCond_106 G (· = 1) → IdealMvPolyCond_106 G' fun _ => True
/-- 规定条件 ModelIdealCond_20 G'。 -/ def LiftCond_242 : Prop := ∀ G G', Lift G G' → PrimeCharPCond_120 G → ModelIdealCond G → PrimeCharPCond_130 G →
  ModelIdealCond_20 G'
/-- 规定条件 SizedModelCond G'。 -/ def LiftCond_241 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → SizedPolyCond G → SizedModelCond G'
/-- 规定条件 SizedCardCond_3 G'。 -/ def LiftCond_248 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamGenCond_2 G → SizedModelCond G →
  ModelIdealCond_20 G → (IdealMvPolyCond_106 G fun _ => True) → SizedCardCond_3 G'
/-- 规定 PrimeCharPCond_209 G' 等条件。 -/ def LiftCond_253 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → NumFieldFinrankCond_36 G → CardAbs.ColumnAxioms G → DerivationSizedCond G →
  PrimeCharPCond_209 G' ∧ PrimeSubfieldCond_42 G' ∧ FiniteDimensionalSizedCond_2 G' ∧ FiniteDimensionalSizedCond G' ∧ NumFieldFinrankCond_103 G' ∧ CardNumFieldCond_13 G' ∧
    NumFieldFinrankCond_349 G' ∧ NumFieldCardCond_39 G'
/-- 规定条件 IdealMvPolyCond_117 G'。 -/ def LiftHeightTransferCond_12 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → PrimeSubfieldCond_42 G → FiniteDimensionalSizedCond_2 G →
  FiniteDimensionalSizedCond G → IdealMvPolyCond_117 G'
/-- 规定条件 IdealMvPolyCond_102 G' ValEvalCond。 -/ def HeightTransferLiftCond : Prop := ArithSubmodMatrixCond_2 → ∀ G G', ClosedCondDimCond 3 G G' → CardAbs.ColumnAxioms G →
  V.EffectiveLogDerivatives.HtTransferA.PolyCardCond G → CharZeroMvPolyCond_17 G → FamGenCond G →
  FamGenCond_2 G → NumFieldQuotOfSizeCond G → SizedCardCond_3 G → IdealMvPolyCond_117 G → FiniteDimensionalSizedCond_2 G →
  FiniteDimensionalSizedCond G → CardNumFieldCond_13 G → NumFieldFinrankCond_349 G → ChainValid G NumFieldCardCond_39 → IdealMvPolyCond_102 G' ValEvalCond
/-- 规定 IdealMvPolyCond_102 的适用条件。 -/ def LiftCond_249 : Prop := ∀ G G', Lift G G' → IdealMvPolyCond_102 G ValEvalCond → IdealMvPolyCond_102 G' fun _ _ _ => True
end Arithmetic.LeadInlCarrier.ArithCond_3
end
end

/- P.M48747 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier.ArithCond_3
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Height
open V V.DegreeOneTransfer
open V.DegreeOneTransfer.DenCofCond V.DegreeOneTransfer.MvPowerSeriesCond
open V.EffectiveForm V.EffectiveForm.MatFld
open APF.ResGeo (PFC)
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
/-- 要求存在满足所列约束的 q。 -/ def IsAlgClosedSubfieldCond_3 {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (PFC p)) (A : Fin m → psIdl (PFC p) fun _ : σ => n)
    (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n) (h : MvPolynomial σ (PFC p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
    let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
    (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
    (∀ f i, derivationAux_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
    (∀ f, derivationAux_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
      ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
        ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i
section Input
open Classical in
/-- 证明条件 MvPDen。 -/ theorem inlBound_12 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ DegreeOneTransfer.LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ DegreeOneTransfer.LeadInlCarrier (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : XEqGetCond 𝒜 (n * k) e den cof num) (naturalAux_78 : ℕ)
    (carrierAux_29 : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ naturalAux_78) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PFC p))
      (c : γ → WittVector p (PFC p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → psIdl (PFC p) fun _ : σ => n)
      (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n) (h : MvPolynomial σ (PFC p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k) → IsAlgClosedSubfieldCond_3 𝒜 c A R h →
      ∀ (τ : DegreeOneTransfer.LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (DegreeOneTransfer.LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + naturalAux_78, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l))
        DegreeOneTransfer.LeadInlCarrier.isOfFinOrderEqValEq (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he supportCoeff_37 hvalAux τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, hpullImpl, hclear⟩ := hGGIndepHspanHsize p (ResGeo.PFC p) n
  choose R' hR' using fun i f => hclear k (R i f) hn ((supportCoeff_37 i).2 f)
  choose A' hA' using fun i => hclear k (A i) hn (supportCoeff_37 i).1
  have hk : ((n * k + 2 + naturalAux_78 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ naturalAux_78 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, pull p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpAux_3 p (ResGeo.PFC p) n (ι := σ ⊕ ν) j b (R' i) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulDep (submodDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, pull p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmodDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S]
      (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ) S),
      (mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (ResGeo.PFC p) _ x (inlInr_32 p _ n (R' i) -
        grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
      ev (ResGeo.PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den) *
          grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h)) -
        ∑ i, pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
    simp only [derivationEq_4] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c' g) with hcSImpl
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g) with hcc
    have hden : IsUnit (derivationAux_2 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨hExistsLeftInv, hSubringEq_4⟩ := hN.exists_left_inv
    have hInlEq_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringEq_4
    set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l))) with adicAbvAddLeMax_2
    have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlEq_9
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -derivationAux_2 cc t (𝒜.W.coeff 0) with wittVectorDerivation
    have hΘ : evalDerivation cc t Θ 𝒜.W = 0 := by
      rw [evalDerivation, 𝒜.monic.eq_X_add_C hW]
      simp [wittVectorDerivation]
    obtain ⟨hunit, hidAux, hEval6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
    obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
    obtain ⟨hz, hE1⟩ := (hEval6 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz hE1 hidAux hnuImpl
    obtain ⟨hMvPolySpecialises, hHahnSeriesEq_2⟩ := hD.exists_left_inv
    obtain ⟨q, hqv, coeffAux_59⟩ := hvalAux S t Θ (fun f => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.β f))
      (fun f j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (coeffNeZero hD) hΘ
      (fun f j => mulEqY hHahnSeriesEq_2 _) (fun f => mulEqY hHahnSeriesEq_2 _)
    have hQ : ∀ i f, q i = wittVector_19 p n S (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.β f)) *
        ev (ResGeo.PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
    have complexAux_13 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b)) * (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination hMvPolySpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesEq_2
    have hValueEqZero_16 : ∀ i f b, ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) =
        wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
          ev (ResGeo.PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(hpullImpl _ (injectiveInlInr b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuImpl f b)) (fun j => complexAux_13 f b j)
    have hd : wittVector_19 p n S hMvPolySpecialises * wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) = 1 := by
      rw [← map_mul, hHahnSeriesEq_2, map_one]
    have hcoordEach : ∀ i f b, ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) *
        wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) = wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
          wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) * q i := fun i f b => by
      rw [hValueEqZero_16, hQ i f, map_mul]
      linear_combination -(wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
        wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) *
        ev (ResGeo.PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f))) *
          ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (derivationAux_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
      simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f'))) * hcoordEach i f b
    have hprodA : ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
    have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
    have hidImpl_2 := congrArg (wittVector_19 p n S) hidAux
    simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
    have hEquivPerm : ∀ i (j : Fin 4) b, ev (ResGeo.PFC p) _ x (cexpAux_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) := fun i j b => by
      simp only [cexpAux_3, map_sum, map_mul, coeffEq_9 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm, coeffEq_9 hn,
        coeffEq_9 hn, coeffEq_9 hn]
      refine (mul_left_inj' hprodA).1 ?_
      rw [zero_mul]
      linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
        q i * hPowBoundEqZero
    ·
      have hSubfieldEq_3 : ev (ResGeo.PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den)) =
          wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) den) := by
        rw [aevalEqInl, map_pow, aevalEqEqCoeff_2 hn Sum.inl, derivationEq_4]
        rfl
      have tendsto16 := grpOverEqAeval (K := ResGeo.PFC p) hn (fun l => t (.inl l)) h
      have hSubfieldGt : ev (ResGeo.PFC p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ => n) x
          (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h))) =
          wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [grpOverEqAeval hn, aeval_rename, aevalEq_38 he _ (fun l => wittVector_19 p n S (t (.inl l))) (fun l => by
          change wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
            wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← tendsto16, coeffAux_59]
        rfl
      have hAv : ∀ i, ev (ResGeo.PFC p) _ x (pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i))) =
          wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hpullImpl _ Sum.inl_injective).2.2.1, aevalEqCof, map_mul, map_pow,
          aevalEqEqCoeff_2 hn (fun a => a), (hpullImpl _ injectiveAux_22).2.2.1, derivationEq_4,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ LeadInlCarrier.isOfFinOrderEqValEq) (fun l => t (.inl l)) (coeffNeZero hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hSubfieldEq_3, hSubfieldGt, map_sum]
      simp only [map_mul, hAv, inlInr_32, coeffEq_9 hn, hEquivPerm]
      refine (mul_left_inj' hprodA).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i)) * (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (ResGeo.PFC p) _ x (pull p _ n (inlInr_26 true f) (R' i f)))) *
            ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
          wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl)
              (derivationAux_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) * wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) *
        q i) * hidImpl_2 - hs
  refine ⟨m, fun i => inlInr_32 p _ n (R' i), fun i => cexpInr p _ n (R' i),
    fun i => aevalEqCof p _ n c' cof (A' i), aevalEq_19 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aevalEqNeZero_2 he h0, aevalEqIsHomog he,
    evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulDep (submodDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (submodDepMembership hn τ _) (hτ f).2.1) (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith)
  · exact add_mem (qMemDep (hInrMembership i 3 false) (by linarith))
      (qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith))
  · refine qMemDep (mulDep (aevalEqMemTotalDegree hn _)
      ((hpullImpl _ injectiveAux_22).1 1 _ _ (by rw [Pi.one_comp]; exact SuppWt.qDep (hA' i).1))) ?_
    have := carrierAux_29 (WittVector p (ResGeo.PFC p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ naturalAux_78 := by exact_mod_cast this
    linarith
  · exact evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i
end Input
section Ultralimits
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
/-- 证明 ht x 非负。 -/ private theorem valueNonneg_123 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 归纳得 ht (x ^ m) ≤ m * ht x。 -/ private theorem powLeMul_16 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [singleEq_7]
  | succ m ih =>
    rw [pow_succ]
    have := mulLeAdd_2 (x ^ m) x
    push_cast
    linarith
/-- 估计 ht (∑ i ∈ s, y i) 的上界。 -/ private theorem sumLeCard_2 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_19]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := addLeLog_2 (y a) (∑ i ∈ s, y i)
    linarith
/-- 估计 ht (derivationAux_2 c x P) 的上界。 -/ private theorem derivationLeCard (hQ : NumFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA g P) (c : γ → F) (x : ι → F) :
    ht (derivationAux_2 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : BddDegA g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (derivationAux_2 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h
/-- 估计 ht (evalDerivation c x ϑ P) 的上界。 -/ private theorem cardBound_98 (hQ : NumFieldQuotOfSizeCond G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : NatDegreeBddDegreeCond g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (evalDerivation c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold evalDerivation
  rw [Polynomial.eval₂_eq_sum_range]
  refine (sumLeCard_2 _ _).trans ?_
  have hValuePos_4 := valueNonneg_123 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    (add_nonneg) (Finset.sum_nonneg fun j _ => valueNonneg_123 _) (Finset.sum_nonneg fun l _ => valueNonneg_123 _)
  have diffExp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (derivationAux_2 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := mulLeAdd_2 (derivationAux_2 c x (P.coeff i)) (ϑ ^ i)
        have h2 := derivationLeCard hQ (hP.2 i) c x
        have h3 := powLeMul_16 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' hValuePos_4
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)
end Ultralimits
/-- 用积定义 arithmeticAux_111。 -/ def arithmeticAux_111 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)
/-- 以 arithmeticAux_111 G g * J 作为对数高度的上界。 -/ theorem derivationLeMul {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : NumFieldQuotOfSizeCond G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : BddDegA g D) (hP : NatDegreeBddDegreeCond g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (hJA : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (hValuePos_4 : ht ϑ ≤ g * J) :
    ht (evalDerivation c x ϑ P / derivationAux_2 c x D) ≤ arithmeticAux_111 G g * J := by
  have hJ0Aux : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' hJ0Aux
  have hSLeStep : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have hG0Aux : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have encodeAux_10 := mul_le_mul_of_nonneg_left hA hG0Aux
  have hD' := derivationLeCard hQ hD c x
  have hR := cardBound_98 hQ hP c x ϑ
  have diffExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hMulEqMulLeMulOfNonnegLeft_7 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left hValuePos_4 hg0
  have hinAux : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (evalDerivation c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left hinAux (by positivity))
  calc ht (evalDerivation c x ϑ P / derivationAux_2 c x D) ≤ ht (evalDerivation c x ϑ P) + ht (derivationAux_2 c x D) :=
        logBound_11 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        (add_le_add) hR' (hD'.trans encodeAux_10)
    _ = arithmeticAux_111 G g * J := by unfold arithmeticAux_111; push_cast; ring
end Arithmetic.LeadInlCarrier.ArithCond_3
end
end

/- P.M98650 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux Height
open Arithmetic.V Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.DegreeOneTransfer.DenCofCond Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCond
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open APF.ResGeo (PFC)
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : BddDegA g P)
    (hg : g ≤ g') : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 证明外层次数与各系数的规模界。 -/ private theorem boundedDegree_7 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : NatDegreeBddDegreeCond g P) (hg : g ≤ g') : NatDegreeBddDegreeCond g' P :=
  ⟨h.1.trans hg, fun j => boundedDegree (h.2 j) hg⟩
/-- 证明条件 BddDegreeCond_2 g' 𝒜。 -/ private theorem boundedDegree_12 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : UniformlyEncardCond γ ι ζ φ} (h : BddDegreeCond_2 g 𝒜)
    (hg : g ≤ g') : BddDegreeCond_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, boundedDegree_7 h.2.1 hg, fun f i => boundedDegree_7 (h.2.2.1 f i) hg,
    fun f => boundedDegree_7 (h.2.2.2 f) hg⟩
section ContainsSpecialLinearTopCondition
variable {M x y i j : ℕ}
/-- 证明 x + y ≤ M ^ (max i j + 1)。 -/ private theorem lamBd8 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega
/-- 证明 x * y ≤ M ^ (i + j)。 -/ private theorem mulLePow_83 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy
end ContainsSpecialLinearTopCondition
section GoodTower
variable {a s : ℕ} {G : ℕ → ℕ}
/-- 证明 x ≤ G b。 -/ private theorem addBound_9 (hG : MonotoneCond a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hmarkedImpl : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hmarkedImpl)
    _ ≤ G b := hG.2 b
/-- 证明 x ≤ G^[i + 1] s。 -/ private theorem xLePow_8 (hG : MonotoneCond a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact addBound_9 hG hE hx
/-- 证明单调性。 -/ private theorem monotoneGtPow_3 (hG : MonotoneCond a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => xLePow_8 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega
/-- 证明 G x ≤ G^[i + 1] s。 -/ private theorem powBoundAux_277 (hG : MonotoneCond a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx
/-- 证明 x ≤ (a + G^[i] s + 2) ^ 1。 -/ private theorem lastBd {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
/-- 证明 x ≤ (a + G^[i] s + 2) ^ 1。 -/ private theorem xLePow_17 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
end GoodTower
/-- 以 G' s 作为左端的上界。 -/ private theorem logBound_6 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G')
    {s n k d hCommuteEqUnits mulBd univEqMemSpan Hc g1 mat2 infinitePlaceAux_43 km contMap : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (hSBd12 : hCommuteEqUnits ≤ s)
    (hsa : mulBd = s + a) (hgSImpl : univEqMemSpan = s + n * k)
    (hHc : Hc = Arithmetic.LeadInlCarrier.ArithCond_3.arithmeticAux_111 G mulBd) (hg1 : g1 = Hc + mulBd + n * k)
    (hMatrixBound_9 : mat2 ≤ G g1) (hgIImpl : infinitePlaceAux_43 = G univEqMemSpan + mulBd)
    (injRingHom : km = G infinitePlaceAux_43 + mat2 + 2 * d * mulBd * mulBd + d * mulBd + 2 * mulBd + k + 1)
    (hg3 : contMap = km + G univEqMemSpan + 8 * (mulBd * mulBd) + 8 * mulBd + 8) :
    G contMap + (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * s) ≤ G' s := by
  have hG : MonotoneCond a G := hS.1
  have mono := monotoneGtPow_3 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hk0Aux : k ≤ G^[0] s := hk
  have hValEq_19 : mulBd ≤ G^[1] s := by
    rw [hsa]
    exact xLePow_8 hG 0 (by norm_num)
      (lamBd8 (by omega) (lastBd hs0) (xLePow_17 le_rfl))
  have hPowEq_83 : univEqMemSpan ≤ G^[1] s := by
    rw [hgSImpl]
    exact xLePow_8 hG 0 (by norm_num) (lamBd8 (by omega) (lastBd hs0)
      (mulLePow_83 (xLePow_17 hn) (lastBd hk0Aux)))
  have hPowEqPowBound_9 : G univEqMemSpan ≤ G^[2] s := powBoundAux_277 hG hPowEq_83
  have hPowEqPowBound_10 : G mulBd ≤ G^[2] s := powBoundAux_277 hG hValEq_19
  have hPowEqMono_5 : mulBd ≤ G^[2] s := hValEq_19.trans (mono (by norm_num))
  have hk2Aux : k ≤ G^[2] s := hk0Aux.trans (mono (by norm_num))
  have B2A : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := lastBd (a := a) hPowEqMono_5
  have morMvPolynomialGt := lastBd (a := a) hPowEqPowBound_10
  have q2A := lamBd8 B2A (lamBd8 B2A p1 pS) (mulLePow_83 pS pS)
  have q3A := mulLePow_83 morMvPolynomialGt q2A
  have q4A := lamBd8 B2A (lamBd8 B2A p1 q3A) (mulLePow_83 pS pS)
  have q5 := lamBd8 B2A (mulLePow_83 (lamBd8 B2A pS p1) q4A) q3A
  have hStarRingEndEq_3 : Hc = (mulBd + 1) * (1 + G mulBd * (1 + mulBd + mulBd * mulBd) + mulBd * mulBd) +
      G mulBd * (1 + mulBd + mulBd * mulBd) := by rw [hHc]; rfl
  have hPowEqBy_208 : g1 ≤ G^[3] s := by
    rw [hg1, hStarRingEndEq_3]
    exact xLePow_8 hG 2 (by norm_num) (lamBd8 B2A (lamBd8 B2A q5 pS)
      (mulLePow_83 (xLePow_17 hn) (lastBd hk2Aux)))
  have hPowEq_112 : infinitePlaceAux_43 ≤ G^[3] s := by
    rw [hgIImpl]
    exact xLePow_8 hG 2 (by norm_num) (lamBd8 B2A (lastBd hPowEqPowBound_9) pS)
  have hMatrixEqPowBound : mat2 ≤ G^[4] s := hMatrixBound_9.trans (powBoundAux_277 hG hPowEqBy_208)
  have hPowEqPowBound_11 : G infinitePlaceAux_43 ≤ G^[4] s := powBoundAux_277 hG hPowEq_112
  have hPowEqMono_2 : mulBd ≤ G^[4] s := hValEq_19.trans (mono (by norm_num))
  have hPowLeT_2 : k ≤ G^[4] s := hk0Aux.trans (mono (by norm_num))
  have hSBound_4 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hPowEqMono_10 : hCommuteEqUnits ≤ G^[4] s := hSBd12.trans (hs0.trans (mono (by norm_num)))
  have MvPowerSeriesMonomCond : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have fractionMap := xLePow_17 (G := G) (s := s) (i := 4) hd
  have dualAux_5 := lastBd (a := a) hPowEqMono_2
  have hPowEqBy_228 : km ≤ G^[5] s := by
    rw [injRingHom]
    have t1 := lamBd8 MvPowerSeriesMonomCond (lastBd hPowEqPowBound_11) (lastBd hMatrixEqPowBound)
    have t2 := lamBd8 MvPowerSeriesMonomCond t1 (mulLePow_83 (mulLePow_83 (mulLePow_83 r2 fractionMap) dualAux_5) dualAux_5)
    have t3A := lamBd8 MvPowerSeriesMonomCond (lamBd8 MvPowerSeriesMonomCond t2 (mulLePow_83 fractionMap dualAux_5)) (mulLePow_83 r2 dualAux_5)
    exact xLePow_8 hG 4 (by norm_num) (lamBd8 MvPowerSeriesMonomCond (lamBd8 MvPowerSeriesMonomCond t3A (lastBd hPowLeT_2)) r1)
  have x1 := lamBd8 MvPowerSeriesMonomCond (mulLePow_83 (mulLePow_83 r2 fractionMap) (lastBd hPowEqMono_10)) r1
  have x2Aux := lamBd8 MvPowerSeriesMonomCond (mulLePow_83 (mulLePow_83 r2 (lamBd8 MvPowerSeriesMonomCond fractionMap r1)) (lastBd hMatrixEqPowBound)) r1
  have hMvPolyEqTotalDegreeX : (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * s) ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (mulLePow_83 x1 (mulLePow_83 x2Aux (lastBd hSBound_4)))
  have hPowEqMono_14 : G univEqMemSpan ≤ G^[5] s := hPowEqPowBound_9.trans (mono (by norm_num))
  have hMulBoundEqMono : mulBd ≤ G^[5] s := hValEq_19.trans (mono (by norm_num))
  have IntermediateFieldFiniteDimensional_3 : 2 ≤ a + G^[5] s + 2 := by omega
  have baseAux_4 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left IntermediateFieldFiniteDimensional_3 3
    norm_num at this
    exact this
  have mvPowerSeries_4 := lastBd (a := a) hMulBoundEqMono
  have hPowEqBy_191 : contMap ≤ G^[6] s := by
    rw [hg3]
    exact xLePow_8 hG 5 (by norm_num) (lamBd8 IntermediateFieldFiniteDimensional_3 (lamBd8 IntermediateFieldFiniteDimensional_3 (lamBd8 IntermediateFieldFiniteDimensional_3 (lamBd8 IntermediateFieldFiniteDimensional_3
      (lastBd hPowEqBy_228) (lastBd hPowEqMono_14)) (mulLePow_83 baseAux_4 (mulLePow_83 mvPowerSeries_4 mvPowerSeries_4))) (mulLePow_83 baseAux_4 mvPowerSeries_4)) baseAux_4)
  have hPowEqPowBound_28 : G contMap ≤ G^[7] s := powBoundAux_277 hG hPowEqBy_191
  have hPowEqPowLtOne_2 : (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * s) ≤ G^[7] s :=
    hMvPolyEqTotalDegreeX.trans (mono (by norm_num))
  have h8Aux : G contMap + (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * s) ≤ G^[8] s :=
    xLePow_8 hG 7 (by norm_num) (lamBd8 (by omega) (lastBd hPowEqPowBound_28) (lastBd hPowEqPowLtOne_2))
  exact (h8Aux.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)
/-- 证明 (Q + 2) ^ E * X ≤ (Q + 2) ^ T。 -/ private theorem powBoundAux_492 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h
/-- 选取 ackBd4 使 1 ≤ P' * ackBd4。 -/ private theorem oneLeAckBound {P P' sz d hCommuteEqUnits mat2 : ℕ} {δ hZeroGe_6 : ℝ} (hP : 1 ≤ P)
    (hOneLeSz : 1 ≤ sz) (hMulBound_32 : 1 ≤ (sz : ℝ) * δ) (hOneBound_58 : 1 ≤ (P : ℝ) * hZeroGe_6)
    (hbasisApply : P * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * sz) ≤ P') :
    ∃ ackBd4 : ℝ, 1 ≤ P' * ackBd4 ∧ 0 < ackBd4 ∧ ackBd4 ≤ 1 ∧ ackBd4 ≤ hZeroGe_6 ∧ 2 * d * hCommuteEqUnits * ackBd4 ≤ hZeroGe_6 ∧
      ((d : ℝ) + 1) * mat2 * ackBd4 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * sz) := ⟨_, rfl⟩
  have hToRealEqENNReal_2 : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have integerAux_17 : (0 : ℝ) < B := by exact_mod_cast hToRealEqENNReal_2
  have hBeq : (B : ℝ) = P * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * sz) := by
    rw [hB]; push_cast; ring
  have primesAux_24 : 0 < hZeroGe_6 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have hHcover : (1 : ℝ) ≤ sz := by exact_mod_cast hOneLeSz
  have hG1Aux : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * mat2 + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hHcover
  have hHahnSeriesEq : (1 : ℝ) ≤ P * (2 * d * hCommuteEqUnits + 1) :=
    one_le_mul_of_one_le_of_one_le hG1Aux (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ hZeroGe_6 / (2 * d * hCommuteEqUnits + 1) := by
    rw [div_le_div_iff₀ integerAux_17 (by positivity), one_mul, hBeq]
    have h1 : (1 : ℝ) * (2 * d * hCommuteEqUnits + 1) * 1 ≤
        (P * hZeroGe_6) * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * mat2 + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self primesAux_24.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ integerAux_17, one_mul]
    exact_mod_cast hB ▸ hbasisApply
  · rw [div_le_one integerAux_17]; exact_mod_cast hToRealEqENNReal_2
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * mat2 + 1) := by
      rw [div_le_div_iff₀ integerAux_17 (by positivity), one_mul, hBeq]
      have h1 : (1 : ℝ) * (2 * (d + 1) * mat2 + 1) * 1 ≤
          (P * (2 * d * hCommuteEqUnits + 1)) * (2 * (d + 1) * mat2 + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2
/-- 证明条件 ExplicitInequalitiesEffectiveForm。 -/ theorem trueGtMerge : ExplicitInequalitiesEffectiveForm := by
  intro a G G' hS trueGt merge matrixCard input trueGtMerge_2 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn hsizeHcover hpostAux idealSpan_48 hsize hcover hMulBound_32 hExpSymNonneg hLeTransEq_23
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have bGt : NumFieldMaxCond := finrankFinrankPos
  obtain ⟨-, -, denominator⟩ := bGtMvPoly finrankFinrankPos
  have hOneLeSz : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hMulBound_32; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hCardEq_82 : card γ ≤ sz := by omega
  obtain ⟨mulBd, hsa⟩ : ∃ mulBd : ℕ, mulBd = sz + a := ⟨_, rfl⟩
  have hMulBoundEq_11 : sz ≤ mulBd := by omega
  have hCardEq_65 : card γ ≤ mulBd := by omega
  have hCardEqCardSum : card (σ ⊕ ν) ≤ mulBd := by rw [Fintype.card_sum]; omega
  obtain ⟨univEqMemSpan, hgSImpl⟩ : ∃ univEqMemSpan : ℕ, univEqMemSpan = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, hDenCof, hValuedStrictBound, hnum, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e univEqMemSpan hW (by omega) (boundedDegree_12 hcover (by omega))
  obtain ⟨infinitePlaceAux_43, hgIImpl⟩ : ∃ infinitePlaceAux_43 : ℕ, infinitePlaceAux_43 = G univEqMemSpan + mulBd := ⟨_, rfl⟩
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℕ, Hc = Arithmetic.LeadInlCarrier.ArithCond_3.arithmeticAux_111 G mulBd := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + mulBd + n * k := ⟨_, rfl⟩
  obtain ⟨mat2, hMatrixMerge, hMatrixBound_9⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = G infinitePlaceAux_43 + mat2 + 2 * d * mulBd * mulBd + d * mulBd + 2 * mulBd + k + 1 :=
    ⟨_, rfl⟩
  have hKMembership_2 : G infinitePlaceAux_43 ≤ km := by omega
  have hkkImpl : k + 1 ≤ km := by omega
  have hHpost_2 : 0 < km := by omega
  have hkN : (mat2 : ℝ) ≤ km := by exact_mod_cast (show mat2 ≤ km by omega)
  have hDetNeZero : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * mulBd * mulBd :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hCardEqCardSum) hMulBoundEq_11
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have hCardEq_21 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * mulBd := Nat.mul_le_mul_left _ hCardEq_65
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have hHpost : (0 : ℝ) < km := by exact_mod_cast hHpost_2
  have hByEq_19 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ hHpost two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨contMap, hg3⟩ : ∃ contMap : ℕ, contMap = km + G univEqMemSpan + 8 * (mulBd * mulBd) + 8 * mulBd + 8 := ⟨_, rfl⟩
  have hcard3 : n + km + d + e + card (Option γ) + card (LeadInlCarrier (σ ⊕ ν) φ) + card (InrInlCarrier ζ φ) +
      card (Option σ) ≤ contMap := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (mulBd * mulBd) := by
      have := Nat.mul_le_mul (show card φ ≤ mulBd by omega) (show card ζ ≤ mulBd by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (mulBd * mulBd) := by omega
    omega
  have hSqrtEq : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨hZeroGe_6, hOneBound_58, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ) den
    num LeadInlCarrier.isOfFinOrderEqValEq (.inr (.inr 0)) n km d e contMap Q r hSqrtEq hn hHpost_2 hcard3
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hLeTransEq_23
  have hE := logBound_6 hS (hCommuteEqUnits := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) hCardEq_82 hsa hgSImpl hHc hg1 hMatrixMerge hgIImpl injRingHom hg3
  have hbasisApply : (Q + 2) ^ G contMap * (2 * d * card γ + 1) * ((2 * (d + 1) * mat2 + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact powBoundAux_492 hE
  have hPowEq_318 : 1 ≤ (((Q + 2) ^ G contMap : ℕ) : ℝ) * hZeroGe_6 := by push_cast; exact hOneBound_58
  obtain ⟨ackBd4, hAckBound_8, hAckBoundEq, hMinLeLeftEq_2, hCardEqBy_23, hCardEqBy_24, hMulEqLeMulOfOneLeLeft⟩ :=
    oneLeAckBound (Nat.one_le_pow _ _ (by omega)) hOneLeSz hMulBound_32 hPowEq_318 hbasisApply
  refine ⟨ackBd4, by push_cast at hAckBound_8; exact hAckBound_8, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc httAux hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hModularFormEq : logDiscr F ≤ ackBd4 * J := hdisc
  have hBGtEq_2 : 1 ≤ logDiscr F := (bGt F).1
  have hJ0Aux : 0 < J := pos_of_mul_pos_right (by linarith) hAckBoundEq.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJ0Aux.le hMinLeLeftEq_2
    linarith
  have hMulLeOfLeOneLeftEq_2 : logDiscr F ≤ J := hModularFormEq.trans (mul_le_of_le_one_left hJ0Aux.le hMinLeLeftEq_2)
  have hHouseEq : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((bGt F).2 x 0).2.2.2.1
  have hBGtEq_3 : ∀ m : ℤ, varLocalHeight (m : 𝓞 F) = intHt m := fun m => ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hMulEqMulLeMulOfNonnegRight : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right hExpSymNonneg hJ0Aux.le
  have hMulBoundEq_8 : (sz : ℝ) * J ≤ mulBd * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hMulBoundEq_11) hJ0Aux.le
  have hcJ : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left hJ0Aux.le hMinLeLeftEq_2)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (httAux l).trans hMulEqMulLeMulOfNonnegRight
  have hMulEq_182 : ht ϑ ≤ sz * J := hValuePos_4.trans hMulEqMulLeMulOfNonnegRight
  have hquot : ∀ P, NatDegreeBddDegreeCond sz P → ht (evalDerivation c t ϑ P / derivationAux_2 c t 𝒜.D) ≤ Hc * J :=
    fun P hP => hHc ▸ Arithmetic.LeadInlCarrier.ArithCond_3.derivationLeMul quot (boundedDegree hcover.1 hMulBoundEq_11)
      (boundedDegree_7 hP hMulBoundEq_11) hCardEq_65 hCardEqCardSum c t ϑ J hJ1 hcJ (fun l => (htJ l).trans hMulBoundEq_8)
      (hMulEq_182.trans hMulBoundEq_8)
  have hz : ∀ f i, ht (evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have hLiftLeEq : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨SFIneq, pointSubmod_2, hPointSubmodDenominator_2, hPointSubmodDenominator, hyc⟩ := denominator F γ c
  obtain ⟨PrimrecPredEncCondition, isSymmOneUnivEq, hDenominator_2, hDenominator, hytImpl⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ackBd4 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ackBd4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (httAux l).trans hMulEqMulLeMulOfNonnegRight
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogEqBy_39 : Real.log SFIneq ≤ d * (Fintype.card γ * (ackBd4 * J)) := by
    rw [← hdR]; exact hPointSubmodDenominator.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hSubfieldEq_2 : ∀ g, varLocalHeight (pointSubmod_2 g) ≤ 2 * d * (Fintype.card γ * (ackBd4 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogEqBy_46 : Real.log PrimrecPredEncCondition ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact hDenominator.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hCardEq_34 : ∀ l, varLocalHeight (isSymmOneUnivEq l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hytImpl l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hLogEq_51 : varLocalHeight (SFIneq : 𝓞 F) = Real.log SFIneq := by
    rw [← logEq_3 SFIneq hPointSubmodDenominator_2, ← hBGtEq_3]; norm_cast
  have hLogEq_58 : varLocalHeight (PrimrecPredEncCondition : 𝓞 F) = Real.log PrimrecPredEncCondition := by
    rw [← logEq_3 PrimrecPredEncCondition hDenominator_2, ← hBGtEq_3]; norm_cast
  have hCardEqBy_35 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hDetNeZero hJ0Aux.le
    linarith
  obtain ⟨nn, ww, matrixAux_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Aux, hMem_28, hM0Aux, hValuePos_36, formHeightAux_9, hS0, hidAux,
    hnorm⟩ :=
    hMatrixBound_9 F hd J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) pa pb hMulLeOfLeOneLeftEq_2 hz hLiftLeEq hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have real32 : 0 ≤ hSubPos := (hHouseEq _).trans (hLe_49 pairIdentity true).2.1
  have hPairEqEq : 0 ≤ hMatrixHnorm_2 := (hHouseEq _).trans (hyg pairIdentity).1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PrimrecPredEncCondition : 𝓞 F) isSymmOneUnivEq)
    (Sum.elim
      (fun q => if q.2 = 2 then matrixAux_43 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzA : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (SFIneq : 𝓞 F) pointSubmod_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (km : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (km : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (km : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPoly_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixAux_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (pointSubmod_2 g) = algebraMap (𝓞 F) F (SFIneq : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (isSymmOneUnivEq l) = algebraMap (𝓞 F) F (PrimrecPredEncCondition : 𝓞 F) * t l
      rw [map_natCast]; exact (hytImpl l).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s => inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (derivationAux_2 c t 𝒜.D)
    (fun f => evalDerivation c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) =
      ∑ f, (matrixAux_43 f : F) * nn f true ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameAux_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodA : ∏ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeA : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (derivationAux_2 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeA (Nat.cast_ne_zero.mpr hPointSubmodDenominator_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (hNeA (Nat.cast_ne_zero.mpr hDenominator_2.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNeA (hLe_49 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNeA hU0Aux)
      · exact isUnit_iff_ne_zero.mpr (hNeA hM0Aux)
    · rw [hBallMembership_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodA hS0)
  have hden : algebraMap (𝓞 F) F (derivationAux_2 c' x den) =
      derivationAux_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change derivationAux_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameAux_2]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalDerivation c t ϑ (𝒜.β f)) * hidAux⟩
  have hMatrixEqMulLeMulOfNonnegRight : (mat2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0Aux.le
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ackBd4 * J))) ≤ hZeroGe_6 * J := by
    have := mul_le_mul_of_nonneg_right hCardEqBy_24 hJ0Aux.le
    linear_combination this
  have hCardEq_33 : 0 ≤ (d : ℝ) * (Fintype.card γ * (ackBd4 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have hptAux : NumFieldDenMvPolyCofData den num km hZeroGe_6 J c' zzA τ (SFIneq : ℤ) := by
    refine ⟨hModularFormEq.trans (mul_le_mul_of_nonneg_right ?_ hJ0Aux.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact hCardEqBy_23
    · intro o
      cases o with
      | none =>
        change varLocalHeight (SFIneq : 𝓞 F) ≤ hZeroGe_6 * J
        rw [hLogEq_51]
        linear_combination hLogEqBy_39 + hCardEq_33 + hcJ
      | some g =>
        change varLocalHeight (pointSubmod_2 g) ≤ hZeroGe_6 * J
        linear_combination hSubfieldEq_2 g + hcJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight (PrimrecPredEncCondition : 𝓞 F) ≤ km * J
          rw [hLogEq_58]
          linear_combination hLogEqBy_46 + hpost + hCardEqBy_35
        | some l =>
          exact ⟨(hCardEq_34 l).trans hCardEqBy_35, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f false).2.1
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f true).2.1
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (matrixAux_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hyg f).1
          · change hMatrixHnorm_2 / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg f) ≤ km * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight U ≤ km * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']
          · change varLocalHeight M / J ≤ km
            rw [div_le_iff₀ hJ0Aux]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftEq_2 (Nat.cast_nonneg mat2))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight μ ≤ km * J
          exact formHeightAux_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact ((hLe_49 f s).2.2 i).2
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Aux : derivationAux_2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Aux, map_zero])
    · intro l
      change derivationAux_2 c' x den * w' l = derivationAux_2 c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMapEqDerivation]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hPointSubmodDenominator_2.ne', ?_⟩
      rw [logEq_3 SFIneq hPointSubmodDenominator_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ0Aux.le hMinLeLeftEq_2)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hCardEq_21 hJ0Aux.le
      linear_combination hLogEqBy_39 + h1 + h2
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseEq M
    positivity
  have hNormEqInfinitePlace : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J ≤
      intHt (Algebra.norm ℤ (zzA (.inl (.inr (.inr 0))))) := by
    change _ ≤ intHt (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J =
        d * varLocalHeight M + d * (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * varLocalHeight M ≤ d * (mat2 * logDiscr F) := mul_le_mul_of_nonneg_left hValuePos_36 (Nat.cast_nonneg d)
    have hMulLeMulOfNonnegLeftEq_11 : ((d : ℝ) + 1) * mat2 * logDiscr F ≤ ((d : ℝ) + 1) * mat2 * (ackBd4 * J) :=
      mul_le_mul_of_nonneg_left hModularFormEq (by positivity)
    have h_c : ((d : ℝ) + 1) * mat2 * ackBd4 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft hJ0Aux.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByEq_19 hJ0Aux.le
    linear_combination hnorm + horder + h_a + hMulLeMulOfNonnegLeftEq_11 + h_c + h_e
  have hfam : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (SFIneq : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (APF.ResGeo.PFC p), MvPDen p _ n (specialize (s ∘ c') den)
        (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValEq (.inr (.inr 0)) τ
        (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e km := by
    intro p _ hp coprimeCard s
    have hNatCastDvdNatCastEq : ¬ p ∣ SFIneq := fun h => coprimeCard (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (SFIneq : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (SFIneq : WittVector p (APF.ResGeo.PFC p)).coeff 0 =
          WittVector.constantCoeff (SFIneq : WittVector p (APF.ResGeo.PFC p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => hNatCastDvdNatCastEq ((CharP.cast_eq_zero_iff (APF.ResGeo.PFC p) p SFIneq).mp h0)
    have hu : s (SFIneq : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatAux := mulGt_11 hI SFIneq pointSubmod_2 (fun g => (hyc g).1) s _ hu
    have himp := idealSpan_48 p (by omega) _ hsatAux
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmod_2 g)) := fun g => by
      change s (pointSubmod_2 g) = s (SFIneq : 𝓞 F) * (↑hsN.unit⁻¹ * s (pointSubmod_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ hSubPos / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨pairIdentity⟩
    exact input γ σ ν ζ φ 𝒜 n k e infinitePlaceAux_43 den cof num hn hW hpres (by omega)
      (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega))
      (boundedDegree hValuedStrictBound (by omega)) (fun l => boundedDegree (hnum l) (by omega)) p (s ∘ c') _
      hcWImpl himp τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg real32 hJ0Aux.le) hτ km hKMembership_2
  have hform := hTrueGtDen F hd J _ c' zzA τ (SFIneq : ℤ) hptAux hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree bGt _ (PrimrecPredEncCondition : 𝓞 F) (Nat.cast_ne_zero.mpr hDenominator_2.ne')
    (fun l => isSymmOneUnivEq (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (hytImpl (.inl l)).1) hform
end Arithmetic.V.SubIffFam
end
end

/- P.M63370 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.AlgNumbersPlaceCond_4
open Fintype (card)
section SystemLeadCond
variable {γ ι φ : Type}
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 给出 supportCoeff_2 P 的等价表达式。 -/ private theorem supportCoeffEqCoeff {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 估计 supportCoeff_2 (P + Q) 的上界。 -/ private theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 证明 supportCoeff_2 (monomial m c) = c.natAbs。 -/ private theorem supportCoeffLeNatAbs_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]
/-- 估计 supportCoeff_2 (∑ j ∈ s, f j) 的上界。 -/ private theorem supportCoeffBound_4 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 由 elim 构造 elimInl_3。 -/ private def elimInl_3 : γ ⊕ ι → Option γ ⊕ LeadInlCarrier ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))
/-- 由 sum 构造 sumElimAux_2。 -/ private def sumElimAux_2 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v
/-- 由 sum 构造 sumElimAux。 -/ private def sumElimAux (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v
/-- 给出 sumElimAux_2 s + sumElimAux s 的等价表达式。 -/ private theorem sumElimEqSum (s : γ ⊕ ι →₀ ℕ) :
    sumElimAux_2 s + sumElimAux s = s.sum fun _ e => e := by
  unfold sumElimAux_2 sumElimAux
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 用和定义 mapDomainElimInl。 -/ private def mapDomainElimInl (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ LeadInlCarrier ι φ →₀ ℕ :=
  s.mapDomain elimInl_3 + Finsupp.single (.inl none) (K - sumElimAux_2 s) +
    Finsupp.single (.inr (.inl none)) (K - sumElimAux s)
/-- 用有限和定义 evalNe2。 -/ private def evalNe2 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (mapDomainElimInl K s) (P.coeff s)
/-- 给出 derivationAux_2 c x (monomial m a) 的等价表达式。 -/ private theorem derivationEqProd {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    derivationAux_2 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [derivationAux_2, eval₂_monomial]
/-- 化简左端为 N ^ sumElimAux_2 s * M ^ sumElimAux s。 -/ private theorem prodEqSumElim {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumElimAux_2 s * M ^ sumElimAux s := by
  unfold sumElimAux_2 sumElimAux Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 给出 derivationAux_2 c' x (evalNe2 φ K P) 的等价表达式。 -/ private theorem derivationEqInl (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    derivationAux_2 c' x (evalNe2 φ K P) = (c' none * x (.inl none)) ^ K * derivationAux_2 c t P := by
  have hvAux : ∀ v, Sum.elim c' x (elimInl_3 (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [elimInl_3, hc, hx]
  have hmonAux : ∀ s ∈ P.support, derivationAux_2 c' x (monomial (mapDomainElimInl K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * derivationAux_2 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sumElimEqSum s
    have e1 : c' none ^ sumElimAux_2 s * c' none ^ (K - sumElimAux_2 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ sumElimAux s * x (.inl none) ^ (K - sumElimAux s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [derivationEqProd, derivationEqProd, mapDomainElimInl,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hvAux, mul_pow, Finsupp.prod_mul, prodEqSumElim, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [evalNe2, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hmonAux
/-- 证明 (evalNe2 φ K P) 满足规模界 (2 * K)。 -/ private theorem boundedDegreeEvalDistinct (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA K P) :
    BddDegA (2 * K) (evalNe2 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sumElimEqSum s
    rw [mapDomainElimInl, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : supportCoeff_2 (evalNe2 φ K P) ≤ supportCoeff_2 P :=
      (supportCoeffBound_4 _ _).trans_eq (by simp only [supportCoeffLeNatAbs_2]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
end SystemLeadCond
section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree_47 (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 h hP
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_33 (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i
/-- 证明 (-P) 满足规模界 g。 -/ private theorem sizeEq_2 (hP : BddDegA g P) : BddDegA g (-P) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.1 hP
/-- 证明 (P + Q) 满足规模界 (g + 1)。 -/ private theorem sizeLeMax (hP : BddDegA g P) (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ
/-- 证明 (P * Q) 满足规模界 (g + g')。 -/ private theorem sizeEq (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 证明 (P ^ k) 满足规模界 (k * g)。 -/ private theorem sizeBound_7 (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k
/-- 证明 (∑ i ∈ s, f i) 满足规模界 (g + s.card)。 -/ private theorem sizeBound_5 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
/-- 证明 (∏ i ∈ s, f i) 满足规模界 (s.card * g)。 -/ private theorem sizeBound_9 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (s.card * g) (∏ i ∈ s, f i) :=
  ((boundedDegree_2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeEval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : NatDegreeBddDegreeCond g q) (hr : BddDegA g r) : BddDegA ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have htermA : ∀ i ∈ Finset.range (q.natDegree + 1), BddDegA (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => boundedDegree_47 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (sizeEq (hq.2 i) (sizeBound_7 hr i))
  refine boundedDegree_47 ?_ (sizeBound_5 _ _ htermA)
  rw [Finset.card_range]
  have := hq.1
  nlinarith
end Laws
section EquationSystem
variable {γ ι ζ φ : Type} [Fintype φ]
/-- 用多元多项式定义 mvPolyAux_238。 -/ private def mvPolyAux_238 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  let X : Option γ ⊕ LeadInlCarrier ι φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ := MvPolynomial.X
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
      (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f)
/-- 用多元多项式定义 mvPolyAux_397。 -/ private def mvPolyAux_397 (K e : ℕ) (mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  let X : Option γ ⊕ LeadInlCarrier ι φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ := MvPolynomial.X
  X (.inl none) * X (.inr (.inl none)) * polynomialMvPoly_6 * mkSingle * (∏ f, mvPolyAux_1023 f) *
    (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e
/-- 用剩余类定义 mvPolyAux_189。 -/ private def mvPolyAux_189 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  let X : Option γ ⊕ LeadInlCarrier ι φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ := MvPolynomial.X
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ A * optionAux_2 f))
    fun inlInr_146 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f) *
      (X (.inr (LeadInlCarrier.polynomialMvPoly_5 inlInr_146.1 inlInr_146.2.1)) * subringZMod (inlInr_146.1, inlInr_146.2.2))
open Classical in
/-- 证明条件 XEqGetCond。 -/ private theorem mvPolyMkSingle (𝒜 : UniformlyEncardCond γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        derivationAux_2 c' x mkSingle = (c' none * x (.inl none)) ^ K * derivationAux_2 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        derivationAux_2 c' x polynomialMvPoly_6 =
          (c' none * x (.inl none)) ^ K * derivationAux_2 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, derivationAux_2 c' x (mvPolyAux_1023 f) =
          (c' none * x (.inl none)) ^ K * derivationAux_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZImpl : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ singleMembership : φ × ζ, derivationAux_2 c' x (subringZMod singleMembership) =
          (c' none * x (.inl none)) ^ K * derivationAux_2 c t ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, derivationAux_2 c' x (optionAux_2 f) = (c' none * x (.inl none)) ^ K *
          derivationAux_2 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    XEqGetCond 𝒜 A e (mvPolyAux_238 K A mkSingle mvPolyAux_1023 optionAux_2) (mvPolyAux_397 K e mkSingle polynomialMvPoly_6 mvPolyAux_1023) (mvPolyAux_189 K A mkSingle mvPolyAux_1023 optionAux_2 subringZMod) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [mvPolyAux_238, map_mul, map_pow, derivationEqElim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := derivationEq_10 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, derivationAux_2 c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f s)) ^ A * optionAux_2 f) =
        (c' none * x (.inl none)) ^ K *
          inrInl_2 A x (derivationAux_2 c t 𝒜.D)
            (fun f => derivationAux_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, derivationEqElim, Sum.elim_inr, hE R c' x c t hc hx, map_prod,
        inrInl_2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [mvPolyAux_238, mvPolyAux_397, oneLeExpExp, map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [mvPolyAux_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIff_6 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [mvPolyAux_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [mvPolyAux_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [mvPolyAux_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (mulIff_6 hu hD' (by ring)).mpr (hs f s i)
end EquationSystem
section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]
/-- 证明所列各项剩余类条件。 -/ private theorem boundedDegreeMvPoly_37 {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ}
    {mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ}
    {subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ} (hD : BddDegA H mkSingle) (hP : BddDegA H polynomialMvPoly_6)
    (hB : ∀ f, BddDegA H (mvPolyAux_1023 f)) (hE : ∀ f, BddDegA H (optionAux_2 f)) (hZImpl : ∀ singleMembership, BddDegA H (subringZMod singleMembership)) :
    BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_238 K A mkSingle mvPolyAux_1023 optionAux_2) ∧
      BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_397 K e mkSingle polynomialMvPoly_6 mvPolyAux_1023) ∧
      ∀ l, BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_189 K A mkSingle mvPolyAux_1023 optionAux_2 subringZMod l) := by
  have hCLeH : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have ec2 : ∀ u v : Option γ ⊕ LeadInlCarrier ι φ, BddDegA (1 + 1) (X u * X v : MvPolynomial _ ℤ) :=
    fun u v => sizeEq (boundedDegreeMvPoly_33 u) (boundedDegreeMvPoly_33 v)
  have hBddDegreeEqBy_2 : BddDegA (card φ * H) (∏ f, mvPolyAux_1023 f) := by
    simpa using sizeBound_9 Finset.univ mvPolyAux_1023 fun f _ => hB f
  have hBddDegreeCard : BddDegA (card φ * (1 + 1))
      (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)) :
        MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)) := by
    simpa using sizeBound_9 Finset.univ _ fun f _ => ec2 _ _
  have hclosedAux : ∀ (j : Fin 4) (s : Bool), BddDegA (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f s)) ^ A * optionAux_2 f :
        MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) := by
    intro j s
    simpa using sizeBound_5 Finset.univ _ fun f _ =>
      sizeEq (sizeEq (boundedDegreeMvPoly_33 _) (sizeBound_7 (boundedDegreeMvPoly_33 _) A)) (hE f)
  have dualCond_6 : BddDegA (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (X (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * X (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeBound_7 (boundedDegreeMvPoly_33 _) A) hD) hBddDegreeEqBy_2) hBddDegreeCard)
      (boundedDegreeMvPoly_33 _)) (boundedDegreeMvPoly_33 _)
  refine ⟨boundedDegree_47 ?_ (sizeEq (sizeBound_7 (ec2 _ _) (K + 1)) (sizeEq dualCond_6 (hclosedAux 2 true))),
    boundedDegree_47 ?_ (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq
      (ec2 _ _) hP) hD) hBddDegreeEqBy_2) hBddDegreeCard) (boundedDegreeMvPoly_33 _)) (sizeBound_7 (ec2 _ _) K))
      (sizeBound_7 (boundedDegreeMvPoly_33 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := sizeLeMax (boundedDegree_47 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (sizeEq (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1)))) (hclosedAux 2 true)))
      (boundedDegree_47 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (sizeEq_2 (sizeEq (boundedDegreeMvPoly_33 (.inr (.inr (.inr 0)))) (hclosedAux 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have hComputableEq := sizeEq (sizeEq (sizeEq (sizeEq
      (sizeBound_7 (boundedDegreeMvPoly_33 (.inr (.inl none))) A) hD) hBddDegreeEqBy_2) hBddDegreeCard) (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeEq (sizeEq (sizeBound_7 (ec2 _ _) (K + 1)) hComputableEq) hsub)
    nlinarith
  · have hComputableEq := sizeEq (sizeEq (sizeEq (sizeEq
      (sizeBound_7 (boundedDegreeMvPoly_33 (.inr (.inl none))) A) hBddDegreeEqBy_2) hBddDegreeCard)
      (boundedDegreeMvPoly_33 (.inr (.inr (.inr 0))))) (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeEq (sizeEq (sizeBound_7 (ec2 _ _) (K + 1))
      (sizeEq hComputableEq (hclosedAux 2 true))) (sizeEq (boundedDegreeMvPoly_33 _) (hZImpl _)))
    nlinarith
/-- 证明 arithmeticAux a b ≤ G' b。 -/ private theorem hmonoLeSelfPowLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    arithmeticAux a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hG'⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (hcastAux y)
  have hidAux : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hself _)
  calc arithmeticAux a b ≤ G b := hcastAux b
    _ ≤ G (G^[8] b) := hmono (hidAux 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b
/-- 估计 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) 的上界。 -/ private theorem powBoundAux_482 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ arithmeticAux a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
end Bounds
open Classical in
/-- 选取 den 等，使所列约束同时成立。 -/ private theorem exDenCof {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (algMap152 : BddDegA K 𝒜.D) (hPK : BddDegA K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, BddDegA K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (boundedDegree_145 : ∀ singleMembership : φ × ζ, BddDegA K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hBddUniv : ∀ f, BddDegA K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, BddDegA (4 * (g + 2) * (2 * K + 2)) den ∧
      BddDegA (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, BddDegA (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ XEqGetCond 𝒜 A e den cof num := by
  have hb := boundedDegreeMvPoly_37 (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (boundedDegreeEvalDistinct (φ := φ) K algMap152) (boundedDegreeEvalDistinct (φ := φ) K hPK)
    (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBK f)) (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBddUniv f))
    (fun singleMembership => boundedDegreeEvalDistinct (φ := φ) K (boundedDegree_145 singleMembership))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, mvPolyMkSingle 𝒜 hW K A e (evalNe2 φ K 𝒜.D)
    (evalNe2 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalNe2 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalNe2 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun singleMembership => evalNe2 φ K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ algMap152.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx singleMembership => derivationEqInl K _ (boundedDegree_145 singleMembership).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBddUniv f).1 c' x c t hc hx
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.hstepHsize : IntermediateFieldSubmodMatrixData NatDegreeCardCond := by
  intro a G G' hstepA γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨hCastSuccEq, hTotalDegreeLeG, hMulEq_13, hHC⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : BddDegA g (-𝒜.W.coeff 0) := sizeEq_2 (hTotalDegreeLeG.2 0)
  have hβ : ∀ f, BddDegA ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => boundedDegreeEval (hHC f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have hValueEqZero_18 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : BddDegA ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine boundedDegree_47 ?_ (sizeBound_9 Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have hBddUniv : ∀ f, BddDegA ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine boundedDegree_47 ?_ (sizeEq hCastSuccEq (sizeBound_9 _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    exDenCof 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (boundedDegree_47 (hgb.trans hValueEqZero_18) hCastSuccEq) hPK (fun f => boundedDegree_47 hValueEqZero_18 (hβ f))
    (fun singleMembership => boundedDegree_47 hValueEqZero_18 (boundedDegreeEval (hMulEq_13 singleMembership.1 singleMembership.2) hr)) hBddUniv
  have hT := (powBoundAux_482 a g).trans (hmonoLeSelfPowLe hstepA g)
  exact ⟨den, cof, num, boundedDegree_47 hT h1, boundedDegree_47 hT h2,
    fun l => boundedDegree_47 hT (h3 l), hp⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M18412 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond
/-- 估计 natDegreeMvPoly N c n 的上界。 -/ private theorem powBoundAux_357 (N c n : ℕ) : natDegreeMvPoly N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [natDegreeMvPoly, pow_zero]; omega
  | succ n ih =>
    rw [natDegreeMvPoly, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]
/-- 估计 2 * c * (N + 2) ^ n 的上界。 -/ private theorem powBoundAux_234 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ arithmeticAux a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = arithmeticAux a (N + c) := rfl
/-- 证明 arithmeticAux a b ≤ G' b。 -/ private theorem arithmeticAuxLeSymmetricGrowth {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    arithmeticAux a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := h
  have hidAux : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hcastAux x)
  have h8Aux : b ≤ G^[8] b := Function.id_le_iterate_of_id_le hidAux 8 b
  calc arithmeticAux a b ≤ G b := hcastAux b
    _ ≤ G (G^[8] b) := hmono h8Aux
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hitAux b
/-- 证明条件 ArithCond_26。 -/ theorem powBoundArith : ArithCond_26 := by
  intro a G G' h N c n hn
  exact ⟨natDegreeMvPoly N c n, (powBoundAux_357 N c n).trans ((powBoundAux_234 hn).trans
    (arithmeticAuxLeSymmetricGrowth h _)), Arithmetic.submoduleMatrix.Loc.Sized.huSubsingletonOrNontrivial monotoneWittVector N c n⟩
end Arithmetic.V.SubIffFam
end

end
