import Conjectures.Erdos.ProgressionsPort.G0178
import Conjectures.Erdos.ProgressionsPort.G0179

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateTaggedPairUniformFactors
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

theorem exists_nativeOptionPair_weighted_common_orbit_factors (s : ℕ) :
    ∃ C A : ℕ, 2 ≤ C ∧ 2 ≤ A ∧
    ∀ {J α σ Ω : Type*} [Fintype J] [Fintype α] [Fintype σ] [Fintype Ω]
      {β : J → Type*} [∀ j, Fintype (β j)]
      {L : Type u} {M : J → Type u}
      [LieRing L] [LieAlgebra ℚ L] [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
      {d₀ : ℕ} {d : J → ℕ}
      (D : RationalFilteredNilmanifold L s d₀)
      (E : ∀ j, RationalFilteredNilmanifold (M j) s (d j))
      (e : Basis α ℚ (∀ i : Option J, optionLieSpace L M i)) (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D E).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i}))
      (b : ∀ j, Basis (β j) ℚ (PairAlgebra L (M j))) (ν : ∀ j, β j → ℕ)
      (hG : ∀ j k, (pi (pairModels D (E j))).filtration.layer k =
        Submodule.span ℚ (b j '' {i | k ≤ ν j i}))
      {height : ℕ}, 1 ≤ height →
      (∀ j i k, RationalHeightLE ((b j).repr (optionPairProjection j (e k)) i) height) →
    ∀ {p : ℝ}, 0 ≤ p → (Fintype.card α : ℝ) ≤ p →
      (∀ j, (Fintype.card (β j) : ℝ) ≤ p) →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (height : ℝ) ≤ Real.exp p →
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ p) →
      let P := p + (p + C) ^ C
      ∀ side : σ → ℝ, (∀ i, Real.exp ((P + 2) ^ A) ≤ side i) →
      ∀ (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
      ∀ (g : Ω → ∀ i : Option J,
          (optionFactors D E i).filtration.realification.PolynomialOrbit (fun _ : σ => 1))
        (η : J → L →ₗ[ℚ] ℚ) (θ : ∀ j, M j →ₗ[ℚ] ℚ),
        (∀ a ∈ H, ∀ j,
          (pi (pairModels D (E j))).filtration.ControlledSymbolFactorization
            (b j) (ν j) (hG j) (pairFrequency (η j) (θ j)) side
            (pairOrbitSymbol D (E j) (g a none) (g a (some j)) (b j) (ν j) (hG j)) p) →
        let q := (P + 2) ^ A + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
        ∃ (W : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)
          (v : Fin (Fintype.card α) → (optionProduct D E).filtration.AssociatedGraded)
          (m : ℕ) (H' : Finset Ω),
          H' ⊆ H ∧ 0 < outer.mass H' ∧
          Real.exp (-((q + 2) ^ 5 + q)) * outer.mass H ≤ outer.mass H' ∧
          Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
          BasisGradedSubmodule ((optionProduct D E).filtration.associatedGradedBasis e ω hF)
            ω W.toSubmodule ∧
          (∀ i k, rationalLogHeight
            (((optionProduct D E).filtration.associatedGradedBasis e ω hF).repr (v i) k) ≤ q) ∧
          (∀ j x, x ∈ (optionProduct D E).filtration.realGradedRefiltrationLayer W s →
            realifyFunctional ((pairFrequency (η j) (θ j)).comp
              (optionPairProjection j).toLinearMap) x = 0) ∧
          0 < m ∧ (m : ℝ) ≤ Real.exp q ∧
          ∀ a ∈ H', (optionProduct D E).filtration.HasCommonRefilteredOrbitFactors
            e ω hF side q m W
            ⟨⟨(piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).log,
              (piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).property⟩⟩ := by
  obtain ⟨C, hC, hbudget⟩ := exists_controlledProjectionUniformBudget_power s
  obtain ⟨A, hA, hcommon⟩ := exists_weighted_common_refiltered_orbit_factors s
  refine ⟨C, A, hC, hA, ?_⟩
  intro J α σ Ω _ _ _ _ β _ L M _ _ _ _ d₀ d D E e ω hF b ν hG
    height hheight hentries p hp hα hβ hσ hJ hheightp hstructure P side hside
    outer H hH g η θ hfactor
  have hpP : p ≤ P := by
    dsimp only [P]
    exact le_add_of_nonneg_right (by positivity)
  have hliftP : (p + C) ^ C ≤ P := by
    dsimp only [P]
    exact le_add_of_nonneg_left hp
  have hsidepos (i) : 0 < side i := (Real.exp_pos _).trans_le (hside i)
  apply hcommon (optionProduct D E).filtration e ω hF
    (fun j => (pairFrequency (η j) (θ j)).comp (optionPairProjection j).toLinearMap)
    (hp.trans hpP) (hα.trans hpP) (hσ.trans hpP) (hJ.trans hpP)
    (fun i j k => (hstructure i j k).trans hpP) side hside outer H hH
    (fun a => ⟨⟨(piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).log,
      (piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).property⟩⟩)
  intro a ha j
  obtain ⟨U, hU⟩ := (hfactor a ha j).exists_fastWitness
    (pi (pairModels D (E j))).filtration (b j) (ν j) (hG j)
  have hpull := (optionProduct D E).filtration.controlledSymbolFactorizationAtFast_projection_of_dimensions
    e ω hF (pi (pairModels D (E j))).filtration (b j) (ν j) (hG j)
    (optionPairProjection j) (optionPairProjection_layers D E j)
    (optionPairProjection_layer_surjective D E j) hheight (hentries j)
    hp hα (hβ j) hσ hheightp side hsidepos
    ((optionProduct D E).filtration.realPolynomialSymbolHom e ω hF (fun _ => 1)
      ⟨⟨(piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).log,
        (piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).property⟩⟩)
    (pairFrequency (η j) (θ j)) U
    (by rw [optionPairProjection_jointOrbitSymbol D E j e ω hF (b j) (ν j) (hG j)]; exact hU)
  obtain ⟨m, E₀, P₀, R₀, v₀, hdata⟩ := hpull.mono
    (optionProduct D E).filtration e ω hF ((hbudget p hp).trans hliftP) hsidepos
  exact ⟨m, E₀, P₀, R₀, _, v₀, hdata⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.VectorPolynomial

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct Classical

def allocatedFrozenTaggedPairBudget (s C A : ℕ) (pGeo p : ℝ) : ℝ :=
  (fixedAdaptedSymbolTransferInput pGeo
    (pGeo + p + ((p + 2 + C) ^ C + (s : ℝ) * (9 * p + 23))) + A) ^ A

def allocatedFrozenTaggedFamilyInputBudget (b t : ℝ) : ℝ :=
  b + t + (b + 3) ^ 4 + 1

theorem exists_allocatedFrozenTaggedFamily_common_factors (s : ℕ) (hs : 1 ≤ s) :
    ∃ C A K T : ℕ, 2 ≤ C ∧ 2 ≤ A ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {Pivot α Ω : Type*} [Fintype Pivot] [Fintype α] [Fintype Ω]
      {LG : Type u} {MG : Pivot → Type u}
      [LieRing LG] [LieAlgebra ℚ LG] [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
      [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
      {d₀ : ℕ} {d : Pivot → ℕ}
      (D : RationalFilteredNilmanifold LG s d₀)
      (E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j))
      {pGeo p bnd : ℝ}, 0 ≤ pGeo → 0 ≤ p → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (E j))).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D E).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight ((optionProduct D E).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C A pGeo p
      let r := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := r + (r + K) ^ K
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
      {I Jgeo : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (Jgeo j)]
      {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
      (Γ : AllocatedFrozenTaggedContext (G := G) (X := X) (J := Jgeo) B)
      (Deck : Fin m → Type*) (keep : LayerSamplerVariables G I n B → Prop)
      [Nonempty {i // keep i}], (Fintype.card {i // keep i} : ℝ) ≤ bnd →
      (∀ i, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤ (Γ.sides keep i : ℝ)) →
      (∀ i, Real.exp ((P + 2) ^ T) ≤ (Γ.sides keep i : ℝ)) →
    ∀ (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
    ∀ (g : Ω → ∀ i : Option Pivot,
        (optionFactors D E i).filtration.realification.PolynomialOrbit
          (fun _ : {i // keep i} => 1))
      (eta : Pivot → LG →ₗ[ℚ] ℚ) (theta : ∀ j, MG j →ₗ[ℚ] ℚ)
      (input : ∀ _a : {a // a ∈ H}, ∀ j,
        AllocatedFrozenTaggedPairInput Γ Deck keep D (E j) p),
      (∀ a j
        (c : Basis (Fin (finrank ℚ (PairAlgebra LG (MG j)))) ℚ (PairAlgebra LG (MG j)))
        (w : Fin (finrank ℚ (PairAlgebra LG (MG j))) → ℕ)
        (hc : ∀ k, (pi (pairModels D (E j))).filtration.layer k =
          Submodule.span ℚ (c '' {i | k ≤ w i})),
        pairOrbitSymbol D (E j) (input a j).V.orbit (input a j).W.orbit c w hc =
          pairOrbitSymbol D (E j) (g a.val none) (g a.val (some j)) c w hc) →
      (∀ a j, (input a j).η = eta j) →
      (∀ a j, (input a j).θ = theta j) →
      let q := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      ∃ (W : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)
        (v : Fin (Fintype.card α) → (optionProduct D E).filtration.AssociatedGraded)
        (den : ℕ) (H' : Finset Ω),
        H' ⊆ H ∧ 0 < outer.mass H' ∧
        Real.exp (-((q + 2) ^ 5 + q)) * outer.mass H ≤ outer.mass H' ∧
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule ((optionProduct D E).filtration.associatedGradedBasis e ω hF)
          ω W.toSubmodule ∧
        (∀ i k, rationalLogHeight
          (((optionProduct D E).filtration.associatedGradedBasis e ω hF).repr (v i) k) ≤ q) ∧
        (∀ j x, x ∈ (optionProduct D E).filtration.realGradedRefiltrationLayer W s →
          realifyFunctional ((pairFrequency (eta j) (theta j)).comp
            (optionPairProjection j).toLinearMap) x = 0) ∧
        0 < den ∧ (den : ℝ) ≤ Real.exp q ∧
        ∀ a ∈ H', (optionProduct D E).filtration.HasCommonRefilteredOrbitFactors
          e ω hF (fun i => (Γ.sides keep i : ℝ)) q den W
          ⟨⟨(piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).log,
            (piRealOrbit (fun i => (optionFactors D E i).filtration) (g a)).property⟩⟩ := by
  obtain ⟨C, A, hC, hA, hstep⟩ := exists_allocatedFrozenTaggedPairInput_fixed_basis_step_drop s hs
  obtain ⟨K, T, hK, hT, hcommon⟩ := exists_nativeOptionPair_weighted_common_orbit_factors s
  refine ⟨C, A, K, T, hC, hA, hK, hT, ?_⟩
  intro Pivot α Ω _ _ _ LG MG _ _ _ _ _ _ _ _ _ _ _ _ d₀ d D E
    pGeo p bnd hpGeo hp hbnd hGeo hpGeoB hInvB hα hPivot e ω hF hstructure he
    localCost r P m G X _ _ I Jgeo _ _ n B _ Γ Deck keep _ hkeep hlong hcommonLong
    outer H hH g eta theta input hsymbol heta htheta
  classical
  choose b ν hG _hforward hinverse hlocal using fun j => hstep D (E j) hpGeo (hGeo j)
  have hcost : 0 ≤ localCost := by
    dsimp [localCost, allocatedFrozenTaggedPairBudget, fixedAdaptedSymbolTransferInput]
    positivity
  have hbndR : bnd ≤ r := by
    dsimp [r, allocatedFrozenTaggedFamilyInputBudget]
    linarith [pow_nonneg (show 0 ≤ bnd + 3 by linarith) 4]
  have hcostR : localCost ≤ r := by
    dsimp [r, allocatedFrozenTaggedFamilyInputBudget]
    linarith [pow_nonneg (show 0 ≤ bnd + 3 by linarith) 4]
  have hheightR : (bnd + 3) ^ 4 + 1 ≤ r := by
    dsimp [r, allocatedFrozenTaggedFamilyInputBudget]
    linarith
  have hdim (j) : (Fintype.card (Σ i : Bool, Fin (Bool.rec (d j) d₀ i)) : ℝ) ≤ bnd :=
    (hGeo j).1.trans hpGeoB
  have hβ (j) : (Fintype.card (Fin (finrank ℚ (PairAlgebra LG (MG j)))) : ℝ) ≤ bnd := by
    simpa only [Fintype.card_fin, finrank_eq_card_basis (pi (pairModels D (E j))).basis]
      using hdim j
  have hentries (j i k) : RationalHeightLE
      ((b j).repr (optionPairProjection j (e k)) i) ⌈Real.exp ((bnd + 3) ^ 4)⌉₊ :=
    rationalHeightLE_ceil_exp (optionPairProjection_adapted_logHeight D E j e (b j)
      hbnd (hdim j) he (fun i k => (hinverse j i k).trans hInvB) k i)
  have hheight : (⌈Real.exp ((bnd + 3) ^ 4)⌉₊ : ℝ) ≤ Real.exp r :=
    (ceil_exp_le_exp_add_one (by positivity)).trans (Real.exp_le_exp.mpr hheightR)
  have hsidepos (i) : 0 < (Γ.sides keep i : ℝ) := (Real.exp_pos _).trans_le (hlong i)
  apply hcommon D E e ω hF b ν hG (one_le_ceil_exp _) hentries
    (hbnd.trans hbndR) (hα.trans hbndR) (fun j => (hβ j).trans hbndR)
    (hkeep.trans hbndR) (hPivot.trans hbndR) hheight
    (fun i j k => (hstructure i j k).trans hbndR)
    (fun i => (Γ.sides keep i : ℝ)) hcommonLong outer H hH g eta theta
  intro a ha j
  have hfactor := hlocal j B Γ Deck keep (input ⟨a, ha⟩ j) hlong
  have hfactor' : (pi (pairModels D (E j))).filtration.ControlledSymbolFactorization
      (b j) (ν j) (hG j) (pairFrequency (eta j) (theta j))
      (fun i => (Γ.sides keep i : ℝ))
      (pairOrbitSymbol D (E j) (g a none) (g a (some j)) (b j) (ν j) (hG j)) localCost := by
    simpa only [heta, htheta, hsymbol, allocatedFrozenTaggedPairBudget, localCost]
      using hfactor
  exact hfactor'.mono (pi (pairModels D (E j))).filtration (b j) (ν j) (hG j)
    hcostR hsidepos

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem centralActionBudget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    centralActionBudget p ≤ centralActionBudget q := by
  unfold centralActionBudget
  gcongr

theorem verticalDecompositionBudget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    verticalDecompositionBudget p ≤ verticalDecompositionBudget q := by
  have hc0 := centralActionBudget_nonneg hp
  have hc := centralActionBudget_mono hp hpq
  have hcq0 := hc0.trans hc
  dsimp only [verticalDecompositionBudget]
  gcongr

namespace VectorPolynomial

open RationalFilteredNilmanifold

theorem spatialNativeVerticalParameter_le {p pNative pLocal r : ℝ}
    (hp : 0 ≤ p) (hNative : pNative ≤ p) (hLocal : pLocal ≤ p) (hr : r ≤ p) :
    spatialNativeVerticalParameter pNative pLocal r ≤ 3 * p + 1 := by
  have hmax : max pNative 0 ≤ p := max_le hNative hp
  unfold spatialNativeVerticalParameter
  linarith only [hmax, hLocal, hr]

theorem spatialNativeFactorParameter_le {p pFamily pNative pLocal r : ℝ}
    (hp : 0 ≤ p) (hFamily : pFamily ≤ p) (hNative : pNative ≤ p)
    (hLocal0 : 0 ≤ pLocal) (hLocal : pLocal ≤ p) (hr0 : 0 ≤ r) (hr : r ≤ p) :
    spatialNativeFactorParameter pFamily pNative pLocal r ≤
      2 * p + verticalDecompositionBudget (3 * p + 1) + 2 := by
  have hvertical0 := (spatialNativeVerticalFactorBounds pFamily pNative pLocal r
    hLocal0 hr0).1
  have hvertical := spatialNativeVerticalParameter_le hp hNative hLocal hr
  have hdecomp := verticalDecompositionBudget_mono hvertical0 hvertical
  have hdecomp0 := verticalDecompositionBudget_nonneg (by positivity : 0 ≤ 3 * p + 1)
  apply max_le
  · linarith only [hFamily, hp, hdecomp0]
  · linarith only [hdecomp, hr, hp]

theorem fixedAdaptedSymbolTransferInput_mono {p p' q q' : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpp : p ≤ p') (hqq : q ≤ q') :
    fixedAdaptedSymbolTransferInput p q ≤ fixedAdaptedSymbolTransferInput p' q' := by
  unfold fixedAdaptedSymbolTransferInput
  gcongr

theorem allocatedFrozenTaggedPairBudget_mono (s C A : ℕ)
    {pGeo pGeo' p p' : ℝ} (hGeo0 : 0 ≤ pGeo) (hp0 : 0 ≤ p)
    (hGeo : pGeo ≤ pGeo') (hp : p ≤ p') :
    allocatedFrozenTaggedPairBudget s C A pGeo p ≤
      allocatedFrozenTaggedPairBudget s C A pGeo' p' := by
  unfold allocatedFrozenTaggedPairBudget fixedAdaptedSymbolTransferInput
  gcongr

theorem allocatedFrozenTaggedFamilyInputBudget_mono {b b' t t' : ℝ}
    (hb : 0 ≤ b) (hbb : b ≤ b') (htt : t ≤ t') :
    allocatedFrozenTaggedFamilyInputBudget b t ≤
      allocatedFrozenTaggedFamilyInputBudget b' t' := by
  unfold allocatedFrozenTaggedFamilyInputBudget
  gcongr

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateTaggedPairFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {s d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    {H : Finset Ω}

def extendedJointOrbit
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
    (a : Ω) : ∀ i : Option Pivot,
      (optionFactors D E i).filtration.realification.PolynomialOrbit
        (fun _ : {i // keep i} => 1) :=
  if ha : a ∈ H then F.jointOrbit ⟨a, ha⟩ else fun _ => 1

omit [Fintype Ω] in
@[simp] theorem extendedJointOrbit_mem
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
    (a : Ω) (ha : a ∈ H) : F.extendedJointOrbit a = F.jointOrbit ⟨a, ha⟩ := by
  simp only [extendedJointOrbit, dite_eq_left ha]

def CommonFactors
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
    (outer : FiniteProbabilityWeights Ω)
    {α : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D E).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i})) (q : ℝ) : Prop :=
  ∃ (W : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)
    (v : Fin (Fintype.card α) → (optionProduct D E).filtration.AssociatedGraded)
    (den : ℕ) (H' : Finset Ω),
    H' ⊆ H ∧ 0 < outer.mass H' ∧
    Real.exp (-((q + 2) ^ 5 + q)) * outer.mass H ≤ outer.mass H' ∧
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule ((optionProduct D E).filtration.associatedGradedBasis e ω hF)
      ω W.toSubmodule ∧
    (∀ i k, rationalLogHeight
      (((optionProduct D E).filtration.associatedGradedBasis e ω hF).repr (v i) k) ≤ q) ∧
    (∀ j x, x ∈ (optionProduct D E).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional ((pairFrequency (F.η j) (F.θ j)).comp
        (optionPairProjection j).toLinearMap) x = 0) ∧
    0 < den ∧ (den : ℝ) ≤ Real.exp q ∧
    ∀ a ∈ H', (optionProduct D E).filtration.HasCommonRefilteredOrbitFactors
      e ω hF (fun i : {i // keep i} => (A.sides i.val : ℝ)) q den W
      ⟨⟨(piRealOrbit (fun i => (optionFactors D E i).filtration)
          (F.extendedJointOrbit a)).log,
        (piRealOrbit (fun i => (optionFactors D E i).filtration)
          (F.extendedJointOrbit a)).property⟩⟩

theorem exists_common_factors (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (E j))).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D E).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight ((optionProduct D E).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let r := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := r + (r + K) ^ K
    ∀ (outer : FiniteProbabilityWeights Ω), 0 < outer.mass H →
    ∀ (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
      [Nonempty {i // keep i}], (Fintype.card {i // keep i} : ℝ) ≤ bnd →
      (∀ i : {i // keep i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keep i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let q := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      F.CommonFactors outer e ω hF q := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedFrozenTaggedFamily_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF
    hstructure he localCost r P outer hH F _ hkeep hlong hcommonLong
  have hresult := hcommon D E hpGeo F.hp hbnd hGeo hpGeoB hInvB hα hPivot
    e ω hF hstructure he B F.context Deck keep hkeep
    (by simpa only [F.context_sides] using hlong)
    (by simpa only [F.context_sides] using hcommonLong)
    outer H hH F.extendedJointOrbit F.η F.θ F.input
    (fun a j c w hc => by
      simpa only [F.extendedJointOrbit_mem a.val a.property] using F.pair_symbol a j c w hc)
    (fun a j => F.input_η a j) (fun a j => F.input_θ a j)
  simpa only [CommonFactors, F.context_sides] using hresult

end AllocatedExternalCandidateTaggedPairFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def candidateFrontFactorScalarConclusion (s : ℕ)
    (p actualGeometry cost terminal commonInput fast longThreshold
      aProjected aCommon aMarkInput common aAdapted aMarkBudget aJointGeo initialShort : ℝ) : Prop :=
  terminal ∈ Set.Icc 0 commonInput ∧
    allocatedCandidateCommonFastBudget s terminal ≤ fast ∧
    max cost initialShort ≤ longThreshold ∧
    (aProjected + 2) ^ 3 + aCommon ≤ commonInput ∧
    aMarkInput ∈ Set.Icc 0 commonInput ∧
    aCommon ∈ Set.Icc 0 common ∧
    p ≤ commonInput ∧ actualGeometry ≤ commonInput ∧
    aAdapted ≤ commonInput ∧ aMarkBudget ≤ commonInput ∧
    aJointGeo ≤ commonInput ∧ (aProjected + 2) ^ 4 ≤ commonInput ∧ cost ≤ commonInput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateTaggedPairFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {s d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    {H : Finset Ω}

def longJointOrbit
    {Λ : Type*}
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck Λ Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
    (keepLong : LayerSamplerVariables G I n B → Prop) (a : Λ) :
    ∀ i : Option Pivot, (optionFactors D E i).filtration.realification.PolynomialOrbit
      (fun _ : {i // keepLong i} => 1) :=
  fun i => (optionFactors D E i).filtration.polynomialOrbitRealChart
    (fun _ : {i // keep i} => 1) (fun _ : {i // keepLong i} => 1)
    ((F.chart a).axisPolynomial keepLong (fun _ => 0))
    ((F.chart a).axisPolynomial_support keepLong (fun _ => 0)) (F.jointOrbit a i)

def extendedLongJointOrbit
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
    (keepLong : LayerSamplerVariables G I n B → Prop) (a : Ω) :
    ∀ i : Option Pivot, (optionFactors D E i).filtration.realification.PolynomialOrbit
      (fun _ : {i // keepLong i} => 1) :=
  if ha : a ∈ H then F.longJointOrbit keepLong ⟨a, ha⟩ else fun _ => 1

omit [Fintype Ω] in
@[simp] theorem extendedLongJointOrbit_mem
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
    (keepLong : LayerSamplerVariables G I n B → Prop) (a : Ω) (ha : a ∈ H) :
    F.extendedLongJointOrbit keepLong a = F.longJointOrbit keepLong ⟨a, ha⟩ := by
  simp only [extendedLongJointOrbit, dite_eq_left ha]

end AllocatedExternalCandidateTaggedPairFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateTaggedPairFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {s d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    {H : Finset Ω}

variable
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)

def extendedJointPolynomialOrbit (a : Ω) :
    ((optionProduct D E).filtration.realification.adaptedPolynomialFiltration
      (fun _ : {i // keep i} => 1)).Group :=
  ⟨⟨(piRealOrbit (fun i => (optionFactors D E i).filtration)
      (F.extendedJointOrbit a)).log,
    (piRealOrbit (fun i => (optionFactors D E i).filtration)
      (F.extendedJointOrbit a)).property⟩⟩

variable (outer : FiniteProbabilityWeights Ω) (js : List Pivot)
    {α κ : Type*} [Fintype α] [Fintype κ]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D E).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))

abbrev quotientFiltration := D.filtration.pivotProductQuotientFiltration φ F.η js
  (NilpotentLieFiltration.pi (fun j => (E j).filtration))

variable
    (c : Basis κ ℚ ((LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) × (∀ j, MG j)))
    (ν : κ → ℕ)
    (hQ : ∀ k, (F.quotientFiltration js).layer k = Submodule.span ℚ (c '' {i | k ≤ ν i}))

def QuotientFactors (q pProj : ℝ) : Prop :=
  ∃ (W : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)
    (v : Fin (Fintype.card α) → (optionProduct D E).filtration.AssociatedGraded)
    (V : LieSubalgebra ℚ (F.quotientFiltration js).AssociatedGraded) (den denQ : ℕ) (H' : Finset Ω),
    H' ⊆ H ∧ 0 < outer.mass H' ∧
    Real.exp (-((q + 2) ^ 5 + q)) * outer.mass H ≤ outer.mass H' ∧
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule ((optionProduct D E).filtration.associatedGradedBasis e ω hF)
      ω W.toSubmodule ∧
    (∀ i k, rationalLogHeight
      (((optionProduct D E).filtration.associatedGradedBasis e ω hF).repr (v i) k) ≤ q) ∧
    0 < den ∧ (den : ℝ) ≤ Real.exp q ∧
    (∀ a ∈ H', (optionProduct D E).filtration.HasCommonRefilteredOrbitFactors
      e ω hF (fun i : {i // keep i} => (A.sides i.val : ℝ)) q den W
      (F.extendedJointPolynomialOrbit a)) ∧
    V = optionCommonPivotQuotientFast D E φ F.η js W ∧
    0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
    (∀ a ∈ H', ∃ El Pl Rl :
      (F.quotientFiltration js).RealPolynomialSymbolGroup (fun _ : {i // keep i} => 1),
      El * Pl * Rl = (F.quotientFiltration js).realPolynomialSymbolHom c ν hQ (fun _ => 1)
        ((optionProduct D E).filtration.realPolynomialGroupMap (F.quotientFiltration js)
          (optionPivotProductQuotientMap D φ F.η js)
          (optionPivotProductQuotientMap_mem_layer D E φ F.η js)
          (fun _ => 1) (F.extendedJointPolynomialOrbit a)) ∧
      Pl.coord ∈ realificationLieSubalgebra
        ((F.quotientFiltration js).symbolPointwiseSubalgebra c ν hQ (fun _ => 1) V) ∧
      (F.quotientFiltration js).SymbolSlowBound c ν hQ (fun _ => 1)
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) (Real.exp ((pProj + 2) ^ 3 + q)) El ∧
      (F.quotientFiltration js).SymbolRationalGrid c ν hQ (fun _ => 1) denQ Rl) ∧
    BasisGradedSubmodule ((F.quotientFiltration js).associatedGradedBasis c ν hQ) ν V.toSubmodule ∧
    (∀ x ∈ (F.quotientFiltration js).gradedRefiltrationLayer V s,
      D.filtration.pivotProductMarkedMap φ F.η js x = 0 → x = 0) ∧
    (∀ (Gmark : NilpotentLieFiltration (LM × (∀ j, MG j)) s)
      (hmarked : ∀ k, ∀ x ∈ (F.quotientFiltration js).layer k,
        D.filtration.pivotProductMarkedMap φ F.η js x ∈ Gmark.layer k),
      ∀ a ∈ V, basisGradeProjection ((F.quotientFiltration js).associatedGradedBasis c ν hQ) ν s a = a →
        (F.quotientFiltration js).associatedGradedMap Gmark (D.filtration.pivotProductMarkedMap φ F.η js)
          hmarked a = 0 → a = 0)

theorem CommonFactors.toQuotientFactors
    [Fintype (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : {i // keep i} => 1) ν)]
    {q pProj : ℝ} (hcommon : F.CommonFactors outer e ω hF q)
    {height : ℕ} (hheight : 1 ≤ height)
    (hentries : ∀ i j,
      RationalHeightLE (c.repr (optionPivotProductQuotientMap D φ F.η js (e j)) i) height)
    (hpProj : 0 ≤ pProj) (hqProj : q ≤ pProj)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω) : ℝ) ≤ pProj)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : {i // keep i} => 1) ν) : ℝ) ≤ pProj)
    (hheightProj : (height : ℝ) ≤ Real.exp pProj) :
    F.QuotientFactors outer js e ω hF c ν hQ q pProj := by
  dsimp only [QuotientFactors, quotientFiltration]
  obtain ⟨W, v, den, H', hsub, hmass, hmassLower, hspan, hgraded, hheightW,
    hzero, hden, hdenBound, hfactor⟩ := hcommon
  have hside (i : {i // keep i}) : (0 : ℝ) < A.sides i.val :=
    Nat.cast_pos.mpr (A.sides_pos i.val)
  have hdenProj : (den : ℝ) ≤ Real.exp pProj :=
    hdenBound.trans (Real.exp_le_exp.mpr hqProj)
  obtain ⟨denQ, hdenQ, hdenQBound, hdiv, hquotient, hquotientGraded, hkernel, hgradedKernel⟩ :=
    exists_optionCommonPivotQuotient_family_symbol_factors
      D E φ F.η js e ω hF c ν hQ hheight hden hentries hpProj
      hsource htarget hheightProj hdenProj W hgraded F.θ hzero
      H' (fun i : {i // keep i} => (A.sides i.val : ℝ)) hside q
      F.extendedJointPolynomialOrbit hfactor
  refine ⟨W, v, optionCommonPivotQuotientFast D E φ F.η js W, den, denQ, H',
    hsub, hmass, hmassLower, hspan, hgraded, hheightW, hden, hdenBound, hfactor,
    rfl, hdenQ, hdenQBound, hdiv, ?_, hquotientGraded, hkernel, hgradedKernel⟩
  exact hquotient

end AllocatedExternalCandidateTaggedPairFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateTaggedPairFamily_common_factors
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

    {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    {H : Finset Ω},
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (E j))).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D E).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight ((optionProduct D E).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let r := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := r + (r + K) ^ K
    ∀ (outer : FiniteProbabilityWeights Ω), 0 < outer.mass H →
    ∀ (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
      [Nonempty {i // keep i}], (Fintype.card {i // keep i} : ℝ) ≤ bnd →
      (∀ i : {i // keep i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keep i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let q := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      F.CommonFactors outer e ω hF q := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedFrozenTaggedFamily_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Ω Pivot _ _ LG LM MG _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₀ t d D E Fmark φ marked
    keep cost p periodCap coverCap Lip H
    α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF
    hstructure he localCost r P outer hH F _ hkeep hlong hcommonLong
  have hresult := hcommon D E hpGeo F.hp hbnd hGeo hpGeoB hInvB hα hPivot
    e ω hF hstructure he B F.context Deck keep hkeep
    (by simpa only [F.context_sides] using hlong)
    (by simpa only [F.context_sides] using hcommonLong)
    outer H hH F.extendedJointOrbit F.η F.θ F.input
    (fun a j c w hc => by
      simpa only [F.extendedJointOrbit_mem a.val a.property] using F.pair_symbol a j c w hc)
    (fun a j => F.input_η a j) (fun a j => F.input_θ a j)
  simpa only [AllocatedExternalCandidateTaggedPairFamily.CommonFactors, F.context_sides] using hresult

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateTaggedPairLongUniformFactors
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    {periodCap coverCap : ℝ} {Lip : ℝ≥0}

local notation "Γ" => A.frozenTaggedContext hpoly hτ1 hξ hσ1 Cgeo hCgeo hchart hsmall
  periodCap coverCap Lip

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := Deck) A cost)

theorem retainedLength_of_densityBudget {densityBudget p : ℝ}
    (hdense : IsDenseCommonStrideBox
      (fun i : C.Variables => A.sides i.val) densityBudget C.slice.integerPoints)
    (hbudget : densityBudget ≤ p) (i : C.Variables) :
    Real.exp (-p) * (A.sides i.val : ℝ) ≤ C.slice.length i :=
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hbudget))
    (Nat.cast_nonneg (A.sides i.val))).trans
      (C.slice.length_lower_of_dense C.step_pos hdense i)

end AllocatedExternalLocalChart

namespace AllocatedFrozenTaggedPairInput

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := Deck) A cost)
    {LG MG LM : Type u} [LieRing LG] [LieAlgebra ℚ LG]
    [LieRing MG] [LieAlgebra ℚ MG] [LieRing LM] [LieAlgebra ℚ LM]
    {s d e t : ℕ} {D : RationalFilteredNilmanifold LG s d}
    {E : RationalFilteredNilmanifold MG s e} {Fmark : NilpotentLieFiltration LM t}
    {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (reference : D.Niltest (fullTaggedVariableWeight (X := X) J))
    (partner : E.Niltest (fullTaggedVariableWeight (X := X) J))
    (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    {p : ℝ} (hp : 0 ≤ p) (hretained : ∀ i : C.Variables,
      Real.exp (-p) * (A.sides i.val : ℝ) ≤ C.slice.length i)
    (hperiod : ((twist.modulus * twist.cover : ℕ) : ℝ) ≤ Real.exp p)
    (hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
      ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p)
    (hV : reference.ComplexityLE p) (hW : partner.ComplexityLE p)
    (hWnorm : partner.normBound ≤ 1)
    (η : LG →ₗ[ℚ] ℚ) (θ : MG →ₗ[ℚ] ℚ)
    (hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
    (hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
      reference.observable (z • x) = CircleFourier.character
        ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * reference.observable x)
    (hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
      partner.observable (z • x) = CircleFourier.character
        ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * partner.observable x)
    (hK : (Fintype.card C.Variables : ℝ) ≤ p)

def ofCandidate_of_retainedLength
    (hcorr : Real.exp (-p) ≤
      ‖(C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean (fun t =>
        star (twist.eval N poly (C.physical t.val)) *
          (reference.observable (candidate.value t.val) * partner.eval (C.chartValues t.val)))‖) :
    AllocatedFrozenTaggedPairInput Γ Deck C.keep D E p where
  twist := twist
  c := C.centerLift
  a := C.path.1.val
  v := C.path.2.val
  hv := by
    change C.path.2.val ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1
    simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq]
      using C.path.2.property
  sample := C.sample
  read := C.read
  hread := C.recovered
  fixed := C.fixed
  hfixed := C.fixed_in_box
  q := C.step
  Q := C.slice
  hq := C.step_pos
  hlen := C.slice.length_pos_of_dense C.dense
  hQ := hretained
  V := reference.withOrbit candidate.orbit
  W := partner.integerChartPullback (fun _ : C.Variables => 1) C.integerChart C.integerChart_support
  hp := hp
  hperiod := hperiod
  hvariationBound := hvariation
  hV := hV
  hW := hW
  hWnorm := hWnorm
  η := η
  θ := θ
  hηheight := hηheight
  hθheight := hθheight
  hη := hη
  hθ := hθ
  hK := hK
  hbias := by
    change Real.exp (-p) ≤
      ‖(C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean (fun t =>
        star (twist.eval N poly (integerSampledSpatial C.integerChart t.val)) *
          ((reference.withOrbit candidate.orbit).eval t.val *
            (partner.integerChartPullback (fun _ : C.Variables => 1)
              C.integerChart C.integerChart_support).eval t.val))‖
    simp only [C.integerChart_spatial, Niltest.integerChartPullback_eval,
      Niltest.withOrbit_eval]
    exact hcorr

variable (hcorr : Real.exp (-p) ≤
  ‖(C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean (fun t =>
    star (twist.eval N poly (C.physical t.val)) *
      (reference.observable (candidate.value t.val) * partner.eval (C.chartValues t.val)))‖)

local notation "candidateInput" => ofCandidate_of_retainedLength A hpoly hτ1 hξ hσ1 Cgeo hCgeo hchart hsmall
  C candidate reference partner twist hp hretained hperiod hvariation hV hW hWnorm
  η θ hηheight hθheight hη hθ hK hcorr

@[simp] theorem ofCandidate_of_retainedLength_V_orbit :
    (candidateInput).V.orbit = candidate.orbit := rfl

@[simp] theorem ofCandidate_of_retainedLength_W_orbit :
    (candidateInput).W.orbit =
      (partner.integerChartPullback (fun _ : C.Variables => 1)
        C.integerChart C.integerChart_support).orbit := rfl

def ofCandidate_of_retainedLength_of_localLaw
    (hcorr : Real.exp (-p) ≤ ‖C.localLaw.complexMean (fun site =>
      star (twist.eval N poly (A.physical C.path site)) *
        (reference.observable (candidate.value (C.retainedParameter site.val)) *
          partner.eval (fullTaggedPhysicalIntegerPoint J poly
            (fun j => (C.centerLift j).val) (A.physical C.path site))))‖) :
    AllocatedFrozenTaggedPairInput Γ Deck C.keep D E p := by
  apply ofCandidate_of_retainedLength A hpoly hτ1 hξ hσ1 Cgeo hCgeo hchart hsmall C candidate
    reference partner twist hp hretained hperiod hvariation hV hW hWnorm
    η θ hηheight hθheight hη hθ hK
  have he := C.localLaw_complexMean_eq_fullSliceLaw (fun x =>
    star (twist.eval N poly (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val))) *
      (reference.observable (candidate.value (C.retainedParameter x)) *
        partner.eval (fullTaggedPhysicalIntegerPoint J poly
          (fun j => (C.centerLift j).val)
          (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)))))
  change Real.exp (-p) ≤ ‖C.localLaw.complexMean (fun site =>
    star (twist.eval N poly (jointIntegerPhysicalSite site.val (C.path.1.val, C.path.2.val))) *
      (reference.observable (candidate.value (C.retainedParameter site.val)) *
        partner.eval (fullTaggedPhysicalIntegerPoint J poly
          (fun j => (C.centerLift j).val)
          (jointIntegerPhysicalSite site.val (C.path.1.val, C.path.2.val)))))‖ at hcorr
  rw [he] at hcorr
  have hf : (fun t : integerBox (fun i : C.Variables => A.sides i.val) =>
      star (twist.eval N poly (C.physical t.val)) *
        (reference.observable (candidate.value t.val) * partner.eval (C.chartValues t.val))) =
      (fun t => star (twist.eval N poly
        (jointIntegerPhysicalSite (C.parameter t.val) (C.path.1.val, C.path.2.val))) *
          (reference.observable (candidate.value (C.retainedParameter (C.parameter t.val))) *
            partner.eval (fullTaggedPhysicalIntegerPoint J poly
              (fun j => (C.centerLift j).val)
              (jointIntegerPhysicalSite (C.parameter t.val) (C.path.1.val, C.path.2.val))))) := by
    funext t
    rw [C.retainedParameter_parameter,
      C.chartValues_eq_physicalIntegerPoint hσ1 Cgeo hCgeo hchart hsmall hpoly t.val t.property]
    rfl
  rw [hf]
  exact hcorr

end AllocatedFrozenTaggedPairInput

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateTaggedPairFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {s d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck Ω Pivot D E Fmark φ marked
      keep cost p periodCap coverCap Lip)

theorem exists_long_pair_inputs
    (keepLong : LayerSamplerVariables G I n B → Prop)
    (hsub : ∀ i, keepLong i → keep i) :
    ∃ input : ∀ _a : Ω, ∀ j : Pivot,
        AllocatedFrozenTaggedPairInput F.context Deck keepLong D (E j) p,
      ∀ a j, (input a j).η = F.η j ∧ (input a j).θ = F.θ j ∧
        ∀ (c : Basis (Fin (finrank ℚ (PairAlgebra LG (MG j)))) ℚ
            (PairAlgebra LG (MG j)))
          (w : Fin (finrank ℚ (PairAlgebra LG (MG j))) → ℕ)
          (hc : ∀ k, (pi (pairModels D (E j))).filtration.layer k =
            Submodule.span ℚ (c '' {i | k ≤ w i})),
          pairOrbitSymbol D (E j) (input a j).V.orbit (input a j).W.orbit c w hc =
            pairOrbitSymbol D (E j)
              ((F.candidate a).axisOrbit keepLong (fun _ => 0))
              ((E j).filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
                ((F.chart a).axisPolynomial keepLong (fun _ => 0))
                ((F.chart a).axisPolynomial_support keepLong (fun _ => 0))
                (F.jointOrbit a (some j))) c w hc := by
  classical
  have hKlong : (Fintype.card {i // keepLong i} : ℝ) ≤ p := by
    have hcard : Fintype.card {i // keepLong i} ≤ Fintype.card {i // keep i} :=
      Fintype.card_le_of_injective
        (fun i : {i // keepLong i} => (⟨i.val, hsub i.val i.property⟩ : {i // keep i}))
        (fun i j h => Subtype.ext
          (congrArg (fun k : {i // keep i} => k.val) h))
    exact (Nat.cast_le.mpr hcard).trans F.hK
  suffices hsingle : ∀ a : Ω, ∀ j : Pivot,
      ∃ input : AllocatedFrozenTaggedPairInput F.context Deck keepLong D (E j) p,
        input.η = F.η j ∧ input.θ = F.θ j ∧
          ∀ (c : Basis (Fin (finrank ℚ (PairAlgebra LG (MG j)))) ℚ
              (PairAlgebra LG (MG j)))
            (w : Fin (finrank ℚ (PairAlgebra LG (MG j))) → ℕ)
            (hc : ∀ k, (pi (pairModels D (E j))).filtration.layer k =
              Submodule.span ℚ (c '' {i | k ≤ w i})),
            pairOrbitSymbol D (E j) input.V.orbit input.W.orbit c w hc =
              pairOrbitSymbol D (E j)
                ((F.candidate a).axisOrbit keepLong (fun _ => 0))
                ((E j).filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
                  ((F.chart a).axisPolynomial keepLong (fun _ => 0))
                  ((F.chart a).axisPolynomial_support keepLong (fun _ => 0))
                  (F.jointOrbit a (some j))) c w hc by
    choose input hinput using hsingle
    exact ⟨input, hinput⟩
  intro a j
  let C := F.chart a
  let candidate := F.candidate a
  have hkeep : ∀ i, keepLong i → C.keep i := hsub
  let test : A.Site → D.Space → ℂ := fun site x =>
    star ((F.twist a j).eval N poly (A.physical C.path site)) *
      ((F.reference a j).observable x *
        (F.selected j).eval (fullTaggedPhysicalIntegerPoint J poly
          (fun k => (C.centerLift k).val) (A.physical C.path site)))
  have hstart : Real.exp (-p) ≤
      ‖C.localLaw.complexMean (fun site => test site (candidate.siteValue site))‖ := by
    change Real.exp (-p) ≤ ‖(F.chart a).localLaw.complexMean _‖
    rw [F.chart_localLaw]
    exact F.hcorr a j
  obtain ⟨fixed, hfixed, hfiber⟩ :=
    candidate.exists_restrictAxes_site_norm keepLong hkeep test
  let C' := C.restrictAxes keepLong hkeep fixed hfixed
  let candidate' := candidate.restrictAxes keepLong hkeep fixed hfixed
  have hcorr : Real.exp (-p) ≤ ‖C'.localLaw.complexMean (fun site =>
      star ((F.twist a j).eval N poly (A.physical C'.path site)) *
        ((F.reference a j).observable (candidate'.value (C'.retainedParameter site.val)) *
          (F.selected j).eval (fullTaggedPhysicalIntegerPoint J poly
            (fun k => (C'.centerLift k).val) (A.physical C'.path site))))‖ :=
    hstart.trans hfiber
  let input := AllocatedFrozenTaggedPairInput.ofCandidate_of_retainedLength_of_localLaw A
    F.hpoly F.hτ1 F.hξ F.hσ1 F.Cgeo F.hCgeo F.hchart F.hsmall
    C' candidate' (F.reference a j) (F.selected j) (F.twist a j)
    F.hp (C'.retainedLength_of_densityBudget C'.dense F.hcost)
    (F.hperiod a j) F.hvariation (F.hV a j) (F.hW j) (F.hWnorm j)
    (F.η j) (F.θ j) (F.hηheight j) (F.hθheight j) (F.hη a j) (F.hθ j) hKlong hcorr
  refine ⟨input, rfl, rfl, ?_⟩
  intro c w hc
  change pairOrbitSymbol D (E j) (candidate.axisOrbit keepLong fixed)
    ((F.selected j).integerChartPullback (fun _ => 1)
      C'.integerChart C'.integerChart_support).orbit c w hc = _
  rw [(F.selected j).integerChartPullback_orbit_eq_of_orbit_eq (fun _ => 1)
    C'.integerChart C'.integerChart_support (F.ambient j) (F.selected_orbit j)]
  simp only [Niltest.integerChartPullback_orbit]
  rw [C.restrictAxes_polynomialOrbitRealChart keepLong hkeep fixed hfixed
    (E j).filtration (F.ambient j).orbit]
  exact candidate.pairOrbitSymbol_axisOrbit_independent (E j) keepLong fixed (fun _ => 0)
    (F.jointOrbit a (some j)) c w hc

end AllocatedExternalCandidateTaggedPairFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateTaggedPairFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {s d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    {H : Finset Ω}

def LongCommonFactors
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
    (keepLong : LayerSamplerVariables G I n B → Prop)
    (outer : FiniteProbabilityWeights Ω)
    {α : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D E).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i})) (q : ℝ) : Prop :=
  ∃ (W : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)
    (v : Fin (Fintype.card α) → (optionProduct D E).filtration.AssociatedGraded)
    (den : ℕ) (H' : Finset Ω),
    H' ⊆ H ∧ 0 < outer.mass H' ∧
    Real.exp (-((q + 2) ^ 5 + q)) * outer.mass H ≤ outer.mass H' ∧
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule ((optionProduct D E).filtration.associatedGradedBasis e ω hF)
      ω W.toSubmodule ∧
    (∀ i k, rationalLogHeight
      (((optionProduct D E).filtration.associatedGradedBasis e ω hF).repr (v i) k) ≤ q) ∧
    (∀ j x, x ∈ (optionProduct D E).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional ((pairFrequency (F.η j) (F.θ j)).comp
        (optionPairProjection j).toLinearMap) x = 0) ∧
    0 < den ∧ (den : ℝ) ≤ Real.exp q ∧
    ∀ a ∈ H', (optionProduct D E).filtration.HasCommonRefilteredOrbitFactors
      e ω hF (fun i : {i // keepLong i} => (A.sides i.val : ℝ)) q den W
      ⟨⟨(piRealOrbit (fun i => (optionFactors D E i).filtration)
          (F.extendedLongJointOrbit keepLong a)).log,
        (piRealOrbit (fun i => (optionFactors D E i).filtration)
          (F.extendedLongJointOrbit keepLong a)).property⟩⟩

theorem exists_long_common_factors (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (E j))).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D E).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight ((optionProduct D E).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let r := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := r + (r + K) ^ K
    ∀ (outer : FiniteProbabilityWeights Ω), 0 < outer.mass H →
    ∀ (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
      (keepLong : LayerSamplerVariables G I n B → Prop)
      (_hsub : ∀ i, keepLong i → keep i)
      [Nonempty {i // keepLong i}], (Fintype.card {i // keepLong i} : ℝ) ≤ bnd →
      (∀ i : {i // keepLong i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keepLong i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let q := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      F.LongCommonFactors keepLong outer e ω hF q := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedFrozenTaggedFamily_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF
    hstructure he localCost r P outer hH F keepLong hsub _ hkeep hlong hcommonLong
  obtain ⟨input, hinput⟩ := F.exists_long_pair_inputs keepLong hsub
  have hresult := hcommon D E hpGeo F.hp hbnd hGeo hpGeoB hInvB hα hPivot
    e ω hF hstructure he B F.context Deck keepLong hkeep
    hlong hcommonLong outer H hH (F.extendedLongJointOrbit keepLong) F.η F.θ input
    (fun a j c w hc => by
      rw [F.extendedLongJointOrbit_mem keepLong a.val a.property]
      exact (hinput a j).2.2 c w hc)
    (fun a j => (hinput a j).1) (fun a j => (hinput a j).2.1)
  exact hresult

end AllocatedExternalCandidateTaggedPairFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateTaggedPairFamily_long_common_factors
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

    {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    {H : Finset Ω},
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (E j))).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D E).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight ((optionProduct D E).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let r := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := r + (r + K) ^ K
    ∀ (outer : FiniteProbabilityWeights Ω), 0 < outer.mass H →
    ∀ (F : AllocatedExternalCandidateTaggedPairFamily A Deck {a // a ∈ H} Pivot
      D E Fmark φ marked keep cost p periodCap coverCap Lip)
      (keepLong : LayerSamplerVariables G I n B → Prop)
      (_hsub : ∀ i, keepLong i → keep i)
      [Nonempty {i // keepLong i}], (Fintype.card {i // keepLong i} : ℝ) ≤ bnd →
      (∀ i : {i // keepLong i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keepLong i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let q := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      F.LongCommonFactors keepLong outer e ω hF q := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedFrozenTaggedFamily_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Ω Pivot _ _ LG LM MG _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₀ t d D E Fmark φ marked
    keep cost p periodCap coverCap Lip H
    α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF
    hstructure he localCost r P outer hH F keepLong hsub _ hkeep hlong hcommonLong
  obtain ⟨input, hinput⟩ := F.exists_long_pair_inputs keepLong hsub
  have hresult := hcommon D E hpGeo F.hp hbnd hGeo hpGeoB hInvB hα hPivot
    e ω hF hstructure he B F.context Deck keepLong hkeep
    hlong hcommonLong outer H hH (F.extendedLongJointOrbit keepLong) F.η F.θ input
    (fun a j c w hc => by
      rw [F.extendedLongJointOrbit_mem keepLong a.val a.property]
      exact (hinput a j).2.2 c w hc)
    (fun a j => (hinput a j).1) (fun a j => (hinput a j).2.1)
  exact hresult

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateSpatialNativeLongCommonFactors
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

def longJointOrbit (keepLong : LayerSamplerVariables G I n B → Prop) (a : Ω) :
    ∀ i : Option Pivot,
      (optionFactors D (fun j => (F.native j).model) i).filtration.realification.PolynomialOrbit
        (fun _ : {i // keepLong i} => 1) :=
  fun i => (optionFactors D (fun j => (F.native j).model) i).filtration.polynomialOrbitRealChart
    (fun _ : {i // keep i} => 1) (fun _ : {i // keepLong i} => 1)
    ((F.chart a).axisPolynomial keepLong (fun _ => 0))
    ((F.chart a).axisPolynomial_support keepLong (fun _ => 0)) (F.jointOrbit a i)

def LongCommonFactors
    (keepLong : LayerSamplerVariables G I n B → Prop)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω)
    {α : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
    (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i})) (qVertical qCommon : ℝ) : Prop :=
  ∃ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
    (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
    (v : Fin (Fintype.card α) →
      (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
    (den : ℕ) (H' : Finset Ω),
    H' ⊆ H ∧ 0 < outer.mass H' ∧
    Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
      ((qCommon + 2) ^ 5 + qCommon))) * outer.mass H ≤ outer.mass H' ∧
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule
      ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
      ω W.toSubmodule ∧
    (∀ i k, rationalLogHeight
      (((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis
        e ω hF).repr (v i) k) ≤ qCommon) ∧
    (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
        (optionPairProjection j).toLinearMap) x = 0) ∧
    0 < den ∧ (den : ℝ) ≤ Real.exp qCommon ∧
    ∀ a ∈ H', (optionProduct D (fun j => (F.native j).model)).filtration.HasCommonRefilteredOrbitFactors
      e ω hF (fun i : {i // keepLong i} => (A.sides i.val : ℝ)) qCommon den W
      ⟨⟨(piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
          (F.longJointOrbit keepLong a)).log,
        (piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
          (F.longJointOrbit keepLong a)).property⟩⟩

end AllocatedExternalCandidateSpatialNativeFamily

private theorem compose_exponential_mass_lossesUnit2 {a b x y z : ℝ}
    (hfirst : Real.exp (-a) * x ≤ y) (hsecond : Real.exp (-b) * y ≤ z) :
    Real.exp (-(a + b)) * x ≤ z := by
  calc
    _ = Real.exp (-b) * (Real.exp (-a) * x) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hfirst (Real.exp_pos _).le).trans hsecond

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateSpatialNativeFamily_long_common_factors
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

    {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip),
    ∀ {qVertical : ℝ}, pNative ≤ qVertical → pLocal + r + 1 ≤ qVertical →
      verticalDecompositionBudget qVertical ≤ p →
      r + verticalDecompositionBudget qVertical + 2 ≤ p →
    ∀ (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
      (∀ a ∈ H, ∀ j, Real.exp (-r) ≤ ‖F.correlation a j‖) →
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (F.native j).model)).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
      (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight
        ((optionProduct D (fun j => (F.native j).model)).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := jointCost + (jointCost + K) ^ K
    ∀ (keepLong : LayerSamplerVariables G I n B → Prop),
      (∀ i, keepLong i → keep i) →
    ∀ [Nonempty {i // keepLong i}], (Fintype.card {i // keepLong i} : ℝ) ≤ bnd →
      (∀ i : {i // keepLong i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keepLong i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let qCommon := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      F.LongCommonFactors keepLong outer H e ω hF qVertical qCommon := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedExternalCandidateTaggedPairFamily_long_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Ω Pivot _ _ LG LM _ _ _ _ _ _ _ _ d₀ t D Fmark φ marked
    keep cost p pLocal pNative r periodCap coverCap Lip F
    qVertical hpq hprecision hfrequency hbudget outer H hH hcorr
    α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF hstructure he
    localCost jointCost P keepLong hLongSub _ hkeep hlong hcommonLong
  obtain ⟨retained, hretSub, hretPos, hretMass, selected,
    _hchart, _hcandidate, _hreference, _htwist, heta, _hambient, hjoint⟩ :=
    F.exists_taggedPairFamily outer H hH hpq hprecision hfrequency hbudget hcorr
  have hselectedCommon := hcommon (A := A) (D := D)
    (E := fun j => (F.native j).model) (H := retained) hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF
    hstructure he outer hretPos selected keepLong hLongSub hkeep hlong hcommonLong
  obtain ⟨W, v, den, H', hsub, hpos, hmass, hspan, hgraded, hheight, hzero,
    hden, hdenBound, hfactor⟩ := hselectedCommon
  refine ⟨selected.θ, W, v, den, H', fun a ha => hretSub (hsub ha), hpos,
    ?_, hspan, hgraded, hheight, ?_, hden, hdenBound, ?_⟩
  · apply compose_exponential_mass_lossesUnit2 (hsecond := hmass)
    simpa only [neg_mul] using hretMass
  · simpa only [heta] using hzero
  · intro a ha
    have hj : selected.extendedLongJointOrbit keepLong a = F.longJointOrbit keepLong a := by
      rw [selected.extendedLongJointOrbit_mem keepLong a (hsub ha)]
      unfold AllocatedExternalCandidateTaggedPairFamily.longJointOrbit
        AllocatedExternalCandidateSpatialNativeFamily.longJointOrbit
      rw [hjoint ⟨a, hsub ha⟩]
      rfl
    simpa only [hj] using hfactor a ha

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateSpatialNativeAutomaticLongGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct BigOperators

variable {ι σ τ : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
    (F : ∀ i, NilpotentLieFiltration (L i) s) {w : σ → ℕ} {v : τ → ℕ}

attribute [local irreducible] realChartSubstitute polynomialOrbitRealChart
  weightedAdaptedRealChartHom

theorem piRealOrbit_polynomialOrbitRealChart_log
    (g : ∀ i, (F i).realification.PolynomialOrbit w)
    (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) :
    (piRealOrbit F (fun i => (F i).polynomialOrbitRealChart w v β hβ (g i))).log =
      realChartSubstitute β (piRealOrbit F g).log := by
  simp only [piRealOrbit, PolynomialOrbit.log, polynomialOrbitOfLog, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change VectorPolynomial.map ((realProductSingle i).restrictScalars ℚ)
    ((F i).polynomialOrbitRealChart w v β hβ (g i)).log =
      realChartSubstitute β
        (VectorPolynomial.map ((realProductSingle i).restrictScalars ℚ) (g i).log)
  rw [polynomialOrbitRealChart_log]
  exact (realChartSubstitute_map β (realProductSingle i) (g i).log).symm

attribute [local irreducible] piRealOrbit

theorem piRealOrbit_polynomialOrbitRealChart
    (g : ∀ i, (F i).realification.PolynomialOrbit w)
    (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) :
    piRealOrbit F (fun i => (F i).polynomialOrbitRealChart w v β hβ (g i)) =
      (pi F).polynomialOrbitRealChart w v β hβ (piRealOrbit F g) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact (piRealOrbit_polynomialOrbitRealChart_log F g β hβ).trans
    ((pi F).polynomialOrbitRealChart_log w v β hβ (piRealOrbit F g)).symm

theorem piRealOrbit_polynomialOrbitRealChart_coordinates
    (g : ∀ i, (F i).realification.PolynomialOrbit w)
    (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i)) :
    (pi F).realification.polynomialOrbitCoordinates v
      (piRealOrbit F (fun i => (F i).polynomialOrbitRealChart w v β hβ (g i))) =
        (pi F).weightedAdaptedRealChartHom w v β hβ
          ((pi F).realification.polynomialOrbitCoordinates w (piRealOrbit F g)) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact (piRealOrbit_polynomialOrbitRealChart_log F g β hβ).trans
    ((pi F).weightedAdaptedRealChartHom_coord w v β hβ
      ((pi F).realification.polynomialOrbitCoordinates w (piRealOrbit F g))).symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

def CommonFactors
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω)
    {α : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
    (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i})) (qVertical qCommon : ℝ) : Prop :=
  ∃ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
    (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
    (v : Fin (Fintype.card α) →
      (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
    (den : ℕ) (H' : Finset Ω),
    H' ⊆ H ∧ 0 < outer.mass H' ∧
    Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
      ((qCommon + 2) ^ 5 + qCommon))) * outer.mass H ≤ outer.mass H' ∧
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule
      ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
      ω W.toSubmodule ∧
    (∀ i k, rationalLogHeight
      (((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis
        e ω hF).repr (v i) k) ≤ qCommon) ∧
    (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
        (optionPairProjection j).toLinearMap) x = 0) ∧
    0 < den ∧ (den : ℝ) ≤ Real.exp qCommon ∧
    ∀ a ∈ H', (optionProduct D (fun j => (F.native j).model)).filtration.HasCommonRefilteredOrbitFactors
      e ω hF (fun i : {i // keep i} => (A.sides i.val : ℝ)) qCommon den W
      ⟨⟨(piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
          (F.jointOrbit a)).log,
        (piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
          (F.jointOrbit a)).property⟩⟩

end AllocatedExternalCandidateSpatialNativeFamily

private theorem compose_exponential_mass_lossesUnit3 {a b x y z : ℝ}
    (hfirst : Real.exp (-a) * x ≤ y) (hsecond : Real.exp (-b) * y ≤ z) :
    Real.exp (-(a + b)) * x ≤ z := by
  calc
    _ = Real.exp (-b) * (Real.exp (-a) * x) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hfirst (Real.exp_pos _).le).trans hsecond

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateSpatialNativeFamily_common_factors
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

    {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip),
    ∀ {qVertical : ℝ}, pNative ≤ qVertical → pLocal + r + 1 ≤ qVertical →
      verticalDecompositionBudget qVertical ≤ p →
      r + verticalDecompositionBudget qVertical + 2 ≤ p →
    ∀ (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
      (∀ a ∈ H, ∀ j, Real.exp (-r) ≤ ‖F.correlation a j‖) →
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (F.native j).model)).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
      (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight
        ((optionProduct D (fun j => (F.native j).model)).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := jointCost + (jointCost + K) ^ K
    ∀ [Nonempty {i // keep i}], (Fintype.card {i // keep i} : ℝ) ≤ bnd →
      (∀ i : {i // keep i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keep i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let qCommon := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      F.CommonFactors outer H e ω hF qVertical qCommon := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedExternalCandidateTaggedPairFamily_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Ω Pivot _ _ LG LM _ _ _ _ _ _ _ _ d₀ t D Fmark φ marked
    keep cost p pLocal pNative r periodCap coverCap Lip F
    qVertical hpq hprecision hfrequency hbudget outer H hH hcorr
    α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF hstructure he
    localCost jointCost P _ hkeep hlong hcommonLong
  obtain ⟨retained, hretSub, hretPos, hretMass, selected,
    _hchart, _hcandidate, _hreference, _htwist, heta, _hambient, hjoint⟩ :=
    F.exists_taggedPairFamily outer H hH hpq hprecision hfrequency hbudget hcorr
  have hselectedCommon := hcommon (A := A) (D := D)
    (E := fun j => (F.native j).model) (H := retained) hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF
    hstructure he outer hretPos selected hkeep hlong hcommonLong
  obtain ⟨W, v, den, H', hsub, hpos, hmass, hspan, hgraded, hheight, hzero,
    hden, hdenBound, hfactor⟩ := hselectedCommon
  refine ⟨selected.θ, W, v, den, H', fun a ha => hretSub (hsub ha), hpos,
    ?_, hspan, hgraded, hheight, ?_, hden, hdenBound, ?_⟩
  · apply compose_exponential_mass_lossesUnit3 (hsecond := hmass)
    simpa only [neg_mul] using hretMass
  · simpa only [heta] using hzero
  · intro a ha
    have hj := selected.extendedJointOrbit_mem a (hsub ha)
    rw [hjoint ⟨a, hsub ha⟩] at hj
    simpa only [hj] using hfactor a ha

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

def actualSourceProblemOn
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained) :
    AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold where
  productive := retained
  mass := hmass
  chart a := F.chart a.val
  chart_path a := hpath a.val (hsub a.property)
  centerLift := sourceCenter
  chart_centerLift a := hcenter a.val (hsub a.property)
  frozen_side a := hfrozen a.val (hsub a.property)
  candidate a := F.candidate a.val
  score a := by
    exact (hscore a.val (hsub a.property)).trans_eq
      ((F.sourceCandidate a.val).withKeep_score
        (observable := observable) (weight := weight) keep (F.keep_eq a.val)).symm

def actualJointProblemOn
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained) :=
  (F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
    scoreThreshold hscore retained hsub hmass).optionJoint
      (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)

@[simp] theorem actualJointProblemOn_productive
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained) :
    (F.actualJointProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).productive = retained := rfl

@[simp] theorem actualJointProblemOn_keep
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained) (a : retained) :
    ((F.actualJointProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).chart a).keep = keep := rfl

@[simp] theorem actualJointProblemOn_orbit
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained) (a : retained) :
    ((F.actualJointProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).candidate a).orbit =
      piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
        (F.jointOrbit a.val) := by
  change piRealOrbit _ ((F.candidate a.val).optionJointLocalOrbits
    (fun j => (F.native j).model)
    (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)) = _
  congr 1

theorem CommonFactors.exists_actualJointProblem
    {α : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
    (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))
    {qVertical qCommon : ℝ} (hcommon : F.CommonFactors A.law H e ω hF qVertical qCommon) :
    ∃ (retained : Finset A.Path) (hsub : retained ⊆ H)
      (hmass : Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
        ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H ≤ A.law.mass retained),
      0 < A.law.mass retained ∧
      ∃ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
        (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
        (v : Fin (Fintype.card α) →
          (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
        (den : ℕ),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule
          ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
          ω W.toSubmodule ∧
        (∀ i k, rationalLogHeight
          (((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis
            e ω hF).repr (v i) k) ≤ qCommon) ∧
        (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
          realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
            (optionPairProjection j).toLinearMap) x = 0) ∧
        0 < den ∧ (den : ℝ) ≤ Real.exp qCommon ∧
        let P := F.actualJointProblemOn H sourceCenter hpath hcenter hfrozen observable weight
          scoreThreshold hscore retained hsub hmass
        ∀ a : P.productive,
          (optionProduct D (fun j => (F.native j).model)).filtration.HasCommonRefilteredOrbitFactors
            e ω hF (fun i : {i // keep i} => (A.sides i.val : ℝ)) qCommon den W
            ⟨⟨(P.candidate a).orbit.log, (P.candidate a).orbit.property⟩⟩ := by
  obtain ⟨theta, W, v, den, retained, hsub, hpos, hmass, hspan, hgraded,
    hheight, hzero, hden, hdenBound, hfactor⟩ := hcommon
  refine ⟨retained, hsub, hmass, hpos, theta, W, v, den, hspan, hgraded,
    hheight, hzero, hden, hdenBound, ?_⟩
  intro P a
  exact hfactor a.val a.property

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Ω] [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

def jointPolynomialOrbit (a : Ω) :
    ((optionProduct D (fun j => (F.native j).model)).filtration.realification.adaptedPolynomialFiltration
      (fun _ : {i // keep i} => 1)).Group :=
  ⟨⟨(piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
      (F.jointOrbit a)).log,
    (piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
      (F.jointOrbit a)).property⟩⟩

variable (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (js : List Pivot)
    {α κ : Type*} [Fintype α] [Fintype κ]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i)) (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))

abbrev quotientFiltration := D.filtration.pivotProductQuotientFiltration φ F.η js
  (NilpotentLieFiltration.pi (fun j => (F.native j).model.filtration))

variable
    (c : Basis κ ℚ ((LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) × (∀ j, (F.native j).L)))
    (ν : κ → ℕ)
    (hQ : ∀ k, (F.quotientFiltration js).layer k = Submodule.span ℚ (c '' {i | k ≤ ν i}))

def QuotientFactors (qVertical qCommon pProj : ℝ) : Prop :=
  ∃ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
    (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
    (v : Fin (Fintype.card α) → (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
    (V : LieSubalgebra ℚ (F.quotientFiltration js).AssociatedGraded) (den denQ : ℕ) (H' : Finset Ω),
    H' ⊆ H ∧ 0 < outer.mass H' ∧
    Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
      ((qCommon + 2) ^ 5 + qCommon))) * outer.mass H ≤ outer.mass H' ∧
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
      ω W.toSubmodule ∧
    (∀ i k, rationalLogHeight
      (((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF).repr (v i) k) ≤ qCommon) ∧
    (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
        (optionPairProjection j).toLinearMap) x = 0) ∧
    0 < den ∧ (den : ℝ) ≤ Real.exp qCommon ∧
    (∀ a ∈ H', (optionProduct D (fun j => (F.native j).model)).filtration.HasCommonRefilteredOrbitFactors
      e ω hF (fun i : {i // keep i} => (A.sides i.val : ℝ)) qCommon den W
      (F.jointPolynomialOrbit a)) ∧
    V = optionCommonPivotQuotientFast D (fun j => (F.native j).model) φ F.η js W ∧
    0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
    (∀ a ∈ H', ∃ El Pl Rl :
      (F.quotientFiltration js).RealPolynomialSymbolGroup (fun _ : {i // keep i} => 1),
      El * Pl * Rl = (F.quotientFiltration js).realPolynomialSymbolHom c ν hQ (fun _ => 1)
        ((optionProduct D (fun j => (F.native j).model)).filtration.realPolynomialGroupMap (F.quotientFiltration js)
          (optionPivotProductQuotientMap D φ F.η js)
          (optionPivotProductQuotientMap_mem_layer D (fun j => (F.native j).model) φ F.η js)
          (fun _ => 1) (F.jointPolynomialOrbit a)) ∧
      Pl.coord ∈ realificationLieSubalgebra
        ((F.quotientFiltration js).symbolPointwiseSubalgebra c ν hQ (fun _ => 1) V) ∧
      (F.quotientFiltration js).SymbolSlowBound c ν hQ (fun _ => 1)
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) (Real.exp ((pProj + 2) ^ 3 + qCommon)) El ∧
      (F.quotientFiltration js).SymbolRationalGrid c ν hQ (fun _ => 1) denQ Rl) ∧
    BasisGradedSubmodule ((F.quotientFiltration js).associatedGradedBasis c ν hQ) ν V.toSubmodule ∧
    (∀ x ∈ (F.quotientFiltration js).gradedRefiltrationLayer V s,
      D.filtration.pivotProductMarkedMap φ F.η js x = 0 → x = 0) ∧
    (∀ (Gmark : NilpotentLieFiltration (LM × (∀ j, (F.native j).L)) s)
      (hmarked : ∀ k, ∀ x ∈ (F.quotientFiltration js).layer k,
        D.filtration.pivotProductMarkedMap φ F.η js x ∈ Gmark.layer k),
      ∀ a ∈ V, basisGradeProjection ((F.quotientFiltration js).associatedGradedBasis c ν hQ) ν s a = a →
        (F.quotientFiltration js).associatedGradedMap Gmark (D.filtration.pivotProductMarkedMap φ F.η js)
          hmarked a = 0 → a = 0)

private def projectedData
    (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
    (den : ℕ) (H' : Finset Ω) (qCommon pProj : ℝ) : Prop :=
  let V := optionCommonPivotQuotientFast D (fun j => (F.native j).model) φ F.η js W
  ∃ denQ : ℕ, 0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
    (∀ a ∈ H', ∃ El Pl Rl :
      (F.quotientFiltration js).RealPolynomialSymbolGroup (fun _ : {i // keep i} => 1),
      El * Pl * Rl = (F.quotientFiltration js).realPolynomialSymbolHom c ν hQ (fun _ => 1)
        ((optionProduct D (fun j => (F.native j).model)).filtration.realPolynomialGroupMap (F.quotientFiltration js)
          (optionPivotProductQuotientMap D φ F.η js)
          (optionPivotProductQuotientMap_mem_layer D (fun j => (F.native j).model) φ F.η js)
          (fun _ => 1) (F.jointPolynomialOrbit a)) ∧
      Pl.coord ∈ realificationLieSubalgebra
        ((F.quotientFiltration js).symbolPointwiseSubalgebra c ν hQ (fun _ => 1) V) ∧
      (F.quotientFiltration js).SymbolSlowBound c ν hQ (fun _ => 1)
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) (Real.exp ((pProj + 2) ^ 3 + qCommon)) El ∧
      (F.quotientFiltration js).SymbolRationalGrid c ν hQ (fun _ => 1) denQ Rl) ∧
    BasisGradedSubmodule ((F.quotientFiltration js).associatedGradedBasis c ν hQ) ν V.toSubmodule ∧
    (∀ x ∈ (F.quotientFiltration js).gradedRefiltrationLayer V s,
      D.filtration.pivotProductMarkedMap φ F.η js x = 0 → x = 0) ∧
    (∀ (Gmark : NilpotentLieFiltration (LM × (∀ j, (F.native j).L)) s)
      (hmarked : ∀ k, ∀ x ∈ (F.quotientFiltration js).layer k,
        D.filtration.pivotProductMarkedMap φ F.η js x ∈ Gmark.layer k),
      ∀ a ∈ V, basisGradeProjection ((F.quotientFiltration js).associatedGradedBasis c ν hQ) ν s a = a →
        (F.quotientFiltration js).associatedGradedMap Gmark (D.filtration.pivotProductMarkedMap φ F.η js)
          hmarked a = 0 → a = 0)

omit [Fintype κ] in
private theorem assembleQuotientFactors
    {qVertical qCommon pProj : ℝ}
    (hcommon : F.CommonFactors outer H e ω hF qVertical qCommon)
    (hproject : ∀ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
      (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
      (den : ℕ) (H' : Finset Ω),
      BasisGradedSubmodule
        ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
        ω W.toSubmodule →
      (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
        realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
          (optionPairProjection j).toLinearMap) x = 0) →
      0 < den → (den : ℝ) ≤ Real.exp qCommon →
      (∀ a ∈ H', (optionProduct D (fun j => (F.native j).model)).filtration.HasCommonRefilteredOrbitFactors
        e ω hF (fun i : {i // keep i} => (A.sides i.val : ℝ)) qCommon den W
        (F.jointPolynomialOrbit a)) →
      F.projectedData js c ν hQ W den H' qCommon pProj) :
    F.QuotientFactors outer H js e ω hF c ν hQ qVertical qCommon pProj := by
  obtain ⟨theta, W, v, den, H', hsub, hmass, hmassLower, hspan, hgraded, hheightW,
    hzero, hden, hdenBound, hfactor⟩ := hcommon
  obtain ⟨denQ, hdenQ, hdenQBound, hdiv, hquotient, hquotientGraded, hkernel, hgradedKernel⟩ :=
    hproject theta W den H' hgraded hzero hden hdenBound hfactor
  unfold QuotientFactors
  refine ⟨theta, W, v, ?_⟩
  let V : LieSubalgebra ℚ (F.quotientFiltration js).AssociatedGraded :=
    optionCommonPivotQuotientFast D (fun j => (F.native j).model) φ F.η js W
  refine ⟨V, den, denQ, H', ?_⟩
  refine And.intro hsub ?_
  refine And.intro hmass ?_
  refine And.intro hmassLower ?_
  refine And.intro hspan ?_
  refine And.intro hgraded ?_
  refine And.intro hheightW ?_
  refine And.intro hzero ?_
  refine And.intro hden ?_
  refine And.intro hdenBound ?_
  refine And.intro hfactor ?_
  refine And.intro rfl ?_
  refine And.intro hdenQ ?_
  refine And.intro hdenQBound ?_
  refine And.intro hdiv ?_
  exact ⟨hquotient, hquotientGraded, hkernel, hgradedKernel⟩

theorem CommonFactors.toQuotientFactors
    [Fintype (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : {i // keep i} => 1) ν)]
    {qVertical qCommon pProj : ℝ}
    (hcommon : F.CommonFactors outer H e ω hF qVertical qCommon)
    {height : ℕ} (hheight : 1 ≤ height)
    (hentries : ∀ i j,
      RationalHeightLE (c.repr (optionPivotProductQuotientMap D φ F.η js (e j)) i) height)
    (hpProj : 0 ≤ pProj) (hqProj : qCommon ≤ pProj)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω) : ℝ) ≤ pProj)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : {i // keep i} => 1) ν) : ℝ) ≤ pProj)
    (hheightProj : (height : ℝ) ≤ Real.exp pProj) :
    F.QuotientFactors outer H js e ω hF c ν hQ qVertical qCommon pProj := by
  apply assembleQuotientFactors F outer H js e ω hF c ν hQ hcommon
  intro theta W den H' hgraded hzero hden hdenBound hfactor
  have hside (i : {i // keep i}) : (0 : ℝ) < A.sides i.val :=
    Nat.cast_pos.mpr (A.sides_pos i.val)
  have hdenProj : (den : ℝ) ≤ Real.exp pProj :=
    hdenBound.trans (Real.exp_le_exp.mpr hqProj)
  dsimp only [projectedData, quotientFiltration]
  exact exists_optionCommonPivotQuotient_family_symbol_factors
    D (fun j => (F.native j).model) φ F.η js e ω hF c ν hQ hheight hden hentries hpProj
    hsource htarget hheightProj hdenProj W hgraded theta hzero
    H' (fun i : {i // keep i} => (A.sides i.val : ℝ)) hside qCommon
    F.jointPolynomialOrbit hfactor

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

variable {α : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
    (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))
    (js : List Pivot)
    {dQ : ℕ}
    (Q : RationalFilteredNilmanifold (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
    (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
    (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
        observable x (QuotientGroup.mk g))
    (adapted : (optionProduct Q (fun j => (F.native j).model)).AdaptedModelData)

def ActualAdaptedPivotQuotientFactors (qVertical qCommon pProj : ℝ) : Prop :=
  ∃ (retained : Finset A.Path) (hsub : retained ⊆ H)
    (hmass : Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
      ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H ≤ A.law.mass retained),
    0 < A.law.mass retained ∧
    ∃ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
      (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
      (v : Fin (Fintype.card α) →
        (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
      (den : ℕ),
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule
        ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
        ω W.toSubmodule ∧
      (∀ i k, rationalLogHeight
        (((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis
          e ω hF).repr (v i) k) ≤ qCommon) ∧
      (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
        realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
          (optionPairProjection j).toLinearMap) x = 0) ∧
      0 < den ∧ (den : ℝ) ≤ Real.exp qCommon ∧
      let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
        scoreThreshold hscore retained hsub hmass
      let target := (source.withKeep keep (fun _ => rfl)).adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker descended hrecovery adapted
      let F₀ := (optionProduct D (fun j => (F.native j).model)).filtration
      let FQ := adapted.model.filtration
      let ψ := optionMarkedLieMap (L := fun j => (F.native j).L)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))
      let hψ := D.optionQuotientMap_mem_layer
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ (fun j => (F.native j).model)
      let V := W.map (F₀.associatedGradedMap FQ ψ hψ)
      let vQ := F₀.gradedImageSpanningFamily FQ ψ hψ v
      ∃ denQ : ℕ, 0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
        Submodule.span ℚ (Set.range vQ) = V.toSubmodule ∧
        BasisGradedSubmodule
          (FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers)
          adapted.weight V.toSubmodule ∧
        (∀ a i, rationalLogHeight
          ((FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers).repr
            (vQ a) i) ≤ (pProj + 2) ^ 4) ∧
        (∀ z : target.productive,
          FQ.HasCommonRefilteredOrbitFactors adapted.model.basis adapted.weight adapted.model_layers
            (fun i : {i // keep i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + qCommon) denQ V
            ⟨⟨(target.candidate z).orbit.log, (target.candidate z).orbit.property⟩⟩) ∧
        (∀ x ∈ FQ.gradedRefiltrationLayer V s,
          optionMarkedLieMap (L := fun j => (F.native j).L)
            (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker) x = 0 →
          x = 0) ∧
        (∀ (Gmark : NilpotentLieFiltration
            (∀ i : Option Pivot, optionLieSpace LM (fun j => (F.native j).L) i) s)
          (hmarked : ∀ k, ∀ x ∈ FQ.layer k,
            optionMarkedLieMap (L := fun j => (F.native j).L)
              (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker) x ∈
                Gmark.layer k),
          ∀ a ∈ V,
            basisGradeProjection
              (FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers)
              adapted.weight s a = a →
            FQ.associatedGradedMap Gmark
              (optionMarkedLieMap (L := fun j => (F.native j).L)
                (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker))
              hmarked a = 0 → a = 0)

theorem CommonFactors.toActualAdaptedPivotQuotientFactors
    {qVertical qCommon pProj : ℝ}
    (hcommon : F.CommonFactors A.law H e ω hF qVertical qCommon)
    {height : ℕ}
    (hentries : ∀ i j, RationalHeightLE
      (adapted.basis.repr
        (optionMarkedLieMap (L := fun j => (F.native j).L)
          (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) (e j)) i) height)
    (hpProj : 0 ≤ pProj) (hqProj : qCommon ≤ pProj)
    (hsource : (Fintype.card α : ℝ) ≤ pProj)
    (htarget : (finrank ℚ (∀ i : Option Pivot,
      optionLieSpace (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (fun j => (F.native j).L) i) : ℝ) ≤ pProj)
    (hheight : (height : ℝ) ≤ Real.exp pProj) :
    F.ActualAdaptedPivotQuotientFactors H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
      qVertical qCommon pProj := by
  obtain ⟨retained, hsub, hmass, hpos, theta, W, v, den, hv, hW, hvH, hzero,
    hden, hdenBound, hfactor⟩ :=
    hcommon.exists_actualJointProblem F H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore e ω hF
  let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
    scoreThreshold hscore retained hsub hmass
  have hproject := source.exists_withKeep_adaptedOptionQuotient_common_factors
    (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
    (D.filtration.pivotAnnihilatorIdeal φ F.η js)
    (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker descended hrecovery adapted
    keep (fun _ => rfl) e ω hF hentries hpProj hsource htarget hheight den hden
    (hdenBound.trans (Real.exp_le_exp.mpr hqProj)) W v hv hW
    (fun a i => (hvH a i).trans hqProj) hfactor
  obtain ⟨denQ, hdenQ, hdenQBound, hdiv, hvQ, hWQ, hvQH, hfactorQ⟩ := hproject
  refine ⟨retained, hsub, hmass, hpos, theta, W, v, den, hv, hW, hvH, hzero,
    hden, hdenBound, denQ, hdenQ, hdenQBound, hdiv, hvQ, hWQ, hvQH, hfactorQ, ?_, ?_⟩
  · exact optionNativeCommonPivotQuotientFast_top_kernel_eq_zero
      D (fun j => (F.native j).model) φ F.η js hker W theta hzero Q hQ
      e ω hF adapted.basis adapted.weight adapted.layers hW
  · exact optionNativeCommonPivotQuotientFast_graded_top_kernel
      D (fun j => (F.native j).model) φ F.η js hker W theta hzero Q hQ
      e ω hF adapted.basis adapted.weight adapted.layers hW

end AllocatedExternalCandidateSpatialNativeFamily

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateSpatialNativeFamily_actual_adapted_quotient_factors
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

    {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip),
    ∀ {qVertical : ℝ}, pNative ≤ qVertical → pLocal + r + 1 ≤ qVertical →
      verticalDecompositionBudget qVertical ≤ p →
      r + verticalDecompositionBudget qVertical + 2 ≤ p →
    ∀ (H : Finset A.Path), 0 < A.law.mass H →
      (∀ a ∈ H, ∀ j, Real.exp (-r) ≤ ‖F.correlation a j‖) →
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (F.native j).model)).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
      (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight
        ((optionProduct D (fun j => (F.native j).model)).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := jointCost + (jointCost + K) ^ K
    ∀ [Nonempty {i // keep i}], (Fintype.card {i // keep i} : ℝ) ≤ bnd →
      (∀ i : {i // keep i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keep i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let qCommon := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
    ∀ (sourceCenter : ∀ j, U j)
      (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
      (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
      (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
      (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
      (scoreThreshold : ℝ)
      (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)
      (js : List Pivot) {dQ : ℕ}
      (Q : RationalFilteredNilmanifold
        (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
      (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
      (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ x = 0)
      (descended : (X → ℤ) → Q.Space → ℂ)
      (hrecovery : ∀ x (g : D.RealGroup),
        descended x (QuotientGroup.mk
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
          observable x (QuotientGroup.mk g))
      (adapted : (optionProduct Q (fun j => (F.native j).model)).AdaptedModelData)
      {height : ℕ} {pProj : ℝ},
      (∀ i j, RationalHeightLE
        (adapted.basis.repr
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) (e j)) i) height) →
      0 ≤ pProj → qCommon ≤ pProj →
      (Fintype.card α : ℝ) ≤ pProj →
      (finrank ℚ (∀ i : Option Pivot,
        optionLieSpace (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js)
          (fun j => (F.native j).L) i) : ℝ) ≤ pProj →
      (height : ℝ) ≤ Real.exp pProj →
      F.ActualAdaptedPivotQuotientFactors H sourceCenter hpath hcenter hfrozen observable weight
        scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
        qVertical qCommon pProj := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedExternalCandidateSpatialNativeFamily_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Pivot _ LG LM _ _ _ _ _ _ _ _ d₀ D Fmark φ marked
    keep cost p pLocal pNative r periodCap coverCap Lip F
    qVertical hpq hprecision hfrequency hbudget H hH hcorr
    α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF hstructure he
    localCost jointCost P _ hkeep hlong hcommonLong qCommon
    sourceCenter hpath hcenter hfrozen observable weight scoreThreshold hscore
    js dQ Q hQ hker descended hrecovery adapted height pProj hentries hpProj hqProj
    hsource htarget hheight
  have hc : F.CommonFactors A.law H e ω hF qVertical qCommon :=
    hcommon F hpq hprecision hfrequency hbudget A.law H hH hcorr
      hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF hstructure he hkeep hlong hcommonLong
  exact hc.toActualAdaptedPivotQuotientFactors F H sourceCenter hpath hcenter hfrozen
    observable weight scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
    hentries hpProj hqProj hsource htarget hheight

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit
  weightedAdaptedRealChartHom realPolynomialGroupMap

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (keepLong : LayerSamplerVariables G I n B → Prop)
    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

variable {α : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
    (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))
    (js : List Pivot)
    {dQ : ℕ}
    (Q : RationalFilteredNilmanifold (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
    (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
    (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
        observable x (QuotientGroup.mk g))
    (adapted : (optionProduct Q (fun j => (F.native j).model)).AdaptedModelData)

def ActualAdaptedPivotQuotientLongFactors (qVertical qCommon pProj : ℝ) : Prop :=
  ∃ (retained : Finset A.Path) (hsub : retained ⊆ H)
    (hmass : Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
      ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H ≤ A.law.mass retained),
    0 < A.law.mass retained ∧
    ∃ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
      (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
      (v : Fin (Fintype.card α) →
        (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
      (den : ℕ),
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule
        ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
        ω W.toSubmodule ∧
      (∀ i k, rationalLogHeight
        (((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis
          e ω hF).repr (v i) k) ≤ qCommon) ∧
      (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
        realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
          (optionPairProjection j).toLinearMap) x = 0) ∧
      0 < den ∧ (den : ℝ) ≤ Real.exp qCommon ∧
      let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
        scoreThreshold hscore retained hsub hmass
      let target := (source.withKeep keep (fun _ => rfl)).adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker descended hrecovery adapted
      let F₀ := (optionProduct D (fun j => (F.native j).model)).filtration
      let FQ := adapted.model.filtration
      let ψ := optionMarkedLieMap (L := fun j => (F.native j).L)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))
      let hψ := D.optionQuotientMap_mem_layer
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ (fun j => (F.native j).model)
      let V := W.map (F₀.associatedGradedMap FQ ψ hψ)
      let vQ := F₀.gradedImageSpanningFamily FQ ψ hψ v
      ∃ denQ : ℕ, 0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
        Submodule.span ℚ (Set.range vQ) = V.toSubmodule ∧
        BasisGradedSubmodule
          (FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers)
          adapted.weight V.toSubmodule ∧
        (∀ a i, rationalLogHeight
          ((FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers).repr
            (vQ a) i) ≤ (pProj + 2) ^ 4) ∧
        (∀ z : target.productive,
          FQ.HasCommonRefilteredOrbitFactors adapted.model.basis adapted.weight adapted.model_layers
            (fun i : {i // keepLong i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + qCommon) denQ V
            (FQ.weightedAdaptedRealChartHom
              (fun _ : {i // keep i} => 1) (fun _ : {i // keepLong i} => 1)
              ((target.chart z).axisPolynomial keepLong (fun _ => 0))
              ((target.chart z).axisPolynomial_support keepLong (fun _ => 0))
              (FQ.realification.polynomialOrbitCoordinates (fun _ => 1)
                (target.candidate z).orbit))) ∧
        (∀ x ∈ FQ.gradedRefiltrationLayer V s,
          optionMarkedLieMap (L := fun j => (F.native j).L)
            (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker) x = 0 →
          x = 0) ∧
        (∀ (Gmark : NilpotentLieFiltration
            (∀ i : Option Pivot, optionLieSpace LM (fun j => (F.native j).L) i) s)
          (hmarked : ∀ k, ∀ x ∈ FQ.layer k,
            optionMarkedLieMap (L := fun j => (F.native j).L)
              (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker) x ∈
                Gmark.layer k),
          ∀ a ∈ V,
            basisGradeProjection
              (FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers)
              adapted.weight s a = a →
            FQ.associatedGradedMap Gmark
              (optionMarkedLieMap (L := fun j => (F.native j).L)
                (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker))
              hmarked a = 0 → a = 0)

theorem longJointOrbit_polynomialCoordinates (a : A.Path) :
    (optionProduct D (fun j => (F.native j).model)).filtration.realification.polynomialOrbitCoordinates
      (fun _ : {i // keepLong i} => 1)
      (piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
        (F.longJointOrbit keepLong a)) =
    (optionProduct D (fun j => (F.native j).model)).filtration.weightedAdaptedRealChartHom
      (fun _ : {i // keep i} => 1) (fun _ : {i // keepLong i} => 1)
      ((F.chart a).axisPolynomial keepLong (fun _ => 0))
      ((F.chart a).axisPolynomial_support keepLong (fun _ => 0))
      ((optionProduct D (fun j => (F.native j).model)).filtration.realification.polynomialOrbitCoordinates
        (fun _ : {i // keep i} => 1)
        (piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
          (F.jointOrbit a))) :=
  piRealOrbit_polynomialOrbitRealChart_coordinates
    (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
    (F.jointOrbit a) ((F.chart a).axisPolynomial keepLong (fun _ => 0))
    ((F.chart a).axisPolynomial_support keepLong (fun _ => 0))

theorem LongCommonFactors.toActualAdaptedPivotQuotientLongFactors
    {qVertical qCommon pProj : ℝ}
    (hcommon : F.LongCommonFactors keepLong A.law H e ω hF qVertical qCommon)
    {height : ℕ}
    (hentries : ∀ i j, RationalHeightLE
      (adapted.basis.repr
        (optionMarkedLieMap (L := fun j => (F.native j).L)
          (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) (e j)) i) height)
    (hpProj : 0 ≤ pProj) (hqProj : qCommon ≤ pProj)
    (hsource : (Fintype.card α : ℝ) ≤ pProj)
    (htarget : (finrank ℚ (∀ i : Option Pivot,
      optionLieSpace (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (fun j => (F.native j).L) i) : ℝ) ≤ pProj)
    (hheight : (height : ℝ) ≤ Real.exp pProj) :
    F.ActualAdaptedPivotQuotientLongFactors keepLong H sourceCenter hpath hcenter hfrozen
      observable weight scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
      qVertical qCommon pProj := by
  obtain ⟨theta, W, v, den, retained, hsub, hpos, hmass, hv, hW, hvH, hzero,
    hden, hdenBound, hfactor⟩ := hcommon
  let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
    scoreThreshold hscore retained hsub hmass
  let target := (source.withKeep keep (fun _ => rfl)).adaptedOptionQuotient
    (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
    (D.filtration.pivotAnnihilatorIdeal φ F.η js)
    (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker descended hrecovery adapted
  let F₀ := (optionProduct D (fun j => (F.native j).model)).filtration
  let FQ := adapted.model.filtration
  let ψ := optionMarkedLieMap (L := fun j => (F.native j).L)
    (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))
  let hψ := D.optionQuotientMap_mem_layer (D.filtration.pivotAnnihilatorIdeal φ F.η js)
    (by rw [D.filtration.terminal]; exact bot_le) Q hQ (fun j => (F.native j).model)
  obtain ⟨denQ, hdenQ, hdenQBound, hdiv, htransport⟩ :=
    F₀.exists_common_refiltered_mapped_orbit_factors
      (σ := {i // keepLong i}) FQ e ω hF
      adapted.model.basis adapted.weight adapted.model_layers ψ hψ
      hentries hpProj hsource (by simpa only [Fintype.card_fin] using htarget) hheight
      den hden (hdenBound.trans (Real.exp_le_exp.mpr hqProj))
  obtain ⟨hvQ, hWQ, hvQH⟩ :=
    F₀.gradedImage_bounded_spanning FQ ψ hψ e ω hF
      adapted.model.basis adapted.weight adapted.model_layers W v hv hW
      hpProj hsource (fun a i => (hvH a i).trans hqProj)
      (fun i j => rationalLogHeight_le_of_height (hentries j i) hheight)
  have hfactorLong (z : source.productive) :
      F₀.HasCommonRefilteredOrbitFactors e ω hF
        (fun i : {i // keepLong i} => (A.sides i.val : ℝ)) qCommon den W
        (F₀.weightedAdaptedRealChartHom
          (fun _ : {i // keep i} => 1) (fun _ : {i // keepLong i} => 1)
          ((source.chart z).axisPolynomial keepLong (fun _ => 0))
          ((source.chart z).axisPolynomial_support keepLong (fun _ => 0))
          (F₀.realification.polynomialOrbitCoordinates (fun _ => 1)
            ((source.optionJoint (fun j => (F.native j).model)
              (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)).candidate z).orbit)) := by
    have hc := hfactor z.val z.property
    change F₀.HasCommonRefilteredOrbitFactors e ω hF
      (fun i : {i // keepLong i} => (A.sides i.val : ℝ)) qCommon den W
      (F₀.realification.polynomialOrbitCoordinates (fun _ => 1)
        (piRealOrbit (fun i => (optionFactors D (fun j => (F.native j).model) i).filtration)
          (F.longJointOrbit keepLong z.val))) at hc
    rw [F.longJointOrbit_polynomialCoordinates keepLong z.val] at hc
    exact hc
  refine ⟨retained, hsub, hmass, hpos, theta, W, v, den, hv, hW, hvH, hzero,
    hden, hdenBound, denQ, hdenQ, hdenQBound, hdiv, hvQ, hWQ, hvQH, ?_, ?_, ?_⟩
  · intro z
    have ht := htransport (fun i => (A.sides i.val : ℝ))
      (fun i => by exact_mod_cast A.sides_pos i.val) qCommon W _ (hfactorLong z)
    have he := ((source.withKeep keep (fun _ => rfl)).candidate z).optionJoint_lieQuotient_chart_polynomialCoordinates
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        ((target.chart z).axisPolynomial keepLong (fun _ => 0))
        ((target.chart z).axisPolynomial_support keepLong (fun _ => 0))
    exact Eq.mpr (congrArg
      (FQ.HasCommonRefilteredOrbitFactors adapted.model.basis adapted.weight adapted.model_layers
        (fun i : {i // keepLong i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + qCommon) denQ
        (W.map (F₀.associatedGradedMap FQ ψ hψ))) he) ht
  · exact optionNativeCommonPivotQuotientFast_top_kernel_eq_zero
      D (fun j => (F.native j).model) φ F.η js hker W theta hzero Q hQ
      e ω hF adapted.basis adapted.weight adapted.layers hW
  · exact optionNativeCommonPivotQuotientFast_graded_top_kernel
      D (fun j => (F.native j).model) φ F.η js hker W theta hzero Q hQ
      e ω hF adapted.basis adapted.weight adapted.layers hW

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateSpatialNativeFamily_actual_adapted_long_quotient_factors
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C Cbasis K T : ℕ, 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

    {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip),
    ∀ {qVertical : ℝ}, pNative ≤ qVertical → pLocal + r + 1 ≤ qVertical →
      verticalDecompositionBudget qVertical ≤ p →
      r + verticalDecompositionBudget qVertical + 2 ≤ p →
    ∀ (H : Finset A.Path), 0 < A.law.mass H →
      (∀ a ∈ H, ∀ j, Real.exp (-r) ≤ ‖F.correlation a j‖) →
    ∀ {α : Type*} [Fintype α] {pGeo bnd : ℝ},
      0 ≤ pGeo → 0 ≤ bnd →
      (∀ j, (pi (pairModels D (F.native j).model)).GeometryComplexityLE pGeo) →
      pGeo ≤ bnd → (pGeo + 3) ^ 5 ≤ bnd →
      (Fintype.card α : ℝ) ≤ bnd → (Fintype.card Pivot : ℝ) ≤ bnd →
    ∀ (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
      (ω : α → ℕ)
      (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
        Submodule.span ℚ (e '' {i | k ≤ ω i})),
      (∀ i j k, rationalLogHeight (e.repr ⁅e i, e j⁆ k) ≤ bnd) →
      (∀ i k, rationalLogHeight
        ((optionProduct D (fun j => (F.native j).model)).basis.repr (e i) k) ≤ bnd) →
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := jointCost + (jointCost + K) ^ K
    ∀ (keepLong : LayerSamplerVariables G I n B → Prop),
      (∀ i, keepLong i → keep i) →
    ∀ [Nonempty {i // keepLong i}], (Fintype.card {i // keepLong i} : ℝ) ≤ bnd →
      (∀ i : {i // keepLong i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keepLong i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let qCommon := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
    ∀ (sourceCenter : ∀ j, U j)
      (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
      (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
      (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
      (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
      (scoreThreshold : ℝ)
      (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)
      (js : List Pivot) {dQ : ℕ}
      (Q : RationalFilteredNilmanifold
        (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
      (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
      (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ x = 0)
      (descended : (X → ℤ) → Q.Space → ℂ)
      (hrecovery : ∀ x (g : D.RealGroup),
        descended x (QuotientGroup.mk
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
          observable x (QuotientGroup.mk g))
      (adapted : (optionProduct Q (fun j => (F.native j).model)).AdaptedModelData)
      {height : ℕ} {pProj : ℝ},
      (∀ i j, RationalHeightLE
        (adapted.basis.repr
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) (e j)) i) height) →
      0 ≤ pProj → qCommon ≤ pProj →
      (Fintype.card α : ℝ) ≤ pProj →
      (finrank ℚ (∀ i : Option Pivot,
        optionLieSpace (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js)
          (fun j => (F.native j).L) i) : ℝ) ≤ pProj →
      (height : ℝ) ≤ Real.exp pProj →
      F.ActualAdaptedPivotQuotientLongFactors keepLong H sourceCenter hpath hcenter hfrozen observable weight
        scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
        qVertical qCommon pProj := by
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hcommon⟩ :=
    exists_allocatedExternalCandidateSpatialNativeFamily_long_common_factors s hs
  refine ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Pivot _ LG LM _ _ _ _ _ _ _ _ d₀ D Fmark φ marked
    keep cost p pLocal pNative r periodCap coverCap Lip F
    qVertical hpq hprecision hfrequency hbudget H hH hcorr
    α _ pGeo bnd hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF hstructure he
    localCost jointCost P keepLong hLongSub _ hkeep hlong hcommonLong qCommon
    sourceCenter hpath hcenter hfrozen observable weight scoreThreshold hscore
    js dQ Q hQ hker descended hrecovery adapted height pProj hentries hpProj hqProj
    hsource htarget hheight
  have hc : F.LongCommonFactors keepLong A.law H e ω hF qVertical qCommon :=
    hcommon F hpq hprecision hfrequency hbudget A.law H hH hcorr
      hpGeo hbnd hGeo hpGeoB hInvB hα hPivot e ω hF hstructure he keepLong hLongSub hkeep hlong hcommonLong
  exact hc.toActualAdaptedPivotQuotientLongFactors F keepLong H sourceCenter hpath hcenter hfrozen
    observable weight scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
    hentries hpProj hqProj hsource htarget hheight

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateSpatialNativeFamily_native_long_geometry_factors
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ Cgeometry C Cbasis K T : ℕ, 2 ≤ Cgeometry ∧ 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

    {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip),
    ∀ {qVertical : ℝ}, pNative ≤ qVertical → pLocal + r + 1 ≤ qVertical →
      verticalDecompositionBudget qVertical ≤ p →
      r + verticalDecompositionBudget qVertical + 2 ≤ p →
    ∀ (H : Finset A.Path), 0 < A.law.mass H →
      (∀ a ∈ H, ∀ j, Real.exp (-r) ≤ ‖F.correlation a j‖) →
    ∀ (pGeometry : ℝ), 2 ≤ pGeometry → D.GeometryComplexityLE pGeometry →
      pNative ≤ pGeometry → (Fintype.card Pivot : ℝ) ≤ pGeometry →
    ∀ (js : List Pivot) {dQ : ℕ}
      (Q : RationalFilteredNilmanifold
        (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
      (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
      (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ x = 0),
      Q.GeometryComplexityLE pGeometry →
      (∀ i j, rationalLogHeight
        (Q.basis.repr (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)
          (D.basis j)) i) ≤ pGeometry) →
      let pGeo := (pGeometry + 2) ^ 2
      let jointGeo := (pGeometry + 3) ^ 2
      let adaptedBudget := (jointGeo + 2) ^ Cgeometry
      let bnd := adaptedBudget + (pGeo + 3) ^ 5 + pGeo + jointGeo + pGeometry + p + 2
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := jointCost + (jointCost + K) ^ K
    ∀ (keepLong : LayerSamplerVariables G I n B → Prop)
      (_hLongSub : ∀ i, keepLong i → keep i) [Nonempty {i // keepLong i}],
      (∀ i : {i // keepLong i}, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤
        (A.sides i.val : ℝ)) →
      (∀ i : {i // keepLong i}, Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ)) →
      let qCommon := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      let pProj := max qCommon 0 + adaptedBudget + 1
    ∀ (sourceCenter : ∀ j, U j)
      (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
      (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
      (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
      (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
      (scoreThreshold : ℝ)
      (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)
      (descended : (X → ℤ) → Q.Space → ℂ)
      (hrecovery : ∀ x (g : D.RealGroup),
        descended x (QuotientGroup.mk
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
          observable x (QuotientGroup.mk g)),
      ∃ geometry : (optionProduct D (fun j => (F.native j).model)).AdaptedMapGeometryData
          (optionProduct Q (fun j => (F.native j).model))
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)))
          jointGeo adaptedBudget,
        F.ActualAdaptedPivotQuotientLongFactors keepLong H sourceCenter hpath hcenter hfrozen observable weight
          scoreThreshold hscore geometry.source.basis geometry.source.weight geometry.source.layers
          js Q hQ hker descended hrecovery geometry.target qVertical qCommon pProj := by
  obtain ⟨Cgeometry, hCgeometry, hgeometry⟩ := exists_native_adapted_map_geometry
  obtain ⟨C, Cbasis, K, T, hC, hCbasis, hK, hT, hfactor⟩ :=
    exists_allocatedExternalCandidateSpatialNativeFamily_actual_adapted_long_quotient_factors s hs
  refine ⟨Cgeometry, C, Cbasis, K, T, hCgeometry, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Pivot _ LG LM _ _ _ _ _ _ _ _ d₀ D Fmark φ marked
    keep cost p pLocal pNative r periodCap coverCap Lip F
    qVertical hpq hprecision hfrequency hbudget H hH hcorr
    pGeometry hpGeometry hD hpNative hPivot js dQ Q hQ hker hQGeometry hmap
    pGeo jointGeo adaptedBudget bnd localCost jointCost P keepLong hLongSub _ hlong hcommonLong qCommon pProj
    sourceCenter hpath hcenter hfrozen observable weight scoreThreshold hscore descended hrecovery
  have hpGeometry0 : 0 ≤ pGeometry := (by norm_num : (0 : ℝ) ≤ 2).trans hpGeometry
  have hnative (j : Pivot) : (F.native j).model.GeometryComplexityLE pGeometry :=
    (F.native j).complexity.1.mono (F.native j).model hpNative
  have hpGeo : 0 ≤ pGeo := by dsimp [pGeo]; positivity
  have hjointGeo : 0 ≤ jointGeo := by dsimp [jointGeo]; positivity
  have hGeometryJoint : pGeometry ≤ jointGeo := by dsimp [jointGeo]; nlinarith
  have hsourceGeo := optionProduct_geometry D (fun j => (F.native j).model)
    hpGeometry0 hPivot hD hnative
  have htargetGeo := optionProduct_geometry Q (fun j => (F.native j).model)
    hpGeometry0 hPivot hQGeometry hnative
  have hmapJoint := optionMarkedLieMap_native_logHeight D Q
    (fun j => (F.native j).model)
    (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) hpGeometry0 hmap
  obtain ⟨geometry⟩ := hgeometry
    (optionProduct D (fun j => (F.native j).model))
    (optionProduct Q (fun j => (F.native j).model))
    (optionMarkedLieMap (L := fun j => (F.native j).L)
      (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)))
    hjointGeo hsourceGeo htargetGeo (fun i j => (hmapJoint j i).trans hGeometryJoint)
  refine ⟨geometry, ?_⟩
  have hpair (j : Pivot) : (pi (pairModels D (F.native j).model)).GeometryComplexityLE pGeo := by
    apply pi_geometry _ hpGeometry0
    · simpa only [Fintype.card_bool, Nat.cast_ofNat] using hpGeometry
    · intro k
      cases k
      · exact hnative j
      · exact hD
  have hadapted : 0 ≤ adaptedBudget := geometry.budget_nonneg
  have hpow : 0 ≤ (pGeo + 3) ^ 5 := by positivity
  have hbnd : 0 ≤ bnd := by dsimp only [bnd]; linarith only [hadapted, hpow, hpGeo, hjointGeo, hpGeometry0, F.hp]
  have habnd : adaptedBudget ≤ bnd := by dsimp only [bnd]; linarith only [hadapted, hpow, hpGeo, hjointGeo, hpGeometry0, F.hp]
  have hpbnd : p ≤ bnd := by dsimp only [bnd]; linarith only [hadapted, hpow, hpGeo, hjointGeo, hpGeometry0]
  have hgbnd : jointGeo + 1 ≤ bnd := by dsimp only [bnd]; linarith only [hadapted, hpow, hpGeo, hjointGeo, hpGeometry0, F.hp]
  have hLongCard : (Fintype.card {i // keepLong i} : ℝ) ≤ p := by
    have hcard : Fintype.card {i // keepLong i} ≤ Fintype.card {i // keep i} :=
      Fintype.card_le_of_injective
        (fun i : {i // keepLong i} => (⟨i.val, hLongSub i.val i.property⟩ : {i // keep i}))
        (fun _ _ h => Subtype.ext (congrArg (fun i : {i // keep i} => i.val) h))
    exact (Nat.cast_le.mpr hcard).trans F.hK
  have hsourceDim : (Fintype.card (Fin (finrank ℚ
      (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))) : ℝ) ≤ bnd := by
    simpa only [Fintype.card_fin] using geometry.source_dimension.trans (by linarith only [hgbnd] : jointGeo ≤ bnd)
  have hProj : 0 ≤ pProj :=
    add_nonneg (add_nonneg (le_max_right qCommon 0) hadapted) zero_le_one
  have hqProj : qCommon ≤ pProj :=
    (le_max_left qCommon 0).trans
      ((le_add_of_nonneg_right hadapted).trans (le_add_of_nonneg_right zero_le_one))
  have haProj : adaptedBudget ≤ pProj :=
    (le_add_of_nonneg_left (le_max_right qCommon 0)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hJointProj : jointGeo ≤ pProj :=
    (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans
      (geometry.forward_budget.trans haProj)
  exact hfactor F hpq hprecision hfrequency hbudget H hH hcorr
    (α := Fin (finrank ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i)))
    (pGeo := pGeo) (bnd := bnd) hpGeo hbnd hpair
    (by dsimp only [bnd]; linarith only [hadapted, hpow, hpGeo, hjointGeo, hpGeometry0, F.hp])
    (by dsimp only [bnd]; linarith only [hadapted, hpow, hpGeo, hjointGeo, hpGeometry0, F.hp]) hsourceDim
    (hPivot.trans (by dsimp only [bnd]; linarith only [hadapted, hpow, hpGeo, hjointGeo, hpGeometry0, F.hp]))
    geometry.source.basis geometry.source.weight geometry.source.layers
    (fun i j k => (geometry.source_structure i j k).trans habnd)
    (fun i k => (geometry.source_forward i k).trans hgbnd)
    keepLong hLongSub (hLongCard.trans hpbnd) hlong hcommonLong
    sourceCenter hpath hcenter hfrozen observable weight scoreThreshold hscore
    js Q hQ hker descended hrecovery geometry.target
    (height := geometry.entries_height) (pProj := pProj) geometry.entries hProj hqProj
    (by simpa only [Fintype.card_fin] using geometry.source_dimension.trans hJointProj)
    (geometry.target_dimension.trans hJointProj)
    (geometry.entries_bound.trans (Real.exp_le_exp.mpr haProj))

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CandidateFrontFactorPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators
open RationalFilteredNilmanifold

private theorem bounds_of_sum {ci fa lt ml B : ℝ}
    (hci : 0 ≤ ci) (hfa : 0 ≤ fa) (hlt : 0 ≤ lt) (hml : 0 ≤ ml)
    (hciFast : ci ≤ fa) (hsum : fa + lt + ml ≤ B) :
    ci ∈ Set.Icc 0 B ∧ fa ∈ Set.Icc 0 B ∧
      lt ∈ Set.Icc 0 B ∧ ml ∈ Set.Icc 0 B := by
  exact ⟨⟨hci, by linarith⟩, ⟨hfa, by linarith⟩,
    ⟨hlt, by linarith⟩, ⟨hml, by linarith⟩⟩

set_option maxHeartbeats 950000 in
theorem exists_candidateFrontFactor_power_budget
    (s Cdesc Cgeometry Cpair Cbasis K T Cmark : ℕ) :
    ∃ Ctotal : ℕ, 2 ≤ Ctotal ∧ ∀ p : ℝ, 0 ≤ p →
    let vertical := verticalDecompositionBudget (3 * p + 1)
    let factor := 2 * p + vertical + 2
    let desc := (p + 2) ^ Cdesc
    let geom := p + desc + 2
    let pairGeo := (geom + 2) ^ 2
    let jointGeo := (geom + 3) ^ 2
    let adapted := (jointGeo + 2) ^ Cgeometry
    let bnd := adapted + (pairGeo + 3) ^ 5 + pairGeo + jointGeo + geom + factor + 2
    let localCost := allocatedFrozenTaggedPairBudget s Cpair Cbasis pairGeo factor
    let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
    let fullCost := jointCost + (jointCost + K) ^ K
    let common := (fullCost + 2) ^ T + (((fullCost + 2) ^ 2 + 2) ^ 63 + 1) + fullCost + 1
    let projected := common + adapted + 1
    let markHeight := quotientInducedMarkHeightBudget geom
    let markInput := jointGeo + markHeight + adapted + 2
    let markBudget := (markInput + 2) ^ Cmark
    let commonInput := p + geom + pairGeo + jointGeo + jointGeo ^ 2 + adapted + bnd + factor +
      common + projected + (projected + 2) ^ 4 + markHeight + markInput + markBudget + 2
    let fast := allocatedCandidateCommonFastBudget s commonInput
    let longThreshold := (factor + 2 + Cpair) ^ Cpair + 7 * factor + 22 +
      (fullCost + 2) ^ T + p + 1
    let massLog := p + vertical * p + ((common + 2) ^ 5 + common)
    commonInput ∈ Set.Icc 0 ((p + 2) ^ Ctotal) ∧
      fast ∈ Set.Icc 0 ((p + 2) ^ Ctotal) ∧
      longThreshold ∈ Set.Icc 0 ((p + 2) ^ Ctotal) ∧
      massLog ∈ Set.Icc 0 ((p + 2) ^ Ctotal) := by
  let X : Polynomial ℕ := Polynomial.X
  let ca := (3 * X + 1 + 3) ^ 9 + 2 * (3 * X + 1) + 2
  let vertical := 2 * ca * (2 * ca + 2) ^ 4 +
    ((2 * ca + 2) ^ 4 + ca + (3 * X + 1 + 3) ^ 5 + 2) ^ 4
  let factor := 2 * X + vertical + 2
  let desc := (X + 2) ^ Cdesc
  let geom := X + desc + 2
  let pairGeo := (geom + 2) ^ 2
  let jointGeo := (geom + 3) ^ 2
  let adapted := (jointGeo + 2) ^ Cgeometry
  let bnd := adapted + (pairGeo + 3) ^ 5 + pairGeo + jointGeo + geom + factor + 2
  let transfer := pairGeo + factor + ((factor + 2 + Polynomial.C Cpair) ^ Cpair +
    Polynomial.C s * (9 * factor + 23))
  let localCost := (((pairGeo + 3) ^ 5 + transfer + 1 + 2) ^ 4 + transfer + 1 +
    Polynomial.C Cbasis) ^ Cbasis
  let jointCost := bnd + localCost + (bnd + 3) ^ 4 + 1
  let fullCost := jointCost + (jointCost + Polynomial.C K) ^ K
  let common := (fullCost + 2) ^ T + (((fullCost + 2) ^ 2 + 2) ^ 63 + 1) + fullCost + 1
  let projected := common + adapted + 1
  let markHeight := (geom + (geom + 3) ^ 7 + 3) ^ 4
  let markInput := jointGeo + markHeight + adapted + 2
  let markBudget := (markInput + 2) ^ Cmark
  let commonInput := X + geom + pairGeo + jointGeo + jointGeo ^ 2 + adapted + bnd + factor +
    common + projected + (projected + 2) ^ 4 + markHeight + markInput + markBudget + 2
  let sec := (commonInput + 2) ^ 4 + 1
  let fast := (sec + 2) ^ 47 + 1 +
    (2 * (commonInput + Polynomial.C (s + 3)) ^ (s + 3) +
      ((commonInput + Polynomial.C (s + 3)) ^ (s + 3)) ^ 2 + commonInput)
  let longThreshold := (factor + 2 + Polynomial.C Cpair) ^ Cpair + 7 * factor + 22 +
    (fullCost + 2) ^ T + X + 1
  let massLog := X + vertical * X + ((common + 2) ^ 5 + common)
  obtain ⟨Ctotal, hCtotal, htotal⟩ :=
    exists_natPolynomial_fixed_power_budget (fast + longThreshold + massLog)
  refine ⟨Ctotal, hCtotal, ?_⟩
  intro p hp v f d g pg jg a b l j full c proj mh mi mb ci fa lt ml
  have hv : 0 ≤ v := verticalDecompositionBudget_nonneg (by positivity)
  have hf : 0 ≤ f := by dsimp only [f]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hpg : 0 ≤ pg := by dsimp only [pg]; positivity
  have hjg : 0 ≤ jg := by dsimp only [jg]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hl : 0 ≤ l := by
    dsimp only [l, allocatedFrozenTaggedPairBudget, fixedAdaptedSymbolTransferInput]
    positivity
  have hj : 0 ≤ j := by dsimp only [j, allocatedFrozenTaggedFamilyInputBudget]; positivity
  have hfull : 0 ≤ full := by dsimp only [full]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hproj : 0 ≤ proj := by dsimp only [proj]; positivity
  have hmh : 0 ≤ mh := by dsimp only [mh, quotientInducedMarkHeightBudget]; positivity
  have hmi : 0 ≤ mi := by dsimp only [mi]; positivity
  have hmb : 0 ≤ mb := by dsimp only [mb]; positivity
  have hci : 0 ≤ ci := by dsimp only [ci]; positivity
  have hciFast : ci ≤ fa := (allocatedCandidateCommonFastBudget_bounds s hci).2.2
  have hfa : 0 ≤ fa := hci.trans hciFast
  have hlt : 0 ≤ lt := by dsimp only [lt]; positivity
  have hml : 0 ≤ ml := by dsimp only [ml]; positivity
  have eval_ca : ca.eval₂ (Nat.castRingHom ℝ) p = centralActionBudget (3 * p + 1) := by
    simp only [ca, X, centralActionBudget, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Polynomial.eval₂_one]
  have eval_vertical : vertical.eval₂ (Nat.castRingHom ℝ) p = v := by
    simp only [vertical, v, verticalDecompositionBudget, X, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Polynomial.eval₂_one, eval_ca]
  have eval_factor : factor.eval₂ (Nat.castRingHom ℝ) p = f := by
    simp only [factor, f, X, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_ofNat, eval_vertical]
  have eval_desc : desc.eval₂ (Nat.castRingHom ℝ) p = d := by
    simp only [desc, d, X, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_ofNat]
  have eval_geom : geom.eval₂ (Nat.castRingHom ℝ) p = g := by
    simp only [geom, g, X, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, eval_desc]
  have eval_pairGeo : pairGeo.eval₂ (Nat.castRingHom ℝ) p = pg := by
    simp only [pairGeo, pg, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat, eval_geom]
  have eval_jointGeo : jointGeo.eval₂ (Nat.castRingHom ℝ) p = jg := by
    simp only [jointGeo, jg, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat, eval_geom]
  have eval_adapted : adapted.eval₂ (Nat.castRingHom ℝ) p = a := by
    simp only [adapted, a, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat, eval_jointGeo]
  have eval_bnd : bnd.eval₂ (Nat.castRingHom ℝ) p = b := by
    simp only [bnd, b, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat, eval_factor,
      eval_geom, eval_pairGeo, eval_jointGeo, eval_adapted]
  have eval_transfer : transfer.eval₂ (Nat.castRingHom ℝ) p = pg + f + ((f + 2 + Cpair) ^ Cpair + (s : ℝ) * (9 * f + 23)) := by
    simp only [transfer, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_ofNat, Nat.coe_castRingHom, eval_factor, eval_pairGeo]
  have eval_localCost : localCost.eval₂ (Nat.castRingHom ℝ) p = l := by
    simp only [localCost, l, allocatedFrozenTaggedPairBudget, fixedAdaptedSymbolTransferInput,
      Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_ofNat,
      Polynomial.eval₂_one, Nat.coe_castRingHom, eval_pairGeo, eval_transfer]
  have eval_jointCost : jointCost.eval₂ (Nat.castRingHom ℝ) p = j := by
    simp only [jointCost, j, allocatedFrozenTaggedFamilyInputBudget, Polynomial.eval₂_add,
      Polynomial.eval₂_pow, Polynomial.eval₂_ofNat, Polynomial.eval₂_one, eval_bnd, eval_localCost]
  have eval_fullCost : fullCost.eval₂ (Nat.castRingHom ℝ) p = full := by
    simp only [fullCost, full, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Nat.coe_castRingHom, eval_jointCost]
  have eval_common : common.eval₂ (Nat.castRingHom ℝ) p = c := by
    simp only [common, c, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat,
      Polynomial.eval₂_one, eval_fullCost]
  have eval_projected : projected.eval₂ (Nat.castRingHom ℝ) p = proj := by
    simp only [projected, proj, Polynomial.eval₂_add, Polynomial.eval₂_one, eval_adapted, eval_common]
  have eval_markHeight : markHeight.eval₂ (Nat.castRingHom ℝ) p = mh := by
    simp only [markHeight, mh, quotientInducedMarkHeightBudget, Polynomial.eval₂_add,
      Polynomial.eval₂_pow, Polynomial.eval₂_ofNat, eval_geom]
  have eval_markInput : markInput.eval₂ (Nat.castRingHom ℝ) p = mi := by
    simp only [markInput, mi, Polynomial.eval₂_add, Polynomial.eval₂_ofNat, eval_jointGeo, eval_adapted,
      eval_markHeight]
  have eval_markBudget : markBudget.eval₂ (Nat.castRingHom ℝ) p = mb := by
    simp only [markBudget, mb, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat,
      eval_markInput]
  have eval_commonInput : commonInput.eval₂ (Nat.castRingHom ℝ) p = ci := by
    simp only [commonInput, ci, X, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_ofNat, eval_factor, eval_geom, eval_pairGeo, eval_jointGeo, eval_adapted,
      eval_bnd, eval_common, eval_projected, eval_markHeight, eval_markInput, eval_markBudget]
  have eval_sec : sec.eval₂ (Nat.castRingHom ℝ) p = allocatedCandidateCommonFastSectionInput ci := by
    simp only [sec, allocatedCandidateCommonFastSectionInput, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_one, eval_commonInput]
  have eval_fast : fast.eval₂ (Nat.castRingHom ℝ) p = fa := by
    simp only [fast, fa, allocatedCandidateCommonFastBudget, allocatedCandidateCommonFastGeometryLog,
      NilpotentLieFiltration.pointwiseFastSectionInput, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_ofNat, Polynomial.eval₂_one,
      Nat.coe_castRingHom, Nat.cast_add, Nat.cast_ofNat, eval_commonInput, eval_sec]
  have eval_longThreshold : longThreshold.eval₂ (Nat.castRingHom ℝ) p = lt := by
    simp only [longThreshold, lt, X, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat, Polynomial.eval₂_one,
      Nat.coe_castRingHom, eval_factor, eval_fullCost]
  have eval_massLog : massLog.eval₂ (Nat.castRingHom ℝ) p = ml := by
    simp only [massLog, ml, X, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_ofNat, eval_vertical, eval_common]
  have hsum : fa + lt + ml ≤ (p + 2) ^ Ctotal := by
    simpa only [Polynomial.eval₂_add, eval_fast, eval_longThreshold, eval_massLog]
      using htotal p hp
  exact bounds_of_sum hci hfa hlt hml hciFast hsum

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CandidateFrontActualPowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open RationalFilteredNilmanifold

attribute [local irreducible] candidateFrontFactorScalarConclusion

set_option maxHeartbeats 950000 in
theorem candidateFrontFactor_actual_bounds
    (s Cgeometry Cpair Cbasis K T Cmark : ℕ)
    {p factor geom actualFactor actualGeometry cost nVariables : ℝ}
    (hp : 0 ≤ p) (hfactor : 0 ≤ actualFactor) (hgeometry : 0 ≤ actualGeometry)
    (hfactor_le : actualFactor ≤ factor) (hgeometry_le : actualGeometry ≤ geom)
    (hcost : cost ≤ p) (hvariables0 : 0 ≤ nVariables) (hvariables : nVariables ≤ p) :
    let pairGeo : ℝ := (geom + 2) ^ 2
    let jointGeo : ℝ := (geom + 3) ^ 2
    let adapted : ℝ := (jointGeo + 2) ^ Cgeometry
    let bnd : ℝ := adapted + (pairGeo + 3) ^ 5 + pairGeo + jointGeo + geom + factor + 2
    let localCost : ℝ := allocatedFrozenTaggedPairBudget s Cpair Cbasis pairGeo factor
    let jointCost : ℝ := allocatedFrozenTaggedFamilyInputBudget bnd localCost
    let fullCost : ℝ := jointCost + (jointCost + K) ^ K
    let common : ℝ := (fullCost + 2) ^ T + (((fullCost + 2) ^ 2 + 2) ^ 63 + 1) + fullCost + 1
    let projected : ℝ := common + adapted + 1
    let markHeight : ℝ := quotientInducedMarkHeightBudget geom
    let markInput : ℝ := jointGeo + markHeight + adapted + 2
    let markBudget : ℝ := (markInput + 2) ^ Cmark
    let commonInput : ℝ := p + geom + pairGeo + jointGeo + jointGeo ^ 2 + adapted + bnd + factor +
      common + projected + (projected + 2) ^ 4 + markHeight + markInput + markBudget + 2
    let fast : ℝ := allocatedCandidateCommonFastBudget s commonInput
    let longThreshold : ℝ := (factor + 2 + Cpair) ^ Cpair + 7 * factor + 22 +
      (fullCost + 2) ^ T + p + 1
    let aPairGeo : ℝ := (actualGeometry + 2) ^ 2
    let aJointGeo : ℝ := (actualGeometry + 3) ^ 2
    let aAdapted : ℝ := (aJointGeo + 2) ^ Cgeometry
    let aBnd : ℝ := aAdapted + (aPairGeo + 3) ^ 5 + aPairGeo + aJointGeo +
      actualGeometry + actualFactor + 2
    let aLocalCost : ℝ := allocatedFrozenTaggedPairBudget s Cpair Cbasis aPairGeo actualFactor
    let aJointCost : ℝ := allocatedFrozenTaggedFamilyInputBudget aBnd aLocalCost
    let aFullCost : ℝ := aJointCost + (aJointCost + K) ^ K
    let aCommon : ℝ := (aFullCost + 2) ^ T + (((aFullCost + 2) ^ 2 + 2) ^ 63 + 1) + aFullCost + 1
    let aProjected : ℝ := max aCommon 0 + aAdapted + 1
    let aMarkInput : ℝ := nativeOptionFixedSourceQuotientMarkInput actualGeometry
    let aMarkBudget : ℝ := (aMarkInput + 2) ^ Cmark
    let terminal : ℝ := (aProjected + 2) ^ 4 + aMarkInput + aMarkBudget + aJointGeo + nVariables + 2
    let initialShort : ℝ := max ((actualFactor + 2 + Cpair) ^ Cpair + 7 * actualFactor + 22)
      ((aFullCost + 2) ^ T)
    candidateFrontFactorScalarConclusion s p actualGeometry cost terminal commonInput fast
      longThreshold aProjected aCommon aMarkInput common aAdapted aMarkBudget aJointGeo initialShort := by
  intro pg jg ad bd lc jc fc co pr mh mi mb ci fa lt
    apg ajg aad abd alc ajc afc aco apr ami amb terminal initialShort
  unfold candidateFrontFactorScalarConclusion
  have hf : 0 ≤ factor := hfactor.trans hfactor_le
  have hg : 0 ≤ geom := hgeometry.trans hgeometry_le
  have hpg0 : 0 ≤ pg := by dsimp only [pg]; positivity
  have hjg0 : 0 ≤ jg := by dsimp only [jg]; positivity
  have had0 : 0 ≤ ad := by dsimp only [ad]; positivity
  have hbpow0 : 0 ≤ (pg + 3) ^ 5 := by positivity
  have hbd0 : 0 ≤ bd := by dsimp only [bd]; positivity
  have hlc0 : 0 ≤ lc := by
    dsimp only [lc, allocatedFrozenTaggedPairBudget, fixedAdaptedSymbolTransferInput]
    positivity
  have hjc0 : 0 ≤ jc := by dsimp only [jc, allocatedFrozenTaggedFamilyInputBudget]; positivity
  have hfc0 : 0 ≤ fc := by dsimp only [fc]; positivity
  have hco0 : 0 ≤ co := by dsimp only [co]; positivity
  have hpr0 : 0 ≤ pr := by dsimp only [pr]; positivity
  have hmh0 : 0 ≤ mh := by dsimp only [mh, quotientInducedMarkHeightBudget]; positivity
  have hmi0 : 0 ≤ mi := by dsimp only [mi]; positivity
  have hmb0 : 0 ≤ mb := by dsimp only [mb]; positivity
  have hjgSq0 : 0 ≤ jg ^ 2 := sq_nonneg _
  have hprPow0 : 0 ≤ (pr + 2) ^ 4 := by positivity
  have hapg0 : 0 ≤ apg := by dsimp only [apg]; positivity
  have hajg0 : 0 ≤ ajg := by dsimp only [ajg]; positivity
  have haad0 : 0 ≤ aad := by dsimp only [aad]; positivity
  have habd0 : 0 ≤ abd := by dsimp only [abd]; positivity
  have halc0 : 0 ≤ alc := by
    dsimp only [alc, allocatedFrozenTaggedPairBudget, fixedAdaptedSymbolTransferInput]
    positivity
  have hajc0 : 0 ≤ ajc := by dsimp only [ajc, allocatedFrozenTaggedFamilyInputBudget]; positivity
  have hafc0 : 0 ≤ afc := by dsimp only [afc]; positivity
  have haco0 : 0 ≤ aco := by dsimp only [aco]; positivity
  have hapr0 : 0 ≤ apr := by dsimp only [apr]; positivity
  have hami0 : 0 ≤ ami := (nativeOptionFixedSourceQuotientMarkInput_bounds hgeometry).1
  have hamb0 : 0 ≤ amb := by dsimp only [amb]; positivity
  have hterminal0 : 0 ≤ terminal := by dsimp only [terminal]; positivity
  have hpg : apg ≤ pg := by dsimp only [apg, pg]; gcongr
  have hjg : ajg ≤ jg := by dsimp only [ajg, jg]; gcongr
  have had : aad ≤ ad := by dsimp only [aad, ad]; gcongr
  have hbd : abd ≤ bd := by dsimp only [abd, bd]; gcongr
  have hlc : alc ≤ lc :=
    allocatedFrozenTaggedPairBudget_mono s Cpair Cbasis hapg0 hfactor hpg hfactor_le
  have hjc : ajc ≤ jc := allocatedFrozenTaggedFamilyInputBudget_mono habd0 hbd hlc
  have hfc : afc ≤ fc := by dsimp only [afc, fc]; gcongr
  have hco : aco ≤ co := by dsimp only [aco, co]; gcongr
  have hpr : apr ≤ pr := by
    dsimp only [apr, pr]
    rw [max_eq_left haco0]
    exact add_le_add (add_le_add hco had) le_rfl
  have hmh : quotientInducedMarkHeightBudget actualGeometry ≤ mh :=
    quotientInducedMarkHeightBudget_mono hgeometry hgeometry_le
  have hmi : ami ≤ mi := by
    dsimp only [ami, nativeOptionFixedSourceQuotientMarkInput, mi]
    change ajg + quotientInducedMarkHeightBudget actualGeometry ≤ jg + mh + ad + 2
    linarith only [hjg, hmh, had0]
  have hmb : amb ≤ mb := by dsimp only [amb, mb]; gcongr
  have hpow4 : (apr + 2) ^ 4 ≤ (pr + 2) ^ 4 := by gcongr
  clear_value pg jg ad bd lc jc fc co pr mh mi mb apg ajg aad abd alc ajc afc aco apr ami amb
  have hterminal : terminal ≤ ci := by
    dsimp only [terminal, ci]
    linarith only [hpow4, hmi, hmb, hjg, hvariables, hp, hg, hpg0, hjg0, hjgSq0,
      had0, hbd0, hf, hco0, hpr0, hmh0]
  have hmi_ci : mi ≤ ci := by
    dsimp only [ci]
    linarith only [hp, hg, hpg0, hjg0, hjgSq0, had0, hbd0, hf, hco0,
      hpr0, hprPow0, hmh0, hmb0]
  have hnative : (apr + 2) ^ 3 + aco ≤ ci := by
    have hpow3base : (apr + 2) ^ 3 ≤ (pr + 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (add_le_add hpr (le_refl 2)) 3
    have hpow3 : (apr + 2) ^ 3 ≤ (pr + 2) ^ 4 :=
      hpow3base.trans (pow_le_pow_right₀
        (by linarith only [hpr0] : 1 ≤ pr + 2) (by decide : 3 ≤ 4))
    dsimp only [ci]
    linarith only [hpow3, hco, hp, hg, hpg0, hjg0, hjgSq0, had0, hbd0,
      hf, hpr0, hmh0, hmi0, hmb0]
  have hlong : max cost initialShort ≤ lt := by
    have hpair : (actualFactor + 2 + Cpair) ^ Cpair + 7 * actualFactor + 22 ≤
        (factor + 2 + Cpair) ^ Cpair + 7 * factor + 22 := by gcongr
    have hfull : (afc + 2) ^ T ≤ (fc + 2) ^ T := by gcongr
    have hpair0 : 0 ≤ (factor + 2 + Cpair) ^ Cpair + 7 * factor + 22 := by positivity
    have hfull0 : 0 ≤ (fc + 2) ^ T := by positivity
    dsimp only [lt, initialShort]
    apply max_le
    · linarith only [hcost, hpair0, hfull0]
    · apply max_le <;> linarith only [hpair, hfull, hpair0, hfull0, hp]
  have hp_ci : p ≤ ci := by
    dsimp only [ci]
    linarith only [hg, hpg0, hjg0, hjgSq0, had0, hbd0, hf, hco0,
      hpr0, hprPow0, hmh0, hmi0, hmb0]
  have hg_ci : geom ≤ ci := by
    dsimp only [ci]
    linarith only [hp, hpg0, hjg0, hjgSq0, had0, hbd0, hf, hco0,
      hpr0, hprPow0, hmh0, hmi0, hmb0]
  have had_ci : ad ≤ ci := by
    dsimp only [ci]
    linarith only [hp, hg, hpg0, hjg0, hjgSq0, hbd0, hf, hco0,
      hpr0, hprPow0, hmh0, hmi0, hmb0]
  have haprPow0 : 0 ≤ (apr + 2) ^ 4 := by positivity
  have hambTerminal : amb ≤ terminal := by
    dsimp only [terminal]
    linarith only [haprPow0, hami0, hajg0, hvariables0]
  have hajgTerminal : ajg ≤ terminal := by
    dsimp only [terminal]
    linarith only [haprPow0, hami0, hamb0, hvariables0]
  have haprTerminal : (apr + 2) ^ 4 ≤ terminal := by
    dsimp only [terminal]
    linarith only [hami0, hamb0, hajg0, hvariables0]
  exact ⟨⟨hterminal0, hterminal⟩,
    allocatedCandidateCommonFastBudget_mono s hterminal0 hterminal, hlong, hnative,
    ⟨hami0, hmi.trans hmi_ci⟩, ⟨haco0, hco⟩, hp_ci, hgeometry_le.trans hg_ci,
    had.trans had_ci, hambTerminal.trans hterminal, hajgTerminal.trans hterminal,
    haprTerminal.trans hterminal, hcost.trans hp_ci⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open RationalFilteredNilmanifold

set_option maxHeartbeats 950000 in
theorem exists_candidateFrontActual_power_budget
    (s Cdesc Cgeometry Cpair Cbasis K T Cmark : ℕ) :
    ∃ Ctotal : ℕ, 2 ≤ Ctotal ∧ ∀ m : ℕ, ∀ p : ℝ, 0 ≤ p → (m : ℝ) ≤ p →
    ∀ cost nVariables nPivot mass0 : ℝ,
    cost ≤ p → nVariables ∈ Set.Icc 0 p → nPivot ∈ Set.Icc 0 p → mass0 ≤ p →
    let vertical := verticalDecompositionBudget (3 * p + 1)
    let factor := 2 * p + vertical + 2
    let geometry := p + (p + 2) ^ Cdesc + 2
    let pairGeo := (geometry + 2) ^ 2
    let jointGeo := (geometry + 3) ^ 2
    let adapted := (jointGeo + 2) ^ Cgeometry
    let bnd := adapted + (pairGeo + 3) ^ 5 + pairGeo + jointGeo + geometry + factor + 2
    let localCost := allocatedFrozenTaggedPairBudget s Cpair Cbasis pairGeo factor
    let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
    let fullCost := jointCost + (jointCost + K) ^ K
    let common := (fullCost + 2) ^ T + (((fullCost + 2) ^ 2 + 2) ^ 63 + 1) + fullCost + 1
    let projected := max common 0 + adapted + 1
    let markInput := nativeOptionFixedSourceQuotientMarkInput geometry
    let markBudget := (markInput + 2) ^ Cmark
    let terminal := (projected + 2) ^ 4 + markInput + markBudget + jointGeo + nVariables + 2
    let initialShort := max ((factor + 2 + Cpair) ^ Cpair + 7 * factor + 22)
      ((fullCost + 2) ^ T)
    let nativeInput := (projected + 2) ^ 3 + common
    let B := (p + 2) ^ Ctotal
    terminal ∈ Set.Icc 0 B ∧
      allocatedCandidateCommonFastBudget s terminal ≤ B ∧
      max cost initialShort ≤ B ∧
      nativeInput ≤ B ∧
      markInput ∈ Set.Icc 0 B ∧
      0 ≤ common ∧
      vertical * nPivot + ((common + 2) ^ 5 + common) + mass0 ≤ B ∧
      (s : ℝ) * (markInput * m) ≤ B ∧
      p ≤ B ∧ geometry ≤ B ∧ adapted ≤ B ∧ markBudget ≤ B ∧
      jointGeo ≤ B ∧ (projected + 2) ^ 4 ≤ B ∧ cost ≤ B := by
  obtain ⟨Cbase, hCbase, hpower⟩ := exists_candidateFrontFactor_power_budget
    s Cdesc Cgeometry Cpair Cbasis K T Cmark
  refine ⟨Cbase + s + 1, hCbase.trans (by omega), ?_⟩
  intro m p hp hm cost nVariables nPivot mass0 hcost hvariables hpivot hmass
    vertical factor geometry pairGeo jointGeo adapted bnd localCost jointCost
    fullCost common projected markInput markBudget terminal initialShort nativeInput B
  let envelopeProjected := common + adapted + 1
  let envelopeMarkHeight := quotientInducedMarkHeightBudget geometry
  let envelopeMarkInput := jointGeo + envelopeMarkHeight + adapted + 2
  let envelopeMarkBudget := (envelopeMarkInput + 2) ^ Cmark
  let commonInput := p + geometry + pairGeo + jointGeo + jointGeo ^ 2 + adapted + bnd + factor +
    common + envelopeProjected + (envelopeProjected + 2) ^ 4 + envelopeMarkHeight +
    envelopeMarkInput + envelopeMarkBudget + 2
  let fast := allocatedCandidateCommonFastBudget s commonInput
  let longThreshold := (factor + 2 + Cpair) ^ Cpair + 7 * factor + 22 +
    (fullCost + 2) ^ T + p + 1
  let massLog := p + vertical * p + ((common + 2) ^ 5 + common)
  have hpoly := hpower p hp
  change commonInput ∈ Set.Icc 0 ((p + 2) ^ Cbase) ∧
    fast ∈ Set.Icc 0 ((p + 2) ^ Cbase) ∧
    longThreshold ∈ Set.Icc 0 ((p + 2) ^ Cbase) ∧
    massLog ∈ Set.Icc 0 ((p + 2) ^ Cbase) at hpoly
  obtain ⟨hci, hfast, hlong, hmassLog⟩ := hpoly
  have hvertical : 0 ≤ vertical :=
    verticalDecompositionBudget_nonneg (by linarith only [hp])
  have hfactor : 0 ≤ factor := by dsimp only [factor]; positivity
  have hgeometry : 0 ≤ geometry := by dsimp only [geometry]; positivity
  have hactual := candidateFrontFactor_actual_bounds s Cgeometry Cpair Cbasis K T Cmark
    (factor := factor) (geom := geometry) hp hfactor hgeometry le_rfl le_rfl
    hcost hvariables.1 hvariables.2
  change terminal ∈ Set.Icc 0 commonInput ∧
    allocatedCandidateCommonFastBudget s terminal ≤ fast ∧
    max cost initialShort ≤ longThreshold ∧
    nativeInput ≤ commonInput ∧
    markInput ∈ Set.Icc 0 commonInput ∧
    common ∈ Set.Icc 0 common ∧
    p ≤ commonInput ∧ geometry ≤ commonInput ∧ adapted ≤ commonInput ∧
    markBudget ≤ commonInput ∧ jointGeo ≤ commonInput ∧
    (projected + 2) ^ 4 ≤ commonInput ∧ cost ≤ commonInput at hactual
  obtain ⟨hterminal, hfastActual, hshort, hnative, hmark, hcommon,
    hpci, hgeoci, hadapted, hmarkBudget, hjoint, hprojected, hcostci⟩ := hactual
  have hB : (p + 2) ^ Cbase ≤ B :=
    pow_le_pow_right₀ (by linarith only [hp]) (by omega)
  have hciB : commonInput ≤ B := hci.2.trans hB
  have hmassActual : vertical * nPivot + ((common + 2) ^ 5 + common) + mass0 ≤ massLog :=
    candidateFrontFactor_massLog_le hvertical le_rfl hpivot.1 hpivot.2
      hcommon.1 le_rfl hmass
  have hblock : (s : ℝ) * (markInput * m) ≤ B :=
    candidateFrontFactor_uniform_block_le_power s Cbase hp hm hmark.2 hci.2
  exact ⟨⟨hterminal.1, hterminal.2.trans hciB⟩,
    hfastActual.trans (hfast.2.trans hB), hshort.trans (hlong.2.trans hB),
    hnative.trans hciB, ⟨hmark.1, hmark.2.trans hciB⟩, hcommon.1,
    hmassActual.trans (hmassLog.2.trans hB), hblock,
    hpci.trans hciB, hgeoci.trans hciB, hadapted.trans hciB, hmarkBudget.trans hciB,
    hjoint.trans hciB, hprojected.trans hciB, hcostci.trans hciB⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateSpatialNativeAdaptedConclusion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

variable {originalMass originalScore : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost originalMass originalScore)
    (hH : H ⊆ P.productive)
    (hsourceChart : ∀ a (ha : a ∈ H), F.sourceChart a = P.chart ⟨a, hH ha⟩)
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained)

def conclusion_of_actualSourceProblemOn {outputCost outputMass outputScore : ℝ}
    (result : (F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).Conclusion outputCost outputMass outputScore) :
    P.Conclusion outputCost outputMass outputScore := by
  let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
    scoreThreshold hscore retained hsub hmass
  have hsourceSub : source.productive ⊆ P.productive := fun _ ha => hH (hsub ha)
  have hsourceKeep (z : source.productive) :
      (P.chart ⟨z.val, hsourceSub z.property⟩).keep = keep := by
    rw [← hsourceChart z.val (hsub z.property)]
    exact F.keep_eq z.val
  have hchart (z : source.productive) :
      source.chart z =
        (P.chart ⟨z.val, hsourceSub z.property⟩).withKeep keep (hsourceKeep z) := by
    change (F.sourceChart z.val).withKeep keep (F.keep_eq z.val) = _
    congr 1
    exact hsourceChart z.val (hsub z.property)
  exact P.conclusion_of_chartwise_withKeep source hsourceSub keep hsourceKeep hchart result

include hH hsourceChart in

theorem conclusion_of_actualSourceOptionQuotient
    (ideal : LieIdeal ℚ LG)
    (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    {dQ : ℕ} (Q : RationalFilteredNilmanifold (LG ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        observable x (QuotientGroup.mk g))
    {outputCost outputMass outputScore : ℝ}
    (result : ((F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).optionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        ideal hI Q hQ hker descended hrecovery).Conclusion outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  obtain ⟨original⟩ :=
    (F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).conclusion_of_optionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        ideal hI Q hQ hker descended hrecovery result
  exact ⟨F.conclusion_of_actualSourceProblemOn H sourceCenter hpath hcenter hfrozen
    observable weight scoreThreshold hscore P hH hsourceChart retained hsub hmass original⟩

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

@[simp] theorem actualSourceProblemOn_withKeep
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained) :
    (F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).withKeep keep (fun _ => rfl) =
    F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass := rfl

@[simp] theorem actualSourceProblemOn_withKeep_optionJoint
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained) :
    ((F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).withKeep keep (fun _ => rfl)).optionJoint
        (fun j => (F.native j).model)
        (fun j => ((F.native j).test.fullTaggedSpatial J).orbit) =
    F.actualJointProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass := rfl

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type*} {Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

variable {originalMass originalScore : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost originalMass originalScore)
    (hH : H ⊆ P.productive)
    (hsourceChart : ∀ a (ha : a ∈ H), F.sourceChart a = P.chart ⟨a, hH ha⟩)
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {massThreshold : ℝ} (hmass : massThreshold ≤ A.law.mass retained)

include hH hsourceChart in

theorem conclusion_of_actualSourceAdaptedOptionQuotient
    (ideal : LieIdeal ℚ LG)
    (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    {dQ : ℕ} (Q : RationalFilteredNilmanifold (LG ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        observable x (QuotientGroup.mk g))
    (adapted : (optionProduct Q (fun j => (F.native j).model)).AdaptedModelData)
    {outputCost outputMass outputScore : ℝ}
    (result : (((F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).withKeep keep (fun _ => rfl)).adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        ideal hI Q hQ hker descended hrecovery adapted).Conclusion
          outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  obtain ⟨original⟩ :=
    ((F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
      scoreThreshold hscore retained hsub hmass).withKeep keep (fun _ => rfl)).conclusion_of_adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        ideal hI Q hQ hker descended hrecovery adapted result
  exact ⟨F.conclusion_of_actualSourceProblemOn H sourceCenter hpath hcenter hfrozen
    observable weight scoreThreshold hscore P hH hsourceChart retained hsub hmass original⟩

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedExternalCandidateReturnedModulusBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem retainedPatchModulusLog_le_cubic {ε B Ptest Pbad Ppres : ℝ}
    (hε : 0 < ε) (hεone : ε ≤ 1) (hB : 1 ≤ B)
    (hinv : ε⁻¹ ≤ B) (htest : Ptest ∈ Set.Icc 0 B)
    (hbad : Pbad ∈ Set.Icc 0 B) (hpres : Ppres ∈ Set.Icc 0 B) :
    (4 * Ptest + 2) * (Pbad + Ppres +
      ((retainedPatchCutoff ε + 1 : ℕ) : ℝ) * Real.log (retainedPatchCutoff ε + 1)) ≤
      2048 * B ^ 3 := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hBsq : B ≤ B ^ 2 := by nlinarith only [hB]
  have hcut : (retainedPatchCutoff ε : ℝ) ≤ 17 * B := by
    apply (retainedPatchCutoffChoice_bounds hε hεone).2.2.2.2.2.2.trans
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 17)
  let x : ℝ := (retainedPatchCutoff ε : ℝ) + 1
  have hx1 : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hx : x ≤ 18 * B := by
    dsimp only [x]
    linarith only [hcut, hB]
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : Real.log x ≤ 18 * B :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx1)).trans
      ((sub_le_self x zero_le_one).trans hx)
  have hprod : x * Real.log x ≤ 324 * B ^ 2 := by
    calc
      _ ≤ (18 * B) * (18 * B) := mul_le_mul hx hlog hlog0 (by positivity)
      _ = _ := by ring
  have hsum0 : 0 ≤ Pbad + Ppres + x * Real.log x :=
    add_nonneg (add_nonneg hbad.1 hpres.1) (mul_nonneg hx0 hlog0)
  have hsum : Pbad + Ppres + x * Real.log x ≤ 326 * B ^ 2 := by
    linarith only [hbad.2, hpres.2, hprod, hBsq]
  have hfac : 4 * Ptest + 2 ≤ 6 * B := by linarith only [htest.2, hB]
  simp only [Nat.cast_add, Nat.cast_one]
  change (4 * Ptest + 2) * (Pbad + Ppres + x * Real.log x) ≤ _
  calc
    _ ≤ (6 * B) * (326 * B ^ 2) := mul_le_mul hfac hsum hsum0 (by positivity)
    _ ≤ 2048 * B ^ 3 := by nlinarith only [pow_nonneg hB0 3]

end Erdos3

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in

theorem referenceRetainedCRTModulus_le_exp_discount
    {ε budget Ptest : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hbudget : 1 ≤ budget) (hinv : ε⁻¹ ≤ budget)
    (htest : Ptest ∈ Set.Icc 0 budget)
    (hbad : Pbad ∈ Set.Icc 0 budget) (hpres : Ppres ∈ Set.Icc 0 budget)
    (hexponent : ∀ p : path.primes,
      path.exponent p.val ≤ Nat.log p.val ⌈Real.exp (2 * Ptest)⌉₊) :
    (path.referenceRetainedCRTModulus (retainedPatchCutoff ε) : ℝ) ≤
      Real.exp (2048 * budget ^ 3) :=
  (path.referenceRetainedCRTModulus_le_exp_tested (retainedPatchCutoff ε)
    htest.1 hexponent).trans (Real.exp_le_exp.mpr
      (retainedPatchModulusLog_le_cubic hε hεone hbudget hinv htest hbad hpres))

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical NNReal Matrix TensorProduct

variable {m : ℕ} {G X J₀ : Type} [Fintype G] [Fintype X]
variable (prep : RankPreparationFamily X J₀ m)
variable {preparationP : ℝ} {Rprep : ℕ}
variable (hprep : prep.PreparedHeights preparationP Rprep)
variable {I Eout : Fin m → Type} [∀ j, Fintype (I j)]
  [∀ j, Fintype (Eout j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B (fun j : Fin m => (prep j).space) b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {N : X → ℕ} {τ ξ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B (fun j : Fin m => (prep j).space) b S Dmod (allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) τ (Real.exp (-cost) / 2))
variable (qnum : ActualFixedSpatialSlicedForecastNumerics s)
variable {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j))
  (euclideanSubspace ((fun j : Fin m => (prep j).space) j)))]
variable {stride : X → ℕ}
variable {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) (fun j : Fin m => (prep j).space)}
variable {A : AllocatedExternalCandidateSampler B (fun j : Fin m => (prep j).space) b S hb o hR hσ N (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
  τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem.Conclusion
variable {Y M : Type} [LieRing M] [LieAlgebra ℚ M] {degree d t : ℕ}
variable (patch : PolynomialPatch Y degree d) [Fintype (PolynomialShearIndex patch.weight)]
variable {Fmark : NilpotentLieFiltration M t}
variable {φ : PolynomialShearLieAlgebra patch.weight ℚ →ₗ⁅ℚ⁆ M}
variable {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) (fun j : Fin m => (prep j).Coord))}
variable (f : (X → ℤ) → ℝ) (lam : ℝ)
variable {chartCost massThreshold scoreThreshold outputMass outputScore : ℝ}
variable {P : AllocatedExternalCandidateProblem (E := Eout) A
  (polynomialShearNilmanifold patch.weight degree patch.weight_le) Fmark φ marked
  (fun _ z => (patch.shearObservable z : ℂ)) (fun x => ((f x - lam : ℝ) : ℂ))
  chartCost massThreshold scoreThreshold}
variable (out : P.Conclusion cost outputMass outputScore)
variable {δbase PpresBase : ℝ}
variable (path : ∀ _z : out.retained, ActualFixedSpatialForecastPath (Eout := Eout)
  B (fun j : Fin m => (prep j).space) b S hR hσ Dmod spatial kernel block spatialEquiv
  (allocatedPhysicalRootBudget B (fun j : Fin m => (prep j).space) b S (fun _ => 0)) (S.value : ℝ) N τ δbase s.P s.Pbad PpresBase)
variable (hkeep : ∀ z : out.retained, ∀ k,
  (P.chart ⟨z.val, out.subset z.property⟩).keep k ↔ qnum.Hchild ≤ A.sides k)
variable (hkernel : Nonempty G) (hcutoff : qnum.Hchild ≤ S.value)
variable (hlate : 2 ≤ Real.exp (-cost) * (S.value : ℝ))
variable (hdensity : qnum.δ ≤ Real.exp (-cost)) (hlog : cost + 1 ≤ qnum.v)
variable (hprescribed : cost + 1 ≤ s.Ppres) (hstride : 2 * Real.exp cost ≤ qnum.Ptail)

local notation "input" z => out.denseSliceInput s qnum z (hkeep z) (ActualFixedSpatialForecastPath.commonTuple (path z))
  hkernel hcutoff hlate hdensity le_rfl hlog hprescribed hstride
local notation "member" z => ActualFixedSpatialForecastPath.toDenseSliceMember (path z) (input z)

omit [Fintype Tsp] in

theorem returned_modulus_le_exp_discount
    {ε budget Ptest : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1)
    (hbudget : 1 ≤ budget) (hinv : ε⁻¹ ≤ budget)
    (htest : Ptest ∈ Set.Icc 0 budget)
    (hbad : s.Pbad ∈ Set.Icc 0 budget) (hpres : s.Ppres ∈ Set.Icc 0 budget)
    (hexponent : ∀ z, (path z).exponent = fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)
    (z : out.retained) :
    ((member z).slice.path.referenceRetainedCRTModulus (retainedPatchCutoff ε) : ℝ) ≤
      Real.exp (2048 * budget ^ 3) := by
  apply (member z).slice.path.referenceRetainedCRTModulus_le_exp_discount
    hε hεone hbudget hinv htest hbad hpres
  intro p
  change (path z).exponent p.val ≤ Nat.log p.val ⌈Real.exp (2 * Ptest)⌉₊
  rw [hexponent z]

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

end OAI
end

