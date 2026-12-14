import Conjectures.Erdos.ProgressionsPort.G0134
import Conjectures.Erdos.ProgressionsPort.G0135

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.AllocatedCanonicalSlicedConstructedProjection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal
universe uX

def AllocatedSlicedSourceProjection {m q : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (x : G → IntegerScalarCubeBox (Fin q) S.value)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (d : ℕ)
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S) →
      EuclideanJetLayers U (fun j => {t : Finset (Fin q) // t ∈ boundedBooleanJetRows (Fin q) (j.val + 1)}) → ℝ)
    (Asample : ℕ) (P : ℝ) : Prop :=
    ∀ {W : ℝ}, 1 ≤ P → ∀ (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hWP : W ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {τ ξ : ℝ} (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) (_hsize : ∀ d, Real.exp ((P + Asample) ^ Asample) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + Asample) ^ Asample) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let Z := selectedJointDensityMass bases stride T widths
      (allocatedJointBaseDensity B U b hb o hR hσ S X p hm)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z,
      (|Z - 1| ≤ Real.exp (-P) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
      ∀ (law : FiniteProbabilityWeights (PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))) (signal : (X → ℤ) → ℂ),
      (∀ v, ‖signal v‖ ≤ 1) → ∀ {κ : ℝ},
      κ ≤ (law.complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X p hm
        N hN _hW _hτ _hξ stride T hmass bases x y signal)).re →
      ∃ base ∈ bases,
        let projected := fun y => ∑' z,
          ((selectedResidueSmoothPMF stride T widths
            (narrowTrimmedSpatialWidths_pos _hW _hτ _hξ N hN) hmass z).toReal : ℂ) *
            (physicalCubeSiteTest (integerSelfSiteTest q signal) (physicalCubeRootDifferences
              (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
              (allocatedPhysicalCubeDirections B U b S x y) base z) *
            (g y (physicalCubeRowSample U d (fun j =>
              (Subtype.val : {t : Finset (Fin q) // t ∈ boundedBooleanJetRows (Fin q) (j.val + 1)} → Finset (Fin q))) p hm
              (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
                (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
        κ - Real.exp (-P) ≤ (law.complexMean projected / (Z : ℂ)).re

theorem exists_allocated_sliced_constructed_projection (m q : ℕ) :
    ∃ A Asample : ℕ, 2 ≤ A ∧ 2 ≤ Asample ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∀ (period : ℕ), 0 < period → (period : ℝ) ≤ Real.exp P →
    ∃ d : ℕ, period ∣ d ∧ 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + (q + 2 : ℕ) + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
    [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μrows : Measure (CoefficientTorus (K := Fin q) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)} => ν j))
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
      allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin q)) : ℝ≥0) *
      Real.toNNReal (Real.exp ((P + (q + 2 : ℕ) + A) ^ A))
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)
    let Row := fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)}
    let Tuple := PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S)
    ∃ g : Tuple → EuclideanJetLayers U Row → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧
      (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : Row j → Finset (Fin q)))) = realDensityMeasure ξ (g y)) ∧
      (∀ y, physicalDensityProjection.{_, _, uX, 0} U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U b S x y) d density
        (fun z => g y ((physicalRowsStandardEquiv U).symm z))) ∧
      (∀ y, ∃ F : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
        LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
        (∀ z, ‖F z‖ ≤ cap) ∧
        ∀ z, (g y z : ℂ) = F (coveredJetAmbientTorus U 1 z)) ∧
      (∀ law : FiniteProbabilityWeights Tuple,
        ∃ F : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
          LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
          (∀ z, ‖F z‖ ≤ cap) ∧
          ∀ z, law.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z)) ∧
      AllocatedSlicedSourceProjection.{uX} B U b S x hb o hR hσ C V d g Asample P := by
  obtain ⟨A, hA, hcover⟩ := exists_allocated_rows_ambient_projected_family_multiple m q
  obtain ⟨An, hAn, hnorm⟩ := exists_allocated_narrow_normalization m
  obtain ⟨Ap, hAp, hprojectSource⟩ := exists_allocated_sliced_rows_projected_source.{uX} m q
  refine ⟨A, max An Ap, hA, hAn.trans (le_max_left _ _), ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ S x P hP hG hL M hperiod period hp hpP
  obtain ⟨d, hdiv, hd, hdb, hconstruct⟩ := hcover B U b S (fun _ => 0) x hP hG
    (fun _ => by simpa using Real.exp_nonneg P) hL hperiod period hp hpP
  refine ⟨d, hdiv, hd, hdb, ?_⟩
  intro _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    _ _ _ μrows _ _ density cap cover ξhaar densityLip sectionLip reconstructionLip Row Tuple
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hambient, hmean⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν μrows
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hambient, hmean, ?_⟩
  unfold AllocatedSlicedSourceProjection
  intro W hPone hmSize hK hW hroot hWP hRP hσP hcount hI hn hJ hAP hCP hVP
    X _ _ hX hdim p hpoly hm stride hs hsP τ ξ hτ hτP hξ hξ1 hξP N hN hsize
    rank hrank hRank T hT bases hbases widths Z
  have hnCut := Real.exp_le_exp.mpr (shifted_power_self_mono hP (by omega : 1 ≤ An)
    (le_max_left An Ap))
  have hpCut := Real.exp_le_exp.mpr (shifted_power_self_mono hP (by omega : 1 ≤ Ap)
    (le_max_right An Ap))
  obtain ⟨hwidths, hmass, _, hglobal⟩ := hnorm B U b S hb o μ ν hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hL hCP hVP
    p hpoly hm stride hs hsP hW hWP hτ hτP hξ hξ1 hξP N (fun i => hnCut.trans (hsize i))
    hrank (hnCut.trans hRank) T hT
  have hnormal := hglobal bases hbases
  change |Z - 1| ≤ Real.exp (-P) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
    0 < Z ∧ Z⁻¹ ≤ 2 at hnormal
  refine ⟨hmass, hnormal, ?_⟩
  intro law signal hsignal κ hsource
  have hZi : Z⁻¹ ≤ Real.exp P := hnormal.2.2.2.trans
    (by linarith [Real.add_one_le_exp P])
  exact hprojectSource B U b S x hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall
    hP hmSize hK hW hroot hWP hL hRP hσP hcount hI hn hJ hAP hCP hVP hperiod hX hdim
    p hpoly hm stride hs hsP hτ hτP hξ hξ1 hξP N hN (fun i => hpCut.trans (hsize i))
    hrank (hpCut.trans hRank) signal hsignal T hT bases hbases d g hprojection hwidths hmass law
    hnormal.2.2.1 hZi hsource

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal
universe uX

theorem exists_allocated_canonical_constructed_projection (m q : ℕ) :
    ∃ A Asample : ℕ, 2 ≤ A ∧ 2 ≤ Asample ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (selection : Fin q ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    {Pk : ℝ} (_hMk : (M : ℝ) ≤ Real.exp Pk) (_hPk : ((m + 1 : ℕ) : ℝ) * Pk ≤ P),
    let period := kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m)

    ∃ d : ℕ, period ∣ d ∧ 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + (q + 2 : ℕ) + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
    [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μrows : Measure (CoefficientTorus (K := Fin q) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)} => ν j))
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
      allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin q)) : ℝ≥0) *
      Real.toNNReal (Real.exp ((P + (q + 2 : ℕ) + A) ^ A))
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)
    let Row := fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)}
    let Tuple := PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S)
    ∃ g : Tuple → EuclideanJetLayers U Row → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧
      (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : Row j → Finset (Fin q)))) = realDensityMeasure ξ (g y)) ∧
      (∀ y, physicalDensityProjection.{_, _, uX, 0} U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U b S x y) d density
        (fun z => g y ((physicalRowsStandardEquiv U).symm z))) ∧
      (∀ y, ∃ F : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
        LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
        (∀ z, ‖F z‖ ≤ cap) ∧
        ∀ z, (g y z : ℂ) = F (coveredJetAmbientTorus U 1 z)) ∧
      (∀ law : FiniteProbabilityWeights Tuple,
        ∃ F : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
          LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
          (∀ z, ‖F z‖ ≤ cap) ∧
          ∀ z, law.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z)) ∧
      AllocatedSlicedSourceProjection.{uX} B U b S x hb o hR hσ C V d g Asample P := by
  obtain ⟨A, Asample, hA, hAsample, hconstruct⟩ := exists_allocated_sliced_constructed_projection.{uX} m q
  refine ⟨A, Asample, hA, hAsample, ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ S x P hP hG hL M selection hx Pk hMk hPk period
  exact hconstruct B U b S x hP hG hL hx.2 period (kernelPeriodCandidate_pos _ _)
    ((kernelPeriodCandidate_le_exp hMk _ _).trans (Real.exp_le_exp.mpr hPk))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedModularCanonicalDetectorSamplingBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem preparedModularDetector_sampling_scalar_bounds
    (K : PreparedModularCanonicalDetectorResourceConstants) {P : ℝ}
    (hP : 0 ≤ P) (hAsample : 2 ≤ K.Asample) (hmP : (K.m : ℝ) ≤ P) :
    let r := preparedModularCanonicalDetectorResources K P
    1 ≤ r.Pproj ∧ P ≤ r.Pproj ∧ 2 * P ≤ r.Pproj ∧ (2 * P + 1) * P ≤ r.Pproj ∧
      r.Pproj ^ 2 ≤ r.Pmass ∧ r.Pproj ≤ r.Pmass ∧
      (K.m : ℝ) * (K.m + 2) * P ≤ r.Pmass ∧
      (K.m : ℝ) * (K.m + 2) ≤ r.Pmass ∧
      r.Pmass ≤ r.Psample ∧ r.coverLog ≤ r.baseAmbient ∧ r.coverLog ≤ r.Psample ∧
      0 ≤ r.Psample ∧ r.Psample ≤ r.Pside ∧ r.Pproj ≤ r.Pside ∧
      r.Pmass ≤ r.Pside ∧ 2 * P ≤ r.Pside := by
  intro r
  have hm : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have hAs : (0 : ℝ) ≤ K.Asample := Nat.cast_nonneg _
  have hproj : r.Pproj = 4 * (P + 8)^2 := rfl
  have hproj0 : 0 ≤ r.Pproj := by rw [hproj]; positivity
  have hproj1 : 1 ≤ r.Pproj := by nlinarith only [hproj, hP, sq_nonneg P]
  have hPproj : P ≤ r.Pproj := by nlinarith only [hproj, hP, sq_nonneg P]
  have h2Pproj : 2 * P ≤ r.Pproj := by nlinarith only [hproj, hP, sq_nonneg P]
  have hprodproj : (2 * P + 1) * P ≤ r.Pproj := by
    nlinarith only [hproj, hP, sq_nonneg P]
  have hmass : r.Pproj ^ 2 ≤ r.Pmass := by
    change r.Pproj ^ 2 ≤ (r.Pproj + K.Asample)^K.Asample
    exact (pow_le_pow_left₀ hproj0 (le_add_of_nonneg_right hAs) 2).trans
      (pow_le_pow_right₀ (by linarith only [hproj1, hAs]) hAsample)
  have hprojMass : r.Pproj ≤ r.Pmass :=
    (by nlinarith only [hproj1] : r.Pproj ≤ r.Pproj^2).trans hmass
  have hmProd : (K.m : ℝ) * (K.m + 2) ≤ r.Pproj := by
    calc
      _ ≤ P * (P + 2) := mul_le_mul hmP (by linarith only [hmP]) (by positivity) hP
      _ ≤ _ := by nlinarith only [hproj, hP, sq_nonneg P]
  have hmProdP : (K.m : ℝ) * (K.m + 2) * P ≤ r.Pmass := by
    calc
      _ ≤ r.Pproj * r.Pproj := mul_le_mul hmProd hPproj hP hproj0
      _ = r.Pproj^2 := (pow_two _).symm
      _ ≤ _ := hmass
  have hcover : 0 ≤ r.coverLog := by
    change 0 ≤ (r.Pproj + 3 + K.Acover)^K.Acover
    positivity
  have hq : 0 ≤ r.Q := by change 0 ≤ (P + K.Cperiod)^K.Cperiod; positivity
  have hvl : 0 ≤ r.Vlog := by
    change 0 ≤ P^2 * ((layerTailDegree K.m + 1 : ℕ) * P + 1)
    positivity
  have hnl : 0 ≤ r.Nlog := by
    change 0 ≤ (2 * K.m : ℕ) * (2 * P + 16) * (1 + 4 * (2 * P + 8))
    positivity
  have hdegP : 0 ≤ ((layerTailDegree K.m + 1 : ℕ) : ℝ) * P := by positivity
  have hprof : (0 : ℝ) ≤ comparisonProfileBound := Nat.cast_nonneg _
  have ha : r.baseAmbient = r.Pproj + r.coverLog + r.Vlog + r.Nlog + r.Q +
      (layerTailDegree K.m + 1 : ℕ) * P + 3 * P + comparisonProfileBound + 32 := rfl
  have hcoverBase : r.coverLog ≤ r.baseAmbient := by
    linarith only [ha, hproj0, hvl, hnl, hq, hdegP, hP, hprof]
  have hbase0 := hcover.trans hcoverBase
  have hbox0 : 0 ≤ r.Pbox := by change 0 ≤ 2 * P + 8; positivity
  have hsum : 0 ≤ r.sumlog := by
    change 0 ≤ r.Pbox + P + r.Vlog + r.Nlog + r.Q + P
    positivity
  have hideal : 0 ≤ r.idealQ := by
    change 0 ≤ 1 + P * r.sumlog + (P + comparisonProfileBound + (P + 1) * r.sumlog) + r.sumlog + 1
    positivity
  let A := 9 * (9 * (r.baseAmbient + r.idealQ) + 13) + 5
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hbaseA : r.baseAmbient ≤ A := by dsimp only [A]; linarith only [hbase0, hideal]
  have hambient : r.ambient = 2 * affineAmbientMassLog A + 7 * A + 1 := rfl
  have hmasslog := affineAmbientMassLog_nonneg hA0
  have hbaseAmbient : r.baseAmbient ≤ r.ambient := by
    linarith only [hambient, hmasslog, hbaseA, hA0]
  have hambient0 := hbase0.trans hbaseAmbient
  have hmass0 := hproj0.trans hprojMass
  have hm2 : 0 ≤ (K.m : ℝ) * (K.m + 2 : ℕ) := by positivity
  have hsample : r.Psample = r.Pmass + r.ambient + r.Pproj + 2 * P +
      K.m * (K.m + 2 : ℕ) + 8 := rfl
  have hmassSample : r.Pmass ≤ r.Psample := by
    linarith only [hsample, hambient0, hproj0, hP, hm2]
  have hambientSample : r.ambient ≤ r.Psample := by
    linarith only [hsample, hmass0, hproj0, hP, hm2]
  have hsample0 := hmass0.trans hmassSample
  have hside : r.Pside = r.Psample + r.Pproj + r.Pmass + 2 * P := rfl
  refine ⟨hproj1, hPproj, h2Pproj, hprodproj, hmass, hprojMass, hmProdP,
    hmProd.trans hprojMass, hmassSample, hcoverBase,
    hcoverBase.trans (hbaseAmbient.trans hambientSample), hsample0, ?_, ?_, ?_, ?_⟩
  all_goals linarith only [hside, hsample0, hproj0, hmass0, hP]

theorem preparedModularDetector_single_coefficient_count (h : ℕ) :
    Fintype.card (BoundedCoefficientExponent (Fin 1) h) ≤ h + 1 := by
  let code : BoundedCoefficientExponent (Fin 1) h → Fin (h + 1) := fun d =>
    ⟨d.val 0, Nat.lt_succ_of_le ((Finsupp.le_degree 0 d.val).trans d.property)⟩
  have hinj : Function.Injective code := by
    intro d e hde
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact congrArg Fin.val hde
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code hinj

theorem preparedModularDetector_single_jet_count (m : ℕ) :
    ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin 1) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤
      (m : ℝ) * (m + 2) := by
  push_cast
  calc
    _ ≤ ∑ _j : Fin m, ((m : ℝ) + 2) := by
      apply Finset.sum_le_sum
      intro j _
      have h := preparedModularDetector_single_coefficient_count (j.val + 1)
      have hbound : Fintype.card (BoundedCoefficientExponent (Fin 1) (j.val + 1)) ≤ m + 2 :=
        h.trans (by omega)
      exact_mod_cast hbound
    _ = _ := by simp; ring

theorem preparedModularDetector_single_ambient_count {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {P : ℝ}
    (hJ : ((∑ j, Fintype.card (J j) : ℕ) : ℝ) ≤ (m : ℝ) * P) :
    (Fintype.card (CoefficientAmbientIndex (Fin 1) J) : ℝ) ≤ (m : ℝ) * (m + 2) * P := by
  have hcard : (Fintype.card (CoefficientAmbientIndex (Fin 1) J) : ℝ) =
      ∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin 1) (j.val + 1)) : ℝ) *
        (Fintype.card (J j) : ℝ) := by
    simp only [CoefficientAmbientIndex, CoefficientSlot, Fintype.card_sigma, Fintype.sum_sigma,
      Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ _ : BoundedCoefficientExponent (Fin 1) (j.val + 1), (Fintype.card (J j) : ℝ)) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcard]
  calc
    _ ≤ ∑ j : Fin m, ((m : ℝ) + 2) * Fintype.card (J j) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have h := preparedModularDetector_single_coefficient_count (j.val + 1)
      have hbound : Fintype.card (BoundedCoefficientExponent (Fin 1) (j.val + 1)) ≤ m + 2 :=
        h.trans (by omega)
      exact_mod_cast hbound
    _ = ((m : ℝ) + 2) * ((∑ j, Fintype.card (J j) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ((m : ℝ) + 2) * ((m : ℝ) * P) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = _ := by ring

variable {m nX : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {T : Type*} [Fintype T] (stride : Fin nX → ℕ)

structure PreparedModularDetectorSamplingBounds
    (r : PreparedModularCanonicalDetectorResources ℝ) (P target Pphysical Qstride Pk : ℝ) : Prop where
  sample_nonneg : 0 ≤ r.Psample
  mass_nonneg : 0 ≤ r.Pmass
  projection_one : 1 ≤ r.Pproj
  primitive_projection : P ≤ r.Pproj
  gain_projection : P + 32 ≤ r.Pproj
  period_projection : ((m + 1 : ℕ) : ℝ) * Pk ≤ r.Pproj
  profile_projection : (probabilityProfileLipschitz : ℝ) ≤ Real.exp r.Pproj
  projection_mass : r.Pproj ≤ r.Pmass
  mass_sample : r.Pmass ≤ r.Psample
  cover_base : r.coverLog ≤ r.baseAmbient
  cover_sample : r.coverLog ≤ r.Psample
  ambient_sample : r.ambient ≤ r.Psample
  sample_side : r.Psample ≤ r.Pside
  projection_side : r.Pproj ≤ r.Pside
  mass_side : r.Pmass ≤ r.Pside
  primitive_side : P ≤ r.Pside
  physical_side : Pphysical ≤ r.Pside
  target_side : target ≤ r.Pside
  X_sample : (Fintype.card (Fin nX) : ℝ) ≤ r.Psample
  frame_sample : (Fintype.card (Option (Fin 1) × Fin nX) : ℝ) ≤ r.Psample
  ambient_dimension_sample : (Fintype.card (CoefficientAmbientIndex (Fin 1) J) : ℝ) ≤ r.Psample
  jet_sample : ((∑ j : Fin m,
    (Fintype.card (BoundedCoefficientExponent (Fin 1) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp r.Psample
  stride_scale_nonneg : 0 ≤ Real.exp Qstride
  stride_scale_sample : Real.exp Qstride ≤ Real.exp r.Psample
  stride_sample : ∀ i, (stride i : ℝ) ≤ Real.exp r.Psample
  tau_pos : 0 < Real.exp (-Pphysical)
  precision_pos : 0 < Real.exp (-target)
  tau_sample : 1 / Real.exp (-Pphysical) ≤ Real.exp r.Psample
  epsilon_sample : 1 / Real.exp (-target) ≤ Real.exp r.Psample
  eta_sample : (Real.exp (-target))⁻¹ ≤ Real.exp r.Psample
  X_mass : (Fintype.card (Fin nX) : ℝ) ≤ r.Pmass
  frame_mass : (Fintype.card (Option (Fin 1) × Fin nX) : ℝ) ≤ r.Pmass
  ambient_dimension_mass : (Fintype.card (CoefficientAmbientIndex (Fin 1) J) : ℝ) ≤ r.Pmass
  jet_mass : ((∑ j : Fin m,
    (Fintype.card (BoundedCoefficientExponent (Fin 1) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp r.Pmass
  stride_mass : ∀ i, (stride i : ℝ) ≤ Real.exp r.Pmass
  tau_mass : 1 / Real.exp (-Pphysical) ≤ Real.exp r.Pmass
  X_projection : (Fintype.card (Fin nX) : ℝ) ≤ r.Pproj
  variables_projection : (Fintype.card T : ℝ) ≤ r.Pproj
  frame_projection : (Fintype.card (Option T × Fin nX) : ℝ) ≤ r.Pproj
  stride_projection : ∀ i, (stride i : ℝ) ≤ Real.exp r.Pproj
  tau_projection : (Real.exp (-Pphysical))⁻¹ ≤ Real.exp r.Pproj

theorem preparedModularDetector_sampling_bounds
    (K : PreparedModularCanonicalDetectorResourceConstants) (hm : K.m = m)
    {P target Pphysical Qstride Pk : ℝ} (hP : 0 ≤ P) (hAsample : 2 ≤ K.Asample)
    (hmP : (m : ℝ) ≤ P) (hX : (nX : ℝ) ≤ P) (hT : (Fintype.card T : ℝ) ≤ 2 * P)
    (hJ : ((∑ j, Fintype.card (J j) : ℕ) : ℝ) ≤ (m : ℝ) * P)
    (htarget : target ≤ P) (hphysical : Pphysical ≤ P) (hQstride : Qstride ≤ P) (hPk : Pk ≤ P)
    (hstride : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ P) :
    PreparedModularDetectorSamplingBounds (J := J) (T := T) stride
      (preparedModularCanonicalDetectorResources K P) P target Pphysical Qstride Pk := by
  let r := preparedModularCanonicalDetectorResources K P
  have hmKP : (K.m : ℝ) ≤ P := by simpa only [hm] using hmP
  obtain ⟨hproj1, hPproj, h2Pproj, hframeProj, hprojSqMass, hprojMass,
    hambMass, hjetMass, hmassSample, hcoverBase, hcoverSample, hsample0,
    hsampleSide, hprojSide, hmassSide, h2PSide⟩ :=
      preparedModularDetector_sampling_scalar_bounds K hP hAsample hmKP
  have hPmass : P ≤ r.Pmass := hPproj.trans hprojMass
  have hPsample : P ≤ r.Psample := hPmass.trans hmassSample
  have hPSide : P ≤ r.Pside := hPproj.trans hprojSide
  have hmass0 : 0 ≤ r.Pmass := hP.trans hPmass
  have hproj0 : 0 ≤ r.Pproj := (by norm_num : (0 : ℝ) ≤ 1).trans hproj1
  have hprojEq : r.Pproj = 4 * (P + 8)^2 := rfl
  have hGainProj : P + 32 ≤ r.Pproj := by nlinarith only [hprojEq, hP, sq_nonneg P]
  have hPeriodProj : ((m + 1 : ℕ) : ℝ) * Pk ≤ r.Pproj := by
    calc
      _ ≤ ((m + 1 : ℕ) : ℝ) * P := mul_le_mul_of_nonneg_left hPk (Nat.cast_nonneg _)
      _ ≤ (P + 1) * P := mul_le_mul_of_nonneg_right (by push_cast; linarith) hP
      _ ≤ _ := by nlinarith only [hprojEq, hP, sq_nonneg P]
  have hAmbientSample : r.ambient ≤ r.Psample := by
    have hm2 : (0 : ℝ) ≤ K.m * (K.m + 2 : ℕ) := by positivity
    change r.ambient ≤ r.Pmass + r.ambient + r.Pproj + 2 * P + K.m * (K.m + 2 : ℕ) + 8
    linarith only [hmass0, hproj0, hP, hm2]
  have hFrame : (Fintype.card (Option (Fin 1) × Fin nX) : ℝ) ≤ r.Pmass := by
    have hcard : (Fintype.card (Option (Fin 1) × Fin nX) : ℝ) = 2 * (nX : ℝ) := by simp
    rw [hcard]
    exact (by linarith : 2 * (nX : ℝ) ≤ 2 * P).trans (h2Pproj.trans hprojMass)
  have hFrameProjection : (Fintype.card (Option T × Fin nX) : ℝ) ≤ r.Pproj := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    calc
      _ ≤ (2 * P + 1) * P := mul_le_mul (by linarith) hX
        (Nat.cast_nonneg _) (by linarith)
      _ ≤ _ := hframeProj
  have hAmb : (Fintype.card (CoefficientAmbientIndex (Fin 1) J) : ℝ) ≤ r.Pmass := by
    apply (preparedModularDetector_single_ambient_count hJ).trans
    simpa only [hm] using hambMass
  have hJet : ((∑ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (Fin 1) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ r.Pmass := by
    apply (preparedModularDetector_single_jet_count m).trans
    simpa only [hm] using hjetMass
  have hTau : (Real.exp (-Pphysical))⁻¹ = Real.exp Pphysical := by rw [Real.exp_neg, inv_inv]
  have hPrecision : (Real.exp (-target))⁻¹ = Real.exp target := by rw [Real.exp_neg, inv_inv]
  have hTauMass : (Real.exp (-Pphysical))⁻¹ ≤ Real.exp r.Pmass := by
    rw [hTau]
    exact Real.exp_le_exp.mpr (hphysical.trans hPmass)
  have hTauSample : (Real.exp (-Pphysical))⁻¹ ≤ Real.exp r.Psample :=
    hTauMass.trans (Real.exp_le_exp.mpr hmassSample)
  have hPrecisionSample : (Real.exp (-target))⁻¹ ≤ Real.exp r.Psample := by
    rw [hPrecision]
    exact Real.exp_le_exp.mpr (htarget.trans hPsample)
  have hStrideProj (i : Fin nX) : (stride i : ℝ) ≤ Real.exp r.Pproj :=
    (hstride i).trans (Real.exp_le_exp.mpr (hQstride.trans hPproj))
  have hStrideMass (i : Fin nX) : (stride i : ℝ) ≤ Real.exp r.Pmass :=
    (hStrideProj i).trans (Real.exp_le_exp.mpr hprojMass)
  exact {
    sample_nonneg := hsample0
    mass_nonneg := hmass0
    projection_one := hproj1
    primitive_projection := hPproj
    gain_projection := hGainProj
    period_projection := hPeriodProj
    profile_projection := hprofile.trans (hPproj.trans (by linarith [Real.add_one_le_exp r.Pproj]))
    projection_mass := hprojMass
    mass_sample := hmassSample
    cover_base := hcoverBase
    cover_sample := hcoverSample
    ambient_sample := hAmbientSample
    sample_side := hsampleSide
    projection_side := hprojSide
    mass_side := hmassSide
    primitive_side := hPSide
    physical_side := hphysical.trans hPSide
    target_side := htarget.trans hPSide
    X_sample := by simpa only [Fintype.card_fin] using hX.trans hPsample
    frame_sample := hFrame.trans hmassSample
    ambient_dimension_sample := hAmb.trans hmassSample
    jet_sample := (hJet.trans hmassSample).trans (by linarith [Real.add_one_le_exp r.Psample])
    stride_scale_nonneg := Real.exp_nonneg _
    stride_scale_sample := Real.exp_le_exp.mpr (hQstride.trans hPsample)
    stride_sample := fun i => (hStrideMass i).trans (Real.exp_le_exp.mpr hmassSample)
    tau_pos := Real.exp_pos _
    precision_pos := Real.exp_pos _
    tau_sample := by simpa only [one_div] using hTauSample
    epsilon_sample := by simpa only [one_div] using hPrecisionSample
    eta_sample := hPrecisionSample
    X_mass := by simpa only [Fintype.card_fin] using hX.trans hPmass
    frame_mass := hFrame
    ambient_dimension_mass := hAmb
    jet_mass := hJet.trans (by linarith [Real.add_one_le_exp r.Pmass])
    stride_mass := hStrideMass
    tau_mass := by simpa only [one_div] using hTauMass
    X_projection := by simpa only [Fintype.card_fin] using hX.trans hPproj
    variables_projection := hT.trans h2Pproj
    frame_projection := hFrameProjection
    stride_projection := hStrideProj
    tau_projection := by rw [hTau]; exact Real.exp_le_exp.mpr (hphysical.trans hPproj) }

end Erdos3.VectorPolynomial

end

end OAI
end

