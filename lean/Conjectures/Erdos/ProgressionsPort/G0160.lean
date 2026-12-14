import Conjectures.Erdos.ProgressionsPort.G0158

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCanonicalSourceExistence
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq fullGridCoverAxisDecidableEq

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "fullRows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

def AllocatedCanonicalGenuineData (p g Psp E e pNum Pbase Qraw pAccuracy pSampling O : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite Kgen : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) : Prop :=
  let Dgeom := allocatedComparisonDimension m p
  let cgeom := g
  let pc := p
  let gc := g
  let Pτ := Psp
  ∃ hgridPeriod : ∀ (q : AllocatedRefinedPeriodIndex m Psp)
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ))
      (a : {a // allocatedGridAxis (I := I) U b S.value a})
      (k : ((witnesses q r).expansion a).Term),
      0 < ((witnesses q r).expansion a).period k,
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m pAccuracy e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m pSampling w v)
    (allocatedSeparatedGeometryLog m Psp pAccuracy pSampling w v (E + 2))
  let Mk := scalarKernelCutoff (Fin dim) G M Dwin η
  let hMk := (scalarKernelCutoff_bounds (Fin dim) G hM hDwin hη).1
  ∀ (selection : Fin dim ↪ G) (_hqDim : dim ≤ m + 1)
    (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
    (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp) (hlarge : Mk ≤ S.value)
    (_hKgen : 2 ≤ Kgen)
    (_hSampling : PhysicalAmbientRowsKernelSampling.{uX,uJ,0} m dim Kgen
      (fun j => (rowSets j : Type)) fullRows),
  let Kernel := G → IntegerScalarCubeBox (Fin dim) S.value
  let Good := GoodScalarKernelTuple (L := S.value) selection (1 / (Mk : ℝ)) Mk
  let GoodKernel := {x : Kernel // Good x}
  ∃ (d : GoodKernel → ℕ) (hd : ∀ x, 0 < d x),
    let : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
    (∀ x, (d x : ℝ) ≤ Real.exp ((Pbase + A) ^ A)) ∧
  ∃ (modulus : GoodKernel → ℕ) (hmodulus : ∀ x, 0 < modulus x),
    let : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
    ∃ hmodulusSize : ∀ x, modulus x ≤ Mk ^ (m + 1),
    (∀ (x : GoodKernel) (root : G → ℤ), integerScalarLattice (Unit ⊕ Fin dim) (modulus x : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x.val) selection)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x.val) selection)) ∧
    (∀ (x : GoodKernel) j, integerScalarLattice (jets j) (modulus x : ℤ) ≤
      (scalarKernelIntegerJet x.val (j.val + 1) (jetRows j)).mulVecLin.range) ∧
    ∀ (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1 ↪ B a.val)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Kcov : Fin m → Type uQ} [∀ j, Fintype (Kcov j)]
    (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (_hCpAccuracy : ∀ j, (C j : ℝ) ≤ Real.exp pAccuracy)
    (_hVpAccuracy : ∀ j, (V j : ℝ) ≤ Real.exp pAccuracy)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hCgeom : ∀ j, Cinv j ≤ Real.exp g)
    (_hCovEarly : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp g)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μsmall : Measure (CoefficientTorus (K := Fin dim) U)) [μsmall.IsAddLeftInvariant] [IsProbabilityMeasure μsmall]
    {X : Type uX} [Fintype X] [DecidableEq X]
    (hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (q : X → ℕ) (hq : ∀ t, 0 < q t) (hqPsp : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let refined := fun x => residueRefinedPeriod (modulus x) q
    let index := fun x => allocatedRefinedPeriodIndex m hP hMkPsp
      (hmodulusSize x)
      hXPsp (hmodulus x) q hq hqPsp
    let : ∀ x, NeZero (refined x) := fun x => ⟨(residueRefinedPeriod_pos (hmodulus x) q hq).ne'⟩
    let W := allocatedPhysicalRootBudget B U b S (fun _ => 0)
    let hW := allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
    let indices := PrincipalTupleIndex B (layerSamplerDegree I n)
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((E + 2) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((E + 2) + 2)
    let mesh := fun x : GoodKernel =>
      allocatedProductCoarseMesh m X selection Mk (modulus x) Psp pAccuracy w v (E + 2)
    let τ := Real.exp (-Psp)
    let hτ := Real.exp_pos (-Psp)
    let Psamp : ℝ := (dim + 2 : ℕ) * Psp
    let sourceThreshold := (Pfinal + Ksite) ^ Ksite
    let genuineThreshold := (allocatedCutoffSamplingLog m dim Pbase
      (normalizedSiteCutoffBound : ℝ) 0 Psamp + Kgen) ^ Kgen
    let threshold := allocatedCanonicalCubeThreshold Psp sourceThreshold genuineThreshold
    ∀ (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp threshold ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp threshold ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
    (_hbaseBox : ∀ base ∈ bases, base ∈ trimmedIntegerBox N (spatialTrimMargin τ N)),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let idealLog := allocatedGenuineComparisonErrorLog m Psp Dgeom cgeom
      (coarseSpatialPartitionLog (allocatedProductCoarseInput m dim Psp pAccuracy w v (E + 2))) O E
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ∃ hnormalizer : |Z - 1| ≤ Real.exp (-Qraw) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2,
    ∃ t : GoodKernel → (X → ℤ) → Fin Mk,
      (∀ x base, kernelPeriodCandidate (m + 1) (t x base) ≤ Mk ^ (m + 1)) ∧
    ∃ F : GoodKernel → (X → ℤ) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
        AllocatedFiniteIdealData (Fin dim) I n,
      (∀ x base y₀, (F x base y₀).Bounds B U b S rowSets x.val y₀ (refined x) (d x)
        (kernelPeriodCandidate (m + 1) (t x base)) hb o bW hR δ (Real.exp (-idealLog))
        (allocatedFiniteIdealInputLog m Dgeom e idealLog) (layerKernelIndexBound m Mk)) ∧
      (∀ x base,
        let _ : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (refined x))
            (a : {a // allocatedGridAxis (I := I) U b S.value a})
            (k : ((witnesses (index x) r).expansion a).Term),
            NeZero (((witnesses (index x) r).expansion a).period k) :=
          fun r a k => ⟨(hgridPeriod (index x) r a k).ne'⟩
        AllocatedCoarseFamilyResources (Kcov := Kcov) (τ := τ)
          B U b S X (modulus x) q (wholeReference x) (witnesses (index x))
          (d x) x.val hMk selection x.property N (kernelPeriodCandidate (m + 1) (t x base))
          (F x base) base (allocatedFiniteIdealInputLog m Dgeom e idealLog)
          Psp pAccuracy w v (E + 2) Dgeom O pc gc Pτ Z) ∧
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ site z, ‖test site z‖ ≤ 1) →
    let genuine := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        if hr : 0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (refined x) y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S (refined x) := ⟨r, hr⟩
          let _ : ∀ (a : {a // allocatedGridAxis (I := I) U b S.value a})
              (k : ((witnesses (index x) rr).expansion a).Term),
              NeZero (((witnesses (index x) rr).expansion a).period k) :=
            fun a k => ⟨(hgridPeriod (index x) rr a k).ne'⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
            ((integerBoxCubeCount N dim : ℂ) *
              𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
                allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X (modulus x) q
                  (wholeReference x) (witnesses (index x)) hb o bW (d x) x.val hMk selection x.property N hW
                  ⟨mesh x, (allocatedProductCoarseMesh_pos m X selection Mk (modulus x)
                    Psp pAccuracy w v (E + 2)).le⟩ base cells poly hmem rr a
                  (kernelPeriodCandidate (m + 1) (t x base))
                  (F x base ((witnesses (index x) rr).representative)).coefficient
                  (F x base ((witnesses (index x) rr).representative)).factor test
                  ((physicalCubeParametersEquiv X dim).symm cube.val))
        else 0) / (Z : ℂ)
    (∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
      (hDwindow : ∀ g, S.value ≤ Dwin * window g)
      (shift : G → ℤ) (moduli : G → Option (Fin dim) → ℕ)
      (residues : ∀ g i, ZMod (moduli g i))
      (hmoduli : ∀ g i, 0 < moduli g i) (hmoduliM : ∀ g i, moduli g i ≤ M),
    let kernelLaw := FiniteProbabilityWeights.pi (fun g =>
      affineScalarCubeWindowWeights (Fin dim) S.value (window g) M Dwin (shift g) S.positive
        (hwindow g) (hDwindow g) (moduli g) (residues g) (hmoduli g) (hmoduliM g)
        (scalarKernelCutoff_window_size (Fin dim) G hM hDwin hη hlarge (hDwindow g)))
    ‖kernelLaw.complexMean (fun x => 𝔼 base ∈ bases,
        allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem) -
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => genuine ⟨x, hx⟩ base)‖ ≤ 2 * Real.exp (-E) + η) ∧
    ‖(allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
        q cells hmass bases _hbases hnormalizer.2.2.1).complexMean (fun z =>
          𝔼 cube : SupportedCube dim (integerBox
            (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) :
              Set (LayerSamplerVariables G I n B → ℤ)),
            physicalCubeSiteTest test
              (physicalCubeRootDifferences cube.val.2 cube.val.1 z.1.val z.2.val)) -
      (FiniteProbabilityWeights.pi (fun _ : G =>
        integerScalarCubeWeights (Fin dim) S.value S.positive)).goodPartBaseMean
          bases Good (fun x hx base => genuine ⟨x, hx⟩ base)‖ ≤ 2 * Real.exp (-E) + η

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq fullGridCoverAxisDecidableEq

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "fullRows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

theorem allocatedCanonicalGenuineData_of_resources
    {p g Psp E e pNum Pbase Qraw pAccuracy pSampling O : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hP : 0 ≤ Psp) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hpAccuracy : 0 ≤ pAccuracy) (hO : 0 ≤ O)
    (hDsp : allocatedComparisonDimension m p ≤ Psp)
    (hmP : ((m + 2 : ℕ) : ℝ) ≤ Psp) (hPNum : Psp ≤ pNum)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ 2 * p)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m p g) (hσ1 : ∀ j, σ j ≤ 1)
    (hNumerics : ∀ (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      (C V : Fin m → ℝ≥0), (∀ j, (C j : ℝ) ≤ Real.exp pNum) →
      (∀ j, (V j : ℝ) ≤ Real.exp pNum) → AllocatedSourceNumerics B U b S C V Pbase)
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδe : (δ : ℝ)⁻¹ ≤ Real.exp e)
    {A Kraw Ksite Kgen : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η)
    (hData : AllocatedOriginalGenuineResourcesData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling
      (allocatedComparisonDimension m p) g O p g Psp hP δ A Kraw Ksite Kgen
      witnesses M Dwin hM hDwin η hη) :
    AllocatedCanonicalGenuineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S p g Psp E e pNum Pbase Qraw pAccuracy pSampling O hP δ
      A Kraw Ksite Kgen witnesses M Dwin hM hDwin η hη := by
  unfold AllocatedCanonicalGenuineData
  intro Dgeom cgeom pc gc Pτ
  obtain ⟨hgridPeriod, hData⟩ := hData
  refine ⟨hgridPeriod, ?_⟩
  intro w v Pfinal Mk hMk selection hqDim hcard _ hMkPsp hlarge hKgen hSampling
    Kernel Good GoodKernel
  have hpD := (allocatedComparisonDimension_bounds m hp).2.2.1
  have hG : (Fintype.card G : ℝ) ≤ Psp :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans
      (hvars.trans (hpD.trans hDsp))
  have hdimP : ((dim + 1 : ℕ) : ℝ) ≤ Psp :=
    (Nat.cast_le.mpr (show dim + 1 ≤ m + 2 by omega)).trans hmP
  have hDexp : Dgeom ≤ Real.exp Psp :=
    hDsp.trans (by linarith [Real.add_one_le_exp Psp])
  have hP1 : 1 ≤ Psp :=
    (show (1 : ℝ) ≤ (m + 2 : ℕ) by exact_mod_cast (show 1 ≤ m + 2 by omega)).trans hmP
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hData⟩ :=
    hData selection hqDim hcard hMkPsp hlarge hG hdimP hDexp hpAccuracy he hE hg hO
      hp hg hP hδ hδ1 hδe hKgen hSampling
  let _ : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let _ : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hCgeom hCovEarly μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp
    refined index _ W hW indices ξ hξ mesh τ hτ Psamp sourceThreshold genuineThreshold threshold
    N hN hsize poly hpoly hmem rank hrank hRank cells hcells bases hbases hbaseBox
  obtain ⟨hgeom, hvarsD, hID, hnD, hKcov, hradius⟩ :=
    allocatedCanonicalSourceGeometry B U b hb bW hp hg hqDim hvars hI hn hJ
  have hsmall : ∀ j, R j ≤ allocatedProductChartRadius m Dgeom g := by
    intro j
    rw [hRadius j]
    exact hradius
  have htrim := allocatedCanonicalTrim_bounds hP1
  have hτP : 1 / τ ≤ Real.exp pNum := htrim.2.2.trans_le (Real.exp_le_exp.mpr hPNum)
  have hsamp := allocatedCanonicalSampling_bounds dim X hP hXPsp
  have hsizeParts (z : X) := allocatedCanonicalCubeThreshold_bounds Psp sourceThreshold genuineThreshold (hsize z)
  have hRankParts := allocatedCanonicalCubeThreshold_bounds Psp sourceThreshold genuineThreshold hRank
  have hresult := hData block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy Cinv hCinv hchart
    hgeom hvarsD hID hnD hKcov hCgeom hsmall hRadius hCovEarly hσ1
    μ ν μsmall hXPsp q hq hqPsp hτ hτP htrim.2.2.le htrim.2.1
    (hNumerics o C V hCp hVp) hsamp.1 hsamp.2.1 hsamp.2.2 N hN
    (fun z => (hsizeParts z).1) (fun z => (hsizeParts z).2.2) (fun z => (hsizeParts z).2.1)
    poly hpoly hmem hrank hRankParts.1 hRankParts.2.1 cells hcells bases hbases hbaseBox
  obtain ⟨hmass, hnormalizer, t, ht, F, hF, hresources, hcompare⟩ := hresult
  refine ⟨hmass, hnormalizer, t, ht, F, hF, hresources, ?_⟩
  intro test htest
  refine ⟨hcompare test htest, ?_⟩
  have hDfull : S.value ≤ Dwin * S.value :=
    Nat.le_mul_of_pos_left S.value hDwin
  have hfull := hcompare test htest (fun _ => S.value) (fun _ => le_rfl)
    (fun _ => hDfull) (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ => Nat.zero_lt_one) (fun _ _ => hM)
  simp only [affineScalarCubeWindowWeights_full_one] at hfull
  rw [allocatedOriginalPathLaw_cube_source]
  exact hfull

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {σ : Fin m → ℝ} (hσ : ∀ j, 0 < σ j)
variable {p g cLate P e E : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g)

local notation "R" => (fun _ : Fin m => allocatedCommonProductRadius m p g)
local notation "hR" => (fun _ : Fin m => And.left (And.right (allocatedCommonProductRadius_bounds m hp hg)))
local notation "cEarly" => g + allocatedCommonProductRadiusLog m p g

local notation "Eraw" => (E + 2) + 4

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "accuracy" => allocatedOriginalCoverAccuracy P (E + 2)
local notation "pAccuracy" => allocatedCommonRefinedSourceLog m p cEarly P e 0 accuracy
local notation "pSampling" => allocatedCommonRefinedSourceLog m p cLate P e Eraw accuracy
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p cLate P e Eraw
local notation "maskLog" => allocatedSiteKernelMaskLog m P
local notation "profileLog" => allocatedIdealProfileLog m pAccuracy e
local notation "resourceLog" => allocatedFullGridPrimitiveResourceLog m pAccuracy maskLog profileLog accuracy
local notation "tolerance" => allocatedSitePrimitiveTolerance m pAccuracy maskLog profileLog accuracy

local notation "D" => allocatedComparisonDimension m p
local notation "pNum" => allocatedCommonScaleNumeric m p cLate P Eraw
local notation "error" => allocatedReferenceIdealError m D P Eraw
local notation "lengthLog" => allocatedIdealScaleLog m D pNum e maskLog error
local notation "gainLog" => allocatedProfileGainLog m D P maskLog
local notation "Pbase" => allocatedIdealSourceBudget m D pNum e maskLog error
local notation "lateLog" => allocatedSpatialLateLog (G := G) B Pbase Pbase
local notation "rawFourier" => allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

include hp hg hσ in
theorem exists_canonical_common_genuine_source
    (hcLate : 0 ≤ cLate) (hEarlyLate : cEarly ≤ cLate)
    (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1) (hmP : ((m + 2 : ℕ) : ℝ) ≤ P)
    (hDP : allocatedComparisonDimension m p ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ 2 * p)
    (hσ1 : ∀ j, σ j ≤ 1) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp cLate)
    (hBlocks : ∀ (j : Fin m) (i : Fin (n j)), max
      (positiveModerateSpectrumBlockCount j.val (rowSets j).card
        ((layerTailDegree m + 2) * (rowSets j).card))
      (uniformSpectrumBlockCount j.val (rowSets j).card ((j.val + 1) * (rowSets j).card)) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδe : (δ : ℝ)⁻¹ ≤ Real.exp e)
    {A T Kproj Kideal Ksite Knorm : ℕ} (hT : 1 ≤ T) (hKsite : 2 ≤ Ksite)
    (hKnorm : 1 ≤ Knorm)
    (hnorm : AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm)
    (hSampling : AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim Ksite rowTypes rows)
    (hraw : AllocatedOriginalResidueWeightedMeshAtScale.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B U b hR hσ D P (E + 2) e pNum δ A T Kproj Kideal) :
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r a, ((witnesses q r).expansion a).Bounds
        (Real.exp resourceLog) (Real.exp resourceLog) (Real.exp resourceLog)
        ⟨Real.exp resourceLog, Real.exp_nonneg _⟩
        (Real.exp (allocatedInactiveSupportLog (allocatedComparisonDimension m pAccuracy)))) ∧
      (∀ q r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) tolerance) ∧
      ∀ (Kgen : ℕ) (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η),
        AllocatedCanonicalGenuineData.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S p g P E e pNum Pbase
          (allocatedSourceSamplingBudget m dim A Pbase (E + 2) lateLog rawFourier)
          pAccuracy pSampling resourceLog hP δ A
          (max T (max Kproj Kideal)) (max Ksite Knorm) Kgen witnesses
          M Dwin hM hDwin η hη := by
  have hRadius := allocatedCommonProductRadius_bounds m hp hg
  have hcEarly : 0 ≤ cEarly := add_nonneg hg hRadius.1
  have hRi : ∀ j : Fin m, (R j)⁻¹ ≤ Real.exp cEarly := by
    intro j
    rw [hRadius.2.2.2.1]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_left hg)
  have hpP : p ≤ P := (allocatedComparisonDimension_bounds m hp).2.2.1.trans hDP
  have hEraw : 0 ≤ Eraw := by linarith only [hE]
  have haccuracy : 0 ≤ accuracy := by
    have hs := coefficientErrorSpatialLog_nonneg hP
    unfold allocatedOriginalCoverAccuracy
    linarith
  have hpAccuracy : 0 ≤ pAccuracy :=
    (allocatedCommonRefinedSourceLog_bounds m hp hcEarly hP he (le_refl (0 : ℝ)) haccuracy).1
  have hw : 0 ≤ maskLog := allocatedSiteKernelMaskLog_nonneg m hP
  have hv : 0 ≤ profileLog := allocatedIdealProfileLog_nonneg m hpAccuracy he
  have hresource : 0 ≤ resourceLog := allocatedFullGridPrimitiveResourceLog_nonneg m hpAccuracy hw hv haccuracy
  have hdimensions : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D :=
    allocatedComparisonDimensions_of_primitive B rows
      (by simpa only [Fintype.card_fin] using hdimSmall)
      (fun _ => Subtype.val_injective) hp hvars hI hn
  obtain ⟨hNum, _, hcNum, hPNum, _⟩ := allocatedCommonScaleNumeric_bounds m hp hcLate hP hEraw
  have herror : 0 ≤ error := allocatedReferenceIdealError_nonneg m hdimensions.nonneg hP hEraw
  have hnum : ∀ (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      (C V : Fin m → ℝ≥0), (∀ j, (C j : ℝ) ≤ Real.exp pNum) →
      (∀ j, (V j : ℝ) ≤ Real.exp pNum) → AllocatedSourceNumerics B U b S C V Pbase := by
    intro o C V hCp hVp
    exact allocatedIdealSource_numerics B U b o hdimensions hNum he hw herror hR hσ
      (fun j => ((hRi j).trans (Real.exp_le_exp.mpr hEarlyLate)).trans (Real.exp_le_exp.mpr hcNum))
      (fun j => (hσi j).trans (Real.exp_le_exp.mpr hcNum)) C V hCp hVp
  obtain ⟨witnesses, hBounds, hWitnesses, hData⟩ :=
    exists_original_common_genuine_resource_source B U b hR hσ hp hcEarly hcLate hEarlyLate hP he hE
      hdimSmall hmP hpP hvars hI hn hJ (fun _ => hRadius.2.2.1) hσ1 hRi hσi hBlocks
      hδ hδ1 hδe hT hKsite hKnorm hnorm hSampling hraw
  refine ⟨witnesses, hBounds, hWitnesses, ?_⟩
  intro Kgen M Dwin hM hDwin η hη
  exact allocatedCanonicalGenuineData_of_resources B U b hR hσ S hp hg hP he hE hpAccuracy hresource
    hDP hmP hPNum hvars hI hn hJ (fun _ => rfl) hσ1 hnum hδ hδ1 hδe
    witnesses M Dwin hM hDwin η hη (hData D g p g P Kgen M Dwin hM hDwin η hη)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uJ uQ uX

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

def AllocatedUniversalCanonicalSourceAt (p P E e t : ℝ) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (δ : ℝ≥0) (A T Kproj Kideal Ksite Knorm Kgen : ℕ) : Prop :=
  ∀ {g : ℝ} (hg : 0 ≤ g),
    let hR := fun _ : Fin m => And.left (And.right (allocatedCommonProductRadius_bounds m hp hg))
    let cEarly := g + allocatedCommonProductRadiusLog m p g
    ∀ {cLate : ℝ} (_hcLate : 0 ≤ cLate), cEarly ≤ cLate →
    ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      {σ : Fin m → ℝ} (hσ : ∀ j, 0 < σ j),
      (∀ j, σ j ≤ t) → (∀ j, (σ j)⁻¹ ≤ Real.exp cLate) →
      (∀ j, (Fintype.card (J j) : ℝ) ≤ 2 * p) →
    let Eraw := (E + 2) + 4
    let accuracy := allocatedOriginalCoverAccuracy P (E + 2)
    let D := allocatedComparisonDimension m p
    let pNum := allocatedCommonScaleNumeric m p cLate P Eraw
    let S := allocatedCommonScale (G := G) B U b hR hσ p cLate P e Eraw
    let pAccuracy := allocatedCommonRefinedSourceLog m p cEarly P e 0 accuracy
    let pSampling := allocatedCommonRefinedSourceLog m p cLate P e Eraw accuracy
    let w := allocatedSiteKernelMaskLog m P
    let v := allocatedIdealProfileLog m pAccuracy e
    let O := allocatedFullGridPrimitiveResourceLog m pAccuracy w v accuracy
    let tolerance := allocatedSitePrimitiveTolerance m pAccuracy w v accuracy
    let error := allocatedReferenceIdealError m D P Eraw
    let lengthLog := allocatedIdealScaleLog m D pNum e w error
    let gainLog := allocatedProfileGainLog m D P w
    let Pbase := allocatedIdealSourceBudget m D pNum e w error
    let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
    let rawFourier := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r a, ((witnesses q r).expansion a).Bounds
        (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩
        (Real.exp (allocatedInactiveSupportLog (allocatedComparisonDimension m pAccuracy)))) ∧
      (∀ q r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) tolerance) ∧
      ∀ (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η),
        AllocatedCanonicalGenuineData.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S p g P E e pNum Pbase
          (allocatedSourceSamplingBudget m dim A Pbase (E + 2) lateLog rawFourier)
          pAccuracy pSampling O hP δ A (max T (max Kproj Kideal)) (max Ksite Knorm) Kgen
          witnesses M Dwin hM hDwin η hη

theorem allocatedUniversalCanonicalSourceAt_of_mesh
    {p P E e t : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hE : 0 ≤ E) (he : 0 ≤ e) (ht1 : t ≤ 1)
    (hdim : dim ≤ m + 1) (hmP : ((m + 2 : ℕ) : ℝ) ≤ P)
    (hDP : allocatedComparisonDimension m p ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hBlocks : ∀ (j : Fin m) (i : Fin (n j)), max
      (positiveModerateSpectrumBlockCount j.val (rowSets j).card
        ((layerTailDegree m + 2) * (rowSets j).card))
      (uniformSpectrumBlockCount j.val (rowSets j).card ((j.val + 1) * (rowSets j).card)) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδe : (δ : ℝ)⁻¹ ≤ Real.exp e)
    {A T Kproj Kideal Ksite Knorm Kgen : ℕ}
    (hT : 1 ≤ T) (hKsite : 2 ≤ Ksite) (hKnorm : 1 ≤ Knorm)
    (hnorm : AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm)
    (hSampling : AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim Ksite rowTypes rows)
    (hraw : AllocatedCommonResidueWeightedOriginalMeshAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P (E + 2) e t δ A T Kproj Kideal) :
    AllocatedUniversalCanonicalSourceAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hp hP δ A T Kproj Kideal Ksite Knorm Kgen := by
  intro g hg hR cEarly cLate hcLate hEarlyLate J _ U b σ hσ hσt hσi hJ
    Eraw accuracy D pNum S pAccuracy pSampling w v O tolerance error lengthLog gainLog Pbase lateLog rawFourier
  have hradius := allocatedCommonProductRadius_bounds m hp hg
  have hRi : ∀ j : Fin m, (allocatedCommonProductRadius m p g)⁻¹ ≤ Real.exp cLate := by
    intro j
    rw [hradius.2.2.2.1]
    exact Real.exp_le_exp.mpr ((le_add_of_nonneg_left hg).trans hEarlyLate)
  obtain ⟨witnesses, hBounds, hWitnesses, hData⟩ :=
    exists_canonical_common_genuine_source B U b hσ hp hg hcLate hEarlyLate hP he hE
      hdim hmP hDP hvars hI hn hJ (fun j => (hσt j).trans ht1) hσi hBlocks
      hδ hδ1 hδe hT hKsite hKnorm hnorm hSampling
      (hraw hcLate U b hR hσ hσt (fun _ => hradius.2.2.1) hRi hσi)
  refine ⟨witnesses, hBounds, hWitnesses, ?_⟩
  intro M Dwin hM hDwin η hη
  exact hData Kgen M Dwin hM hDwin η hη

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "hLayer" => layerSamplerDegree I n
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

def AllocatedFlexibleCanonicalSourceAt (p P E : ℝ) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (A T : ℝ≥0) (Ksite Knorm Kgen Kideal A₀ T₀ Kproj : ℕ) : Prop :=
  let D := allocatedComparisonDimension m p
  let target := profileReferenceErrorLog P ((E + 2) + 4)
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * P
  let gainLog := allocatedProfileGainLog m D P w
  let ε := physicalIdealErrorShare target gainLog
  let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) hLayer A T target gainLog
  let eTail := physicalIdealTailLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) G (G × Option (Fin dim)) hLayer A T m target gainLog
  0 ≤ e ∧ 0 ≤ eTail ∧
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
        ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧ t⁻¹ ≤ Real.exp eTail ∧
        ∀ (e' t' : ℝ), e ≤ e' → t' ≤ t →
          AllocatedUniversalCanonicalSourceAt.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B p P E e' t' hp hP δ A₀ T₀ Kproj Kideal Ksite Knorm Kgen

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "hLayer" => layerSamplerDegree I n
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

def AllocatedInitializedCanonicalSourceAt (p P E : ℝ) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (A T : ℝ≥0) (Ksite Knorm Kgen Kideal A₀ T₀ Kproj : ℕ) : Prop :=
  let D := allocatedComparisonDimension m p
  let target := profileReferenceErrorLog P ((E + 2) + 4)
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * P
  let gainLog := allocatedProfileGainLog m D P w
  let ε := physicalIdealErrorShare target gainLog
  let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) hLayer A T target gainLog
  let eTail := physicalIdealTailLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) G (G × Option (Fin dim)) hLayer A T m target gainLog
  0 ≤ e ∧ 0 ≤ eTail ∧
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
        ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧ t⁻¹ ≤ Real.exp eTail ∧
          AllocatedUniversalCanonicalSourceAt.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B p P E e t hp hP δ A₀ T₀ Kproj Kideal Ksite Knorm Kgen

def AllocatedInitializedCanonicalSource (p P E : ℝ) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (A T : ℝ≥0) (Ksite Knorm Kgen : ℕ) : Prop :=
  let D := allocatedComparisonDimension m p
  let target := profileReferenceErrorLog P ((E + 2) + 4)
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * P
  let gainLog := allocatedProfileGainLog m D P w
  let ε := physicalIdealErrorShare target gainLog
  let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) hLayer A T target gainLog
  let eTail := physicalIdealTailLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) G (G × Option (Fin dim)) hLayer A T m target gainLog
  0 ≤ e ∧ 0 ≤ eTail ∧ ∃ Kideal : ℕ, 2 ≤ Kideal ∧
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
        ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧ t⁻¹ ≤ Real.exp eTail ∧
        ∃ A₀ T₀ Kproj : ℕ, 2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧
          AllocatedUniversalCanonicalSourceAt.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B p P E e t hp hP δ A₀ T₀ Kproj Kideal Ksite Knorm Kgen

theorem AllocatedInitializedCanonicalSourceAt.to_source
    {p P E : ℝ} {hp : 0 ≤ p} {hP : 0 ≤ P} {A T : ℝ≥0}
    {Ksite Knorm Kgen Kideal A₀ T₀ Kproj : ℕ}
    (hKideal : 2 ≤ Kideal) (hA₀ : 2 ≤ A₀) (hT₀ : 2 ≤ T₀) (hKproj : 2 ≤ Kproj)
    (h : AllocatedInitializedCanonicalSourceAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E hp hP A T Ksite Knorm Kgen Kideal A₀ T₀ Kproj) :
    AllocatedInitializedCanonicalSource.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E hp hP A T Ksite Knorm Kgen := by
  unfold AllocatedInitializedCanonicalSource
  intro D target w gainLog ε e eTail
  obtain ⟨he, heTail, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hti, hsource⟩ := h
  exact ⟨he, heTail, Kideal, hKideal, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hti,
    A₀, T₀, Kproj, hA₀, hT₀, hKproj, hsource⟩

theorem allocatedInitializedCanonicalSource_of_cutoff
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {p P E : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hdim : dim ≤ m + 1) (hmP : ((m + 2 : ℕ) : ℝ) ≤ P)
    (hDP : allocatedComparisonDimension m p ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hBlocks : ∀ (j : Fin m) (i : Fin (n j)), max
      (positiveModerateSpectrumBlockCount j.val (rowSets j).card
        ((layerTailDegree m + 2) * (rowSets j).card))
      (uniformSpectrumBlockCount j.val (rowSets j).card ((j.val + 1) * (rowSets j).card)) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    {Ksite Knorm Kgen : ℕ} (hKsite : 2 ≤ Ksite) (hKnorm : 1 ≤ Knorm)
    (hnorm : AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm)
    (hSampling : AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim Ksite rowTypes rows) :
    AllocatedInitializedCanonicalSource.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E hp hP A T Ksite Knorm Kgen := by
  unfold AllocatedInitializedCanonicalSource
  intro D target w gainLog ε e eTail
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hP
    dsimp only [target, profileReferenceErrorLog]
    linarith
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hP
  have hgain : 0 ≤ gainLog :=
    allocatedProfileGainLog_nonneg m (allocatedComparisonDimension_bounds m hp).1 hP hw
  have he : 0 ≤ e := physicalIdealSmoothingLog_nonneg hLayer A T htarget hgain
  have heTail : 0 ≤ eTail :=
    physicalIdealTailLog_nonneg G (G × Option (Fin dim)) hLayer A T m htarget hgain
  have hpP : p ≤ P := (allocatedComparisonDimension_bounds m hp).2.2.1.trans hDP
  obtain ⟨Kideal, hKideal, δ, hδ, hδ1, hδeq, hδe, ht, ht1, A₀, T₀, Kproj, hA₀, hT₀, hKproj, hraw⟩ :=
    exists_allocated_common_residue_weighted_original_mesh.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B ψ hψ hrange hzero hone A T hLip hTransition
      hp hP (show 0 ≤ E + 2 by linarith) hdim hmP hpP hvars hI hn
  refine ⟨he, heTail, Kideal, hKideal, δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_,
    A₀, T₀, Kproj, hA₀, hT₀, hKproj, ?_⟩
  · let _ : ∀ a : LayerSamplerAxis I n, Nonempty (jets a.1) :=
      fun _ => ⟨⟨∅, by simp⟩⟩
    exact physicalIdeal_tail_inverse_le_exp G (G × Option (Fin dim))
      hLayer (fun _ => Nat.succ_pos _) A T m htarget hgain
  · exact allocatedUniversalCanonicalSourceAt_of_mesh B hp hP hE he ht1 hdim hmP hDP
      hvars hI hn hBlocks hδ hδ1 hδe (by omega) hKsite hKnorm hnorm hSampling hraw

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

theorem exists_uniform_flexible_canonical_sources :
    ∃ A T : ℝ≥0, 1 ≤ A ∧ 1 ≤ T ∧ ∀ m dim : ℕ,
      let rowSets := fun j : Fin m => boundedBooleanJetRows (Fin dim) (j.val + 1)
      ∃ Ksite Knorm Kgen Kideal A₀ T₀ Kproj : ℕ,
        2 ≤ Ksite ∧ 2 ≤ Knorm ∧ 2 ≤ Kgen ∧
        2 ≤ Kideal ∧ 2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧
        PhysicalAmbientRowsKernelSampling.{uX,uJ,0} m dim Kgen
          (fun j => (rowSets j : Type)) (fun _ => Subtype.val) ∧
        ∀ {G : Type uG} [Fintype G] [DecidableEq G]
          {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
          (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
          {p P E : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P), 0 ≤ E →
          dim ≤ m + 1 → ((m + 2 : ℕ) : ℝ) ≤ P → allocatedComparisonDimension m p ≤ P →
          (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
          (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
          (∀ (j : Fin m) (i : Fin (n j)), max
            (positiveModerateSpectrumBlockCount j.val (rowSets j).card
              ((layerTailDegree m + 2) * (rowSets j).card))
            (uniformSpectrumBlockCount j.val (rowSets j).card ((j.val + 1) * (rowSets j).card)) ≤
            Fintype.card (B ⟨j, Sum.inr i⟩)) →
          AllocatedFlexibleCanonicalSourceAt.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B p P E hp hP A T Ksite Knorm Kgen Kideal A₀ T₀ Kproj := by
  obtain ⟨A, hA, ψ, hψ, hrange, hzero, hone, hLip⟩ := exists_smooth_sublevel_cutoff
  obtain ⟨T, hT, hTransition⟩ := exists_smoothTransition_lipschitz
  refine ⟨A, T, hA, hT, ?_⟩
  intro m dim rowSets
  obtain ⟨Ksite, hKsite, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  obtain ⟨Knorm, hKnorm, hnorm⟩ :=
    exists_allocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m
  obtain ⟨Kgen, hKgen, hGen⟩ :=
    exists_physical_ambient_rows_kernel_sampling.{uX,uJ,0} m dim
  obtain ⟨Kideal, A₀, T₀, Kproj, hKideal, hA₀, hT₀, hKproj, hsource⟩ :=
    exists_uniform_allocated_flexible_original_mesh.{uG,uI,uB,uJ,uQ,uX} m dim
  refine ⟨Ksite, Knorm, Kgen, Kideal, A₀, T₀, Kproj,
    hKsite, hKnorm, hKgen, hKideal, hA₀, hT₀, hKproj,
    hGen (fun j => fullBooleanRowSetFintype dim (j.val + 1)), ?_⟩
  intro G _ _ I _ n B _ p P E hp hP hE hdim hmP hDP hvars hI hn hBlocks
  unfold AllocatedFlexibleCanonicalSourceAt
  intro D target w gainLog ε e eTail
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hP
    dsimp only [target, profileReferenceErrorLog]
    linarith
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hP
  have hgain : 0 ≤ gainLog :=
    allocatedProfileGainLog_nonneg m (allocatedComparisonDimension_bounds m hp).1 hP hw
  have he : 0 ≤ e := physicalIdealSmoothingLog_nonneg (layerSamplerDegree I n) A T htarget hgain
  have heTail : 0 ≤ eTail :=
    physicalIdealTailLog_nonneg G (G × Option (Fin dim)) (layerSamplerDegree I n) A T m htarget hgain
  have hpP : p ≤ P := (allocatedComparisonDimension_bounds m hp).2.2.1.trans hDP
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hraw⟩ :=
    hsource B ψ hψ hrange hzero hone A T hLip hTransition
      hp hP (show 0 ≤ E + 2 by linarith) hdim hmP hpP hvars hI hn
  refine ⟨he, heTail, δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_, ?_⟩
  · let _ : ∀ a : LayerSamplerAxis I n,
        Nonempty (BoundedBooleanJet (Fin dim) (a.1.val + 1)) :=
      fun _ => ⟨⟨∅, by simp⟩⟩
    exact physicalIdeal_tail_inverse_le_exp G (G × Option (Fin dim))
      (layerSamplerDegree I n) (fun _ => Nat.succ_pos _) A T m htarget hgain
  · intro e' t' hee htt
    exact allocatedUniversalCanonicalSourceAt_of_mesh B hp hP hE (he.trans hee)
      (htt.trans ht1) hdim hmP hDP hvars hI hn hBlocks hδ hδ1
      (hδe.trans (Real.exp_le_exp.mpr hee)) (by omega) hKsite (by omega) hnorm
      (hSampling (fun j => fullBooleanRowSetFintype dim (j.val + 1))) (hraw e' t' hee htt)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

theorem exists_uniform_initialized_canonical_sources :
    ∃ A T : ℝ≥0, 1 ≤ A ∧ 1 ≤ T ∧ ∀ m dim : ℕ,
      let rowSets := fun j : Fin m => boundedBooleanJetRows (Fin dim) (j.val + 1)
      ∃ Ksite Knorm Kgen Kideal A₀ T₀ Kproj : ℕ,
        2 ≤ Ksite ∧ 2 ≤ Knorm ∧ 2 ≤ Kgen ∧
        2 ≤ Kideal ∧ 2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧
        PhysicalAmbientRowsKernelSampling.{uX,uJ,0} m dim Kgen
          (fun j => (rowSets j : Type)) (fun _ => Subtype.val) ∧
        ∀ {G : Type uG} [Fintype G] [DecidableEq G]
          {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
          (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
          {p P E : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P), 0 ≤ E →
          dim ≤ m + 1 → ((m + 2 : ℕ) : ℝ) ≤ P → allocatedComparisonDimension m p ≤ P →
          (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
          (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
          (∀ (j : Fin m) (i : Fin (n j)), max
            (positiveModerateSpectrumBlockCount j.val (rowSets j).card
              ((layerTailDegree m + 2) * (rowSets j).card))
            (uniformSpectrumBlockCount j.val (rowSets j).card ((j.val + 1) * (rowSets j).card)) ≤
            Fintype.card (B ⟨j, Sum.inr i⟩)) →
          AllocatedInitializedCanonicalSourceAt.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B p P E hp hP A T Ksite Knorm Kgen Kideal A₀ T₀ Kproj := by
  obtain ⟨A, hA, ψ, hψ, hrange, hzero, hone, hLip⟩ := exists_smooth_sublevel_cutoff
  obtain ⟨T, hT, hTransition⟩ := exists_smoothTransition_lipschitz
  refine ⟨A, T, hA, hT, ?_⟩
  intro m dim rowSets
  obtain ⟨Ksite, hKsite, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  obtain ⟨Knorm, hKnorm, hnorm⟩ :=
    exists_allocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m
  obtain ⟨Kgen, hKgen, hGen⟩ :=
    exists_physical_ambient_rows_kernel_sampling.{uX,uJ,0} m dim
  obtain ⟨Kideal, A₀, T₀, Kproj, hKideal, hA₀, hT₀, hKproj, hsource⟩ :=
    exists_uniform_allocated_common_residue_weighted_original_mesh.{uG,uI,uB,uJ,uQ,uX} m dim
  refine ⟨Ksite, Knorm, Kgen, Kideal, A₀, T₀, Kproj,
    hKsite, hKnorm, hKgen, hKideal, hA₀, hT₀, hKproj,
    hGen (fun j => fullBooleanRowSetFintype dim (j.val + 1)), ?_⟩
  intro G _ _ I _ n B _ p P E hp hP hE hdim hmP hDP hvars hI hn hBlocks
  unfold AllocatedInitializedCanonicalSourceAt
  intro D target w gainLog ε e eTail
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hP
    dsimp only [target, profileReferenceErrorLog]
    linarith
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hP
  have hgain : 0 ≤ gainLog :=
    allocatedProfileGainLog_nonneg m (allocatedComparisonDimension_bounds m hp).1 hP hw
  have he : 0 ≤ e := physicalIdealSmoothingLog_nonneg (layerSamplerDegree I n) A T htarget hgain
  have heTail : 0 ≤ eTail :=
    physicalIdealTailLog_nonneg G (G × Option (Fin dim)) (layerSamplerDegree I n) A T m htarget hgain
  have hpP : p ≤ P := (allocatedComparisonDimension_bounds m hp).2.2.1.trans hDP
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hraw⟩ :=
    hsource B ψ hψ hrange hzero hone A T hLip hTransition
      hp hP (show 0 ≤ E + 2 by linarith) hdim hmP hpP hvars hI hn
  refine ⟨he, heTail, δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_, ?_⟩
  · let _ : ∀ a : LayerSamplerAxis I n,
        Nonempty (BoundedBooleanJet (Fin dim) (a.1.val + 1)) :=
      fun _ => ⟨⟨∅, by simp⟩⟩
    exact physicalIdeal_tail_inverse_le_exp G (G × Option (Fin dim))
      (layerSamplerDegree I n) (fun _ => Nat.succ_pos _) A T m htarget hgain
  · exact allocatedUniversalCanonicalSourceAt_of_mesh B hp hP hE he ht1 hdim hmP hDP
      hvars hI hn hBlocks hδ hδ1 hδe (by omega) hKsite (by omega) hnorm
      (hSampling (fun j => fullBooleanRowSetFintype dim (j.val + 1))) hraw

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

theorem exists_initialized_canonical_sources :
    ∃ A T : ℝ≥0, 1 ≤ A ∧ 1 ≤ T ∧ ∀ m dim : ℕ,
      let rowSets := fun j : Fin m => boundedBooleanJetRows (Fin dim) (j.val + 1)
      ∃ Ksite Knorm Kgen : ℕ, 2 ≤ Ksite ∧ 2 ≤ Knorm ∧ 2 ≤ Kgen ∧
        PhysicalAmbientRowsKernelSampling.{uX,uJ,0} m dim Kgen
          (fun j => (rowSets j : Type)) (fun _ => Subtype.val) ∧
        ∀ {G : Type uG} [Fintype G] [DecidableEq G]
          {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
          (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
          {p P E : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P), 0 ≤ E →
          dim ≤ m + 1 → ((m + 2 : ℕ) : ℝ) ≤ P → allocatedComparisonDimension m p ≤ P →
          (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
          (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
          (∀ (j : Fin m) (i : Fin (n j)), max
            (positiveModerateSpectrumBlockCount j.val (rowSets j).card
              ((layerTailDegree m + 2) * (rowSets j).card))
            (uniformSpectrumBlockCount j.val (rowSets j).card ((j.val + 1) * (rowSets j).card)) ≤
            Fintype.card (B ⟨j, Sum.inr i⟩)) →
          AllocatedInitializedCanonicalSource.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B p P E hp hP A T Ksite Knorm Kgen := by
  obtain ⟨A, T, hA, hT, hsource⟩ :=
    exists_uniform_initialized_canonical_sources.{uG,uI,uB,uJ,uQ,uX}
  refine ⟨A, T, hA, hT, ?_⟩
  intro m dim rowSets
  obtain ⟨Ksite, Knorm, Kgen, Kideal, A₀, T₀, Kproj,
    hKsite, hKnorm, hKgen, hKideal, hA₀, hT₀, hKproj, hGen, hsource⟩ := hsource m dim
  refine ⟨Ksite, Knorm, Kgen, hKsite, hKnorm, hKgen, hGen, ?_⟩
  intro G _ _ I _ n B _ p P E hp hP hE hdim hmP hDP hvars hI hn hBlocks
  exact (hsource B hp hP hE hdim hmP hDP hvars hI hn hBlocks).to_source
    B hKideal hA₀ hT₀ hKproj

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastPreparedScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def preparedSamplerBlockCount (m dim : ℕ) (j : Fin m) : ℕ :=
  let rows := boundedBooleanJetRows (Fin dim) (j.val + 1)
  1 + Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) +
    max (positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card))
      (uniformSpectrumBlockCount j.val rows.card ((j.val + 1) * rows.card))

theorem preparedSamplerBlockCount_positive (m dim : ℕ) (j : Fin m) :
    0 < preparedSamplerBlockCount m dim j := by dsimp only [preparedSamplerBlockCount]; omega

theorem preparedSamplerBlockCount_spectrum (m dim : ℕ) (j : Fin m) :
    let rows := boundedBooleanJetRows (Fin dim) (j.val + 1)
    max (positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card))
      (uniformSpectrumBlockCount j.val rows.card ((j.val + 1) * rows.card)) ≤
        preparedSamplerBlockCount m dim j := by dsimp only [preparedSamplerBlockCount]; omega

theorem preparedSamplerBlockCount_jets (m dim : ℕ) (j : Fin m) :
    Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) ≤ preparedSamplerBlockCount m dim j := by
  dsimp only [preparedSamplerBlockCount]
  omega

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

abbrev PreparedSamplerContinuous (j : Fin m) := Fin (L j).rank

noncomputable def preparedSamplerTransverse (j : Fin m) : ℕ :=
  finrank ℝ (euclideanSubspace (L j).space)ᗮ

abbrev PreparedSamplerBlock (dim : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :=
  Fin (preparedSamplerBlockCount m dim a.1)

noncomputable def preparedSamplerDimension (m dim M : ℕ) : ℕ :=
  dim * (dim + 2) + M * m * (∑ j, preparedSamplerBlockCount m dim j) + M + m + 2

theorem preparedSamplerDimension_ge (m dim M : ℕ) : M ≤ preparedSamplerDimension m dim M := by
  unfold preparedSamplerDimension
  omega

theorem preparedSampler_axis_card (j : Fin m) :
    Fintype.card (PreparedSamplerContinuous L j) + preparedSamplerTransverse L j =
      Fintype.card (L j).Coord := by
  simpa only [PreparedSamplerContinuous, Fintype.card_fin, preparedSamplerTransverse] using
    (L j).rank_add_orthogonal_finrank

theorem preparedSampler_variables_card (dim : ℕ) :
    Fintype.card (LayerSamplerVariables (Fin (dim * (dim + 2)))
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (PreparedSamplerBlock L dim)) =
      dim * (dim + 2) + ∑ j : Fin m,
        Fintype.card (L j).Coord * (preparedSamplerBlockCount m dim j * (j.val + 1)) := by
  rw [samplerTupleIndex_card]
  simp only [Fintype.card_fin, LayerSamplerAxis, Fintype.sum_sigma,
    PreparedSamplerBlock, layerSamplerDegree, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simpa only [PreparedSamplerContinuous, Fintype.card_fin, Nat.cast_id] using
    congrArg (fun d : ℕ => d * (preparedSamplerBlockCount m dim j * (j.val + 1)))
      (preparedSampler_axis_card L j)

theorem preparedSampler_dimensions (dim : ℕ) {M : ℕ}
    (hM : ∀ j, Fintype.card (L j).Coord ≤ M) :
    Fintype.card (LayerSamplerVariables (Fin (dim * (dim + 2)))
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (PreparedSamplerBlock L dim)) ≤
        preparedSamplerDimension m dim M ∧
      (∀ j, Fintype.card (PreparedSamplerContinuous L j) ≤ preparedSamplerDimension m dim M) ∧
      (∀ j, preparedSamplerTransverse L j ≤ preparedSamplerDimension m dim M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [preparedSampler_variables_card]
    have hs : (∑ j : Fin m, Fintype.card (L j).Coord *
        (preparedSamplerBlockCount m dim j * (j.val + 1))) ≤
        M * m * (∑ j, preparedSamplerBlockCount m dim j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ M * (preparedSamplerBlockCount m dim j * m) :=
          Nat.mul_le_mul (hM j) (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt))
        _ = _ := by ring
    unfold preparedSamplerDimension
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := preparedSamplerDimension_ge m dim M
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := preparedSamplerDimension_ge m dim M
    omega

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def preparedCommonBlockCount (m : ℕ) (j : Fin m) : ℕ :=
  ∑ s : Fin (m + 1), preparedSamplerBlockCount m (s.val + 1) j

theorem preparedCommonBlockCount_ge (m : ℕ) (j : Fin m) (s : Fin (m + 1)) :
    preparedSamplerBlockCount m (s.val + 1) j ≤ preparedCommonBlockCount m j := by
  exact Finset.single_le_sum
    (f := fun r : Fin (m + 1) => preparedSamplerBlockCount m (r.val + 1) j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

theorem preparedCommonBlockCount_positive (m : ℕ) (j : Fin m) :
    0 < preparedCommonBlockCount m j :=
  (preparedSamplerBlockCount_positive m 1 j).trans_le (preparedCommonBlockCount_ge m j 0)

theorem preparedCommonBlockCount_spectrum (m : ℕ) (j : Fin m) (s : Fin (m + 1)) :
    let rows := boundedBooleanJetRows (Fin (s.val + 1)) (j.val + 1)
    max (positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card))
      (uniformSpectrumBlockCount j.val rows.card ((j.val + 1) * rows.card)) ≤
        preparedCommonBlockCount m j :=
  (preparedSamplerBlockCount_spectrum m (s.val + 1) j).trans (preparedCommonBlockCount_ge m j s)

theorem preparedCommonBlockCount_jets (m : ℕ) (j : Fin m) (s : Fin (m + 1)) :
    Fintype.card (BoundedBooleanJet (Fin (s.val + 1)) (j.val + 1)) ≤ preparedCommonBlockCount m j :=
  (preparedSamplerBlockCount_jets m (s.val + 1) j).trans (preparedCommonBlockCount_ge m j s)

abbrev PreparedCommonKernel (m : ℕ) := Fin ((m + 1) * (m + 3))

theorem preparedCommonKernel_card (m : ℕ) (s : Fin (m + 1)) :
    (s.val + 1) * ((s.val + 1) + 2) ≤ Fintype.card (PreparedCommonKernel m) := by
  simp only [PreparedCommonKernel, Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) (by omega)

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

abbrev PreparedCommonSamplerBlock
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :=
  Fin (preparedCommonBlockCount m a.1)

noncomputable def preparedCommonSamplerDimension (m M : ℕ) : ℕ :=
  (m + 1) * (m + 3) + M * m * (∑ j, preparedCommonBlockCount m j) + M + m + 2

theorem preparedCommonSamplerDimension_ge (m M : ℕ) : M ≤ preparedCommonSamplerDimension m M := by
  unfold preparedCommonSamplerDimension
  omega

theorem preparedCommonSampler_variables_card :
    Fintype.card (LayerSamplerVariables (PreparedCommonKernel m)
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (PreparedCommonSamplerBlock L)) =
      (m + 1) * (m + 3) + ∑ j : Fin m,
        Fintype.card (L j).Coord * (preparedCommonBlockCount m j * (j.val + 1)) := by
  rw [samplerTupleIndex_card]
  simp only [PreparedCommonKernel, Fintype.card_fin, LayerSamplerAxis, Fintype.sum_sigma,
    PreparedCommonSamplerBlock, layerSamplerDegree, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simpa only [PreparedSamplerContinuous, Fintype.card_fin, Nat.cast_id] using
    congrArg (fun d : ℕ => d * (preparedCommonBlockCount m j * (j.val + 1)))
      (preparedSampler_axis_card L j)

theorem preparedCommonSampler_dimensions {M : ℕ}
    (hM : ∀ j, Fintype.card (L j).Coord ≤ M) :
    Fintype.card (LayerSamplerVariables (PreparedCommonKernel m)
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (PreparedCommonSamplerBlock L)) ≤
        preparedCommonSamplerDimension m M ∧
      (∀ j, Fintype.card (PreparedSamplerContinuous L j) ≤ preparedCommonSamplerDimension m M) ∧
      (∀ j, preparedSamplerTransverse L j ≤ preparedCommonSamplerDimension m M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [preparedCommonSampler_variables_card]
    have hs : (∑ j : Fin m, Fintype.card (L j).Coord *
        (preparedCommonBlockCount m j * (j.val + 1))) ≤
        M * m * (∑ j, preparedCommonBlockCount m j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ M * (preparedCommonBlockCount m j * m) :=
          Nat.mul_le_mul (hM j) (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt))
        _ = _ := by ring
    unfold preparedCommonSamplerDimension
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := preparedCommonSamplerDimension_ge m M
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := preparedCommonSamplerDimension_ge m M
    omega

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def preparedCommonBlockCountWithCutoff (m d : ℕ) (j : Fin m) : ℕ :=
  ∑ s : Fin (d + 1), preparedSamplerBlockCount m (s.val + 1) j

theorem preparedCommonBlockCountWithCutoff_ge (m d : ℕ) (j : Fin m) (s : Fin (d + 1)) :
    preparedSamplerBlockCount m (s.val + 1) j ≤ preparedCommonBlockCountWithCutoff m d j := by
  exact Finset.single_le_sum
    (f := fun r : Fin (d + 1) => preparedSamplerBlockCount m (r.val + 1) j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

theorem preparedCommonBlockCountWithCutoff_positive (m d : ℕ) (j : Fin m) :
    0 < preparedCommonBlockCountWithCutoff m d j :=
  (preparedSamplerBlockCount_positive m 1 j).trans_le (preparedCommonBlockCountWithCutoff_ge m d j 0)

theorem preparedCommonBlockCountWithCutoff_spectrum (m d : ℕ) (j : Fin m) (s : Fin (d + 1)) :
    let rows := boundedBooleanJetRows (Fin (s.val + 1)) (j.val + 1)
    max (positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card))
      (uniformSpectrumBlockCount j.val rows.card ((j.val + 1) * rows.card)) ≤
        preparedCommonBlockCountWithCutoff m d j :=
  (preparedSamplerBlockCount_spectrum m (s.val + 1) j).trans (preparedCommonBlockCountWithCutoff_ge m d j s)

theorem preparedCommonBlockCountWithCutoff_jets (m d : ℕ) (j : Fin m) (s : Fin (d + 1)) :
    Fintype.card (BoundedBooleanJet (Fin (s.val + 1)) (j.val + 1)) ≤ preparedCommonBlockCountWithCutoff m d j :=
  (preparedSamplerBlockCount_jets m (s.val + 1) j).trans (preparedCommonBlockCountWithCutoff_ge m d j s)

noncomputable def preparedCommonSamplerDimensionWithCutoff (m d M : ℕ) : ℕ :=
  (d + 1) * (d + 3) + M * m * (∑ j, preparedCommonBlockCountWithCutoff m d j) + M + m + 2

abbrev EnlargedPreparedCommonKernelWithCutoff (m d Jalloc : ℕ) :=
  Fin ((d + 1) * (d + 3) + (m + 1) * Jalloc)

theorem enlargedPreparedCommonKernelWithCutoff_analytic_capacity (m d Jalloc s : ℕ) (hs : s ≤ d) :
    (s + 1) * (s + 3) ≤ Fintype.card (EnlargedPreparedCommonKernelWithCutoff m d Jalloc) := by
  simp only [EnlargedPreparedCommonKernelWithCutoff, Fintype.card_fin]
  exact (Nat.mul_le_mul (by omega) (by omega)).trans (Nat.le_add_right _ _)

theorem enlargedPreparedCommonKernelWithCutoff_allocation_capacity (m d Jalloc : ℕ) :
    Jalloc ≤ Fintype.card (EnlargedPreparedCommonKernelWithCutoff m d Jalloc) := by
  simp only [EnlargedPreparedCommonKernelWithCutoff, Fintype.card_fin]
  have h : Jalloc ≤ (m + 1) * Jalloc := by
    simpa only [Nat.succ_eq_add_one, Nat.zero_add, one_mul] using
      Nat.mul_le_mul_right Jalloc (Nat.succ_le_succ (Nat.zero_le m))
  omega

theorem enlargedPreparedCommonKernelWithCutoff_multiple_capacity (m d Jalloc h : ℕ) (hh : h ≤ m) :
    h * Jalloc ≤ Fintype.card (EnlargedPreparedCommonKernelWithCutoff m d Jalloc) := by
  simp only [EnlargedPreparedCommonKernelWithCutoff, Fintype.card_fin]
  exact (Nat.mul_le_mul_right Jalloc (hh.trans (Nat.le_succ m))).trans (Nat.le_add_left _ _)

def enlargedPreparedCommonCanonicalSelectionWithCutoff (m d Jalloc s : ℕ) (hs : s ≤ d) :
    Fin (s + 1) ↪ EnlargedPreparedCommonKernelWithCutoff m d Jalloc where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt (by
    have hcap := enlargedPreparedCommonKernelWithCutoff_analytic_capacity m d Jalloc s hs
    have hsmall : s + 1 ≤ (s + 1) * (s + 3) := by nlinarith
    simpa only [EnlargedPreparedCommonKernelWithCutoff, Fintype.card_fin] using hsmall.trans hcap)⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun z : EnlargedPreparedCommonKernelWithCutoff m d Jalloc => z.val) h)

@[simp] theorem enlargedPreparedCommonCanonicalSelectionWithCutoff_val (m d Jalloc s : ℕ)
    (hs : s ≤ d) (i : Fin (s + 1)) :
    (enlargedPreparedCommonCanonicalSelectionWithCutoff m d Jalloc s hs i).val = i.val := rfl

noncomputable def enlargedPreparedCommonSamplerDimensionWithCutoff (m d M Jalloc : ℕ) : ℕ :=
  (d + 1) * (d + 3) + (m + 1) * Jalloc +
    M * m * (∑ j : Fin m, (preparedCommonBlockCountWithCutoff m d j + Jalloc)) + M + m + Jalloc + 2

theorem enlargedPreparedCommonSamplerDimensionWithCutoff_polynomial (m d M Jalloc : ℕ) :
    enlargedPreparedCommonSamplerDimensionWithCutoff m d M Jalloc =
      preparedCommonSamplerDimensionWithCutoff m d M + (m + 2 + M * m * m) * Jalloc := by
  simp only [enlargedPreparedCommonSamplerDimensionWithCutoff, preparedCommonSamplerDimensionWithCutoff,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]
  ring

theorem enlargedPreparedCommonSamplerDimensionWithCutoff_ge (m d M Jalloc : ℕ) :
    M ≤ enlargedPreparedCommonSamplerDimensionWithCutoff m d M Jalloc := by
  unfold enlargedPreparedCommonSamplerDimensionWithCutoff
  omega

theorem enlargedPreparedCommonSamplerDimensionWithCutoff_allocation (m d M Jalloc : ℕ) :
    Jalloc ≤ enlargedPreparedCommonSamplerDimensionWithCutoff m d M Jalloc := by
  unfold enlargedPreparedCommonSamplerDimensionWithCutoff
  omega

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

abbrev EnlargedPreparedCommonSamplerBlockWithCutoff (d Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :=
  Fin (preparedCommonBlockCountWithCutoff m d a.1 + Jalloc)

theorem enlargedPreparedCommonSamplerBlockWithCutoff_allocation (d Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    Jalloc ≤ Fintype.card (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc a) := by
  simp only [EnlargedPreparedCommonSamplerBlockWithCutoff, Fintype.card_fin]
  omega

theorem enlargedPreparedCommonSamplerBlockWithCutoff_positive (d Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    0 < Fintype.card (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc a) := by
  simpa only [EnlargedPreparedCommonSamplerBlockWithCutoff, Fintype.card_fin] using
    (preparedCommonBlockCountWithCutoff_positive m d a.1).trans_le (Nat.le_add_right _ Jalloc)

theorem enlargedPreparedCommonSamplerBlockWithCutoff_jets (d Jalloc s : ℕ) (hs : s ≤ d)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    Fintype.card (BoundedBooleanJet (Fin (s + 1)) (a.1.val + 1)) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc a) := by
  simpa only [EnlargedPreparedCommonSamplerBlockWithCutoff, Fintype.card_fin] using
    (preparedCommonBlockCountWithCutoff_jets m d a.1 ⟨s, Nat.lt_succ_of_le hs⟩).trans
      (Nat.le_add_right _ Jalloc)

theorem enlargedPreparedCommonSamplerBlockWithCutoff_spectrum (d Jalloc s : ℕ) (hs : s ≤ d)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    let rows := boundedBooleanJetRows (Fin (s + 1)) (a.1.val + 1)
    max (positiveModerateSpectrumBlockCount a.1.val rows.card ((layerTailDegree m + 2) * rows.card))
      (uniformSpectrumBlockCount a.1.val rows.card ((a.1.val + 1) * rows.card)) ≤
        Fintype.card (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc a) := by
  simpa only [EnlargedPreparedCommonSamplerBlockWithCutoff, Fintype.card_fin] using
    (preparedCommonBlockCountWithCutoff_spectrum m d a.1 ⟨s, Nat.lt_succ_of_le hs⟩).trans
      (Nat.le_add_right _ Jalloc)

theorem enlargedPreparedCommonSamplerBlockWithCutoff_positiveModerate (d Jalloc s : ℕ) (hs : s ≤ d)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    let rows := boundedBooleanJetRows (Fin (s + 1)) (a.1.val + 1)
    positiveModerateSpectrumBlockCount a.1.val rows.card ((layerTailDegree m + 1) * rows.card) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc a) := by
  dsimp only
  apply le_trans _ ((le_max_left _ _).trans
    (enlargedPreparedCommonSamplerBlockWithCutoff_spectrum L d Jalloc s hs a))
  unfold positiveModerateSpectrumBlockCount
  apply Nat.succ_le_succ
  apply max_le_max (le_refl _)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem enlargedPreparedCommonSamplerBlockWithCutoff_uniform (d Jalloc s : ℕ) (hs : s ≤ d)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    let rows := boundedBooleanJetRows (Fin (s + 1)) (a.1.val + 1)
    uniformSpectrumBlockCount a.1.val rows.card ((a.1.val + 1) * rows.card) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc a) :=
  (le_max_right _ _).trans (enlargedPreparedCommonSamplerBlockWithCutoff_spectrum L d Jalloc s hs a)

theorem enlargedPreparedCommonSamplerWithCutoff_variables_card (d Jalloc : ℕ) :
    Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernelWithCutoff m d Jalloc)
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
      (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc)) =
      (d + 1) * (d + 3) + (m + 1) * Jalloc + ∑ j : Fin m,
        Fintype.card (L j).Coord * ((preparedCommonBlockCountWithCutoff m d j + Jalloc) * (j.val + 1)) := by
  rw [samplerTupleIndex_card]
  simp only [EnlargedPreparedCommonKernelWithCutoff, Fintype.card_fin, LayerSamplerAxis, Fintype.sum_sigma,
    EnlargedPreparedCommonSamplerBlockWithCutoff, layerSamplerDegree, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simpa only [PreparedSamplerContinuous, Fintype.card_fin, Nat.cast_id] using
    congrArg (fun count : ℕ => count * ((preparedCommonBlockCountWithCutoff m d j + Jalloc) * (j.val + 1)))
      (preparedSampler_axis_card L j)

theorem enlargedPreparedCommonSamplerWithCutoff_dimensions (d Jalloc : ℕ) {M : ℕ}
    (hM : ∀ j, Fintype.card (L j).Coord ≤ M) :
    Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernelWithCutoff m d Jalloc)
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
      (EnlargedPreparedCommonSamplerBlockWithCutoff L d Jalloc)) ≤ enlargedPreparedCommonSamplerDimensionWithCutoff m d M Jalloc ∧
      (∀ j, Fintype.card (PreparedSamplerContinuous L j) ≤ enlargedPreparedCommonSamplerDimensionWithCutoff m d M Jalloc) ∧
      (∀ j, preparedSamplerTransverse L j ≤ enlargedPreparedCommonSamplerDimensionWithCutoff m d M Jalloc) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [enlargedPreparedCommonSamplerWithCutoff_variables_card]
    have hsum : (∑ j : Fin m, Fintype.card (L j).Coord *
        ((preparedCommonBlockCountWithCutoff m d j + Jalloc) * (j.val + 1))) ≤
        M * m * (∑ j : Fin m, (preparedCommonBlockCountWithCutoff m d j + Jalloc)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ M * ((preparedCommonBlockCountWithCutoff m d j + Jalloc) * m) :=
          Nat.mul_le_mul (hM j) (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt))
        _ = _ := by ring
    unfold enlargedPreparedCommonSamplerDimensionWithCutoff
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := enlargedPreparedCommonSamplerDimensionWithCutoff_ge m d M Jalloc
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := enlargedPreparedCommonSamplerDimensionWithCutoff_ge m d M Jalloc
    omega

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical BigOperators

theorem preparedForecastJacobian_budget
    {m M nX : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    {R : Fin m → ℝ} {pRadius gainLog Pchart : ℝ}
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog) (hChart : 0 ≤ Pchart)
    (hR : ∀ j, 0 < R j) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hcovol : ∀ j, ZLattice.covolume
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))) ≤ Real.exp Pchart)
    (L : ℕ) {gridVolume : ℝ} (hgrid : 1 ≤ gridVolume) :
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    let Pκ := ((nX + m + m * M : ℕ) : ℝ) *
      (pRadius + gainLog + nX + Pchart + 11)
    0 < forecastGeometricJacobian (X := Fin nX) (I := PreparedSamplerContinuous prep)
      U b R L gridVolume τ ∧
    0 ≤ Pκ ∧
    forecastGeometricJacobian (X := Fin nX) (I := PreparedSamplerContinuous prep)
      U b R L gridVolume τ ≤ Real.exp Pκ := by
  intro τ Pκ
  let P := pRadius + gainLog + nX + Pchart + 8
  have hn : (0 : ℝ) ≤ nX := Nat.cast_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; linarith
  have hrP : pRadius ≤ P := by dsimp only [P]; linarith
  have hcP : Pchart ≤ P := by dsimp only [P]; linarith
  have htP : gainLog + nX + 8 ≤ P := by dsimp only [P]; linarith
  have hτ : 0 < τ := Real.exp_pos _
  have hτinv : τ⁻¹ ≤ Real.exp P := by
    change (Real.exp (-(gainLog + (nX : ℝ) + 8)))⁻¹ ≤ Real.exp P
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr htP
  have hdim : Fintype.card (Σ j, PreparedSamplerContinuous prep j) +
      Fintype.card (Σ j : Fin m, Fin (preparedSamplerTransverse prep j)) ≤ m * M := by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j : Fin m, Fintype.card (prep j).Coord := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [PreparedSamplerContinuous, Fintype.card_fin] using preparedSampler_axis_card prep j
      _ ≤ ∑ _j : Fin m, M := Finset.sum_le_sum (fun j _ => hCoord j)
      _ = m * M := by simp
  have hdimR := Nat.cast_le (α := ℝ).mpr hdim
  simp only [Nat.cast_add, Nat.cast_mul] at hdimR
  have hκ := forecastGeometricJacobian_uniform_le_exp
    (X := Fin nX) (I := PreparedSamplerContinuous prep) U b hR L hP hgrid hτ hτinv
    (fun j => (hRinv j).trans (Real.exp_le_exp.mpr hrP))
    (fun j => (hcovol j).trans (Real.exp_le_exp.mpr hcP))
  refine ⟨forecastGeometricJacobian_pos U b hR L (lt_of_lt_of_le zero_lt_one hgrid) hτ, ?_, ?_⟩
  · dsimp only [Pκ]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · apply hκ.trans (Real.exp_le_exp.mpr ?_)
    have hmult := mul_le_mul_of_nonneg_right
      (show (m : ℝ) + Fintype.card (Fin nX) +
        Fintype.card (Σ j, PreparedSamplerContinuous prep j) +
        Fintype.card (Σ j : Fin m, Fin (preparedSamplerTransverse prep j)) ≤
        ((nX + m + m * M : ℕ) : ℝ) by
          simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
          linarith) (show 0 ≤ P + 3 by linarith)
    apply hmult.trans_eq
    dsimp only [Pκ, P]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

abbrev EnlargedPreparedCommonKernel (m Jalloc : ℕ) :=
  Fin ((m + 1) * (m + 3) + (m + 1) * Jalloc)

theorem enlargedPreparedCommonKernel_analytic_capacity (m Jalloc s : ℕ) (hs : s ≤ m) :
    (s + 1) * (s + 3) ≤ Fintype.card (EnlargedPreparedCommonKernel m Jalloc) := by
  simp only [EnlargedPreparedCommonKernel, Fintype.card_fin]
  exact (Nat.mul_le_mul (by omega) (by omega)).trans (Nat.le_add_right _ _)

theorem enlargedPreparedCommonKernel_allocation_capacity (m Jalloc : ℕ) :
    Jalloc ≤ Fintype.card (EnlargedPreparedCommonKernel m Jalloc) := by
  simp only [EnlargedPreparedCommonKernel, Fintype.card_fin]
  have h : Jalloc ≤ (m + 1) * Jalloc := by
    simpa only [Nat.succ_eq_add_one, Nat.zero_add, one_mul] using
      Nat.mul_le_mul_right Jalloc (Nat.succ_le_succ (Nat.zero_le m))
  omega

theorem enlargedPreparedCommonKernel_multiple_capacity (m Jalloc h : ℕ) (hh : h ≤ m) :
    h * Jalloc ≤ Fintype.card (EnlargedPreparedCommonKernel m Jalloc) := by
  simp only [EnlargedPreparedCommonKernel, Fintype.card_fin]
  exact (Nat.mul_le_mul_right Jalloc (hh.trans (Nat.le_succ m))).trans (Nat.le_add_left _ _)

def enlargedPreparedCommonCanonicalSelection (m Jalloc s : ℕ) (hs : s ≤ m) :
    Fin (s + 1) ↪ EnlargedPreparedCommonKernel m Jalloc where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt (by
    have hcap := enlargedPreparedCommonKernel_analytic_capacity m Jalloc s hs
    have hsmall : s + 1 ≤ (s + 1) * (s + 3) := by nlinarith
    simpa only [EnlargedPreparedCommonKernel, Fintype.card_fin] using hsmall.trans hcap)⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun z : EnlargedPreparedCommonKernel m Jalloc => z.val) h)

@[simp] theorem enlargedPreparedCommonCanonicalSelection_val (m Jalloc s : ℕ)
    (hs : s ≤ m) (i : Fin (s + 1)) :
    (enlargedPreparedCommonCanonicalSelection m Jalloc s hs i).val = i.val := rfl

noncomputable def enlargedPreparedCommonSamplerDimension (m M Jalloc : ℕ) : ℕ :=
  (m + 1) * (m + 3) + (m + 1) * Jalloc +
    M * m * (∑ j : Fin m, (preparedCommonBlockCount m j + Jalloc)) + M + m + Jalloc + 2

theorem enlargedPreparedCommonSamplerDimension_polynomial (m M Jalloc : ℕ) :
    enlargedPreparedCommonSamplerDimension m M Jalloc =
      preparedCommonSamplerDimension m M + (m + 2 + M * m * m) * Jalloc := by
  simp only [enlargedPreparedCommonSamplerDimension, preparedCommonSamplerDimension,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]
  ring

theorem enlargedPreparedCommonSamplerDimension_ge (m M Jalloc : ℕ) :
    M ≤ enlargedPreparedCommonSamplerDimension m M Jalloc := by
  unfold enlargedPreparedCommonSamplerDimension
  omega

theorem enlargedPreparedCommonSamplerDimension_allocation (m M Jalloc : ℕ) :
    Jalloc ≤ enlargedPreparedCommonSamplerDimension m M Jalloc := by
  unfold enlargedPreparedCommonSamplerDimension
  omega

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

abbrev EnlargedPreparedCommonSamplerBlock (Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :=
  Fin (preparedCommonBlockCount m a.1 + Jalloc)

theorem enlargedPreparedCommonSamplerBlock_allocation (Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    Jalloc ≤ Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) := by
  simp only [EnlargedPreparedCommonSamplerBlock, Fintype.card_fin]
  omega

theorem enlargedPreparedCommonSamplerBlock_positive (Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    0 < Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) := by
  simpa only [EnlargedPreparedCommonSamplerBlock, Fintype.card_fin] using
    (preparedCommonBlockCount_positive m a.1).trans_le (Nat.le_add_right _ Jalloc)

theorem enlargedPreparedCommonSamplerBlock_jets (Jalloc s : ℕ) (hs : s ≤ m)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    Fintype.card (BoundedBooleanJet (Fin (s + 1)) (a.1.val + 1)) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) := by
  simpa only [EnlargedPreparedCommonSamplerBlock, Fintype.card_fin] using
    (preparedCommonBlockCount_jets m a.1 ⟨s, Nat.lt_succ_of_le hs⟩).trans
      (Nat.le_add_right _ Jalloc)

theorem enlargedPreparedCommonSamplerBlock_spectrum (Jalloc s : ℕ) (hs : s ≤ m)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    let rows := boundedBooleanJetRows (Fin (s + 1)) (a.1.val + 1)
    max (positiveModerateSpectrumBlockCount a.1.val rows.card ((layerTailDegree m + 2) * rows.card))
      (uniformSpectrumBlockCount a.1.val rows.card ((a.1.val + 1) * rows.card)) ≤
        Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) := by
  simpa only [EnlargedPreparedCommonSamplerBlock, Fintype.card_fin] using
    (preparedCommonBlockCount_spectrum m a.1 ⟨s, Nat.lt_succ_of_le hs⟩).trans
      (Nat.le_add_right _ Jalloc)

theorem enlargedPreparedCommonSamplerBlock_positiveModerate (Jalloc s : ℕ) (hs : s ≤ m)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    let rows := boundedBooleanJetRows (Fin (s + 1)) (a.1.val + 1)
    positiveModerateSpectrumBlockCount a.1.val rows.card ((layerTailDegree m + 1) * rows.card) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) := by
  dsimp only
  apply le_trans _ ((le_max_left _ _).trans
    (enlargedPreparedCommonSamplerBlock_spectrum L Jalloc s hs a))
  unfold positiveModerateSpectrumBlockCount
  apply Nat.succ_le_succ
  apply max_le_max (le_refl _)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem enlargedPreparedCommonSamplerBlock_uniform (Jalloc s : ℕ) (hs : s ≤ m)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    let rows := boundedBooleanJetRows (Fin (s + 1)) (a.1.val + 1)
    uniformSpectrumBlockCount a.1.val rows.card ((a.1.val + 1) * rows.card) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) :=
  (le_max_right _ _).trans (enlargedPreparedCommonSamplerBlock_spectrum L Jalloc s hs a)

theorem enlargedPreparedCommonSampler_variables_card (Jalloc : ℕ) :
    Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc)
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
      (EnlargedPreparedCommonSamplerBlock L Jalloc)) =
      (m + 1) * (m + 3) + (m + 1) * Jalloc + ∑ j : Fin m,
        Fintype.card (L j).Coord * ((preparedCommonBlockCount m j + Jalloc) * (j.val + 1)) := by
  rw [samplerTupleIndex_card]
  simp only [EnlargedPreparedCommonKernel, Fintype.card_fin, LayerSamplerAxis, Fintype.sum_sigma,
    EnlargedPreparedCommonSamplerBlock, layerSamplerDegree, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simpa only [PreparedSamplerContinuous, Fintype.card_fin, Nat.cast_id] using
    congrArg (fun d : ℕ => d * ((preparedCommonBlockCount m j + Jalloc) * (j.val + 1)))
      (preparedSampler_axis_card L j)

theorem enlargedPreparedCommonSampler_dimensions (Jalloc : ℕ) {M : ℕ}
    (hM : ∀ j, Fintype.card (L j).Coord ≤ M) :
    Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc)
      (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
      (EnlargedPreparedCommonSamplerBlock L Jalloc)) ≤ enlargedPreparedCommonSamplerDimension m M Jalloc ∧
      (∀ j, Fintype.card (PreparedSamplerContinuous L j) ≤ enlargedPreparedCommonSamplerDimension m M Jalloc) ∧
      (∀ j, preparedSamplerTransverse L j ≤ enlargedPreparedCommonSamplerDimension m M Jalloc) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [enlargedPreparedCommonSampler_variables_card]
    have hsum : (∑ j : Fin m, Fintype.card (L j).Coord *
        ((preparedCommonBlockCount m j + Jalloc) * (j.val + 1))) ≤
        M * m * (∑ j : Fin m, (preparedCommonBlockCount m j + Jalloc)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ M * ((preparedCommonBlockCount m j + Jalloc) * m) :=
          Nat.mul_le_mul (hM j) (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt))
        _ = _ := by ring
    unfold enlargedPreparedCommonSamplerDimension
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := enlargedPreparedCommonSamplerDimension_ge m M Jalloc
    omega
  · intro j
    have h := preparedSampler_axis_card L j
    have hb := hM j
    have hp := enlargedPreparedCommonSamplerDimension_ge m M Jalloc
    omega

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

theorem forecast_block_card_le_variables
    {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
    {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (a : LayerSamplerAxis I n) :
    Fintype.card (B a) ≤ Fintype.card (LayerSamplerVariables G I n B) := by
  let f : B a → LayerSamplerVariables G I n B :=
    fun x => Sum.inr ⟨a, x, ⟨0, Nat.zero_lt_succ _⟩⟩
  apply Fintype.card_le_of_injective f
  intro x y h
  simpa only [f, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, and_true, true_and] using h

theorem prepared_forecast_independent_scale_budget
    {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m) (Jalloc : ℕ)
    {M : ℕ} (hM : ∀ j, Fintype.card (L j).Coord ≤ M)
    {Palloc Pearly pRadius : ℝ} (hPalloc : 0 ≤ Palloc) (hEarly : 0 ≤ Pearly)
    (hnum : (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ Palloc)
    (hRadius : pRadius ≤ Pearly) (R : Fin m → ℝ)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) :
    0 ≤ Pearly + Palloc ∧
      (∀ j, (R j)⁻¹ ≤ Real.exp (Pearly + Palloc)) ∧
      (∀ j i, ((layerIntegerPrincipalSlots (G := EnlargedPreparedCommonKernel m Jalloc)
        (EnlargedPreparedCommonSamplerBlock L Jalloc) j i).card : ℝ) ≤ Pearly + Palloc) := by
  apply forecastIndependentScaleBudget (EnlargedPreparedCommonSamplerBlock L Jalloc)
    hRadius hEarly hPalloc hRinv
  intro a
  exact (Nat.cast_le.mpr (forecast_block_card_le_variables
    (G := EnlargedPreparedCommonKernel m Jalloc) (EnlargedPreparedCommonSamplerBlock L Jalloc) a)).trans
    ((Nat.cast_le.mpr (enlargedPreparedCommonSampler_dimensions L Jalloc hM).1).trans hnum)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PreparedSpatialKernelBlocks
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem modularRank_exceptional_numeric {s J : ℕ} {q c C m : ℝ}
    (hq : 2 ≤ q) (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hthreshold : (s : ℝ) ^ (4 / c) ≤ q)
    (hJ : 2 * (C + m + 10) / c ≤ (J : ℝ)) :
    (s : ℝ) ^ (J + 1) * q ^ (C + m - c * J) ≤ q ^ (-(10 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hJc : 2 * (C + m + 10) ≤ c * J := by
    have := (div_le_iff₀ hc).mp hJ
    nlinarith only [this]
  have hJpos : 0 < J := by
    by_contra hz
    have hzero : J = 0 := by omega
    simp only [hzero, Nat.cast_zero, mul_zero] at hJc
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJpos
  have hs : (s : ℝ) ≤ q ^ (c / 4) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg s) _) hthreshold
      (show 0 ≤ c / 4 by positivity)
    rw [← Real.rpow_mul (Nat.cast_nonneg s)] at h
    have heq : 4 / c * (c / 4) = 1 := by field_simp
    simpa only [heq, Real.rpow_one] using h
  have hsJ : (s : ℝ) ^ (J + 1) ≤ q ^ (c / 4 * ((J + 1 : ℕ) : ℝ)) := by
    simpa only [Real.rpow_mul_natCast hq0.le] using
      pow_le_pow_left₀ (Nat.cast_nonneg s) hs (J + 1)
  have hexp : c / 4 * ((J + 1 : ℕ) : ℝ) + (C + m - c * J) ≤ -(10 : ℝ) := by
    push_cast
    have htwice : (J : ℝ) + 1 ≤ 2 * J := by linarith only [hJ1]
    have hmul := mul_le_mul_of_nonneg_left htwice (show 0 ≤ c / 4 by positivity)
    nlinarith only [hJc, hmul]
  calc
    _ ≤ q ^ (c / 4 * ((J + 1 : ℕ) : ℝ)) * q ^ (C + m - c * J) :=
      mul_le_mul_of_nonneg_right hsJ (Real.rpow_nonneg hq0.le _)
    _ = q ^ (c / 4 * ((J + 1 : ℕ) : ℝ) + (C + m - c * J)) := (Real.rpow_add hq0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 hexp

theorem finiteProbability_rank_markov {Ω : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (ρ : Ω → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {q C : ℝ} (hq : 0 < q) :
    w.eventProbability (fun x => q ^ (-C) < ρ x) ≤ q ^ C * w.mean ρ := by
  change w.mean (fun x => if q ^ (-C) < ρ x then 1 else 0) ≤ _
  calc
    _ ≤ w.mean (fun x => q ^ C * ρ x) := by
      apply w.mean_mono
      intro x
      split_ifs with hx
      · have h := mul_le_mul_of_nonneg_left hx.le (Real.rpow_nonneg hq.le C)
        simpa only [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero] using h
      · exact mul_nonneg (Real.rpow_nonneg hq.le C) (hρ x)
    _ = _ := by
      simp only [FiniteProbabilityWeights.mean, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem modularRank_exceptional_probability {Ω Row : Type*} [Fintype Ω] [Fintype Row]
    (w : FiniteProbabilityWeights Ω) (ρ : Row → Ω → ℝ)
    (hρ : ∀ r x, 0 ≤ ρ r x) {s J : ℕ} {q c C m : ℝ}
    (hq : 2 ≤ q) (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hthreshold : (s : ℝ) ^ (4 / c) ≤ q)
    (hJ : 2 * (C + m + 10) / c ≤ (J : ℝ))
    (hrows : (Fintype.card Row : ℝ) ≤ s * q ^ m)
    (hmean : ∀ r, w.mean (ρ r) ≤ ((s : ℝ) * q ^ (-c)) ^ J) :
    w.eventProbability (fun x => ∃ r, q ^ (-C) < ρ r x) ≤ q ^ (-(10 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hunion := w.eventProbability_union_bound
    (fun x => ∃ r, q ^ (-C) < ρ r x) (fun r x => q ^ (-C) < ρ r x)
    (fun _ h => h)
  have hrow (r) : w.eventProbability (fun x => q ^ (-C) < ρ r x) ≤
      q ^ C * ((s : ℝ) * q ^ (-c)) ^ J :=
    (finiteProbability_rank_markov w (ρ r) (hρ r) hq0).trans
      (mul_le_mul_of_nonneg_left (hmean r) (Real.rpow_nonneg hq0.le C))
  calc
    _ ≤ ∑ _r : Row, q ^ C * ((s : ℝ) * q ^ (-c)) ^ J :=
      hunion.trans (Finset.sum_le_sum (fun r _ => hrow r))
    _ = (Fintype.card Row : ℝ) * (q ^ C * ((s : ℝ) * q ^ (-c)) ^ J) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ ((s : ℝ) * q ^ m) * (q ^ C * ((s : ℝ) * q ^ (-c)) ^ J) :=
      mul_le_mul_of_nonneg_right hrows (by positivity)
    _ = (s : ℝ) ^ (J + 1) * q ^ (C + m - c * J) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hq0.le]
      rw [pow_succ]
      calc
        _ = (s : ℝ) ^ J * s * (q ^ m * q ^ C * q ^ (-c * J)) := by ring
        _ = _ := by rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 2; ring
    _ ≤ _ := modularRank_exceptional_numeric hq hc hC hm hthreshold hJ

noncomputable def modularRankSmallBallExponent (s : ℕ) : ℝ := (2 : ℝ) ^ (1 - (s : ℝ))

theorem modularRankSmallBallExponent_pos (s : ℕ) : 0 < modularRankSmallBallExponent s :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem modularRankSmallBallExponent_eq {s : ℕ} (hs : 0 < s) :
    modularRankSmallBallExponent s = 1 / (2 : ℝ) ^ (s - 1) := by
  have hexp : 1 - (s : ℝ) = -((s - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [modularRankSmallBallExponent, hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast,
    one_div]

theorem modularRank_exceptional_probability_of_parameters
    {Ω Row : Type*} [Fintype Ω] [Fintype Row]
    (w : FiniteProbabilityWeights Ω) (ρ : Row → Ω → ℝ)
    (hρ : ∀ r x, 0 ≤ ρ r x) {s J : ℕ} {q C m : ℝ}
    (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hq : max 2 ((s : ℝ) ^ (4 / modularRankSmallBallExponent s)) ≤ q)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ J)
    (hrows : (Fintype.card Row : ℝ) ≤ s * q ^ m)
    (hmean : ∀ r, w.mean (ρ r) ≤ ((s : ℝ) * q ^ (-modularRankSmallBallExponent s)) ^ J) :
    w.eventProbability (fun x => ∃ r, q ^ (-C) < ρ r x) ≤ q ^ (-(10 : ℝ)) := by
  apply modularRank_exceptional_probability w ρ hρ
    ((le_max_left _ _).trans hq) (modularRankSmallBallExponent_pos s) hC hm
    ((le_max_right _ _).trans hq) _ hrows hmean
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hJ)

end Erdos3

end

section

namespace Erdos3

def modularInitialRankStrength (s d : ℕ) : ℕ :=
  2 ^ (2 * s) * s.factorial * (d + 2)

def modularInitialBlockCount (s d : ℕ) : ℕ :=
  2 ^ s * (modularInitialRankStrength s d + d + 10) + 1

theorem modularInitialRankStrength_exponent (s d : ℕ) :
    (modularInitialRankStrength s d : ℝ) /
      ((2 ^ s * s.factorial : ℕ) : ℝ) / (2 ^ s : ℕ) = d + 2 := by
  have hpow : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hfac : (s.factorial : ℝ) ≠ 0 := by positivity
  simp only [modularInitialRankStrength, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add]
  rw [show 2 * s = s + s by omega, pow_add]
  field_simp

theorem modularInitialBlockCount_threshold {s : ℕ} (hs : 0 < s) (d : ℕ) :
    ⌈2 * ((modularInitialRankStrength s d : ℝ) + d + 10) /
      modularRankSmallBallExponent s⌉₊ ≤ modularInitialBlockCount s d := by
  apply Nat.ceil_le.mpr
  rw [modularRankSmallBallExponent_eq hs, div_div_eq_mul_div, div_one]
  have hpow : 2 * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  calc
    _ = (2 : ℝ) ^ s * ((modularInitialRankStrength s d : ℝ) + d + 10) := by
      rw [← hpow]
      ring
    _ ≤ (modularInitialBlockCount s d : ℝ) := by
      simp only [modularInitialBlockCount, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
      linarith

theorem modularInitialBlockCount_linear_bound (s d : ℕ) :
    modularInitialBlockCount s d ≤
      (2 ^ s * (2 ^ (2 * s) * s.factorial + 1) + 1) * (d + 11) := by
  dsimp only [modularInitialBlockCount, modularInitialRankStrength]
  nlinarith [Nat.zero_le (2 ^ s), Nat.zero_le (2 ^ (2 * s) * s.factorial)]

end Erdos3

end

section

namespace Erdos3

theorem modularRank_tag_cost_le {s n a : ℕ} (hn : n + 1 ≤ s)
    {p : ℝ} (hp : 1 ≤ p) :
    ((n + 1 : ℕ) : ℝ) * p ^ (-(a : ℝ) / (2 : ℝ) ^ n) ≤
      (s : ℝ) * (p ^ a) ^ (-modularRankSmallBallExponent s) := by
  have hs : 0 < s := by omega
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (s - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : (a : ℝ) / (2 : ℝ) ^ (s - 1) ≤ (a : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg a) (by positivity) hpow
  have hphase : p ^ (-(a : ℝ) / (2 : ℝ) ^ n) ≤
      (p ^ a) ^ (-modularRankSmallBallExponent s) := by
    rw [modularRankSmallBallExponent_eq hs, ← Real.rpow_natCast_mul hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le hp
    simpa only [neg_div, mul_neg, mul_one_div] using neg_le_neg hdiv
  exact mul_le_mul (by exact_mod_cast hn) hphase (Real.rpow_nonneg hp0.le _)
    (Nat.cast_nonneg s)

end Erdos3

end

section

namespace Erdos3

theorem modularInitialBlockCount_two_dimensions (m d : ℕ) :
    2 * d ≤ modularInitialBlockCount m d := by
  have ha : 1 ≤ 2 ^ (2 * m) * m.factorial := Nat.succ_le_of_lt (by positivity)
  have hb : 1 ≤ 2 ^ m := Nat.succ_le_of_lt (by positivity)
  have hr : d + 2 ≤ modularInitialRankStrength m d := by
    unfold modularInitialRankStrength
    nlinarith
  unfold modularInitialBlockCount
  nlinarith

namespace VectorPolynomial

def preparedSpatialKernelBlocks (m M nX : ℕ) :
    Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)) where
  toFun z := ⟨(m + 1) * (m + 3) + (finProdFinEquiv z).val, by
    have hz := (finProdFinEquiv z).isLt
    have hdim := modularInitialBlockCount_two_dimensions m (nX + m * M)
    have hmul : modularInitialBlockCount m (nX + m * M) ≤
        (m + 1) * modularInitialBlockCount m (nX + m * M) := by
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    omega⟩
  inj' := by
    intro z w h
    apply finProdFinEquiv.injective
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

theorem preparedSpatialKernelBlocks_outside_selection (m M nX s : ℕ) (hs : s ≤ m)
    (z : Fin 2 × Fin nX) :
    preparedSpatialKernelBlocks m M nX z ∉ Set.range
      (enlargedPreparedCommonCanonicalSelection m (modularInitialBlockCount m (nX + m * M)) s hs) := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  change i.val = (m + 1) * (m + 3) + (finProdFinEquiv z).val at hv
  have hn : s + 1 ≤ (m + 1) * (m + 3) := by nlinarith
  have hi' := i.isLt
  omega

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankCongruenceOutput
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {D G : Type*} {B : D → Type*}

def canonicalRankBlockEmbedding (h : D → ℕ) (d : D) (b : B d) :
    Fin (h d) ↪ SamplerTupleIndex G B h where
  toFun v := .inr ⟨d, b, v⟩
  inj' := by intro v w he; simpa only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
    Prod.mk.injEq, true_and] using he

def canonicalRankBlock (h : D → ℕ) (d : D) (b : B d) :
    Finset (SamplerTupleIndex G B h) :=
  Finset.univ.map (canonicalRankBlockEmbedding h d b)

theorem canonicalRankBlock_card (h : D → ℕ) (d : D) (b : B d) :
    (canonicalRankBlock (G := G) h d b).card = h d := by
  simp only [canonicalRankBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mem_canonicalRankBlock (h : D → ℕ) (d : D) (b : B d)
    (k : SamplerTupleIndex G B h) :
    k ∈ canonicalRankBlock h d b ↔ ∃ v : Fin (h d), k = .inr ⟨d, b, v⟩ := by
  simp only [canonicalRankBlock, Finset.mem_map, Finset.mem_univ, true_and,
    canonicalRankBlockEmbedding, eq_comm]
  rfl

theorem canonicalRankBlock_pairwise_disjoint (h : D → ℕ) :
    Pairwise (fun a b : (Σ d, B d) =>
      Disjoint (canonicalRankBlock (G := G) h a.1 a.2)
        (canonicalRankBlock h b.1 b.2)) := by
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro k hka hkb
  obtain ⟨v, hv⟩ := (mem_canonicalRankBlock h a.1 a.2 k).mp hka
  obtain ⟨w, hw⟩ := (mem_canonicalRankBlock h b.1 b.2 k).mp hkb
  have he : (Sum.inr ⟨a.1, a.2, v⟩ : SamplerTupleIndex G B h) = .inr ⟨b.1, b.2, w⟩ :=
    hv.symm.trans hw
  have hp := congrArg (fun t : SamplerTupleIndex G B h =>
    match t with
    | .inl _ => none
    | .inr t => some (⟨t.1, t.2.1⟩ : Σ d, B d)) he
  exact hab (Option.some.inj hp)

theorem canonicalRankBlock_disjoint (h : D → ℕ) (d : D) :
    Pairwise (fun b c : B d => Disjoint (canonicalRankBlock (G := G) h d b)
      (canonicalRankBlock h d c)) := by
  intro b c hbc
  apply canonicalRankBlock_pairwise_disjoint (G := G) h (i := ⟨d, b⟩) (j := ⟨d, c⟩)
  intro he
  apply hbc
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using he

theorem principalCoefficientSlot_eq_block_sum (h : D → ℕ) (d : D) (b : B d) :
    (principalCoefficientSlot (G := G) h d b).val =
      ∑ k ∈ canonicalRankBlock h d b, Finsupp.single k 1 := by
  simp only [principalCoefficientSlot, canonicalPrincipalExponent, productBlockExponent,
    canonicalRankBlock, Finset.sum_map, canonicalRankBlockEmbedding]
  rfl

theorem principalCoefficientSlot_monomial {R : Type*} [CommSemiring R]
    (h : D → ℕ) (d : D) (b : B d) (c : R) :
    MvPolynomial.monomial (principalCoefficientSlot (G := G) h d b).val c =
      MvPolynomial.C c * ∏ k ∈ canonicalRankBlock h d b, MvPolynomial.X k := by
  rw [principalCoefficientSlot_eq_block_sum, MvPolynomial.monomial_sum_index]
  rfl

theorem principalCoefficientSlot_squarefree (h : D → ℕ) (d : D) (b : B d) :
    SquarefreeExponent (principalCoefficientSlot (G := G) h d b).val := by
  intro k
  rw [principalCoefficientSlot_eq_block_sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hk : k ∈ canonicalRankBlock (G := G) h d b
  · simp only [Finset.sum_ite_eq', hk, ite_true, le_refl]
  · simp only [Finset.sum_ite_eq', hk, ite_false, zero_le]

theorem principalCoefficientSlot_eq_squarefree [Fintype G] [Fintype D]
    [∀ d, Fintype (B d)] (h : D → ℕ) (d : D) (b : B d) :
    (principalCoefficientSlot (G := G) h d b).val =
      (SquarefreeIndex.ofFinset (canonicalRankBlock h d b)).val := by
  ext k
  rw [principalCoefficientSlot_eq_block_sum, Finsupp.finsetSum_apply,
    SquarefreeIndex.ofFinset_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
  {B : LayerSamplerAxis I n → Type*}

def allocatedRankBlockEmbedding (a : LayerSamplerAxis I n) (b : B a) :
    Fin (a.1.val + 1) ↪ LayerSamplerVariables G I n B :=
  canonicalRankBlockEmbedding (layerSamplerDegree I n) a b

def allocatedRankBlock (a : LayerSamplerAxis I n) (b : B a) :
    Finset (LayerSamplerVariables G I n B) :=
  canonicalRankBlock (layerSamplerDegree I n) a b

def allocatedRankSelected (a : LayerSamplerAxis I n) (b : B a) :
    LayerSamplerVariables G I n B :=
  allocatedRankBlockEmbedding a b 0

theorem allocatedRankSelected_mem (a : LayerSamplerAxis I n) (b : B a) :
    allocatedRankSelected (G := G) a b ∈ allocatedRankBlock a b := by
  exact Finset.mem_map.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, rfl⟩

theorem allocatedRankBlock_pairwise_disjoint :
    Pairwise (fun a b : (Σ a : LayerSamplerAxis I n, B a) =>
      Disjoint (allocatedRankBlock (G := G) a.1 a.2)
        (allocatedRankBlock b.1 b.2)) :=
  canonicalRankBlock_pairwise_disjoint _

theorem allocatedRankBlock_card (a : LayerSamplerAxis I n) (b : B a) :
    (allocatedRankBlock (G := G) a b).card = a.1.val + 1 :=
  canonicalRankBlock_card _ _ _

theorem allocatedRankBlock_disjoint (a : LayerSamplerAxis I n) :
    Pairwise (fun b c : B a => Disjoint (allocatedRankBlock (G := G) a b)
      (allocatedRankBlock a c)) :=
  canonicalRankBlock_disjoint _ _

theorem allocatedRankBlock_monomial {R : Type*} [CommSemiring R]
    (a : LayerSamplerAxis I n) (b : B a) (c : R) :
    MvPolynomial.monomial
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) a b).val c =
      MvPolynomial.C c * ∏ k ∈ allocatedRankBlock a b, MvPolynomial.X k :=
  principalCoefficientSlot_monomial _ _ _ _

theorem allocatedRankBlock_monomial_smul {R : Type*} [CommSemiring R]
    (a : LayerSamplerAxis I n) (b : B a) (c : R) :
    MvPolynomial.monomial
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) a b).val c =
      c • ∏ k ∈ allocatedRankBlock a b, MvPolynomial.X k := by
  rw [allocatedRankBlock_monomial, MvPolynomial.smul_eq_C_mul]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators Classical

variable {D G A : Type*} {B : D → Type*} {h : ℕ}

def kernelRankBlockEmbedding (degree : D → ℕ) (e : A × Fin h ↪ G) (a : A) :
    Fin h ↪ SamplerTupleIndex G B degree where
  toFun v := .inl (e (a, v))
  inj' := by
    intro v w he
    exact congrArg Prod.snd (e.injective (Sum.inl.inj he))

@[simp] theorem kernelRankBlockEmbedding_apply (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a : A) (v : Fin h) :
    kernelRankBlockEmbedding (B := B) degree e a v = .inl (e (a, v)) := rfl

def kernelRankBlock (degree : D → ℕ) (e : A × Fin h ↪ G) (a : A) :
    Finset (SamplerTupleIndex G B degree) :=
  Finset.univ.map (kernelRankBlockEmbedding degree e a)

theorem kernelRankBlock_eq_image (degree : D → ℕ) (e : A × Fin h ↪ G) (a : A) :
    kernelRankBlock (B := B) degree e a =
      Finset.univ.image (fun v : Fin h => (Sum.inl (e (a, v)) : SamplerTupleIndex G B degree)) := by
  rw [kernelRankBlock, Finset.map_eq_image]
  rfl

theorem kernelRankBlock_card (degree : D → ℕ) (e : A × Fin h ↪ G) (a : A) :
    (kernelRankBlock (B := B) degree e a).card = h := by
  simp only [kernelRankBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mem_kernelRankBlock (degree : D → ℕ) (e : A × Fin h ↪ G) (a : A)
    (k : SamplerTupleIndex G B degree) :
    k ∈ kernelRankBlock degree e a ↔ ∃ v : Fin h, k = .inl (e (a, v)) := by
  simp only [kernelRankBlock, Finset.mem_map, Finset.mem_univ, true_and,
    kernelRankBlockEmbedding, eq_comm]
  rfl

theorem kernelRankBlock_pairwise_disjoint (degree : D → ℕ) (e : A × Fin h ↪ G) :
    Pairwise (fun a b : A => Disjoint (kernelRankBlock (B := B) degree e a)
      (kernelRankBlock degree e b)) := by
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro k hka hkb
  obtain ⟨v, hv⟩ := (mem_kernelRankBlock degree e a k).mp hka
  obtain ⟨w, hw⟩ := (mem_kernelRankBlock degree e b k).mp hkb
  exact hab (congrArg Prod.fst (e.injective (Sum.inl.inj (hv.symm.trans hw))))

theorem kernelRankBlock_disjoint_canonicalRankBlock (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a : A) (d : D) (b : B d) :
    Disjoint (kernelRankBlock degree e a) (canonicalRankBlock degree d b) := by
  apply Finset.disjoint_left.mpr
  intro k hk hp
  obtain ⟨v, hv⟩ := (mem_kernelRankBlock degree e a k).mp hk
  obtain ⟨w, hw⟩ := (mem_canonicalRankBlock degree d b k).mp hp
  exact Sum.inl_ne_inr (hv.symm.trans hw)

noncomputable def kernelRankCoefficientSlot (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a : A) :
    BoundedCoefficientExponent (SamplerTupleIndex G B degree) h :=
  ⟨productBlockExponent (kernelRankBlockEmbedding degree e a),
    (productBlockExponent_degree _).le⟩

theorem kernelRankCoefficientSlot_degree (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a : A) :
    (kernelRankCoefficientSlot (B := B) degree e a).val.degree = h :=
  productBlockExponent_degree _

theorem kernelRankCoefficientSlot_eq_block_sum (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a : A) :
    (kernelRankCoefficientSlot (B := B) degree e a).val =
      ∑ k ∈ kernelRankBlock degree e a, Finsupp.single k 1 := by
  simp only [kernelRankCoefficientSlot, productBlockExponent, kernelRankBlock,
    Finset.sum_map]

theorem kernelRankCoefficientSlot_apply (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a b : A) (v : Fin h) :
    (kernelRankCoefficientSlot (B := B) degree e a).val (.inl (e (b, v))) =
      if a = b then 1 else 0 := by
  by_cases hab : a = b <;>
    simp [kernelRankCoefficientSlot, productBlockExponent,
      Finsupp.single_apply, e.injective.eq_iff, hab]

theorem kernelRankCoefficientSlot_injective (degree : D → ℕ)
    (e : A × Fin h ↪ G) (hh : 0 < h) :
    Function.Injective (kernelRankCoefficientSlot (B := B) degree e) := by
  intro a b he
  have hv := congrArg (fun q : BoundedCoefficientExponent (SamplerTupleIndex G B degree) h =>
    q.val (.inl (e (b, ⟨0, hh⟩)))) he
  rw [kernelRankCoefficientSlot_apply, kernelRankCoefficientSlot_apply] at hv
  by_contra hab
  simp [hab] at hv

theorem kernelRankCoefficientSlot_monomial {R : Type*} [CommSemiring R]
    (degree : D → ℕ) (e : A × Fin h ↪ G) (a : A) (c : R) :
    MvPolynomial.monomial (kernelRankCoefficientSlot (B := B) degree e a).val c =
      c • ∏ k ∈ kernelRankBlock degree e a, MvPolynomial.X k := by
  rw [kernelRankCoefficientSlot_eq_block_sum, MvPolynomial.monomial_sum_index,
    MvPolynomial.smul_eq_C_mul]
  rfl

theorem kernelRankCoefficientSlot_squarefree (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a : A) :
    SquarefreeExponent (kernelRankCoefficientSlot (B := B) degree e a).val := by
  intro k
  rw [kernelRankCoefficientSlot_eq_block_sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs <;> omega

theorem kernelRankCoefficientSlot_eq_squarefree [Fintype G] [Fintype D]
    [∀ d, Fintype (B d)] (degree : D → ℕ) (e : A × Fin h ↪ G) (a : A) :
    (kernelRankCoefficientSlot (B := B) degree e a).val =
      (SquarefreeIndex.ofFinset (kernelRankBlock degree e a)).val := by
  ext k
  rw [kernelRankCoefficientSlot_eq_block_sum, Finsupp.finsetSum_apply,
    SquarefreeIndex.ofFinset_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

theorem exists_kernelRankEmbedding [Fintype A] [Fintype G]
    (hcap : Fintype.card A * h ≤ Fintype.card G) : Nonempty (A × Fin h ↪ G) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcap

noncomputable def kernelRankEmbeddingOfCapacity [Fintype A] [Fintype G]
    (hcap : Fintype.card A * h ≤ Fintype.card G) : A × Fin h ↪ G :=
  Classical.choice (exists_kernelRankEmbedding hcap)

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {D G : Type*} {B : D → Type*}

abbrev SamplerLongVariables (inactive : D → Prop) (G : Type*) (B : D → Type*)
    (h : D → ℕ) :=
  SamplerTupleIndex G (fun d : {d // ¬ inactive d} => B d.val) (fun d => h d.val)

def samplerLongEmbedding (inactive : D → Prop) (h : D → ℕ) :
    SamplerLongVariables inactive G B h ↪ SamplerTupleIndex G B h :=
  Function.Embedding.sumMap (Function.Embedding.refl G)
    (Function.Embedding.sigmaMap (Function.Embedding.subtype (fun d => ¬ inactive d))
      (fun _ => Function.Embedding.refl _))

@[simp] theorem samplerLongEmbedding_common (inactive : D → Prop) (h : D → ℕ) (g : G) :
    samplerLongEmbedding (B := B) inactive h (.inl g) = .inl g := rfl

@[simp] theorem samplerLongEmbedding_dedicated (inactive : D → Prop) (h : D → ℕ)
    (d : {d // ¬ inactive d}) (b : B d.val) (v : Fin (h d.val)) :
    samplerLongEmbedding (G := G) inactive h (.inr ⟨d, b, v⟩) =
      .inr ⟨d.val, b, v⟩ := rfl

theorem samplerLongEmbedding_common_mem_range (inactive : D → Prop) (h : D → ℕ) (g : G) :
    (Sum.inl g : SamplerTupleIndex G B h) ∈ Set.range (samplerLongEmbedding inactive h) :=
  ⟨.inl g, rfl⟩

theorem samplerLongEmbedding_dedicated_mem_range (inactive : D → Prop) (h : D → ℕ)
    (d : D) (b : B d) (v : Fin (h d)) :
    (Sum.inr ⟨d, b, v⟩ : SamplerTupleIndex G B h) ∈
      Set.range (samplerLongEmbedding inactive h) ↔ ¬ inactive d := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with g | ⟨a, c, w⟩
    · simp only [samplerLongEmbedding_common, Sum.inl_ne_inr] at hk
    · have he : a.val = d := congrArg Sigma.fst (Sum.inr.inj hk)
      exact he ▸ a.property
  · intro hd
    exact ⟨.inr ⟨⟨d, hd⟩, b, v⟩, rfl⟩

theorem samplerLongEmbedding_block (inactive : D → Prop) (h : D → ℕ)
    (d : {d // ¬ inactive d}) (b : B d.val) :
    (canonicalRankBlock (G := G) (B := fun a : {a // ¬ inactive a} => B a.val)
      (fun a => h a.val) d b).map (samplerLongEmbedding inactive h) =
        canonicalRankBlock h d.val b := by
  simp only [canonicalRankBlock, Finset.map_map]
  congr 1

theorem samplerLongEmbedding_principalExponent (inactive : D → Prop) (h : D → ℕ)
    (d : {d // ¬ inactive d}) (b : B d.val) :
    ((principalCoefficientSlot (G := G) (B := fun a : {a // ¬ inactive a} => B a.val)
      (fun a => h a.val) d b).val).mapDomain (samplerLongEmbedding inactive h) =
        (principalCoefficientSlot h d.val b).val := by
  simp only [principalCoefficientSlot, canonicalPrincipalExponent, productBlockExponent,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, samplerLongEmbedding_dedicated]

section TopPart

variable {I J R : Type*} [CommRing R]

theorem homogeneousComponent_killCompl (f : J → I) (hf : Function.Injective f)
    (P : MvPolynomial I R) (r : ℕ) :
    homogeneousComponent r (killCompl hf P) = killCompl hf (homogeneousComponent r P) := by
  ext a
  simp only [coeff_homogeneousComponent, coeff_killCompl, Finsupp.degree_mapDomain]

theorem homogeneousComponent_polynomialTranslate_top (P : MvPolynomial I R)
    (v : I → R) (r : ℕ) (hP : P.totalDegree ≤ r) :
    homogeneousComponent r (polynomialTranslate v P) = homogeneousComponent r P := by
  ext a
  simp only [coeff_homogeneousComponent]
  split_ifs with ha
  · exact top_coeff_polynomialTranslate P v a (ha.symm ▸ hP)
  · rfl

theorem homogeneousComponent_restricted_translate_top (f : J → I)
    (hf : Function.Injective f) (P : MvPolynomial I R) (v : I → R)
    (r : ℕ) (hP : P.totalDegree ≤ r) :
    homogeneousComponent r (killCompl hf (polynomialTranslate v P)) =
      killCompl hf (homogeneousComponent r P) := by
  rw [homogeneousComponent_killCompl, homogeneousComponent_polynomialTranslate_top P v r hP]

theorem homogeneousComponent_conditionPolynomial_top (f : J → I)
    (hf : Function.Injective f) (P : MvPolynomial I R) (v : I → R)
    (r : ℕ) (hP : P.totalDegree ≤ r) :
    homogeneousComponent r (conditionPolynomial f hf v P) =
      killCompl hf (homogeneousComponent r P) :=
  homogeneousComponent_restricted_translate_top f hf P _ r hP

end TopPart

theorem samplerLong_principal_coefficient {R : Type*} [CommRing R]
    (inactive : D → Prop) (h : D → ℕ) (d : {d // ¬ inactive d}) (b : B d.val)
    (P : MvPolynomial (SamplerTupleIndex G B h) R)
    (v : SamplerTupleIndex G B h → R) (hP : P.totalDegree ≤ h d.val) :
    (conditionPolynomial (samplerLongEmbedding inactive h)
      (samplerLongEmbedding inactive h).injective v P).coeff
        (principalCoefficientSlot (G := G) (B := fun a : {a // ¬ inactive a} => B a.val)
          (fun a => h a.val) d b).val =
      P.coeff (principalCoefficientSlot h d.val b).val := by
  rw [coeff_conditionPolynomial_top, samplerLongEmbedding_principalExponent]
  simpa only [principalCoefficientSlot, canonicalPrincipalExponent_degree] using hP

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}

abbrev LayerSamplerLongVariables (inactive : LayerSamplerAxis I n → Prop)
    (G : Type*) (B : LayerSamplerAxis I n → Type*) :=
  SamplerLongVariables inactive G B (layerSamplerDegree I n)

def allocatedLongEmbedding (inactive : LayerSamplerAxis I n → Prop) :
    LayerSamplerLongVariables inactive G B ↪ LayerSamplerVariables G I n B :=
  samplerLongEmbedding inactive (layerSamplerDegree I n)

theorem allocatedLong_top_independent {R : Type*} [CommRing R]
    (inactive : LayerSamplerAxis I n → Prop)
    (P : MvPolynomial (LayerSamplerVariables G I n B) R)
    (v : LayerSamplerVariables G I n B → R) (j : Fin m)
    (hP : P.totalDegree ≤ j.val + 1) :
    homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v P) =
      killCompl (allocatedLongEmbedding inactive).injective
        (homogeneousComponent (j.val + 1) P) :=
  homogeneousComponent_conditionPolynomial_top _ _ P v _ hP

theorem allocatedLong_top_origin_independent {R : Type*} [CommRing R]
    (inactive : LayerSamplerAxis I n → Prop)
    (P : MvPolynomial (LayerSamplerVariables G I n B) R)
    (origin : LayerSamplerVariables G I n B → R) (j : Fin m)
    (hP : P.totalDegree ≤ j.val + 1) :
    homogeneousComponent (j.val + 1)
      (killCompl (allocatedLongEmbedding inactive).injective (polynomialTranslate origin P)) =
      killCompl (allocatedLongEmbedding inactive).injective
        (homogeneousComponent (j.val + 1) P) :=
  homogeneousComponent_restricted_translate_top _ _ P origin _ hP

theorem allocatedLongEmbedding_block (inactive : LayerSamplerAxis I n → Prop)
    (a : {a // ¬ inactive a}) (b : B a.val) :
    (canonicalRankBlock (G := G) (B := fun c : {c // ¬ inactive c} => B c.val)
      (fun c => c.val.1.val + 1) a b).map (allocatedLongEmbedding inactive) =
        allocatedRankBlock a.val b :=
  samplerLongEmbedding_block inactive (layerSamplerDegree I n) a b

theorem allocatedLong_principal_coefficient {R : Type*} [CommRing R]
    (inactive : LayerSamplerAxis I n → Prop) (a : {a // ¬ inactive a}) (b : B a.val)
    (P : MvPolynomial (LayerSamplerVariables G I n B) R)
    (v : LayerSamplerVariables G I n B → R) (hP : P.totalDegree ≤ a.val.1.val + 1) :
    (conditionPolynomial (allocatedLongEmbedding inactive)
      (allocatedLongEmbedding inactive).injective v P).coeff
        (principalCoefficientSlot (G := G) (B := fun c : {c // ¬ inactive c} => B c.val)
          (fun c => c.val.1.val + 1) a b).val =
      P.coeff (principalCoefficientSlot (layerSamplerDegree I n) a.val b).val :=
  samplerLong_principal_coefficient inactive (layerSamplerDegree I n) a b P v hP

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}

abbrev AllocatedDegreeActiveAxis (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :=
  {a : I j ⊕ Fin (n j) // ¬ inactive ⟨j, a⟩}

abbrev AllocatedDegreeRankOutput (E : Fin m → Type*)
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :=
  E j ⊕ AllocatedDegreeActiveAxis inactive j

def allocatedDegreeLongAxis (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (a : AllocatedDegreeActiveAxis inactive j) : {a // ¬ inactive a} :=
  ⟨⟨j, a.val⟩, a.property⟩

def allocatedDegreeRankBlock (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedDegreeRankOutput E inactive j → Fin L →
      Finset (LayerSamplerLongVariables inactive G B)
  | .inl _, l => kernelRankBlock (fun a : {a : LayerSamplerAxis I n // ¬ inactive a} => a.val.1.val + 1) kernel l
  | .inr a, l => canonicalRankBlock (fun a : {a : LayerSamplerAxis I n // ¬ inactive a} => a.val.1.val + 1)
      (allocatedDegreeLongAxis inactive j a) (block a l)

theorem allocatedDegreeRankBlock_card (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedDegreeRankOutput E inactive j) (l : Fin L) :
    (allocatedDegreeRankBlock (E := E) inactive j kernel block o l).card = j.val + 1 := by
  cases o with
  | inl e => exact kernelRankBlock_card _ _ _
  | inr a => exact canonicalRankBlock_card _ _ _

theorem allocatedDegreeRankBlock_disjoint (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedDegreeRankOutput E inactive j) :
    Pairwise (fun l q => Disjoint (allocatedDegreeRankBlock (E := E) inactive j kernel block o l)
      (allocatedDegreeRankBlock (E := E) inactive j kernel block o q)) := by
  cases o with
  | inl e => exact kernelRankBlock_pairwise_disjoint _ _
  | inr a =>
    intro l q hlq
    exact canonicalRankBlock_disjoint _ _ ((block a).injective.ne hlq)

def allocatedDegreeRankSelected (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedDegreeRankOutput E inactive j → Fin L → LayerSamplerLongVariables inactive G B
  | .inl _, l => .inl (kernel (l, 0))
  | .inr a, l => .inr ⟨allocatedDegreeLongAxis inactive j a, block a l, ⟨0, Nat.zero_lt_succ _⟩⟩

theorem allocatedDegreeRankSelected_mem (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedDegreeRankOutput E inactive j) (l : Fin L) :
    allocatedDegreeRankSelected inactive j kernel block o l ∈
      allocatedDegreeRankBlock (E := E) inactive j kernel block o l := by
  cases o with
  | inl e => exact (mem_kernelRankBlock _ _ _ _).mpr ⟨0, rfl⟩
  | inr a => exact (mem_canonicalRankBlock _ _ _ _).mpr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩

theorem allocatedDegreeRankBlock_deck_projection_disjoint
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (e : E j) (a : AllocatedDegreeActiveAxis inactive j) (l q : Fin L) :
    Disjoint (allocatedDegreeRankBlock (E := E) inactive j kernel block (.inl e) l)
      (allocatedDegreeRankBlock (E := E) inactive j kernel block (.inr a) q) :=
  kernelRankBlock_disjoint_canonicalRankBlock _ _ _ _ _

theorem allocatedDegreeRankOutput_card_le [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :
    Fintype.card (AllocatedDegreeRankOutput E inactive j) ≤
      Fintype.card (E j) + Fintype.card (I j) + n j := by
  change Fintype.card (E j ⊕ AllocatedDegreeActiveAxis inactive j) ≤ _
  rw [Fintype.card_sum, add_assoc]
  apply Nat.add_le_add_left
  exact (Fintype.card_subtype_le _).trans_eq (by
    simp only [Fintype.card_sum, Fintype.card_fin])

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial VectorPolynomial
open scoped BigOperators Classical

variable {D G R : Type*} {B : D → Type*} [Fintype D] [Fintype G]
    [∀ d, Fintype (B d)] [CommRing R]

noncomputable def canonicalPrincipalSubblockSlot (h : D → ℕ) (d : D) {J : ℕ}
    (block : Fin J ↪ B d) :
    Fin J → BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) :=
  fun j => principalCoefficientSlot h d (block j)

omit [Fintype D] [Fintype G] [∀ d, Fintype (B d)] in
theorem canonicalPrincipalSubblockSlot_injective (h : D → ℕ) (d : D) (hd : 0 < h d)
    {J : ℕ} (block : Fin J ↪ B d) :
    Function.Injective (canonicalPrincipalSubblockSlot (G := G) h d block) :=
  (principalCoefficientSlot_injective h d hd).comp block.injective

omit [Fintype D] [Fintype G] [∀ d, Fintype (B d)] in
theorem canonicalPrincipalSubblockSlot_degree (h : D → ℕ) (d : D) {J : ℕ}
    (block : Fin J ↪ B d) (j : Fin J) :
    (canonicalPrincipalSubblockSlot (G := G) h d block j).val.degree = h d :=
  canonicalPrincipalExponent_degree h d (block j)

noncomputable def canonicalSelectedTopResidual (h : D → ℕ) (d : D) {J : ℕ}
    (block : Fin J ↪ B d)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → R) :
    MvPolynomial (SamplerTupleIndex G B h) R :=
  homogeneousComponent (h d) (modularUnselectedCoefficientPolynomial (h d)
    (canonicalPrincipalSubblockSlot h d block) fixed)

theorem canonicalBoundedCoefficient_selected_top (h : D → ℕ) (d : D) (hd : 0 < h d)
    {J : ℕ} (block : Fin J ↪ B d)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → R)
    (c : Fin J → R) :
    homogeneousComponent (h d) (modularBoundedCoefficientPolynomial (h d)
      (Function.extend (canonicalPrincipalSubblockSlot h d block) c fixed)) =
      canonicalSelectedTopResidual h d block fixed +
        ∑ j, c j • ∏ k ∈ canonicalRankBlock h d (block j), X k := by
  rw [modularBoundedCoefficientPolynomial_selected_top (h d) _
    (canonicalPrincipalSubblockSlot_injective h d hd block)
    (canonicalPrincipalSubblockSlot_degree h d block)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [canonicalPrincipalSubblockSlot, principalCoefficientSlot_monomial, smul_eq_C_mul]

omit [Fintype D] [Fintype G] [∀ d, Fintype (B d)] in

theorem samplerLong_killCompl_principal_monomial (inactive : D → Prop) (h : D → ℕ)
    (d : {d // ¬ inactive d}) (b : B d.val) (c : R) :
    killCompl (samplerLongEmbedding (G := G) inactive h).injective
      (monomial (principalCoefficientSlot h d.val b).val c) =
      c • ∏ k ∈ canonicalRankBlock (G := G)
        (B := fun a : {a // ¬ inactive a} => B a.val) (fun a => h a.val) d b, X k := by
  rw [← samplerLongEmbedding_principalExponent inactive h d b,
    killCompl_monomial_mapDomain, principalCoefficientSlot_monomial, smul_eq_C_mul]

noncomputable def canonicalSelectedLongTopResidual (inactive : D → Prop) (h : D → ℕ)
    (d : {d // ¬ inactive d}) {J : ℕ} (block : Fin J ↪ B d.val)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d.val) → R) :
    MvPolynomial (SamplerLongVariables inactive G B h) R :=
  killCompl (samplerLongEmbedding inactive h).injective
    (canonicalSelectedTopResidual h d.val block fixed)

theorem canonicalBoundedCoefficient_selected_long_top (inactive : D → Prop) (h : D → ℕ)
    (d : {d // ¬ inactive d}) (hd : 0 < h d.val) {J : ℕ} (block : Fin J ↪ B d.val)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d.val) → R)
    (c : Fin J → R) (v : SamplerTupleIndex G B h → R) :
    homogeneousComponent (h d.val)
      (conditionPolynomial (samplerLongEmbedding inactive h)
        (samplerLongEmbedding inactive h).injective v
        (modularBoundedCoefficientPolynomial (h d.val)
          (Function.extend (canonicalPrincipalSubblockSlot h d.val block) c fixed))) =
      canonicalSelectedLongTopResidual inactive h d block fixed +
        ∑ j, c j • ∏ k ∈ canonicalRankBlock (G := G)
          (B := fun a : {a // ¬ inactive a} => B a.val)
          (fun a => h a.val) d (block j), X k := by
  have hdegree : (modularBoundedCoefficientPolynomial (h d.val)
      (Function.extend (canonicalPrincipalSubblockSlot h d.val block) c fixed)).totalDegree ≤
        h d.val := by
    apply totalDegree_finsetSum_le
    intro e _
    exact (totalDegree_monomial_le e.val _).trans e.property
  rw [homogeneousComponent_conditionPolynomial_top _ _ _ v (h d.val) hdegree,
    modularBoundedCoefficientPolynomial_selected_top (h d.val) _
      (canonicalPrincipalSubblockSlot_injective h d.val hd block)
      (canonicalPrincipalSubblockSlot_degree h d.val block), map_add, map_sum]
  change canonicalSelectedLongTopResidual inactive h d block fixed + _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact samplerLong_killCompl_principal_monomial inactive h d (block j) (c j)

theorem canonicalBoundedInteger_selected_long_top (N : ℕ) (inactive : D → Prop)
    (h : D → ℕ) (d : {d // ¬ inactive d}) (hd : 0 < h d.val)
    {J : ℕ} (block : Fin J ↪ B d.val)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d.val) → ℤ)
    (c : Fin J → ℤ) (v : SamplerTupleIndex G B h → ZMod N) :
    homogeneousComponent (h d.val)
      (conditionPolynomial (samplerLongEmbedding inactive h)
        (samplerLongEmbedding inactive h).injective v
        ((integerMonomialArrayPolynomial Subtype.val
          (Function.extend (canonicalPrincipalSubblockSlot h d.val block) c fixed)).map
            (Int.castRingHom (ZMod N)))) =
      canonicalSelectedLongTopResidual inactive h d block (fun e => (fixed e : ZMod N)) +
        ∑ j, (c j : ZMod N) • ∏ k ∈ canonicalRankBlock (G := G)
          (B := fun a : {a // ¬ inactive a} => B a.val)
          (fun a => h a.val) d (block j), X k := by
  rw [← modularBoundedCoefficientPolynomial_integer_reduce]
  have hi := canonicalPrincipalSubblockSlot_injective (G := G) h d.val hd block
  have he : (fun e => ((Function.extend (canonicalPrincipalSubblockSlot h d.val block)
      c fixed e : ℤ) : ZMod N)) =
      Function.extend (canonicalPrincipalSubblockSlot h d.val block)
        (fun j => (c j : ZMod N)) (fun e => (fixed e : ZMod N)) := by
    funext e
    by_cases he : e ∈ Set.range (canonicalPrincipalSubblockSlot (G := G) h d.val block)
    · obtain ⟨j, rfl⟩ := he
      simp only [hi.extend_apply]
    · simp only [Function.extend_apply' _ _ _ he]
  rw [he]
  exact canonicalBoundedCoefficient_selected_long_top inactive h d hd block
    (fun e => (fixed e : ZMod N)) (fun j => (c j : ZMod N)) v

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]

theorem allocatedBoundedCoefficient_selected_long_top
    (inactive : LayerSamplerAxis I n → Prop) (a : {a // ¬ inactive a})
    {J : ℕ} (block : Fin J ↪ B a.val)
    (fixed : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (a.val.1.val + 1) → R)
    (c : Fin J → R) (v : LayerSamplerVariables G I n B → R) :
    homogeneousComponent (a.val.1.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (modularBoundedCoefficientPolynomial (a.val.1.val + 1)
          (Function.extend (canonicalPrincipalSubblockSlot (layerSamplerDegree I n) a.val block)
            c fixed))) =
      canonicalSelectedLongTopResidual inactive (layerSamplerDegree I n) a block fixed +
        ∑ j, c j • ∏ k ∈ canonicalRankBlock (G := G)
          (B := fun b : {b // ¬ inactive b} => B b.val)
          (fun b => b.val.1.val + 1) a (block j), X k :=
  canonicalBoundedCoefficient_selected_long_top inactive (layerSamplerDegree I n) a
    (Nat.zero_lt_succ _) block fixed c v

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}

abbrev SpatialDegreeOutput (X : Type*) (j : Fin m) := {_x : X // j.val = 0}

abbrev AllocatedTaggedRankOutput (X : Type*) (E : Fin m → Type*)
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :=
  SpatialDegreeOutput X j ⊕ AllocatedDegreeRankOutput E inactive j

def allocatedSpatialRankBlock (inactive : LayerSamplerAxis I n → Prop)
    {L : ℕ} (spatial : Fin L ↪ G) (l : Fin L) :
    Finset (LayerSamplerLongVariables inactive G B) :=
  {.inl (spatial l)}

def allocatedTaggedRankBlock (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedTaggedRankOutput X E inactive j → Fin L →
      Finset (LayerSamplerLongVariables inactive G B)
  | .inl _, l => allocatedSpatialRankBlock inactive spatial l
  | .inr o, l => allocatedDegreeRankBlock inactive j kernel block o l

theorem allocatedTaggedRankBlock_card (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedTaggedRankOutput X E inactive j) (l : Fin L) :
    (allocatedTaggedRankBlock inactive j spatial kernel block o l).card = j.val + 1 := by
  cases o with
  | inl x => simp only [allocatedTaggedRankBlock, allocatedSpatialRankBlock,
      Finset.card_singleton, x.property, zero_add]
  | inr o => exact allocatedDegreeRankBlock_card inactive j kernel block o l

theorem allocatedTaggedRankBlock_disjoint (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedTaggedRankOutput X E inactive j) :
    Pairwise (fun l q => Disjoint (allocatedTaggedRankBlock inactive j spatial kernel block o l)
      (allocatedTaggedRankBlock inactive j spatial kernel block o q)) := by
  cases o with
  | inl x =>
    intro l q hlq
    apply Finset.disjoint_singleton.mpr
    exact fun he => hlq (spatial.injective (Sum.inl.inj he))
  | inr o => exact allocatedDegreeRankBlock_disjoint inactive j kernel block o

def allocatedTaggedRankSelected (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedTaggedRankOutput X E inactive j → Fin L → LayerSamplerLongVariables inactive G B
  | .inl _, l => .inl (spatial l)
  | .inr o, l => allocatedDegreeRankSelected inactive j kernel block o l

theorem allocatedTaggedRankSelected_mem (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    {L : ℕ} (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedTaggedRankOutput X E inactive j) (l : Fin L) :
    allocatedTaggedRankSelected inactive j spatial kernel block o l ∈
      allocatedTaggedRankBlock inactive j spatial kernel block o l := by
  cases o with
  | inl x => exact Finset.mem_singleton_self _
  | inr o => exact allocatedDegreeRankSelected_mem inactive j kernel block o l

theorem allocatedSpatialRankBlock_product {R : Type*} [CommSemiring R]
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G) (l : Fin L) :
    (∏ k ∈ allocatedSpatialRankBlock (B := B) inactive spatial l,
      MvPolynomial.X k : MvPolynomial (LayerSamplerLongVariables inactive G B) R) =
        MvPolynomial.X (.inl (spatial l)) := by
  rw [allocatedSpatialRankBlock, Finset.prod_singleton]

theorem spatialDegreeOutput_card [Fintype X] (j : Fin m) :
    Fintype.card (SpatialDegreeOutput X j) = if j.val = 0 then Fintype.card X else 0 := by
  rw [Fintype.card_subtype]
  by_cases hj : j.val = 0 <;> simp only [hj, ite_true, ite_false, Finset.filter_true,
    Finset.filter_false, Finset.card_univ, Finset.card_empty]

theorem allocatedTaggedRankOutput_card_le [Fintype X]
    [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :
    Fintype.card (AllocatedTaggedRankOutput X E inactive j) ≤
      Fintype.card X + (Fintype.card (E j) + Fintype.card (I j) + n j) := by
  change Fintype.card (SpatialDegreeOutput X j ⊕ AllocatedDegreeRankOutput E inactive j) ≤ _
  rw [Fintype.card_sum]
  exact Nat.add_le_add (Fintype.card_subtype_le _) (allocatedDegreeRankOutput_card_le (E := E) inactive j)

theorem spatialDegreeOutput_sum_card [Fintype X] (hm : 0 < m) :
    (∑ j : Fin m, Fintype.card (SpatialDegreeOutput X j)) = Fintype.card X := by
  simp_rw [spatialDegreeOutput_card]
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · rfl
  · intro j _ hj
    have hne : j.val ≠ 0 := fun he => hj (Fin.ext he)
    simp only [hne, ite_false]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

theorem allocatedTaggedRankOutput_sum_card_le [Fintype X]
    [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] (hm : 0 < m)
    (inactive : LayerSamplerAxis I n → Prop) :
    (∑ j : Fin m, Fintype.card (AllocatedTaggedRankOutput X E inactive j)) ≤
      Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + Fintype.card (I j) + n j) := by
  simp only [AllocatedTaggedRankOutput, Fintype.card_sum, Finset.sum_add_distrib]
  rw [spatialDegreeOutput_sum_card hm]
  simpa only [AllocatedDegreeRankOutput, Fintype.card_sum, Finset.sum_add_distrib] using
    Nat.add_le_add_left (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      allocatedDegreeRankOutput_card_le (E := E) inactive j)) (Fintype.card X)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}

abbrev AllocatedCongruenceIntegerAxis (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :=
  {i : Fin (n j) // ¬ inactive ⟨j, Sum.inr i⟩}

abbrev AllocatedCongruenceRankOutput (X : Type*) (E : Fin m → Type*)
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :=
  SpatialDegreeOutput X j ⊕ (E j ⊕ AllocatedCongruenceIntegerAxis inactive j)

def allocatedCongruenceIntegerEmbedding (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :
    AllocatedCongruenceIntegerAxis inactive j ↪ AllocatedDegreeActiveAxis inactive j where
  toFun i := ⟨Sum.inr i.val, i.property⟩
  inj' := by
    intro i k he
    apply Subtype.ext
    exact Sum.inr.inj (congrArg Subtype.val he)

def allocatedCongruenceOutputEmbedding (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :
    AllocatedCongruenceRankOutput X E inactive j ↪ AllocatedTaggedRankOutput X E inactive j :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    (Function.Embedding.sumMap (Function.Embedding.refl _)
      (allocatedCongruenceIntegerEmbedding inactive j))

@[simp] theorem allocatedCongruenceOutputEmbedding_spatial
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) (x : SpatialDegreeOutput X j) :
    allocatedCongruenceOutputEmbedding (E := E) inactive j (.inl x) = .inl x := rfl

@[simp] theorem allocatedCongruenceOutputEmbedding_deck
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) (e : E j) :
    allocatedCongruenceOutputEmbedding (X := X) inactive j (.inr (.inl e)) = .inr (.inl e) := rfl

@[simp] theorem allocatedCongruenceOutputEmbedding_integer
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) (i : AllocatedCongruenceIntegerAxis inactive j) :
    allocatedCongruenceOutputEmbedding (X := X) (E := E) inactive j (.inr (.inr i)) =
      .inr (.inr ⟨Sum.inr i.val, i.property⟩) := rfl

theorem allocatedCongruenceRankOutput_card_le [Fintype X] [∀ j, Fintype (E j)]
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :
    Fintype.card (AllocatedCongruenceRankOutput X E inactive j) ≤
      Fintype.card (SpatialDegreeOutput X j) + (Fintype.card (E j) + n j) := by
  change Fintype.card (SpatialDegreeOutput X j ⊕
    (E j ⊕ AllocatedCongruenceIntegerAxis inactive j)) ≤ _
  simp only [Fintype.card_sum]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le
    (fun i : Fin (n j) => ¬ inactive ⟨j, Sum.inr i⟩)

theorem allocatedCongruenceRankOutput_sum_card_le [Fintype X] [∀ j, Fintype (E j)]
    (hm : 0 < m) (inactive : LayerSamplerAxis I n → Prop) :
    (∑ j : Fin m, Fintype.card (AllocatedCongruenceRankOutput X E inactive j)) ≤
      Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) := by
  calc
    _ ≤ ∑ j : Fin m,
        (Fintype.card (SpatialDegreeOutput X j) + (Fintype.card (E j) + n j)) :=
      Finset.sum_le_sum (fun j _ => allocatedCongruenceRankOutput_card_le inactive j)
    _ = _ := by rw [Finset.sum_add_distrib, spatialDegreeOutput_sum_card hm]

theorem allocatedCongruenceRankOutput_sum_card_le_uniform [Fintype X] [∀ j, Fintype (E j)]
    (hm : 0 < m) (inactive : LayerSamplerAxis I n → Prop) (M : ℕ)
    (hM : ∀ j, Fintype.card (E j) + n j ≤ M) :
    (∑ j : Fin m, Fintype.card (AllocatedCongruenceRankOutput X E inactive j)) ≤
      Fintype.card X + m * M := by
  apply (allocatedCongruenceRankOutput_sum_card_le hm inactive).trans
  apply Nat.add_le_add_left
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM j)

theorem preparedCongruenceRankOutput_sum_card_le {X₀ J₀ : Type}
    [Fintype X] [∀ j, Fintype (E j)] (prep : RankPreparationFamily X₀ J₀ m)
    (hm : 0 < m)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) → Prop)
    {M : ℕ} (hM : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hE : ∀ j, Fintype.card (E j) ≤ Fintype.card (PreparedSamplerContinuous prep j)) :
    (∑ j : Fin m, Fintype.card (AllocatedCongruenceRankOutput X E inactive j)) ≤
      Fintype.card X + m * M := by
  apply allocatedCongruenceRankOutput_sum_card_le_uniform hm inactive M
  intro j
  calc
    Fintype.card (E j) + preparedSamplerTransverse prep j ≤
        Fintype.card (PreparedSamplerContinuous prep j) + preparedSamplerTransverse prep j :=
      Nat.add_le_add_right (hE j) _
    _ = Fintype.card (prep j).Coord := preparedSampler_axis_card prep j
    _ ≤ M := hM j

theorem preparedCongruenceRankOutput_sum_card_fin_le {X₀ J₀ : Type} {nX : ℕ}
    [∀ j, Fintype (E j)] (prep : RankPreparationFamily X₀ J₀ m)
    (hm : 0 < m)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) → Prop)
    {M : ℕ} (hM : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hE : ∀ j, Fintype.card (E j) ≤ Fintype.card (PreparedSamplerContinuous prep j)) :
    (∑ j : Fin m, Fintype.card (AllocatedCongruenceRankOutput (Fin nX) E inactive j)) ≤
      nX + m * M := by
  simpa only [Fintype.card_fin] using
    preparedCongruenceRankOutput_sum_card_le (X := Fin nX) prep hm inactive hM hE

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularDesignatedCoefficientMarkov
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

noncomputable def designatedRankFailureProbability {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (N n : ℕ) [NeZero N] (S : A → Finset I)
    (Q : MvPolynomial I (ZMod N)) (unit : A → (ZMod N)ˣ) (c : A → ZMod N) : ℝ :=
  𝔼 u : Fin n → I → ZMod N,
    if polynomialLinearRow (polynomialIterDifference n
      (Q + ∑ b, ((unit b : ZMod N) * c b) • ∏ i ∈ S b, X i) u) = 0 then 1 else 0

theorem designatedRankFailureProbability_nonneg {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (N n : ℕ) [NeZero N] (S : A → Finset I)
    (Q : MvPolynomial I (ZMod N)) (unit : A → (ZMod N)ˣ) (c : A → ZMod N) :
    0 ≤ designatedRankFailureProbability N n S Q unit c :=
  Finset.expect_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem designatedRankFailureProbability_mean_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {p a n s : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (hns : n + 1 ≤ s) (S : A → Finset I) (hcard : ∀ b, (S b).card = n + 1)
    (hdisjoint : Pairwise (fun b c => Disjoint (S b) (S c)))
    (Q : MvPolynomial I (ZMod (p ^ a))) (unit : A → (ZMod (p ^ a))ˣ) :
    (FiniteProbabilityWeights.uniform (A → ZMod (p ^ a))).mean
      (designatedRankFailureProbability (p ^ a) n S Q unit) ≤
        ((s : ℝ) * ((p : ℝ) ^ a) ^ (-modularRankSmallBallExponent s)) ^ Fintype.card A := by
  rw [FiniteProbabilityWeights.uniform_mean]
  have h := designatedPolynomial_expected_rank_failure_le hp ha S hcard hdisjoint Q unit
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  exact modularRank_tag_cost_le hns (by exact_mod_cast hp.one_lt.le)

theorem designatedRankFailureProbability_markov {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {p a n s : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (hns : n + 1 ≤ s) (S : A → Finset I) (hcard : ∀ b, (S b).card = n + 1)
    (hdisjoint : Pairwise (fun b c => Disjoint (S b) (S c)))
    (Q : MvPolynomial I (ZMod (p ^ a))) (unit : A → (ZMod (p ^ a))ˣ) (C : ℝ) :
    (FiniteProbabilityWeights.uniform (A → ZMod (p ^ a))).eventProbability
      (fun c => ((p : ℝ) ^ a) ^ (-C) < designatedRankFailureProbability (p ^ a) n S Q unit c) ≤
        ((p : ℝ) ^ a) ^ C *
          ((s : ℝ) * ((p : ℝ) ^ a) ^ (-modularRankSmallBallExponent s)) ^ Fintype.card A := by
  have hq : 0 < (p : ℝ) ^ a := pow_pos (by exact_mod_cast hp.pos) _
  have h := finiteProbability_rank_markov
    (FiniteProbabilityWeights.uniform (A → ZMod (p ^ a)))
    (designatedRankFailureProbability (p ^ a) n S Q unit)
    (designatedRankFailureProbability_nonneg (p ^ a) n S Q unit) (C := C) hq
  exact h.trans (mul_le_mul_of_nonneg_left
    (designatedRankFailureProbability_mean_le hp ha hns S hcard hdisjoint Q unit)
    (Real.rpow_nonneg hq.le _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SpatialMatrixBlockWideProbability
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

noncomputable def spatialRankExponent {K : Type*} : Option K → K →₀ ℕ
  | none => 0
  | some k => Finsupp.single k 1

noncomputable def spatialRankPolynomial {K R : Type*} [Fintype K] [CommRing R]
    (c : Option K → R) : MvPolynomial K R :=
  ∑ e, monomial (spatialRankExponent e) (c e)

theorem spatialRankPolynomial_degree {K R : Type*} [Fintype K] [CommRing R]
    (c : Option K → R) : (spatialRankPolynomial c).totalDegree ≤ 1 := by
  unfold spatialRankPolynomial
  apply totalDegree_finsetSum_le
  intro e _
  apply (totalDegree_monomial_le _ _).trans
  cases e <;> simp [spatialRankExponent]

theorem spatialRankPolynomial_eq {K R : Type*} [Fintype K] [CommRing R]
    (c : Option K → R) :
    spatialRankPolynomial c = C (c none) + ∑ k, C (c (some k)) * X k := by
  rw [spatialRankPolynomial, Fintype.sum_option]
  simp only [spatialRankExponent, monomial_zero', C_mul_X_eq_monomial]

theorem spatialRankPolynomial_actual_eval {K X : Type*} [Fintype K]
    (base : X → ℤ) (noise : Option K × X → ℤ) (x : X) (t : K → ℤ) :
    MvPolynomial.eval t (C (base x) + spatialRankPolynomial (fun e => noise (e,x))) =
      BooleanCubeKernel.jointIntegerPhysicalSite t (base, noise) x := by
  rw [spatialRankPolynomial_eq]
  simp only [map_add, eval_C, map_sum, map_mul, eval_X]
  simp only [BooleanCubeKernel.jointIntegerPhysicalSite, Pi.add_apply,
    BooleanCubeKernel.integerPhysicalSite]
  congr 1
  simp only [mul_comm]

theorem spatialRankPolynomial_top {K R : Type*} [Fintype K] [CommRing R]
    (base : R) (c : Option K → R) :
    homogeneousComponent 1 (C base + spatialRankPolynomial c) =
      ∑ k, C (c (some k)) * X k := by
  rw [spatialRankPolynomial_eq, map_add, map_add, map_sum]
  have hc (r : R) : homogeneousComponent 1 (C r : MvPolynomial K R) = 0 :=
    homogeneousComponent_eq_zero 1 (C r) (by simp)
  simp only [hc, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [C_mul_X_eq_monomial]
  exact homogeneousComponent_eq_self (isHomogeneous_monomial _ (by simp))

def spatialKernelRankSlot {G P A : Type*} (e : A ↪ G) (a : A) : Option (G ⊕ P) :=
  some (.inl (e a))

theorem spatialKernelRankSlot_injective {G P A : Type*} (e : A ↪ G) :
    Function.Injective (spatialKernelRankSlot (P := P) e) := by
  intro a b hab
  exact e.injective (Sum.inl.inj (Option.some.inj hab))

private theorem spatial_kernel_selected_sum {G P A R : Type*}
    [Fintype A] [CommRing R] (e : A ↪ G) (c : A → R) :
    (∑ a, monomial (spatialRankExponent (spatialKernelRankSlot (P := P) e a)) (c a) :
      MvPolynomial (G ⊕ P) R) = ∑ a, c a • X (.inl (e a)) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_eq_C_mul, C_mul_X_eq_monomial]
  rfl

private theorem spatial_kernel_selected_raw {G P A R : Type*}
    [Fintype G] [Fintype P] [Fintype A] [CommRing R]
    (e : A ↪ G) (fixed : Option (G ⊕ P) → R) (c : A → R) :
    spatialRankPolynomial (Function.extend (spatialKernelRankSlot e) c fixed) =
      (∑ d ∈ Finset.univ.filter (fun d => d ∉ Set.range (spatialKernelRankSlot (P := P) e)),
        monomial (spatialRankExponent d) (fixed d)) +
      ∑ a, monomial (spatialRankExponent (spatialKernelRankSlot (P := P) e a)) (c a) := by
  unfold spatialRankPolynomial
  convert modularMonomialArrayPolynomial_selected (E := Option (G ⊕ P))
    (K := G ⊕ P) (R := R) (A := A) spatialRankExponent
    (spatialKernelRankSlot e) (spatialKernelRankSlot_injective (P := P) e) fixed c using 1
  congr 1
  apply Finset.sum_congr
  · congr 1
  · intro d _
    rfl

theorem spatialRankPolynomial_kernel_selected {G P A R : Type*}
    [Fintype G] [Fintype P] [Fintype A] [CommRing R]
    (e : A ↪ G) (fixed : Option (G ⊕ P) → R) (c : A → R) :
    spatialRankPolynomial (Function.extend (spatialKernelRankSlot e) c fixed) =
      (∑ d ∈ Finset.univ.filter (fun d => d ∉ Set.range (spatialKernelRankSlot (P := P) e)),
        monomial (spatialRankExponent d) (fixed d)) +
      ∑ a, c a • (X (.inl (e a)) : MvPolynomial (G ⊕ P) R) := by
  rw [spatial_kernel_selected_raw e fixed c, spatial_kernel_selected_sum e c]

theorem spatialRankPolynomial_kernel_selected_top {G P A R : Type*}
    [Fintype G] [Fintype P] [Fintype A] [CommRing R]
    (e : A ↪ G) (fixed : Option (G ⊕ P) → R) (c : A → R) :
    homogeneousComponent 1 (spatialRankPolynomial (Function.extend (spatialKernelRankSlot e) c fixed)) =
      homogeneousComponent 1
        (∑ d ∈ Finset.univ.filter (fun d => d ∉ Set.range (spatialKernelRankSlot (P := P) e)),
          monomial (spatialRankExponent d) (fixed d)) +
      ∑ a, c a • (X (.inl (e a)) : MvPolynomial (G ⊕ P) R) := by
  rw [spatialRankPolynomial_kernel_selected e fixed c, map_add]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_eq_C_mul, C_mul_X_eq_monomial]
  exact homogeneousComponent_eq_self (isHomogeneous_monomial _ (by simp))

end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {D G A R : Type*} {B : D → Type*} [CommRing R]

theorem samplerLong_killCompl_common (inactive : D → Prop) (h : D → ℕ) (g : G) :
    killCompl (samplerLongEmbedding (B := B) inactive h).injective
      (X (.inl g) : MvPolynomial (SamplerTupleIndex G B h) R) = X (.inl g) := by
  change killCompl (samplerLongEmbedding (B := B) inactive h).injective
    (X (samplerLongEmbedding inactive h (.inl g))) = _
  rw [← rename_X, killCompl_rename_app]

theorem spatialRankPolynomial_kernel_selected_long
    [Fintype D] [Fintype G] [∀ d, Fintype (B d)] [Fintype A]
    (inactive : D → Prop) (h : D → ℕ) (e : A ↪ G)
    (fixed : Option (SamplerTupleIndex G B h) → R) (c : A → R)
    (v : SamplerTupleIndex G B h → R) :
    homogeneousComponent 1
      (conditionPolynomial (samplerLongEmbedding inactive h)
        (samplerLongEmbedding inactive h).injective v
        (spatialRankPolynomial (Function.extend (spatialKernelRankSlot e) c fixed))) =
      killCompl (samplerLongEmbedding inactive h).injective
        (homogeneousComponent 1
          (∑ d ∈ Finset.univ.filter
            (fun d => d ∉ Set.range (spatialKernelRankSlot (P := PrincipalTupleIndex B h) e)),
            MvPolynomial.monomial (spatialRankExponent d) (fixed d))) +
      ∑ a, c a • (X (.inl (e a)) : MvPolynomial (SamplerLongVariables inactive G B h) R) := by
  rw [homogeneousComponent_conditionPolynomial_top _ _ _ v 1
    (spatialRankPolynomial_degree _), spatialRankPolynomial_kernel_selected_top, map_add]
  apply congrArg₂ (fun P Q => P + Q)
  · apply congrArg (killCompl (samplerLongEmbedding inactive h).injective)
    apply congrArg (homogeneousComponent 1)
    apply Finset.sum_congr
    · exact Finset.filter_congr_decidable _ _ _
    · intro d _
      rfl
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, samplerLong_killCompl_common]

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}

theorem allocatedSpatialRankPolynomial_kernel_selected_long
    [∀ j, Fintype (I j)] [Fintype G] [∀ d, Fintype (B d)] [Fintype A]
    (inactive : LayerSamplerAxis I n → Prop) (e : A ↪ G)
    (fixed : Option (LayerSamplerVariables G I n B) → R) (c : A → R)
    (v : LayerSamplerVariables G I n B → R) :
    homogeneousComponent 1
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (spatialRankPolynomial (Function.extend (spatialKernelRankSlot e) c fixed))) =
      killCompl (allocatedLongEmbedding inactive).injective
        (homogeneousComponent 1
          (∑ d ∈ Finset.univ.filter (fun d => d ∉ Set.range
            (spatialKernelRankSlot (P := PrincipalTupleIndex B (layerSamplerDegree I n)) e)),
            MvPolynomial.monomial (spatialRankExponent d) (fixed d))) +
      ∑ a, c a • (X (.inl (e a)) : MvPolynomial (LayerSamplerLongVariables inactive G B) R) := by
  convert spatialRankPolynomial_kernel_selected_long inactive (layerSamplerDegree I n) e fixed c v using 1
  · rfl
  · apply congrArg₂ (fun P Q => P + Q)
    · apply congrArg (killCompl (allocatedLongEmbedding inactive).injective)
      apply congrArg (homogeneousComponent 1)
      apply Finset.sum_congr
      · congr 1
      · intro d _
        rfl
    · rfl

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

def spatialNoiseRankSlot {G P A X : Type*} (e : A ↪ G) :
    A × X → Option (G ⊕ P) × X :=
  fun ax => (spatialKernelRankSlot e ax.1, ax.2)

theorem spatialNoiseRankSlot_injective {G P A X : Type*} (e : A ↪ G) :
    Function.Injective (spatialNoiseRankSlot (P := P) (X := X) e) := by
  intro a b hab
  apply Prod.ext
  · exact spatialKernelRankSlot_injective e (congrArg (fun z : Option (G ⊕ P) × X => z.1) hab)
  · exact congrArg (fun z : Option (G ⊕ P) × X => z.2) hab

noncomputable def resampleSpatialRankNoise {G P A X R : Type*} (e : A ↪ G)
    (fixed : Option (G ⊕ P) × X → R) (c : X → A → R) :
    Option (G ⊕ P) × X → R :=
  Function.extend (spatialNoiseRankSlot e) (fun ax => c ax.2 ax.1) fixed

theorem resampleSpatialRankNoise_coordinate {G P A X R : Type*} (e : A ↪ G)
    (fixed : Option (G ⊕ P) × X → R) (c : X → A → R) (x : X) :
    (fun d => resampleSpatialRankNoise e fixed c (d,x)) =
      Function.extend (spatialKernelRankSlot e) (c x) (fun d => fixed (d,x)) := by
  funext d
  by_cases hd : d ∈ Set.range (spatialKernelRankSlot (P := P) e)
  · obtain ⟨a, rfl⟩ := hd
    change Function.extend (spatialNoiseRankSlot e) (fun ax => c ax.2 ax.1)
      fixed (spatialNoiseRankSlot e (a,x)) = _
    rw [(spatialNoiseRankSlot_injective e).extend_apply,
      (spatialKernelRankSlot_injective e).extend_apply]
  · have hdx : (d,x) ∉ Set.range (spatialNoiseRankSlot (P := P) (X := X) e) := by
      rintro ⟨⟨a,y⟩, h⟩
      exact hd ⟨a, congrArg Prod.fst h⟩
    simp only [resampleSpatialRankNoise, Function.extend_apply' _ _ _ hdx,
      Function.extend_apply' _ _ _ hd]

theorem spatialRankNoise_selected_top {G P A X R : Type*}
    [Fintype G] [Fintype P] [Fintype A] [CommRing R]
    (e : A ↪ G) (fixed : Option (G ⊕ P) × X → R) (c : X → A → R) (x : X) :
    homogeneousComponent 1
      (spatialRankPolynomial (fun d => resampleSpatialRankNoise e fixed c (d,x))) =
      homogeneousComponent 1
        (∑ d ∈ Finset.univ.filter (fun d => d ∉ Set.range (spatialKernelRankSlot (P := P) e)),
          monomial (spatialRankExponent d) (fixed (d,x))) +
      ∑ a, c x a • (MvPolynomial.X (.inl (e a)) : MvPolynomial (G ⊕ P) R) := by
  rw [resampleSpatialRankNoise_coordinate]
  exact spatialRankPolynomial_kernel_selected_top e (fun d => fixed (d,x)) (c x)

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {K J R : Type*} [Fintype K] [CommRing R]

theorem spatialRankPolynomial_top_congr (f g : Option K → R)
    (hfg : ∀ k, f (some k) = g (some k)) :
    homogeneousComponent 1 (spatialRankPolynomial f) =
      homogeneousComponent 1 (spatialRankPolynomial g) := by
  have hf := spatialRankPolynomial_top (0 : R) f
  have hg := spatialRankPolynomial_top (0 : R) g
  simp only [map_zero, zero_add] at hf hg
  rw [hf, hg]
  apply Finset.sum_congr rfl
  intro k _
  rw [hfg k]

theorem spatialRankPolynomial_conditioned_top_congr (e : J ↪ K)
    (f g : Option K → R) (hfg : ∀ k, f (some k) = g (some k))
    (v w : K → R) :
    homogeneousComponent 1 (conditionPolynomial e e.injective v (spatialRankPolynomial f)) =
      homogeneousComponent 1 (conditionPolynomial e e.injective w (spatialRankPolynomial g)) := by
  rw [homogeneousComponent_conditionPolynomial_top e e.injective _ v 1
      (spatialRankPolynomial_degree f),
    homogeneousComponent_conditionPolynomial_top e e.injective _ w 1
      (spatialRankPolynomial_degree g),
    spatialRankPolynomial_top_congr f g hfg]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
open BooleanCubeKernel

theorem selectedResidueSmoothPMF_singleton_eq_residue
    {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (r : ColumnResiduePattern K X q)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q {r} V z)
    (hc : 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative q r) q) (residueProfileWidth q V)) :
    selectedResidueSmoothPMF q {r} V hV hZ =
      residueSmoothPMF (columnResidueRepresentative q r) q hq V hV hc := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [selectedResidueSmoothPMF_toReal, selectedResidueSmoothWeight_singleton,
    residueSmoothPMF_conditional_weight]

theorem selectedResidueSmoothWeight_singleton_index_mass_pos
    {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (r : ColumnResiduePattern K X q)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q {r} V z) :
    0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative q r) q) (residueProfileWidth q V) := by
  rw [residueSmoothWeight_mass _ q hq V hV]
  simpa only [selectedResidueSmoothWeight_singleton] using hZ

theorem selectedResidueSmoothPMF_singleton_eq_independent_map
    {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (r : ColumnResiduePattern K X q)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q {r} V z) :
    let hc := selectedResidueSmoothWeight_singleton_index_mass_pos q hq r V hV hZ
    selectedResidueSmoothPMF q {r} V hV hZ =
      (independentProductPMF
        (residueSmoothScalarPMFs (columnResidueRepresentative q r) q hq V hV hc)).map
        (residueLatticeArray (columnResidueRepresentative q r) q) := by
  intro hc
  rw [selectedResidueSmoothPMF_singleton_eq_residue q hq r V hV hZ hc,
    residueSmoothPMF, residueSmoothIndexPMF_eq_independent]

theorem selectedResidueSmoothPMF_independent_mixture
    {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (T : Finset (ColumnResiduePattern K X q))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative q r.val) q)
      (residueProfileWidth q V)) (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF q T V hV hZ z).toReal : ℂ) * φ z) =
      ∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' t, ((independentProductPMF
          (residueSmoothScalarPMFs (boundedColumnResidueRepresentative q r.val)
            q hq V hV (hc r)) t).toReal : ℂ) *
          φ (residueLatticeArray (boundedColumnResidueRepresentative q r.val) q t) := by
  rw [selectedResidueSmoothPMF_bounded_mixture q hq T V hV hZ hc φ]
  apply Finset.sum_congr rfl
  intro r _
  rw [residueSmoothPMF_expectation, residueSmoothIndexPMF_eq_independent]

theorem allocatedSpatialRank_residue_width
    {G P A X : Type*} (e : A ↪ G) (W τ ξ : ℝ) (N q : X → ℕ)
    (a : A) (x : X) :
    residueProfileWidth q (narrowTrimmedSpatialWidths (G := G) (J := P) W τ ξ N)
      (spatialNoiseRankSlot e (a,x)) = trimmedSpatialSlopeScale W τ N q x := by
  exact congrFun (narrowTrimmedSpatial_residue_scale (G := G) (J := P) W τ ξ N q x)
    (some (.inl (e a)))

theorem allocatedSpatialRank_scalar_law
    {G P A X : Type*} [Fintype G] [Fintype P] [Fintype X]
    (e : A ↪ G) (residue : Option (G ⊕ P) × X → ℤ)
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (N : X → ℕ)
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ) (hN : ∀ x, 0 < N x)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q)
      (residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N))) (a : A) (x : X)
    (hwidth : 0 < trimmedSpatialSlopeScale W τ N q x)
    (hmass : 0 < shiftedSmoothSampleSum
      (-(residue (spatialNoiseRankSlot e (a,x)) : ℝ) / q x)
      (trimmedSpatialSlopeScale W τ N q x)) :
    residueSmoothScalarPMFs residue q hq (narrowTrimmedSpatialWidths W τ ξ N)
      (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hZ (spatialNoiseRankSlot e (a,x)) =
      shiftedSmoothCoefficientPMF
        (-(residue (spatialNoiseRankSlot e (a,x)) : ℝ) / q x)
        (trimmedSpatialSlopeScale W τ N q x) hwidth hmass := by
  unfold residueSmoothScalarPMFs
  have hw := allocatedSpatialRank_residue_width (P := P) e W τ ξ N q a x
  simp only [residueProfileCenter, spatialNoiseRankSlot, spatialKernelRankSlot] at *
  congr 1

theorem allocatedSpatialRank_scalar_mass_pos
    {G P A X : Type*} [Fintype G] [Fintype P] [Fintype X]
    (e : A ↪ G) (residue : Option (G ⊕ P) × X → ℤ)
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (N : X → ℕ)
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ) (hN : ∀ x, 0 < N x)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q)
      (residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N))) (a : A) (x : X) :
    0 < shiftedSmoothSampleSum
      (-(residue (spatialNoiseRankSlot e (a,x)) : ℝ) / q x)
      (trimmedSpatialSlopeScale W τ N q x) := by
  have h := shiftedSmoothProductMass_coordinate_pos (residueProfileCenter residue q)
    (residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N))
    (residueProfileWidth_pos q _ hq (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN))
    hZ (spatialNoiseRankSlot e (a,x))
  rw [allocatedSpatialRank_residue_width] at h
  exact h

theorem allocatedSpatialRank_index_mass_pos
    {G P X : Type*} [Fintype G] [Fintype P] [Fintype X]
    (residue : Option (G ⊕ P) × X → ℤ) (q N : X → ℕ)
    (hq : ∀ x, 0 < q x) (hN : ∀ x, 0 < N x)
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 8 * (1 + W) * (q x : ℝ) *
      (8 * (probabilityProfileLipschitz : ℝ)) ≤ (ξ * τ) * (N x : ℝ)) :
    0 < shiftedSmoothProductMass (residueProfileCenter residue q)
      (residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N)) := by
  have hscale (z : Option (G ⊕ P) × X) :
      8 * (probabilityProfileLipschitz : ℝ) ≤
        residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N) z :=
    narrowTrimmedSpatial_residue_width_lower hW hτ hξ1 (by positivity) N q hN hq hsize z
  rw [shiftedSmoothProductMass_eq_prod _ _ (fun z => smoothSamplingScale_pos (hscale z))]
  exact Finset.prod_pos (fun z _ => shiftedSmoothSampleSum_pos _ (hscale z))

theorem allocatedSpatialRank_scalar_law_of_cell_mass
    {G P A X : Type*} [Fintype G] [Fintype P] [Fintype X]
    (e : A ↪ G) (residue : Option (G ⊕ P) × X → ℤ)
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (N : X → ℕ)
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ) (hN : ∀ x, 0 < N x)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q)
      (residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N))) (a : A) (x : X) :
    residueSmoothScalarPMFs residue q hq (narrowTrimmedSpatialWidths W τ ξ N)
      (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hZ (spatialNoiseRankSlot e (a,x)) =
      shiftedSmoothCoefficientPMF
        (-(residue (spatialNoiseRankSlot e (a,x)) : ℝ) / q x)
        (trimmedSpatialSlopeScale W τ N q x)
        (trimmedSpatial_scales_pos hW hτ N q x (hN x) (hq x)).2
        (allocatedSpatialRank_scalar_mass_pos e residue q hq N hW hτ hξ hN hZ a x) :=
  allocatedSpatialRank_scalar_law e residue q hq N hW hτ hξ hN hZ a x _ _

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

abbrev SpatialMatrixBlockIndex (X : Type*) := Fin 2 × X × X

def spatialMatrixBlockSlot {G P X : Type*} (e : Fin 2 × X ↪ G) :
    SpatialMatrixBlockIndex X ↪ Option (G ⊕ P) × X where
  toFun t := (some (.inl (e (t.1,t.2.1))),t.2.2)
  inj' := by
    rintro ⟨b,j,x⟩ ⟨c,k,y⟩ h
    have hx : x = y := congrArg Prod.snd h
    have hbj : (b,j) = (c,k) := e.injective
      (Sum.inl.inj (Option.some.inj (congrArg Prod.fst h)))
    have hb : b = c := congrArg Prod.fst hbj
    have hj : j = k := congrArg Prod.snd hbj
    subst c
    subst k
    subst y
    rfl

noncomputable def spatialMatrixNormalizedEntries {G P X : Type*} (e : Fin 2 × X ↪ G)
    (V : Option (G ⊕ P) × X → ℝ) (z : Option (G ⊕ P) × X → ℤ) :
    SpatialMatrixBlockIndex X → ℝ :=
  fun t => (z (spatialMatrixBlockSlot e t) : ℝ) / V (spatialMatrixBlockSlot e t)

noncomputable def spatialMatrixIndexCenter {G P X : Type*} (e : Fin 2 × X ↪ G)
    (residue : Option (G ⊕ P) × X → ℤ) (q : X → ℕ) : SpatialMatrixBlockIndex X → ℝ :=
  fun t => -(residue (spatialMatrixBlockSlot e t) : ℝ) / q t.2.2

noncomputable def spatialMatrixIndexWidth {G P X : Type*} (e : Fin 2 × X ↪ G)
    (q : X → ℕ) (V : Option (G ⊕ P) × X → ℝ) : SpatialMatrixBlockIndex X → ℝ :=
  fun t => V (spatialMatrixBlockSlot e t) / q t.2.2

theorem spatialMatrixIndexWidth_pos {G P X : Type*} (e : Fin 2 × X ↪ G)
    (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z) (t : SpatialMatrixBlockIndex X) :
    0 < spatialMatrixIndexWidth e q V t :=
  div_pos (hV _) (by exact_mod_cast hq t.2.2)

variable {G P X : Type*} [Fintype G] [Fintype P] [Fintype X]

theorem spatialMatrixIndexMass_pos (e : Fin 2 × X ↪ G)
    (residue : Option (G ⊕ P) × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q) (residueProfileWidth q V)) :
    0 < shiftedSmoothProductMass (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V) :=
  shiftedSmoothProductMass_restrict_pos (spatialMatrixBlockSlot e)
    (residueProfileCenter residue q) (residueProfileWidth q V)
    (residueProfileWidth_pos q V hq hV) hZ

theorem spatialMatrixNormalizedEntries_residue (e : Fin 2 × X ↪ G)
    (residue : Option (G ⊕ P) × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (t : Option (G ⊕ P) × X → ℤ) :
    spatialMatrixNormalizedEntries e V (residueLatticeArray residue q t) =
      rectangularLatticePoint (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V)
        (fun i => t (spatialMatrixBlockSlot e i)) := by
  funext i
  exact (congrFun (residueProfile_point residue q hq V hV t) (spatialMatrixBlockSlot e i)).symm

theorem spatialMatrixIndexPMF_marginal (e : Fin 2 × X ↪ G)
    (residue : Option (G ⊕ P) × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q) (residueProfileWidth q V)) :
    (residueSmoothIndexPMF residue q hq V hV hZ).map
      (fun t i => t (spatialMatrixBlockSlot e i)) =
      shiftedSmoothProductPMF (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V)
        (spatialMatrixIndexWidth_pos e q hq V hV) (spatialMatrixIndexMass_pos e residue q hq V hV hZ) := by
  exact shiftedSmoothProductPMF_selected_marginal (spatialMatrixBlockSlot e)
    (residueProfileCenter residue q) (residueProfileWidth q V)
    (residueProfileWidth_pos q V hq hV) hZ

theorem spatialMatrixNormalizedEntries_residue_law (e : Fin 2 × X ↪ G)
    (residue : Option (G ⊕ P) × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q) (residueProfileWidth q V)) :
    (residueSmoothPMF residue q hq V hV hZ).map (spatialMatrixNormalizedEntries e V) =
      (shiftedSmoothProductPMF (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V)
        (spatialMatrixIndexWidth_pos e q hq V hV) (spatialMatrixIndexMass_pos e residue q hq V hV hZ)).map
        (rectangularLatticePoint (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V)) := by
  rw [residueSmoothPMF, PMF.map_comp]
  have hf : spatialMatrixNormalizedEntries e V ∘ residueLatticeArray residue q =
      rectangularLatticePoint (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V) ∘
        (fun t i => t (spatialMatrixBlockSlot e i)) := by
    funext t
    exact spatialMatrixNormalizedEntries_residue e residue q hq V hV t
  rw [hf, ← PMF.map_comp, spatialMatrixIndexPMF_marginal]

theorem spatialMatrixNormalizedEntries_singleton_law (e : Fin 2 × X ↪ G)
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (r : ColumnResiduePattern (Option (G ⊕ P)) X q)
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q {r} V z) :
    let hc := selectedResidueSmoothWeight_singleton_index_mass_pos q hq r V hV hZ
    (selectedResidueSmoothPMF q {r} V hV hZ).map (spatialMatrixNormalizedEntries e V) =
      (shiftedSmoothProductPMF (spatialMatrixIndexCenter e (columnResidueRepresentative q r) q)
        (spatialMatrixIndexWidth e q V) (spatialMatrixIndexWidth_pos e q hq V hV)
        (spatialMatrixIndexMass_pos e _ q hq V hV hc)).map
          (rectangularLatticePoint (spatialMatrixIndexCenter e (columnResidueRepresentative q r) q)
            (spatialMatrixIndexWidth e q V)) := by
  intro hc
  rw [selectedResidueSmoothPMF_singleton_eq_residue q hq r V hV hZ hc]
  exact spatialMatrixNormalizedEntries_residue_law e _ q hq V hV hc

theorem spatialMatrixNormalizedEntries_residue_expectation (e : Fin 2 × X ↪ G)
    (residue : Option (G ⊕ P) × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q) (residueProfileWidth q V))
    (φ : (SpatialMatrixBlockIndex X → ℝ) → ℂ) :
    (∑' z, ((residueSmoothPMF residue q hq V hV hZ z).toReal : ℂ) *
      φ (spatialMatrixNormalizedEntries e V z)) =
      ∑' t, ((shiftedSmoothProductPMF (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V)
        (spatialMatrixIndexWidth_pos e q hq V hV) (spatialMatrixIndexMass_pos e residue q hq V hV hZ) t).toReal : ℂ) *
          φ (rectangularLatticePoint (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V) t) := by
  rw [residueSmoothPMF_expectation]
  simp only [spatialMatrixNormalizedEntries_residue e residue q hq V hV]
  exact shiftedSmoothProductPMF_selected_expectation (spatialMatrixBlockSlot e)
    (residueProfileCenter residue q) (residueProfileWidth q V)
    (residueProfileWidth_pos q V hq hV) hZ
    (fun t => φ (rectangularLatticePoint (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V) t))

theorem spatialMatrixNormalizedEntries_mixture_expectation (e : Fin 2 × X ↪ G)
    (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (T : Finset (ColumnResiduePattern (Option (G ⊕ P)) X q))
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative q r.val) q) (residueProfileWidth q V))
    (φ : (SpatialMatrixBlockIndex X → ℝ) → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF q T V hV hZ z).toReal : ℂ) *
      φ (spatialMatrixNormalizedEntries e V z)) =
      ∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' t, ((shiftedSmoothProductPMF
          (spatialMatrixIndexCenter e (boundedColumnResidueRepresentative q r.val) q)
          (spatialMatrixIndexWidth e q V) (spatialMatrixIndexWidth_pos e q hq V hV)
          (spatialMatrixIndexMass_pos e _ q hq V hV (hc r)) t).toReal : ℂ) *
            φ (rectangularLatticePoint
              (spatialMatrixIndexCenter e (boundedColumnResidueRepresentative q r.val) q)
              (spatialMatrixIndexWidth e q V) t) := by
  rw [selectedResidueSmoothPMF_bounded_mixture q hq T V hV hZ hc]
  apply Finset.sum_congr rfl
  intro r _
  rw [spatialMatrixNormalizedEntries_residue_expectation e _ q hq V hV (hc r)]

theorem spatialMatrixNormalizedEntries_mixture_event (e : Fin 2 × X ↪ G)
    (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (T : Finset (ColumnResiduePattern (Option (G ⊕ P)) X q))
    (V : Option (G ⊕ P) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative q r.val) q) (residueProfileWidth q V))
    (bad : (SpatialMatrixBlockIndex X → ℝ) → Prop) :
    (∑' z, (selectedResidueSmoothPMF q T V hV hZ z).toReal *
      (if bad (spatialMatrixNormalizedEntries e V z) then 1 else 0)) =
      ∑ r : T, selectedResidueCellWeight q T V r *
        ∑' t, (shiftedSmoothProductPMF
          (spatialMatrixIndexCenter e (boundedColumnResidueRepresentative q r.val) q)
          (spatialMatrixIndexWidth e q V) (spatialMatrixIndexWidth_pos e q hq V hV)
          (spatialMatrixIndexMass_pos e _ q hq V hV (hc r)) t).toReal *
            (if bad (rectangularLatticePoint
              (spatialMatrixIndexCenter e (boundedColumnResidueRepresentative q r.val) q)
              (spatialMatrixIndexWidth e q V) t) then 1 else 0) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_tsum, Complex.ofReal_sum, Complex.ofReal_mul,
    apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using
    spatialMatrixNormalizedEntries_mixture_expectation e q hq T V hV hZ hc
      (fun z => if bad z then 1 else 0)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def spatialMatrixBlockEquiv (n : ℕ) :
    SpatialMatrixBlockIndex (Fin n) ≃ Fin (2 * n * n) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_assoc 2 n n).symm))

def spatialMatrixBlockEntry (n : ℕ) (b : Fin 2) :
    Fin n × Fin n ↪ Fin (2 * n * n) where
  toFun rc := spatialMatrixBlockEquiv n (b, rc.2, rc.1)
  inj' := by
    intro x y h
    have hs := (spatialMatrixBlockEquiv n).injective h
    have hp := congrArg Prod.snd hs
    exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)

@[simp] theorem spatialMatrixBlockEntry_apply (n : ℕ) (b : Fin 2) (r c : Fin n) :
    spatialMatrixBlockEntry n b (r,c) = spatialMatrixBlockEquiv n (b,c,r) := rfl

@[simp] theorem spatialMatrixBlockEntry_symm (n : ℕ) (b : Fin 2) (r c : Fin n) :
    (spatialMatrixBlockEquiv n).symm (spatialMatrixBlockEntry n b (r,c)) = (b,c,r) :=
  (spatialMatrixBlockEquiv n).symm_apply_apply _

theorem spatialMatrixBlockEntry_reindex_eval {R : Type*}
    (n : ℕ) (z : SpatialMatrixBlockIndex (Fin n) → R) (b : Fin 2) (r c : Fin n) :
    z ((spatialMatrixBlockEquiv n).symm (spatialMatrixBlockEntry n b (r,c))) = z (b,c,r) := by
  rw [spatialMatrixBlockEntry_symm]

theorem spatialMatrixBlockEntry_disjoint (n : ℕ) {b c : Fin 2} (hbc : b ≠ c) :
    Disjoint (Set.range (spatialMatrixBlockEntry n b))
      (Set.range (spatialMatrixBlockEntry n c)) := by
  rw [Set.disjoint_left]
  rintro k ⟨x, rfl⟩ ⟨y, he⟩
  have hh := (spatialMatrixBlockEquiv n).injective he
  exact hbc (congrArg Prod.fst hh).symm

theorem shiftedSmoothProductPMF_reindex {D J : Type*} [Fintype D] [Fintype J]
    (e : D ≃ J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) :
    (shiftedSmoothProductPMF a S hS hZ).map (fun z d => z (e d)) =
      shiftedSmoothProductPMF (fun d => a (e d)) (fun d => S (e d))
        (fun d => hS (e d)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ) :=
  shiftedSmoothProductPMF_selected_marginal e.toEmbedding a S hS hZ

theorem rectangularLatticePoint_reindex {D J : Type*} (e : D → J)
    (a S : J → ℝ) (z : J → ℤ) :
    rectangularLatticePoint (fun d => a (e d)) (fun d => S (e d)) (fun d => z (e d)) =
      fun d => rectangularLatticePoint a S z (e d) := rfl

theorem spatialMatrixBlock_normalized_law (n : ℕ)
    (a S : SpatialMatrixBlockIndex (Fin n) → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) :
    (shiftedSmoothProductPMF a S hS hZ).map
      (fun z k => rectangularLatticePoint a S z ((spatialMatrixBlockEquiv n).symm k)) =
      (shiftedSmoothProductPMF
        (fun k => a ((spatialMatrixBlockEquiv n).symm k))
        (fun k => S ((spatialMatrixBlockEquiv n).symm k))
        (fun k => hS ((spatialMatrixBlockEquiv n).symm k))
        (shiftedSmoothProductMass_restrict_pos (spatialMatrixBlockEquiv n).symm a S hS hZ)).map
          (rectangularLatticePoint (fun k => a ((spatialMatrixBlockEquiv n).symm k))
            (fun k => S ((spatialMatrixBlockEquiv n).symm k))) := by
  exact shiftedSmoothProductPMF_selected_map (spatialMatrixBlockEquiv n).symm.toEmbedding
    a S hS hZ
    (rectangularLatticePoint (fun k => a ((spatialMatrixBlockEquiv n).symm k))
      (fun k => S ((spatialMatrixBlockEquiv n).symm k)))

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

private theorem spatialMatrix_decide_eq_classical (p : Prop) [d : Decidable p] :
    @decide p d = @decide p (Classical.propDecidable p) := by
  cases Subsingleton.elim d (Classical.propDecidable p)
  rfl

noncomputable def spatialMatrixBlockThreshold (n : ℕ) (η : ℝ) : ℝ :=
  shiftedSmoothSublevelThreshold (2 * n * n) n 2 η

theorem spatialMatrixBlockThreshold_pos {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    0 < spatialMatrixBlockThreshold n η :=
  shiftedSmoothSublevelThreshold_pos (by positivity) n 2 hη

def spatialMatrixBlockBad {G P : Type*} {n : ℕ} (e : Fin 2 × Fin n ↪ G)
    (V : Option (G ⊕ P) × Fin n → ℝ) (κ : ℝ)
    (z : Option (G ⊕ P) × Fin n → ℤ) : Prop :=
  ∃ b : Fin 2, |Matrix.det (fun i j : Fin n => spatialMatrixNormalizedEntries e V z (b,j,i))| ≤ κ

theorem spatialMatrixBlock_flat_bad_probability {n : ℕ} (hn : 0 < n)
    (a S : SpatialMatrixBlockIndex (Fin n) → ℝ) (hS : ∀ i, 0 < S i)
    (hZ : 0 < shiftedSmoothProductMass a S)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ S i)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : embeddedMatrixDeterminantLip n (2*n*n) * δ ≤ spatialMatrixBlockThreshold n η) :
    ((shiftedSmoothProductPMF a S hS hZ).map (fun k => decide
      (∃ b : Fin 2, |Matrix.det (fun i j : Fin n => rectangularLatticePoint a S k (b,j,i))| ≤
        spatialMatrixBlockThreshold n η)) true).toReal ≤ η / 2 := by
  unfold spatialMatrixBlockThreshold at hsmall ⊢
  simp only [spatialMatrix_decide_eq_classical]
  have h := smoothMatrixBlock_bad_probability hn (show 0 < 2*n*n by positivity)
    (spatialMatrixBlockEntry n)
    (fun k => a ((spatialMatrixBlockEquiv n).symm k))
    (fun k => S ((spatialMatrixBlockEquiv n).symm k))
    (fun k => hS ((spatialMatrixBlockEquiv n).symm k))
    (shiftedSmoothProductMass_restrict_pos (spatialMatrixBlockEquiv n).symm a S hS hZ)
    (fun k => hlarge ((spatialMatrixBlockEquiv n).symm k)) hδ hδ1 hη
    (fun k => hmesh ((spatialMatrixBlockEquiv n).symm k))
    (by simpa only [Fintype.card_fin, spatialMatrixBlockThreshold] using hsmall)
  rw [← shiftedSmoothProductPMF_reindex (spatialMatrixBlockEquiv n).symm a S hS hZ,
    PMF.map_comp] at h
  simpa only [Function.comp_def, rectangularLatticePoint_reindex,
    spatialMatrixBlockEntry_reindex_eval, Fintype.card_fin, spatialMatrixBlockThreshold,
    spatialMatrix_decide_eq_classical] using h

variable {G P : Type*} [Fintype G] [Fintype P] {n : ℕ}

theorem spatialMatrixBlock_residue_bad_probability (hn : 0 < n) (e : Fin 2 × Fin n ↪ G)
    (residue : Option (G ⊕ P) × Fin n → ℤ) (q : Fin n → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × Fin n → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue q) (residueProfileWidth q V))
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ spatialMatrixIndexWidth e q V i)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (hmesh : ∀ i, 1 / spatialMatrixIndexWidth e q V i ≤ δ)
    (hsmall : embeddedMatrixDeterminantLip n (2*n*n) * δ ≤ spatialMatrixBlockThreshold n η) :
    ((residueSmoothPMF residue q hq V hV hZ).map
      (fun z => decide (spatialMatrixBlockBad e V (spatialMatrixBlockThreshold n η) z)) true).toReal ≤ η / 2 := by
  let test : (SpatialMatrixBlockIndex (Fin n) → ℝ) → Bool := fun z => decide
    (∃ b : Fin 2, |Matrix.det (fun i j : Fin n => z (b,j,i))| ≤ spatialMatrixBlockThreshold n η)
  have heq := congrArg (fun law : PMF (SpatialMatrixBlockIndex (Fin n) → ℝ) =>
      (law.map test true).toReal)
    (spatialMatrixNormalizedEntries_residue_law e residue q hq V hV hZ)
  have hbound := spatialMatrixBlock_flat_bad_probability hn
    (spatialMatrixIndexCenter e residue q) (spatialMatrixIndexWidth e q V)
    (spatialMatrixIndexWidth_pos e q hq V hV) (spatialMatrixIndexMass_pos e residue q hq V hV hZ)
    hlarge hδ hδ1 hη hmesh hsmall
  simp only [PMF.map_comp, Function.comp_def, test, spatialMatrixBlockBad,
    spatialMatrix_decide_eq_classical] at heq hbound ⊢
  exact heq.trans_le hbound

theorem spatialMatrixBlock_cellMass_pos
    (q : Fin n → ℕ) (hq : ∀ x, 0 < q x)
    (V : Option (G ⊕ P) × Fin n → ℝ) (hV : ∀ z, 0 < V z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (residue : Option (G ⊕ P) × Fin n → ℤ) :
    0 < shiftedSmoothProductMass (residueProfileCenter residue q) (residueProfileWidth q V) := by
  rw [shiftedSmoothProductMass_eq_prod _ _ (residueProfileWidth_pos q V hq hV)]
  exact Finset.prod_pos (fun z _ => shiftedSmoothSampleSum_pos _ (hscale z))

theorem spatialMatrixBlock_bad_probability (hn : 0 < n) (e : Fin 2 × Fin n ↪ G)
    (q : Fin n → ℕ) (hq : ∀ x, 0 < q x)
    (T : Finset (ColumnResiduePattern (Option (G ⊕ P)) (Fin n) q))
    (V : Option (G ⊕ P) × Fin n → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (hmesh : ∀ i, 1 / spatialMatrixIndexWidth e q V i ≤ δ)
    (hsmall : embeddedMatrixDeterminantLip n (2*n*n) * δ ≤ spatialMatrixBlockThreshold n η) :
    ((selectedResidueSmoothPMF q T V hV hZ).map
      (fun z => decide (spatialMatrixBlockBad e V (spatialMatrixBlockThreshold n η) z)) true).toReal ≤ η / 2 := by
  let hc (r : T) := spatialMatrixBlock_cellMass_pos q hq V hV hscale
    (boundedColumnResidueRepresentative q r.val)
  apply selectedResidueSmoothPMF_bind_le_of_cells q hq T V hV hZ hc
    (fun z => PMF.pure (decide (spatialMatrixBlockBad e V (spatialMatrixBlockThreshold n η) z))) true (η/2)
  intro r
  exact spatialMatrixBlock_residue_bad_probability hn e _ q hq V hV (hc r)
    (fun i => hscale (spatialMatrixBlockSlot e i)) hδ hδ1 hη hmesh hsmall

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem spatialMatrixBlockThreshold_inverse_le_exp {n : ℕ} (hn : 0 < n)
    {η E : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hηb : η⁻¹ ≤ Real.exp E) :
    (spatialMatrixBlockThreshold n η)⁻¹ ≤
      Real.exp (smoothMatrixBlockThresholdLogBudget (2 * n * n) n 2 E) :=
  smoothMatrixBlock_threshold_inverse_le_exp (by positivity) hn 2 hη hE hηb

theorem spatialMatrixBlock_bad_probability_of_exp_width
    {G P : Type*} [Fintype G] [Fintype P] {n : ℕ} (hn : 0 < n)
    (e : Fin 2 × Fin n ↪ G)
    (q : Fin n → ℕ) (hq : ∀ x, 0 < q x)
    (T : Finset (ColumnResiduePattern (Option (G ⊕ P)) (Fin n) q))
    (V : Option (G ⊕ P) × Fin n → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    {η E : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hηb : η⁻¹ ≤ Real.exp E)
    (hwide : ∀ i, Real.exp (smoothMatrixBlockWidthLogBudget (2 * n * n) n 2 E) ≤
      spatialMatrixIndexWidth e q V i) :
    ((selectedResidueSmoothPMF q T V hV hZ).map
      (fun z => decide (spatialMatrixBlockBad e V (spatialMatrixBlockThreshold n η) z)) true).toReal ≤ η / 2 := by
  have hκ := spatialMatrixBlockThreshold_pos hn hη
  have hδ := smoothMatrixBlockMesh_spec n (2 * n * n) hκ
  have hwide' (i) := smoothMatrixBlockMesh_width_spec n (2 * n * n) hκ
    ((smoothMatrixBlock_actual_width_le_exp (by positivity) hn 2 hη hE hηb).trans (hwide i))
  exact spatialMatrixBlock_bad_probability hn e q hq T V hV hZ hscale
    hδ.1.le hδ.2.1 hη (fun i => (hwide' i).2.2) hδ.2.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ModularVectorCoefficientRank
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

noncomputable def vectorDesignatedRankFailureProbability {A B I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] (N n : ℕ) [NeZero N]
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod N))
    (w : B → ZMod N) (c : B → A → ZMod N) : ℝ :=
  𝔼 u : Fin n → I → ZMod N,
    if polynomialLinearRow (polynomialIterDifference n
      (∑ b, w b • designatedVectorComponent S Q c b) u) = 0 then 1 else 0

theorem vectorDesignatedRankFailureProbability_nonneg {A B I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] (N n : ℕ) [NeZero N]
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod N))
    (w : B → ZMod N) (c : B → A → ZMod N) :
    0 ≤ vectorDesignatedRankFailureProbability N n S Q w c :=
  Finset.expect_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem vectorDesignatedRankFailureProbability_mean_le_of_unit {A B I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {p a n : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a)
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod (p ^ a)))
    (w : B → ZMod (p ^ a)) (b₀ : B) (hunit : IsUnit (w b₀))
    (hcard : ∀ j, (S b₀ j).card = n + 1)
    (hdisjoint : Pairwise (fun j k => Disjoint (S b₀ j) (S b₀ k))) :
    (FiniteProbabilityWeights.uniform (B → A → ZMod (p ^ a))).mean
      (vectorDesignatedRankFailureProbability (p ^ a) n S Q w) ≤
        (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ Fintype.card A := by
  obtain ⟨unit, hunit⟩ := hunit
  have hconditional (c : B → A → ZMod (p ^ a)) :
      (𝔼 d : A → ZMod (p ^ a), vectorDesignatedRankFailureProbability (p ^ a) n S Q w
        (Function.update c b₀ d)) ≤
        (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ Fintype.card A := by
    unfold vectorDesignatedRankFailureProbability
    simp_rw [designatedVectorComponent_update_row]
    have h := designatedPolynomial_expected_rank_failure_le hp ha (S b₀) hcard hdisjoint
      ((∑ b ∈ Finset.univ.erase b₀, w b • designatedVectorComponent S Q c b) + w b₀ • Q b₀)
      (fun _ => unit)
    simpa only [hunit] using h
  rw [FiniteProbabilityWeights.uniform_mean,
    ← expect_uniform_coordinate_refresh b₀ (vectorDesignatedRankFailureProbability (p ^ a) n S Q w)]
  calc
    _ ≤ 𝔼 _c : B → A → ZMod (p ^ a),
        (((n + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-(a : ℝ) / (2 : ℝ) ^ n)) ^ Fintype.card A :=
      Finset.expect_le_expect (fun c _ => hconditional c)
    _ = _ := Fintype.expect_const _

theorem vectorDesignatedRankFailureProbability_mean_le {A B I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {p a n s : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a) (hns : n + 1 ≤ s)
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod (p ^ a)))
    (hcard : ∀ b j, (S b j).card = n + 1)
    (hdisjoint : ∀ b, Pairwise (fun j k => Disjoint (S b j) (S b k)))
    (w : B → ZMod (p ^ a)) (hprimitive : ∃ b, IsUnit (w b)) :
    (FiniteProbabilityWeights.uniform (B → A → ZMod (p ^ a))).mean
      (vectorDesignatedRankFailureProbability (p ^ a) n S Q w) ≤
        ((s : ℝ) * ((p : ℝ) ^ a) ^ (-modularRankSmallBallExponent s)) ^ Fintype.card A := by
  obtain ⟨b, hb⟩ := hprimitive
  have h := vectorDesignatedRankFailureProbability_mean_le_of_unit hp ha S Q w b hb
    (hcard b) (hdisjoint b)
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  exact modularRank_tag_cost_le hns (by exact_mod_cast hp.one_lt.le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankMixedUniform
noncomputable section
namespace OAI

section

namespace Erdos3
open VectorPolynomial
open scoped BigOperators Matrix

theorem modularBoundedCoefficientPolynomial_booleanCoefficient
    {α K O : Type*} [DecidableEq α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h N : ℕ)
    (rows : O → Finset α) (c : BoundedCoefficientExponent K h → ZMod N) (t : O) :
    booleanCoefficient (fun s => MvPolynomial.eval
      (fun k => (integerAffineCube root D s k : ZMod N))
      (modularBoundedCoefficientPolynomial h c)) (rows t) =
      ∑ e, (boundedCoefficientJetMatrix root D h rows t e : ZMod N) * c e := by
  classical
  simp only [modularBoundedCoefficientPolynomial, map_sum, MvPolynomial.eval_monomial]
  rw [booleanCoefficient_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [booleanCoefficient_const_mul]
  rw [mul_comm]
  congr 1
  change booleanCoefficient (fun s => e.val.prod
    (fun k n => (integerAffineCube root D s k : ZMod N) ^ n)) (rows t) =
    ((booleanCoefficient (fun s => MvPolynomial.eval (integerAffineCube root D s)
      (MvPolynomial.monomial e.val (1 : ℤ))) (rows t) : ℤ) : ZMod N)
  rw [show ((booleanCoefficient (fun s => MvPolynomial.eval (integerAffineCube root D s)
      (MvPolynomial.monomial e.val (1 : ℤ))) (rows t) : ℤ) : ZMod N) =
      (Int.castRingHom (ZMod N)) (booleanCoefficient (fun s =>
        MvPolynomial.eval (integerAffineCube root D s)
          (MvPolynomial.monomial e.val (1 : ℤ))) (rows t)) from rfl,
    booleanCoefficient_map]
  simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod,
    Int.coe_castRingHom, Int.cast_prod, Int.cast_pow]

namespace VectorPolynomial

theorem coefficientDeckJetMap_eq_booleanCoefficient
    {α K : Type*} [DecidableEq α] [Fintype K]
    {m : ℕ} {O B : Fin m → Type*}
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (N : ℕ) (r : CoefficientDeckResidues (K := K) B N)
    (j : Fin m) (t : O j) (i : B j) :
    coefficientDeckJetMap root D rows N r j t i =
      booleanCoefficient (fun s => MvPolynomial.eval
        (fun k => (integerAffineCube root D s k : ZMod N))
        (modularBoundedCoefficientPolynomial (j.val + 1) (fun e => r j e i)))
        (rows j t) := by
  rw [modularBoundedCoefficientPolynomial_booleanCoefficient]
  change (∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) t e • r j e) i = _
  simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial VectorPolynomial
open scoped BigOperators Classical

namespace VectorPolynomial

variable {K : Type*} [Fintype K] {m : ℕ} {E : Fin m → Type*} {N : ℕ}

noncomputable def modularDeckPolynomial (r : CoefficientDeckResidues (K := K) E N)
    (j : Fin m) (i : E j) : MvPolynomial K (ZMod N) :=
  modularBoundedCoefficientPolynomial (j.val + 1) (fun e => r j e i)

theorem coefficientDeckJetMap_eq_modularDeckPolynomial
    {α : Type*} [DecidableEq α] {O : Fin m → Type*}
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m) (t : O j) (i : E j) :
    coefficientDeckJetMap root D rows N r j t i =
      booleanCoefficient (fun s => MvPolynomial.eval
        (fun k => (integerAffineCube root D s k : ZMod N)) (modularDeckPolynomial r j i))
        (rows j t) :=
  coefficientDeckJetMap_eq_booleanCoefficient root D rows N r j t i

theorem modularDeckPolynomial_degree (r : CoefficientDeckResidues (K := K) E N)
    (j : Fin m) (i : E j) : (modularDeckPolynomial r j i).totalDegree ≤ j.val + 1 := by
  apply totalDegree_finsetSum_le
  intro e _
  exact (totalDegree_monomial_le e.val (r j e i)).trans e.property

noncomputable def resampleCoefficientDeckCoordinate {A : Type*}
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (c : A → ZMod N) :
    CoefficientDeckResidues (K := K) E N :=
  Function.update r j (fun e => Function.update (r j e) i
    (Function.extend slot c (fun e => r j e i) e))

omit [Fintype K] in
theorem resampleCoefficientDeckCoordinate_apply {A : Type*}
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (c : A → ZMod N)
    (e : BoundedCoefficientExponent K (j.val + 1)) :
    resampleCoefficientDeckCoordinate r j i slot c j e i =
      Function.extend slot c (fun e => r j e i) e := by
  simp only [resampleCoefficientDeckCoordinate, Function.update_self]

omit [Fintype K] in
theorem resampleCoefficientDeckCoordinate_selected {A : Type*}
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (c : A → ZMod N) (a : A) :
    resampleCoefficientDeckCoordinate r j i slot c j (slot a) i = c a := by
  rw [resampleCoefficientDeckCoordinate_apply, hinj.extend_apply]

theorem modularDeckPolynomial_resample_top {A : Type*} [Fintype A]
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (hdegree : ∀ a, (slot a).val.degree = j.val + 1) (c : A → ZMod N) :
    homogeneousComponent (j.val + 1)
      (modularDeckPolynomial (resampleCoefficientDeckCoordinate r j i slot c) j i) =
      homogeneousComponent (j.val + 1)
        (modularUnselectedCoefficientPolynomial (j.val + 1) slot (fun e => r j e i)) +
      ∑ a, MvPolynomial.monomial (slot a).val (c a) := by
  simp only [modularDeckPolynomial, resampleCoefficientDeckCoordinate_apply]
  exact modularBoundedCoefficientPolynomial_selected_top _ slot hinj hdegree _ c

end VectorPolynomial

variable {D G A : Type*} {B : D → Type*} {h : ℕ}

theorem samplerLongEmbedding_kernelExponent (inactive : D → Prop) (degree : D → ℕ)
    (e : A × Fin h ↪ G) (a : A) :
    ((kernelRankCoefficientSlot (G := G)
      (B := fun d : {d // ¬ inactive d} => B d.val) (fun d => degree d.val) e a).val).mapDomain
        (samplerLongEmbedding inactive degree) =
      (kernelRankCoefficientSlot (B := B) degree e a).val := by
  simp only [kernelRankCoefficientSlot, productBlockExponent,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    kernelRankBlockEmbedding_apply, samplerLongEmbedding_common]

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {E : Fin m → Type*}
    [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)] [Fintype A]
    {N : ℕ}

theorem modularDeckPolynomial_kernel_resample_top
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (j : Fin m) (i : E j) (e : A × Fin (j.val + 1) ↪ G) (c : A → ZMod N) :
    homogeneousComponent (j.val + 1)
      (modularDeckPolynomial (resampleCoefficientDeckCoordinate r j i
        (kernelRankCoefficientSlot (layerSamplerDegree I n) e) c) j i) =
      homogeneousComponent (j.val + 1)
        (modularUnselectedCoefficientPolynomial (j.val + 1)
          (kernelRankCoefficientSlot (layerSamplerDegree I n) e) (fun q => r j q i)) +
      ∑ a, c a • ∏ k ∈ kernelRankBlock (layerSamplerDegree I n) e a, X k := by
  rw [modularDeckPolynomial_resample_top r j i _
    (kernelRankCoefficientSlot_injective _ e (Nat.zero_lt_succ _))
    (kernelRankCoefficientSlot_degree _ e)]
  simp_rw [kernelRankCoefficientSlot_monomial]

theorem modularDeckPolynomial_kernel_resample_long_top
    (inactive : LayerSamplerAxis I n → Prop)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (j : Fin m) (i : E j) (e : A × Fin (j.val + 1) ↪ G) (c : A → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N) :
    homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (modularDeckPolynomial (resampleCoefficientDeckCoordinate r j i
          (kernelRankCoefficientSlot (layerSamplerDegree I n) e) c) j i)) =
      killCompl (allocatedLongEmbedding inactive).injective
        (homogeneousComponent (j.val + 1)
          (modularUnselectedCoefficientPolynomial (j.val + 1)
            (kernelRankCoefficientSlot (layerSamplerDegree I n) e) (fun q => r j q i))) +
      ∑ a, c a • ∏ k ∈ kernelRankBlock
        (B := fun d : {d : LayerSamplerAxis I n // ¬ inactive d} => B d.val)
        (fun d => layerSamplerDegree I n d.val) e a, X k := by
  rw [homogeneousComponent_conditionPolynomial_top _ _ _ v _
    (modularDeckPolynomial_degree _ j i)]
  rw [modularDeckPolynomial_resample_top r j i _
    (kernelRankCoefficientSlot_injective _ e (Nat.zero_lt_succ _))
    (kernelRankCoefficientSlot_degree _ e), map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change killCompl (samplerLongEmbedding inactive (layerSamplerDegree I n)).injective
    (MvPolynomial.monomial (kernelRankCoefficientSlot (layerSamplerDegree I n) e a).val (c a)) = _
  rw [← samplerLongEmbedding_kernelExponent inactive (layerSamplerDegree I n) e a,
    killCompl_monomial_mapDomain, kernelRankCoefficientSlot_monomial]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {K A : Type*} {m : ℕ} {E : Fin m → Type*} {N : ℕ}

abbrev CoefficientDeckScalarIndex (K : Type*) (E : Fin m → Type*) :=
  Σ j : Fin m, BoundedCoefficientExponent K (j.val + 1) × E j

def coefficientDeckScalarEquiv :
    CoefficientDeckResidues (K := K) E N ≃ (CoefficientDeckScalarIndex K E → ZMod N) where
  toFun r t := r t.1 t.2.1 t.2.2
  invFun f j e i := f ⟨j, e, i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def coefficientDeckSelectedEmbedding (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot) :
    A ↪ CoefficientDeckScalarIndex K E where
  toFun a := ⟨j, slot a, i⟩
  inj' := by
    intro a b hab
    have he : (slot a, i) = (slot b, i) := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hab
    exact hinj (congrArg Prod.fst he)

theorem coefficientDeckScalarEquiv_resample
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (c : A → ZMod N) :
    coefficientDeckScalarEquiv (resampleCoefficientDeckCoordinate r j i slot c) =
      Function.extend (coefficientDeckSelectedEmbedding j i slot hinj) c
        (coefficientDeckScalarEquiv r) := by
  funext t
  rcases t with ⟨q, e, k⟩
  by_cases hq : q = j
  · subst q
    by_cases hk : k = i
    · subst k
      by_cases he : e ∈ Set.range slot
      · obtain ⟨a, rfl⟩ := he
        change resampleCoefficientDeckCoordinate r j i slot c j (slot a) i =
          Function.extend (coefficientDeckSelectedEmbedding j i slot hinj) c
            (coefficientDeckScalarEquiv r) (coefficientDeckSelectedEmbedding j i slot hinj a)
        rw [resampleCoefficientDeckCoordinate_selected r j i slot hinj,
          (coefficientDeckSelectedEmbedding j i slot hinj).injective.extend_apply]
      · have hn : (⟨j, e, i⟩ : CoefficientDeckScalarIndex K E) ∉
            Set.range (coefficientDeckSelectedEmbedding j i slot hinj) := by
          rintro ⟨a, ha⟩
          have hp : (slot a, i) = (e, i) := by
            change (⟨j, slot a, i⟩ : CoefficientDeckScalarIndex K E) = ⟨j, e, i⟩ at ha
            simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using ha
          exact he ⟨a, congrArg Prod.fst hp⟩
        change resampleCoefficientDeckCoordinate r j i slot c j e i = _
        rw [resampleCoefficientDeckCoordinate_apply, Function.extend_apply' c _ e he,
          Function.extend_apply' c _ _ hn]
        rfl
    · have hn : (⟨j, e, k⟩ : CoefficientDeckScalarIndex K E) ∉
          Set.range (coefficientDeckSelectedEmbedding j i slot hinj) := by
        rintro ⟨a, ha⟩
        have hp : (slot a, i) = (e, k) := by
          change (⟨j, slot a, i⟩ : CoefficientDeckScalarIndex K E) = ⟨j, e, k⟩ at ha
          simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using ha
        exact hk (congrArg Prod.snd hp).symm
      rw [Function.extend_apply' c _ _ hn]
      change resampleCoefficientDeckCoordinate r j i slot c j e k = r j e k
      simp [resampleCoefficientDeckCoordinate, hk]
  · have hn : (⟨q, e, k⟩ : CoefficientDeckScalarIndex K E) ∉
        Set.range (coefficientDeckSelectedEmbedding j i slot hinj) := by
      rintro ⟨a, ha⟩
      exact hq (congrArg Sigma.fst ha).symm
    rw [Function.extend_apply' c _ _ hn]
    change resampleCoefficientDeckCoordinate r j i slot c q e k = r q e k
    simp [resampleCoefficientDeckCoordinate, hq]

variable [Fintype K] [Fintype A] [∀ j, Fintype (E j)] [NeZero N]

theorem expect_resampleCoefficientDeckCoordinate
    (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (F : CoefficientDeckResidues (K := K) E N → ℝ) :
    (𝔼 r : CoefficientDeckResidues (K := K) E N,
      𝔼 c : A → ZMod N, F (resampleCoefficientDeckCoordinate r j i slot c)) = 𝔼 r, F r := by
  let e := coefficientDeckScalarEquiv (K := K) (E := E) (N := N)
  let f := coefficientDeckSelectedEmbedding j i slot hinj
  calc
    _ = 𝔼 r : CoefficientDeckScalarIndex K E → ZMod N,
        𝔼 c : A → ZMod N, F (e.symm (Function.extend f c r)) := by
      apply Fintype.expect_equiv e
      intro r
      apply Finset.expect_congr rfl
      intro c _
      rw [← coefficientDeckScalarEquiv_resample r j i slot hinj c]
      rfl
    _ = 𝔼 r : CoefficientDeckScalarIndex K E → ZMod N, F (e.symm r) :=
      expect_coordinate_resampling f f.injective (fun r => F (e.symm r))
    _ = _ := by
      apply Fintype.expect_equiv e.symm
      intro r
      rfl

theorem expect_coefficientDeck_selected
    (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (F : (A → ZMod N) → ℝ) :
    (𝔼 r : CoefficientDeckResidues (K := K) E N, F (fun a => r j (slot a) i)) =
      𝔼 c : A → ZMod N, F c := by
  rw [← expect_resampleCoefficientDeckCoordinate j i slot hinj
    (fun r => F (fun a => r j (slot a) i))]
  simp only [resampleCoefficientDeckCoordinate_selected _ _ _ slot hinj]
  exact Fintype.expect_const _

theorem coefficientDeck_expect_le_of_resampling
    (j : Fin m) (i : E j)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (F : CoefficientDeckResidues (K := K) E N → ℝ) {C : ℝ}
    (hF : ∀ r, (𝔼 c : A → ZMod N, F (resampleCoefficientDeckCoordinate r j i slot c)) ≤ C) :
    (𝔼 r : CoefficientDeckResidues (K := K) E N, F r) ≤ C := by
  rw [← expect_resampleCoefficientDeckCoordinate j i slot hinj F]
  calc
    _ ≤ 𝔼 _r : CoefficientDeckResidues (K := K) E N, C :=
      Finset.expect_le_expect (fun r _ => hF r)
    _ = C := Fintype.expect_const C

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}

abbrev AllocatedProjectionCoefficientIndex (K : Type*) (I : Fin m → Type*) (n : Fin m → ℕ) :=
  Σ a : LayerSamplerAxis I n, BoundedCoefficientExponent K (a.1.val + 1)

abbrev AllocatedActualCoefficientIndex (G X : Type*) (I E : Fin m → Type*)
    (n : Fin m → ℕ) (B : LayerSamplerAxis I n → Type*) :=
  (Option (LayerSamplerVariables G I n B) × X) ⊕
    (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E ⊕
      AllocatedProjectionCoefficientIndex (LayerSamplerVariables G I n B) I n)

abbrev AllocatedSelectedCoefficientIndex (X : Type*) (E : Fin m → Type*)
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :=
  Σ j : Fin m, AllocatedTaggedRankOutput X E inactive j × Fin L

noncomputable def allocatedActualCoefficientSlot
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedSelectedCoefficientIndex X E inactive L → AllocatedActualCoefficientIndex G X I E n B
  | ⟨_j, .inl x, l⟩ => .inl (some (.inl (spatial l)), x.val)
  | ⟨j, .inr (.inl i), l⟩ => .inr (.inl ⟨j,
      kernelRankCoefficientSlot (layerSamplerDegree I n) (kernel j) l, i⟩)
  | ⟨j, .inr (.inr a), l⟩ => .inr (.inr ⟨⟨j, a.val⟩,
      principalCoefficientSlot (layerSamplerDegree I n) ⟨j, a.val⟩ (block j a l)⟩)

theorem allocatedActualCoefficientSlot_injective
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩) :
    Function.Injective (allocatedActualCoefficientSlot (X := X) (E := E) inactive spatial kernel block) := by
  rintro ⟨j, o, l⟩ ⟨k, p, q⟩ he
  cases o with
  | inl x =>
    cases p with
    | inl y =>
      have hjk : j = k := Fin.ext (x.property.trans y.property.symm)
      subst k
      change Sum.inl (some (Sum.inl (spatial l)), x.val) =
        Sum.inl (some (Sum.inl (spatial q)), y.val) at he
      have hp := Sum.inl.inj he
      have hl : l = q := spatial.injective
        (Sum.inl.inj (Option.some.inj (congrArg Prod.fst hp)))
      have hxy : x = y := Subtype.ext (congrArg Prod.snd hp)
      subst q
      subst y
      rfl
    | inr p => cases p <;> cases he
  | inr o =>
    cases p with
    | inl y => cases o <;> cases he
    | inr p =>
      cases o with
      | inl i =>
        cases p with
        | inl t =>
          have hh := Sum.inl.inj (Sum.inr.inj he)
          have hjk : j = k := congrArg Sigma.fst hh
          subst k
          have hp : (kernelRankCoefficientSlot (B := B) (layerSamplerDegree I n) (kernel j) l, i) =
              (kernelRankCoefficientSlot (B := B) (layerSamplerDegree I n) (kernel j) q, t) := by
            simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hh
          have hl : l = q := kernelRankCoefficientSlot_injective
            (layerSamplerDegree I n) (kernel j) (Nat.zero_lt_succ _) (congrArg Prod.fst hp)
          have hit : i = t := congrArg Prod.snd hp
          subst q
          subst t
          rfl
        | inr a => cases he
      | inr a =>
        cases p with
        | inl t => cases he
        | inr b =>
          have hh := Sum.inr.inj (Sum.inr.inj he)
          have haxis : (⟨j, a.val⟩ : LayerSamplerAxis I n) = ⟨k, b.val⟩ := congrArg Sigma.fst hh
          have hjk : j = k := congrArg Sigma.fst haxis
          subst k
          have hab : a = b := Subtype.ext (by
            simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using haxis)
          subst b
          have hslot : principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, a.val⟩
              (block j a l) = principalCoefficientSlot (layerSamplerDegree I n) ⟨j, a.val⟩
              (block j a q) := by
            exact eq_of_heq (Sigma.mk.inj hh).2
          have hblocks := principalCoefficientSlot_injective (G := G)
            (layerSamplerDegree I n) ⟨j, a.val⟩ (Nat.zero_lt_succ _) hslot
          have hl : l = q := (block j a).injective hblocks
          subst q
          rfl

noncomputable def allocatedActualCoefficientEmbedding
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedSelectedCoefficientIndex X E inactive L ↪ AllocatedActualCoefficientIndex G X I E n B :=
  ⟨allocatedActualCoefficientSlot inactive spatial kernel block,
    allocatedActualCoefficientSlot_injective inactive spatial kernel block⟩

variable {R : Type*}

def allocatedReadNoise (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    Option (LayerSamplerVariables G I n B) × X → R :=
  fun t => f (.inl t)

def allocatedReadDeck (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    ∀ j : Fin m, BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → R :=
  fun j e i => f (.inr (.inl ⟨j, e, i⟩))

def allocatedReadProjection (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    ∀ a : LayerSamplerAxis I n,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (a.1.val + 1) → R :=
  fun a e => f (.inr (.inr ⟨a, e⟩))

def allocatedActualCoefficientEquiv (R : Type*) :
    (AllocatedActualCoefficientIndex G X I E n B → R) ≃
      ((Option (LayerSamplerVariables G I n B) × X → R) ×
       (∀ j : Fin m, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
          (j.val + 1) → E j → R) ×
       (∀ a : LayerSamplerAxis I n,
          BoundedCoefficientExponent (LayerSamplerVariables G I n B) (a.1.val + 1) → R)) where
  toFun f := (allocatedReadNoise f, allocatedReadDeck f, allocatedReadProjection f)
  invFun p t := match t with
    | .inl t => p.1 t
    | .inr (.inl ⟨j, e, i⟩) => p.2.1 j e i
    | .inr (.inr ⟨a, e⟩) => p.2.2 a e
  left_inv f := by
    funext t
    rcases t with t | t | t <;> rfl
  right_inv p := rfl

theorem allocatedActualCoefficientSlot_read_spatial
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → R)
    (j : Fin m) (x : SpatialDegreeOutput X j) (l : Fin L) :
    f (allocatedActualCoefficientSlot inactive spatial kernel block ⟨j, .inl x, l⟩) =
      allocatedReadNoise f (some (.inl (spatial l)), x.val) := rfl

theorem allocatedActualCoefficientSlot_read_deck
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → R)
    (j : Fin m) (i : E j) (l : Fin L) :
    f (allocatedActualCoefficientSlot inactive spatial kernel block ⟨j, .inr (.inl i), l⟩) =
      allocatedReadDeck f j (kernelRankCoefficientSlot (layerSamplerDegree I n) (kernel j) l) i := rfl

theorem allocatedActualCoefficientSlot_read_projection
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → R)
    (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j) (l : Fin L) :
    f (allocatedActualCoefficientSlot inactive spatial kernel block ⟨j, .inr (.inr a), l⟩) =
      allocatedReadProjection f ⟨j, a.val⟩
        (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, a.val⟩ (block j a l)) := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {K A : Type*} {m : ℕ} {E : Fin m → Type*} {N : ℕ}

noncomputable def resampleCoefficientDeckLayer
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (c : E j → A → ZMod N) :
    CoefficientDeckResidues (K := K) E N :=
  Function.update r j (fun e i => Function.extend slot (c i) (fun e => r j e i) e)

theorem resampleCoefficientDeckLayer_apply
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (c : E j → A → ZMod N)
    (e : BoundedCoefficientExponent K (j.val + 1)) (i : E j) :
    resampleCoefficientDeckLayer r j slot c j e i =
      Function.extend slot (c i) (fun e => r j e i) e := by
  simp only [resampleCoefficientDeckLayer, Function.update_self]

theorem resampleCoefficientDeckLayer_selected
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (c : E j → A → ZMod N) (a : A) (i : E j) :
    resampleCoefficientDeckLayer r j slot c j (slot a) i = c i a := by
  rw [resampleCoefficientDeckLayer_apply, hinj.extend_apply]

theorem modularDeckPolynomial_resampleLayer [Fintype K]
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (c : E j → A → ZMod N)
    (i : E j) :
    modularDeckPolynomial (resampleCoefficientDeckLayer r j slot c) j i =
      modularDeckPolynomial (resampleCoefficientDeckCoordinate r j i slot (c i)) j i := by
  simp only [modularDeckPolynomial, resampleCoefficientDeckLayer_apply,
    resampleCoefficientDeckCoordinate_apply]

theorem exists_coefficientDeck_layer_witness [Fintype K]
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (c : E j → A → ZMod N) :
    ∃ r' : CoefficientDeckResidues (K := K) E N, ∀ i : E j,
      modularDeckPolynomial r' j i =
        modularDeckPolynomial (resampleCoefficientDeckCoordinate r j i slot (c i)) j i :=
  ⟨resampleCoefficientDeckLayer r j slot c, modularDeckPolynomial_resampleLayer r j slot c⟩

def coefficientDeckLayerSelectedEmbedding (j : Fin m)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot) :
    E j × A ↪ CoefficientDeckScalarIndex K E where
  toFun p := ⟨j, slot p.2, p.1⟩
  inj' := by
    intro a b hab
    have hp : (slot a.2, a.1) = (slot b.2, b.1) := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hab
    exact Prod.ext (congrArg Prod.snd hp) (hinj (congrArg Prod.fst hp))

def coefficientDeckLayerFreshEquiv (j : Fin m) :
    (E j → A → ZMod N) ≃ (E j × A → ZMod N) where
  toFun c p := c p.1 p.2
  invFun c i a := c (i, a)
  left_inv _ := rfl
  right_inv _ := rfl

theorem coefficientDeckScalarEquiv_resampleLayer
    (r : CoefficientDeckResidues (K := K) E N) (j : Fin m)
    (slot : A → BoundedCoefficientExponent K (j.val + 1)) (hinj : Function.Injective slot)
    (c : E j → A → ZMod N) :
    coefficientDeckScalarEquiv (resampleCoefficientDeckLayer r j slot c) =
      Function.extend (coefficientDeckLayerSelectedEmbedding j slot hinj)
        (coefficientDeckLayerFreshEquiv j c) (coefficientDeckScalarEquiv r) := by
  funext t
  rcases t with ⟨q, e, i⟩
  by_cases hq : q = j
  · subst q
    by_cases he : e ∈ Set.range slot
    · obtain ⟨a, rfl⟩ := he
      change resampleCoefficientDeckLayer r j slot c j (slot a) i =
        Function.extend (coefficientDeckLayerSelectedEmbedding j slot hinj)
          (coefficientDeckLayerFreshEquiv j c) (coefficientDeckScalarEquiv r)
          (coefficientDeckLayerSelectedEmbedding j slot hinj (i, a))
      rw [resampleCoefficientDeckLayer_selected r j slot hinj,
        (coefficientDeckLayerSelectedEmbedding j slot hinj).injective.extend_apply]
      rfl
    · have hn : (⟨j, e, i⟩ : CoefficientDeckScalarIndex K E) ∉
          Set.range (coefficientDeckLayerSelectedEmbedding j slot hinj) := by
        rintro ⟨a, ha⟩
        have hp : (slot a.2, a.1) = (e, i) := by
          change (⟨j, slot a.2, a.1⟩ : CoefficientDeckScalarIndex K E) = ⟨j, e, i⟩ at ha
          simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using ha
        exact he ⟨a.2, congrArg Prod.fst hp⟩
      change resampleCoefficientDeckLayer r j slot c j e i = _
      rw [resampleCoefficientDeckLayer_apply, Function.extend_apply' (c i) _ e he,
        Function.extend_apply' _ _ _ hn]
      rfl
  · have hn : (⟨q, e, i⟩ : CoefficientDeckScalarIndex K E) ∉
        Set.range (coefficientDeckLayerSelectedEmbedding j slot hinj) := by
      rintro ⟨a, ha⟩
      exact hq (congrArg Sigma.fst ha).symm
    rw [Function.extend_apply' _ _ _ hn]
    change resampleCoefficientDeckLayer r j slot c q e i = r q e i
    simp [resampleCoefficientDeckLayer, hq]

variable [Fintype K] [Fintype A] [∀ j, Fintype (E j)] [NeZero N]

theorem expect_resampleCoefficientDeckLayer
    (j : Fin m) (slot : A → BoundedCoefficientExponent K (j.val + 1))
    (hinj : Function.Injective slot) (F : CoefficientDeckResidues (K := K) E N → ℝ) :
    (𝔼 r : CoefficientDeckResidues (K := K) E N,
      𝔼 c : E j → A → ZMod N, F (resampleCoefficientDeckLayer r j slot c)) = 𝔼 r, F r := by
  let e := coefficientDeckScalarEquiv (K := K) (E := E) (N := N)
  let f := coefficientDeckLayerSelectedEmbedding (E := E) j slot hinj
  let g := coefficientDeckLayerFreshEquiv (E := E) (A := A) (N := N) j
  calc
    _ = 𝔼 r : CoefficientDeckScalarIndex K E → ZMod N,
        𝔼 c : E j × A → ZMod N, F (e.symm (Function.extend f c r)) := by
      apply Fintype.expect_equiv e
      intro r
      apply Fintype.expect_equiv g
      intro c
      rw [← coefficientDeckScalarEquiv_resampleLayer r j slot hinj c]
      rfl
    _ = 𝔼 r : CoefficientDeckScalarIndex K E → ZMod N, F (e.symm r) :=
      expect_coordinate_resampling f f.injective (fun r => F (e.symm r))
    _ = _ := by
      apply Fintype.expect_equiv e.symm
      intro r
      rfl

theorem expect_coefficientDeck_layer_selected
    (j : Fin m) (slot : A → BoundedCoefficientExponent K (j.val + 1))
    (hinj : Function.Injective slot) (F : (E j → A → ZMod N) → ℝ) :
    (𝔼 r : CoefficientDeckResidues (K := K) E N, F (fun i a => r j (slot a) i)) =
      𝔼 c : E j → A → ZMod N, F c := by
  rw [← expect_resampleCoefficientDeckLayer j slot hinj (fun r => F (fun i a => r j (slot a) i))]
  simp only [resampleCoefficientDeckLayer_selected _ _ slot hinj]
  exact Fintype.expect_const _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)] {N L : ℕ} [NeZero N]

noncomputable local instance selectedIndexFintype
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :
    Fintype (AllocatedSelectedCoefficientIndex X E inactive L) := inferInstance

noncomputable local instance selectedIndexDecidableEq
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :
    DecidableEq (AllocatedSelectedCoefficientIndex X E inactive L) := Classical.decEq _

theorem expect_allocatedActualCoefficient_selected
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (F : (AllocatedSelectedCoefficientIndex X E inactive L → ZMod N) → ℝ) :
    (𝔼 c : AllocatedActualCoefficientIndex G X I E n B → ZMod N,
      F (c ∘ allocatedActualCoefficientSlot inactive spatial kernel block)) =
      𝔼 d : AllocatedSelectedCoefficientIndex X E inactive L → ZMod N, F d := by
  exact uniform_expect_coordinate_pullback
    (X := fun _ : AllocatedActualCoefficientIndex G X I E n B => ZMod N)
    (allocatedActualCoefficientSlot inactive spatial kernel block)
    (allocatedActualCoefficientSlot_injective inactive spatial kernel block) F

theorem expect_allocatedActualCoefficient_resample
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (F : (AllocatedActualCoefficientIndex G X I E n B → ZMod N) → ℝ) :
    (𝔼 c : AllocatedActualCoefficientIndex G X I E n B → ZMod N,
      𝔼 d : AllocatedSelectedCoefficientIndex X E inactive L → ZMod N,
        F (Function.extend (allocatedActualCoefficientSlot inactive spatial kernel block) d c)) =
      𝔼 c : AllocatedActualCoefficientIndex G X I E n B → ZMod N, F c :=
  expect_coordinate_resampling (allocatedActualCoefficientSlot inactive spatial kernel block)
    (allocatedActualCoefficientSlot_injective inactive spatial kernel block) F

theorem expect_allocatedActualCoefficient_selected_subfamily {T : Type*} [Fintype T]
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (e : T ↪ AllocatedSelectedCoefficientIndex X E inactive L) (F : (T → ZMod N) → ℝ) :
    (𝔼 c : AllocatedActualCoefficientIndex G X I E n B → ZMod N,
      F (fun t => c (allocatedActualCoefficientSlot inactive spatial kernel block (e t)))) =
      𝔼 d : T → ZMod N, F d := by
  exact uniform_expect_coordinate_pullback
    (X := fun _ : AllocatedActualCoefficientIndex G X I E n B => ZMod N)
    (fun t => allocatedActualCoefficientSlot inactive spatial kernel block (e t))
    ((allocatedActualCoefficientSlot_injective inactive spatial kernel block).comp e.injective) F

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}

abbrev AllocatedCongruenceCoefficientIndex (X : Type*) (E : Fin m → Type*)
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :=
  Σ j : Fin m, AllocatedCongruenceRankOutput X E inactive j × Fin L

abbrev AllocatedSmoothRankCoefficientIndex (X : Type*)
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :=
  Σ j : Fin m, (SpatialDegreeOutput X j ⊕ AllocatedCongruenceIntegerAxis inactive j) × Fin L

abbrev AllocatedDeckRankCoefficientIndex (E : Fin m → Type*) (L : ℕ) :=
  Σ j : Fin m, E j × Fin L

def allocatedCongruenceCoefficientSplit (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :
    AllocatedCongruenceCoefficientIndex X E inactive L ≃
      AllocatedSmoothRankCoefficientIndex X inactive L ⊕ AllocatedDeckRankCoefficientIndex E L where
  toFun k := match k with
    | ⟨j,.inl x,l⟩ => .inl ⟨j,.inl x,l⟩
    | ⟨j,.inr (.inl e),l⟩ => .inr ⟨j,e,l⟩
    | ⟨j,.inr (.inr i),l⟩ => .inl ⟨j,.inr i,l⟩
  invFun k := match k with
    | .inl ⟨j,.inl x,l⟩ => ⟨j,.inl x,l⟩
    | .inr ⟨j,e,l⟩ => ⟨j,.inr (.inl e),l⟩
    | .inl ⟨j,.inr i,l⟩ => ⟨j,.inr (.inr i),l⟩
  left_inv := by rintro ⟨j,(x | e | i),l⟩ <;> rfl
  right_inv := by rintro (⟨j,(x | i),l⟩ | ⟨j,e,l⟩) <;> rfl

def allocatedCongruenceCoefficientEmbedding (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :
    AllocatedCongruenceCoefficientIndex X E inactive L ↪
      AllocatedSelectedCoefficientIndex X E inactive L :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _)
    (fun j => Function.Embedding.prodMap (allocatedCongruenceOutputEmbedding inactive j)
      (Function.Embedding.refl _))

noncomputable def allocatedCongruenceActualCoefficientEmbedding
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedCongruenceCoefficientIndex X E inactive L ↪ AllocatedActualCoefficientIndex G X I E n B :=
  (allocatedCongruenceCoefficientEmbedding inactive L).trans
    (allocatedActualCoefficientEmbedding inactive spatial kernel block)

noncomputable def allocatedMixedSelectedValues (inactive : LayerSamplerAxis I n → Prop)
    {L N : ℕ} (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N) :
    AllocatedCongruenceCoefficientIndex X E inactive L → ℤ :=
  Sum.elim x (fun j => (deck j).val) ∘ allocatedCongruenceCoefficientSplit inactive L

theorem allocatedMixedSelectedValues_spatial (inactive : LayerSamplerAxis I n → Prop)
    {L N : ℕ} (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N)
    (j : Fin m) (z : SpatialDegreeOutput X j) (l : Fin L) :
    allocatedMixedSelectedValues inactive x deck ⟨j,.inl z,l⟩ = x ⟨j,.inl z,l⟩ := rfl

theorem allocatedMixedSelectedValues_deck (inactive : LayerSamplerAxis I n → Prop)
    {L N : ℕ} (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N)
    (j : Fin m) (e : E j) (l : Fin L) :
    allocatedMixedSelectedValues inactive x deck ⟨j,.inr (.inl e),l⟩ = (deck ⟨j,e,l⟩).val := rfl

theorem allocatedMixedSelectedValues_integer (inactive : LayerSamplerAxis I n → Prop)
    {L N : ℕ} (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N)
    (j : Fin m) (i : AllocatedCongruenceIntegerAxis inactive j) (l : Fin L) :
    allocatedMixedSelectedValues inactive x deck ⟨j,.inr (.inr i),l⟩ = x ⟨j,.inr i,l⟩ := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}

def AllocatedRankComponentCoefficient
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m) :
    AllocatedCongruenceRankOutput X E inactive j → Type _
  | .inl _ => Option (LayerSamplerVariables G I n B)
  | .inr _ => BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)

abbrev AllocatedRankComponentCoefficientIndex
    (G X : Type*) (I E : Fin m → Type*) (n : Fin m → ℕ)
    (B : LayerSamplerAxis I n → Type*) (inactive : LayerSamplerAxis I n → Prop) :=
  Σ t : (Σ j : Fin m, AllocatedCongruenceRankOutput X E inactive j),
    AllocatedRankComponentCoefficient (G := G) (B := B) inactive t.1 t.2

def allocatedRankComponentCoefficientSlot
    (inactive : LayerSamplerAxis I n → Prop) :
    AllocatedRankComponentCoefficientIndex G X I E n B inactive →
      AllocatedActualCoefficientIndex G X I E n B
  | ⟨⟨_j, .inl x⟩, q⟩ => .inl (q, x.val)
  | ⟨⟨j, .inr (.inl i)⟩, q⟩ => .inr (.inl ⟨j, q, i⟩)
  | ⟨⟨j, .inr (.inr i)⟩, q⟩ => .inr (.inr ⟨⟨j, .inr i.val⟩, q⟩)

theorem allocatedRankComponentCoefficientSlot_injective
    (inactive : LayerSamplerAxis I n → Prop) :
    Function.Injective
      (allocatedRankComponentCoefficientSlot (G := G) (X := X) (E := E) (B := B) inactive) := by
  rintro ⟨⟨j, o⟩, q⟩ ⟨⟨k, p⟩, r⟩ he
  cases o with
  | inl x =>
    cases p with
    | inl y =>
      have hjk : j = k := Fin.ext (x.property.trans y.property.symm)
      subst k
      have hp : (q, x.val) = (r, y.val) := Sum.inl.inj he
      have hxy : x = y := Subtype.ext (congrArg Prod.snd hp)
      subst y
      have hqr : q = r := congrArg Prod.fst hp
      subst r
      rfl
    | inr p => cases p <;> cases he
  | inr o =>
    cases p with
    | inl y => cases o <;> cases he
    | inr p =>
      cases o with
      | inl i =>
        cases p with
        | inl t =>
          have hh := Sum.inl.inj (Sum.inr.inj he)
          have hjk : j = k := congrArg Sigma.fst hh
          subst k
          have hp : (q, i) = (r, t) := by
            simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and,
              AllocatedRankComponentCoefficient] using hh
          have hit : i = t := congrArg Prod.snd hp
          subst t
          have hqr : q = r := congrArg Prod.fst hp
          subst r
          rfl
        | inr a => cases he
      | inr a =>
        cases p with
        | inl t => cases he
        | inr b =>
          have hh := Sum.inr.inj (Sum.inr.inj he)
          have haxis : (⟨j, .inr a.val⟩ : LayerSamplerAxis I n) = ⟨k, .inr b.val⟩ :=
            congrArg Sigma.fst hh
          have hjk : j = k := congrArg Sigma.fst haxis
          subst k
          have hab : a = b := Subtype.ext (by
            apply Sum.inr.inj
            exact eq_of_heq (Sigma.mk.inj haxis).2)
          subst b
          have hqr : q = r := eq_of_heq (Sigma.mk.inj hh).2
          subst r
          rfl

def allocatedRankComponentCoefficientEmbedding
    (inactive : LayerSamplerAxis I n → Prop) :
    AllocatedRankComponentCoefficientIndex G X I E n B inactive ↪
      AllocatedActualCoefficientIndex G X I E n B :=
  ⟨allocatedRankComponentCoefficientSlot inactive,
    allocatedRankComponentCoefficientSlot_injective inactive⟩

noncomputable def allocatedRankComponentSelectedSlot
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (j : Fin m) : (o : AllocatedCongruenceRankOutput X E inactive j) →
      Fin L → AllocatedRankComponentCoefficient (G := G) (B := B) inactive j o
  | .inl _ => spatialKernelRankSlot spatial
  | .inr (.inl _) => kernelRankCoefficientSlot (layerSamplerDegree I n) (kernel j)
  | .inr (.inr i) => canonicalPrincipalSubblockSlot (layerSamplerDegree I n)
      ⟨j, .inr i.val⟩ (block j (allocatedCongruenceIntegerEmbedding inactive j i))

theorem allocatedRankComponentSelectedSlot_injective
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j) :
    Function.Injective (allocatedRankComponentSelectedSlot inactive spatial kernel block j o) := by
  rcases o with x | i | a
  · exact spatialKernelRankSlot_injective spatial
  · exact kernelRankCoefficientSlot_injective (layerSamplerDegree I n) (kernel j)
      (Nat.zero_lt_succ _)
  · exact canonicalPrincipalSubblockSlot_injective (layerSamplerDegree I n)
      ⟨j, .inr a.val⟩ (Nat.zero_lt_succ _)
      (block j (allocatedCongruenceIntegerEmbedding inactive j a))

noncomputable def allocatedRankComponentSelectedEmbedding
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j) :
    Fin L ↪ AllocatedRankComponentCoefficient (G := G) (B := B) inactive j o :=
  ⟨allocatedRankComponentSelectedSlot inactive spatial kernel block j o,
    allocatedRankComponentSelectedSlot_injective inactive spatial kernel block j o⟩

theorem allocatedRankComponentCoefficientEmbedding_selected
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j) (l : Fin L) :
    allocatedRankComponentCoefficientEmbedding inactive
      ⟨⟨j, o⟩, allocatedRankComponentSelectedEmbedding inactive spatial kernel block j o l⟩ =
      allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block ⟨j, o, l⟩ := by
  rcases o with x | i | a <;> rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}

def allocatedMixedCoefficientEquiv (inactive : LayerSamplerAxis I n → Prop) (L : ℕ)
    (R : Type*) [AddCommGroup R] :
    ((AllocatedSmoothRankCoefficientIndex X inactive L ⊕ AllocatedDeckRankCoefficientIndex E L) → R) ≃+
      (AllocatedCongruenceCoefficientIndex X E inactive L → R) where
  toFun f := f ∘ allocatedCongruenceCoefficientSplit inactive L
  invFun f := f ∘ (allocatedCongruenceCoefficientSplit inactive L).symm
  left_inv f := by funext j; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv f := by funext j; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  map_add' _ _ := rfl

noncomputable local instance congruenceIndexFintype [Fintype X] [∀ j, Fintype (E j)]
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :
    Fintype (AllocatedCongruenceCoefficientIndex X E inactive L) := inferInstance

noncomputable local instance congruenceIndexDecidableEq
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :
    DecidableEq (AllocatedCongruenceCoefficientIndex X E inactive L) := Classical.decEq _

theorem allocatedMixedCoefficient_uniform_event [Fintype X] [∀ j, Fintype (E j)]
    (inactive : LayerSamplerAxis I n → Prop) (L M : ℕ) [NeZero M]
    (F : (AllocatedCongruenceCoefficientIndex X E inactive L → ZMod M) → Prop) :
    (FiniteProbabilityWeights.uniform
      ((AllocatedSmoothRankCoefficientIndex X inactive L ⊕ AllocatedDeckRankCoefficientIndex E L) → ZMod M)).eventProbability
        (fun f => F (allocatedMixedCoefficientEquiv inactive L (ZMod M) f)) =
      (FiniteProbabilityWeights.uniform
        (AllocatedCongruenceCoefficientIndex X E inactive L → ZMod M)).eventProbability F := by
  exact uniform_mean_surjective_hom
    (allocatedMixedCoefficientEquiv (X := X) (E := E) inactive L (ZMod M)).toAddMonoidHom
    (allocatedMixedCoefficientEquiv (X := X) (E := E) inactive L (ZMod M)).surjective
    (fun f => if F f then (1 : ℝ) else 0)

theorem allocatedMixedCoefficientEquiv_cast (inactive : LayerSamplerAxis I n → Prop)
    {L N : ℕ} [NeZero N] (M : ℕ)
    (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N) :
    allocatedMixedCoefficientEquiv inactive L (ZMod M)
      (Sum.elim (fun j => (x j : ZMod M)) (fun j => ZMod.cast (deck j))) =
        fun j => (allocatedMixedSelectedValues inactive x deck j : ZMod M) := by
  funext j
  rcases j with ⟨j,(z | e | i),l⟩
  · rfl
  · exact (ZMod.cast_eq_val _).trans (Int.cast_natCast _).symm
  · rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularVectorCoefficientExceptions
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

theorem vectorDesignatedRank_exceptional_probability {A B I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {p a n s m : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a) (hns : n + 1 ≤ s) (hBm : Fintype.card B ≤ m)
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod (p ^ a)))
    (hcard : ∀ b j, (S b j).card = n + 1)
    (hdisjoint : ∀ b, Pairwise (fun j k => Disjoint (S b j) (S b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((s : ℝ) ^ (4 / modularRankSmallBallExponent s)) ≤ (p : ℝ) ^ a)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card A) :
    (FiniteProbabilityWeights.uniform (B → A → ZMod (p ^ a))).eventProbability
      (fun c => ∃ w : B → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
        ((p : ℝ) ^ a) ^ (-C) < vectorDesignatedRankFailureProbability (p ^ a) n S Q w c) ≤
      ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  let Row := {w : B → ZMod (p ^ a) // ∃ b, IsUnit (w b)}
  let ρ : Row → (B → A → ZMod (p ^ a)) → ℝ :=
    fun w => vectorDesignatedRankFailureProbability (p ^ a) n S Q w.val
  have hρ (w : Row) (c) : 0 ≤ ρ w c :=
    vectorDesignatedRankFailureProbability_nonneg (p ^ a) n S Q w.val c
  have hmean (w : Row) :
      (FiniteProbabilityWeights.uniform (B → A → ZMod (p ^ a))).mean (ρ w) ≤
        ((s : ℝ) * ((p : ℝ) ^ a) ^ (-modularRankSmallBallExponent s)) ^ Fintype.card A :=
    vectorDesignatedRankFailureProbability_mean_le hp ha hns S Q hcard hdisjoint w.val w.property
  have hq1 : (1 : ℝ) ≤ (p : ℝ) ^ a := by
    exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hcount : (Fintype.card Row : ℝ) ≤ ((p : ℝ) ^ a) ^ (m : ℝ) := by
    calc
      _ ≤ (Fintype.card (B → ZMod (p ^ a)) : ℝ) := by
        exact_mod_cast Fintype.card_subtype_le (fun w : B → ZMod (p ^ a) => ∃ b, IsUnit (w b))
      _ = ((p : ℝ) ^ a) ^ (Fintype.card B : ℝ) := by
        simp [ZMod.card, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by exact_mod_cast hBm)
  have hrows : (Fintype.card Row : ℝ) ≤ (s : ℝ) * ((p : ℝ) ^ a) ^ (m : ℝ) := by
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hnonneg : 0 ≤ ((p : ℝ) ^ a) ^ (m : ℝ) := by positivity
    nlinarith
  have h := modularRank_exceptional_probability_of_parameters
    (FiniteProbabilityWeights.uniform (B → A → ZMod (p ^ a))) ρ hρ
    hC (Nat.cast_nonneg m) hq hJ hrows hmean
  simpa only [ρ, Row, Subtype.exists, exists_prop] using h

theorem taggedVectorDesignatedRank_exceptional_probability {T A I : Type*}
    [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {B : T → Type*}
    [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]
    {p a s m : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (S : ∀ t, B t → A → Finset I)
    (Q : ∀ t, B t → MvPolynomial I (ZMod (p ^ a)))
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((s : ℝ) ^ (4 / modularRankSmallBallExponent s)) ≤ (p : ℝ) ^ a)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card A) :
    (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))).eventProbability
      (fun c => ∃ t, ∃ w : B t → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
        ((p : ℝ) ^ a) ^ (-C) <
          vectorDesignatedRankFailureProbability (p ^ a) (n t) (S t) (Q t) w (c t)) ≤
      ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  let Rows (t : T) := {w : B t → ZMod (p ^ a) // ∃ b, IsUnit (w b)}
  let Row := Σ t, Rows t
  let ρ : Row → (∀ t, B t → A → ZMod (p ^ a)) → ℝ := fun w c =>
    vectorDesignatedRankFailureProbability (p ^ a) (n w.1) (S w.1) (Q w.1) w.2.val (c w.1)
  have hρ (w : Row) (c) : 0 ≤ ρ w c :=
    vectorDesignatedRankFailureProbability_nonneg (p ^ a) (n w.1) (S w.1) (Q w.1) w.2.val (c w.1)
  have hmean (w : Row) :
      (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))).mean (ρ w) ≤
        ((s : ℝ) * ((p : ℝ) ^ a) ^ (-modularRankSmallBallExponent s)) ^ Fintype.card A := by
    rw [FiniteProbabilityWeights.uniform_mean]
    change (𝔼 c : ∀ t, B t → A → ZMod (p ^ a),
      vectorDesignatedRankFailureProbability (p ^ a) (n w.1) (S w.1) (Q w.1) w.2.val (c w.1)) ≤ _
    rw [expect_uniform_coordinate w.1]
    have h := vectorDesignatedRankFailureProbability_mean_le hp ha (hns w.1)
      (S w.1) (Q w.1) (hcard w.1) (hdisjoint w.1) w.2.val w.2.property
    simpa only [FiniteProbabilityWeights.uniform_mean] using h
  have hq1 : (1 : ℝ) ≤ (p : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hcount (t : T) : (Fintype.card (Rows t) : ℝ) ≤ ((p : ℝ) ^ a) ^ (m : ℝ) := by
    calc
      _ ≤ (Fintype.card (B t → ZMod (p ^ a)) : ℝ) := by
        exact_mod_cast Fintype.card_subtype_le (fun w : B t → ZMod (p ^ a) => ∃ b, IsUnit (w b))
      _ = ((p : ℝ) ^ a) ^ (Fintype.card (B t) : ℝ) := by
        simp [ZMod.card, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by exact_mod_cast hBm t)
  have hrows : (Fintype.card Row : ℝ) ≤ (s : ℝ) * ((p : ℝ) ^ a) ^ (m : ℝ) := by
    change (Fintype.card (Σ t, Rows t) : ℝ) ≤ _
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _t : T, ((p : ℝ) ^ a) ^ (m : ℝ) := Finset.sum_le_sum (fun t _ => hcount t)
      _ = (Fintype.card T : ℝ) * ((p : ℝ) ^ a) ^ (m : ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hTs) (by positivity)
  have h := modularRank_exceptional_probability_of_parameters
    (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))) ρ hρ
    hC (Nat.cast_nonneg m) hq hJ hrows hmean
  have hev (c : ∀ t, B t → A → ZMod (p ^ a)) :
      (∃ w : Row, ((p : ℝ) ^ a) ^ (-C) < ρ w c) ↔
        (∃ t, ∃ w : B t → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
          ((p : ℝ) ^ a) ^ (-C) <
            vectorDesignatedRankFailureProbability (p ^ a) (n t) (S t) (Q t) w (c t)) := by
    constructor
    · rintro ⟨⟨t, ⟨w, hw⟩⟩, hh⟩
      exact ⟨t, w, hw, hh⟩
    · rintro ⟨t, w, hw, hh⟩
      exact ⟨⟨t, ⟨w, hw⟩⟩, hh⟩
  simpa only [hev] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedModularRankTaggedPolynomials
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]
    {N L : ℕ}

noncomputable def allocatedDegreeRankPolynomial
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (c : AllocatedDegreeRankOutput E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N) :
    AllocatedDegreeRankOutput E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) (ZMod N)
  | .inl i => homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (modularDeckPolynomial (resampleCoefficientDeckCoordinate r j i
          (kernelRankCoefficientSlot (layerSamplerDegree I n) kernel) (c (.inl i))) j i))
  | .inr a => homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (modularBoundedCoefficientPolynomial (j.val + 1)
          (Function.extend (canonicalPrincipalSubblockSlot (layerSamplerDegree I n)
            ⟨j,a.val⟩ (block a)) (c (.inr a)) (projection a))))

noncomputable def allocatedDegreeRankResidual
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedDegreeRankOutput E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) (ZMod N)
  | .inl i => killCompl (allocatedLongEmbedding inactive).injective
      (homogeneousComponent (j.val + 1)
        (modularUnselectedCoefficientPolynomial (j.val + 1)
          (kernelRankCoefficientSlot (layerSamplerDegree I n) kernel) (fun q => r j q i)))
  | .inr a => canonicalSelectedLongTopResidual inactive (layerSamplerDegree I n)
      (allocatedDegreeLongAxis inactive j a) (block a) (projection a)

theorem allocatedDegreeRankPolynomial_eq_designated
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (c : AllocatedDegreeRankOutput E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedDegreeRankOutput E inactive j) :
    allocatedDegreeRankPolynomial inactive j r projection kernel block c v o =
      designatedVectorComponent (allocatedDegreeRankBlock inactive j kernel block)
        (allocatedDegreeRankResidual inactive j r projection kernel block) c o := by
  cases o with
  | inl i =>
    exact modularDeckPolynomial_kernel_resample_long_top inactive r j i kernel (c (.inl i)) v
  | inr a =>
    exact allocatedBoundedCoefficient_selected_long_top inactive
      (allocatedDegreeLongAxis inactive j a) (block a) (projection a) (c (.inr a)) v

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]
    {N L : ℕ}

noncomputable def allocatedTaggedRankPolynomial
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (c : AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N) :
    AllocatedTaggedRankOutput X E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) (ZMod N)
  | .inl x => homogeneousComponent 1
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (spatialRankPolynomial (Function.extend (spatialKernelRankSlot spatial)
          (c (.inl x)) (fun d => noise (d,x.val)))))
  | .inr o => allocatedDegreeRankPolynomial inactive j r projection kernel block
      (fun o => c (.inr o)) v o

noncomputable def allocatedTaggedRankResidual
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedTaggedRankOutput X E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) (ZMod N)
  | .inl x => killCompl (allocatedLongEmbedding inactive).injective
      (homogeneousComponent 1
        (∑ d ∈ Finset.univ.filter (fun d => d ∉ Set.range
          (spatialKernelRankSlot (P := PrincipalTupleIndex B (layerSamplerDegree I n)) spatial)),
          MvPolynomial.monomial (spatialRankExponent d) (noise (d,x.val))))
  | .inr o => allocatedDegreeRankResidual inactive j r projection kernel block o

theorem allocatedTaggedRankPolynomial_eq_designated
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (c : AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedTaggedRankOutput X E inactive j) :
    allocatedTaggedRankPolynomial inactive j noise r projection spatial kernel block c v o =
      designatedVectorComponent (allocatedTaggedRankBlock inactive j spatial kernel block)
        (allocatedTaggedRankResidual inactive j noise r projection spatial kernel block) c o := by
  cases o with
  | inl x =>
    have h := allocatedSpatialRankPolynomial_kernel_selected_long inactive spatial
      (fun d => noise (d,x.val)) (c (.inl x)) v
    simpa only [allocatedTaggedRankPolynomial, designatedVectorComponent,
      allocatedTaggedRankResidual, allocatedTaggedRankBlock,
      allocatedSpatialRankBlock_product] using h
  | inr o =>
    simpa only [allocatedTaggedRankPolynomial, designatedVectorComponent,
      allocatedTaggedRankBlock, allocatedTaggedRankResidual] using
      allocatedDegreeRankPolynomial_eq_designated inactive j r projection kernel block
        (fun o => c (.inr o)) v o

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ModularCoefficientBadPrimeProduct
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def modularCoefficientPrimeThreshold (s : ℕ) : ℕ :=
  max 2 ⌈(s : ℝ) ^ (4 / modularRankSmallBallExponent s)⌉₊

theorem modularCoefficientPrimeThreshold_two_le (s : ℕ) :
    2 ≤ modularCoefficientPrimeThreshold s := le_max_left _ _

theorem modularCoefficientPrimeThreshold_real (s : ℕ) :
    max 2 ((s : ℝ) ^ (4 / modularRankSmallBallExponent s)) ≤
      (modularCoefficientPrimeThreshold s : ℝ) := by
  apply max_le
  · exact_mod_cast modularCoefficientPrimeThreshold_two_le s
  · exact (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_max_right 2 ⌈(s : ℝ) ^ (4 / modularRankSmallBallExponent s)⌉₊))

theorem modularCoefficientPrimeThreshold_le_primePower {s p a : ℕ}
    (h : modularCoefficientPrimeThreshold s ≤ p ^ a) :
    max 2 ((s : ℝ) ^ (4 / modularRankSmallBallExponent s)) ≤ (p : ℝ) ^ a := by
  have hc : (modularCoefficientPrimeThreshold s : ℝ) ≤ (p : ℝ) ^ a := by
    exact_mod_cast h
  exact (modularCoefficientPrimeThreshold_real s).trans hc

theorem primePower_rpow_neg_ten (p a : ℕ) :
    ((p : ℝ) ^ a) ^ (-(10 : ℝ)) = 1 / ((p ^ a : ℕ) : ℝ) ^ 10 := by
  rw [Real.rpow_neg (by positivity)]
  norm_cast
  rw [one_div]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {T D : Type*} {B : T → Type*}

noncomputable def taggedCoefficientReduction {M N : ℕ} (hMN : M ∣ N) :
    (∀ t, B t → D → ZMod N) →+ (∀ t, B t → D → ZMod M) where
  toFun c t b j := ZMod.castHom hMN (ZMod M) (c t b j)
  map_zero' := by ext t b j; simp
  map_add' := by
    intro c d
    ext t b j
    exact map_add (ZMod.castHom hMN (ZMod M)) (c t b j) (d t b j)

theorem taggedCoefficientReduction_surjective {M N : ℕ} (hMN : M ∣ N) :
    Function.Surjective (taggedCoefficientReduction (T := T) (B := B) (D := D) hMN) := by
  intro y
  choose c hc using fun t b j => ZMod.castHom_surjective hMN (y t b j)
  exact ⟨c, funext fun t => funext fun b => funext (hc t b)⟩

theorem uniform_taggedCoefficientReduction_event
    [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (E : (∀ t, B t → D → ZMod M) → Prop) :
    (FiniteProbabilityWeights.uniform (∀ t, B t → D → ZMod N)).eventProbability
      (fun c => E (taggedCoefficientReduction hMN c)) =
      (FiniteProbabilityWeights.uniform (∀ t, B t → D → ZMod M)).eventProbability E := by
  exact uniform_mean_surjective_hom (taggedCoefficientReduction hMN)
    (taggedCoefficientReduction_surjective hMN) (fun c => if E c then 1 else 0)

end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {T D I : Type*} [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {B : T → Type*} [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]

def topDepthCoefficientBad {p : ℕ} [NeZero p] (depth : ℕ)
    (n : T → ℕ) (S : ∀ t, B t → D → Finset I)
    (Q : ∀ t, B t → MvPolynomial I (ZMod (p ^ depth)))
    (C : ℝ) (a : ℕ) (c : ∀ t, B t → D → ZMod (p ^ depth)) : Prop :=
  ∃ ha : a ≤ depth, ∃ t, ∃ w : B t → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
    ((p : ℝ) ^ a) ^ (-C) <
      vectorDesignatedRankFailureProbability (p ^ a) (n t) (S t)
        (fun b => (Q t b).map (ZMod.castHom (pow_dvd_pow p ha) (ZMod (p ^ a)))) w
        (taggedCoefficientReduction (pow_dvd_pow p ha) c t)

omit [Fintype T] [DecidableEq T] in
theorem topDepthCoefficientBad_iff {p depth a : ℕ} [NeZero p] (ha : a ≤ depth)
    (n : T → ℕ) (S : ∀ t, B t → D → Finset I)
    (Q : ∀ t, B t → MvPolynomial I (ZMod (p ^ depth)))
    (C : ℝ) (c : ∀ t, B t → D → ZMod (p ^ depth)) :
    topDepthCoefficientBad depth n S Q C a c ↔
      ∃ t, ∃ w : B t → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
        ((p : ℝ) ^ a) ^ (-C) <
          vectorDesignatedRankFailureProbability (p ^ a) (n t) (S t)
            (fun b => (Q t b).map (ZMod.castHom (pow_dvd_pow p ha) (ZMod (p ^ a)))) w
            (taggedCoefficientReduction (pow_dvd_pow p ha) c t) := by
  constructor
  · rintro ⟨h, ht⟩
    exact ht
  · exact fun ht => ⟨ha, ht⟩

theorem topDepthCoefficientBad_probability {p depth a s m : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a) (had : a ≤ depth)
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (S : ∀ t, B t → D → Finset I)
    (Q : ∀ t, B t → MvPolynomial I (ZMod (p ^ depth)))
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((s : ℝ) ^ (4 / modularRankSmallBallExponent s)) ≤ (p : ℝ) ^ a)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card D) :
    (FiniteProbabilityWeights.uniform (∀ t, B t → D → ZMod (p ^ depth))).eventProbability
      (topDepthCoefficientBad depth n S Q C a) ≤ ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  let f := ZMod.castHom (pow_dvd_pow p had) (ZMod (p ^ a))
  let Qlow := fun t b => (Q t b).map f
  let E : (∀ t, B t → D → ZMod (p ^ a)) → Prop := fun c =>
    ∃ t, ∃ w : B t → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
      ((p : ℝ) ^ a) ^ (-C) <
        vectorDesignatedRankFailureProbability (p ^ a) (n t) (S t) (Qlow t) w (c t)
  have he : topDepthCoefficientBad depth n S Q C a =
      fun c => E (taggedCoefficientReduction (pow_dvd_pow p had) c) := by
    funext c
    exact propext (topDepthCoefficientBad_iff had n S Q C c)
  rw [he, uniform_taggedCoefficientReduction_event]
  exact taggedVectorDesignatedRank_exceptional_probability hp ha n hns hTs hBm
    S Qlow hcard hdisjoint hC hq hJ

end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {T D I : Type*} [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {B : T → Type*} [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]

def coefficientPrimeArrayBad (P : Finset ℕ) (depth : ℕ → ℕ)
    [∀ p : P, NeZero p.val] (n : T → ℕ) (S : ∀ t, B t → D → Finset I)
    (Q : ∀ p : P, ∀ t, B t → MvPolynomial I (ZMod (p.val ^ depth p.val))) (C : ℝ) :
    ℕ → ℕ → (∀ p : P, ∀ t, B t → D → ZMod (p.val ^ depth p.val)) → Prop :=
  primeArrayBad P (fun p a => topDepthCoefficientBad (depth p.val) n S (Q p) C a)

theorem coefficientPrimeArray_bad_product_probability
    (P : Finset ℕ) (depth : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) {s m R : ℕ} (hR : 0 < R)
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (S : ∀ t, B t → D → Finset I)
    (Q : ∀ p : P, ∀ t, B t → MvPolynomial I (ZMod (p.val ^ depth p.val)))
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card D) :
    (FiniteProbabilityWeights.pi (fun p : P =>
      FiniteProbabilityWeights.uniform (∀ t, B t → D → ZMod (p.val ^ depth p.val)))).eventProbability
      (fun c => smallPrimePowerCorrection (modularCoefficientPrimeThreshold s) * R <
        ∏ p ∈ P, p ^ largestTestedBadDepth depth
          (coefficientPrimeArrayBad P depth n S Q C) p c) ≤ 2 / (9 * (R : ℝ) ^ 9) := by
  let maxPower := max 1 (P.sup (fun p => p ^ depth p))
  have hmax : ∀ p ∈ P, p ^ depth p ≤ maxPower := by
    intro p hp
    exact (Finset.le_sup (f := fun p => p ^ depth p) hp).trans (le_max_right _ _)
  apply independent_largestBadPrimeProduct_probability P
    (fun p : P => FiniteProbabilityWeights.uniform (∀ t, B t → D → ZMod (p.val ^ depth p.val)))
    (fun p a => topDepthCoefficientBad (depth p.val) n S (Q p) C a) depth
    hprime (modularCoefficientPrimeThreshold_two_le s) (le_max_left 1 _) hR hmax
  intro p a ha had hlarge
  have h := topDepthCoefficientBad_probability (hprime p.val p.property) ha had n hns hTs hBm
    S (Q p) hcard hdisjoint hC (modularCoefficientPrimeThreshold_le_primePower hlarge) hJ
  simpa only [primePower_rpow_neg_ten] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankActualRead
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

theorem extend_selected_original {A K R : Type*} (slot : A → K)
    (hinj : Function.Injective slot) (c : K → R) :
    Function.extend slot (fun a => c (slot a)) c = c := by
  funext k
  by_cases hk : k ∈ Set.range slot
  · obtain ⟨a,rfl⟩ := hk
    exact hinj.extend_apply _ _ a
  · exact Function.extend_apply' _ _ k hk

namespace VectorPolynomial
variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]
    {N L : ℕ}

noncomputable def allocatedSelectedRankCoefficients
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod N
  | .inl x, l => noise (spatialKernelRankSlot spatial l,x.val)
  | .inr (.inl i), l => r j (kernelRankCoefficientSlot (layerSamplerDegree I n) kernel l) i
  | .inr (.inr a), l => projection a
      (canonicalPrincipalSubblockSlot (layerSamplerDegree I n) ⟨j,a.val⟩ (block a) l)

noncomputable def allocatedOriginalTaggedTop
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N) :
    AllocatedTaggedRankOutput X E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) (ZMod N)
  | .inl x => homogeneousComponent 1
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (spatialRankPolynomial (fun d => noise (d,x.val))))
  | .inr (.inl i) => homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v (modularDeckPolynomial r j i))
  | .inr (.inr a) => homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (modularBoundedCoefficientPolynomial (j.val + 1) (projection a)))

theorem allocatedTaggedRankPolynomial_original
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedTaggedRankOutput X E inactive j) :
    allocatedTaggedRankPolynomial inactive j noise r projection spatial kernel block
      (allocatedSelectedRankCoefficients inactive j noise r projection spatial kernel block) v o =
        allocatedOriginalTaggedTop inactive j noise r projection v o := by
  rcases o with x | i | a
  · have hs : allocatedSelectedRankCoefficients inactive j noise r projection spatial kernel block
        (.inl x) = fun l => noise (spatialKernelRankSlot spatial l,x.val) := by
      funext l
      rfl
    simp only [allocatedTaggedRankPolynomial, allocatedOriginalTaggedTop, hs]
    rw [extend_selected_original _ (spatialKernelRankSlot_injective spatial) (fun d => noise (d,x.val))]
  · have hs : allocatedSelectedRankCoefficients inactive j noise r projection spatial kernel block
        (.inr (.inl i)) = fun l => r j (kernelRankCoefficientSlot (layerSamplerDegree I n) kernel l) i := by
      funext l
      rfl
    simp only [allocatedTaggedRankPolynomial, allocatedDegreeRankPolynomial,
      allocatedOriginalTaggedTop, modularDeckPolynomial, resampleCoefficientDeckCoordinate_apply, hs]
    rw [extend_selected_original _ (kernelRankCoefficientSlot_injective
      (layerSamplerDegree I n) kernel (Nat.zero_lt_succ _)) (fun q => r j q i)]
  · have hs : allocatedSelectedRankCoefficients inactive j noise r projection spatial kernel block
        (.inr (.inr a)) = fun l => projection a
          (canonicalPrincipalSubblockSlot (layerSamplerDegree I n) ⟨j,a.val⟩ (block a) l) := by
      funext l
      rfl
    simp only [allocatedTaggedRankPolynomial, allocatedDegreeRankPolynomial,
      allocatedOriginalTaggedTop, hs]
    exact congrArg
      (fun coefficients : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N =>
        homogeneousComponent (j.val + 1)
          (conditionPolynomial (allocatedLongEmbedding inactive)
            (allocatedLongEmbedding inactive).injective v
            (modularBoundedCoefficientPolynomial (j.val + 1) coefficients)))
      (extend_selected_original _ (canonicalPrincipalSubblockSlot_injective
        (G := G) (layerSamplerDegree I n) ⟨j,a.val⟩ (Nat.zero_lt_succ _) (block a)) (projection a))

theorem allocatedOriginalTaggedTop_eq_designated
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedTaggedRankOutput X E inactive j) :
    allocatedOriginalTaggedTop inactive j noise r projection v o =
      designatedVectorComponent (allocatedTaggedRankBlock inactive j spatial kernel block)
        (allocatedTaggedRankResidual inactive j noise r projection spatial kernel block)
        (allocatedSelectedRankCoefficients inactive j noise r projection spatial kernel block) o := by
  rw [← allocatedTaggedRankPolynomial_original inactive j noise r projection spatial kernel block v o]
  exact allocatedTaggedRankPolynomial_eq_designated inactive j noise r projection spatial kernel block _ v o

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    {N L : ℕ}

theorem allocatedSelectedRankCoefficients_read
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (f : AllocatedActualCoefficientIndex G X I E n B → ZMod N)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedTaggedRankOutput X E inactive j) (l : Fin L) :
    allocatedSelectedRankCoefficients inactive j (allocatedReadNoise f) (allocatedReadDeck f)
      (fun a => allocatedReadProjection f ⟨j, a.val⟩) spatial (kernel j) (block j) o l =
      f (allocatedActualCoefficientSlot inactive spatial kernel block ⟨j, o, l⟩) := by
  rcases o with x | i | a <;> rfl

theorem allocatedSelectedRankCoefficients_read_function
    (inactive : LayerSamplerAxis I n → Prop)
    (f : AllocatedActualCoefficientIndex G X I E n B → ZMod N)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩) :
    (fun t : AllocatedSelectedCoefficientIndex X E inactive L =>
      allocatedSelectedRankCoefficients inactive t.1 (allocatedReadNoise f) (allocatedReadDeck f)
        (fun a => allocatedReadProjection f ⟨t.1, a.val⟩) spatial (kernel t.1) (block t.1) t.2.1 t.2.2) =
      f ∘ allocatedActualCoefficientSlot inactive spatial kernel block := by
  funext t
  exact allocatedSelectedRankCoefficients_read inactive t.1 f spatial kernel block t.2.1 t.2.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SmoothCoefficientRankBadProduct
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

def scalarCoefficientTupleEquiv {T D V : Type*} {B : T → Type*} [AddCommGroup V] :
    ((Σ t, B t × D) → V) ≃+ (∀ t, B t → D → V) where
  toFun x t b d := x ⟨t, (b,d)⟩
  invFun c j := c j.1 j.2.1 j.2.2
  left_inv x := by
    funext j
    rcases j with ⟨t,b,d⟩
    rfl
  right_inv c := rfl
  map_add' x y := rfl

variable {T D I : Type*} [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {B : T → Type*} [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]

def scalarCoefficientBad (n : T → ℕ) (S : ∀ t, B t → D → Finset I)
    (Q : ∀ t, B t → MvPolynomial I ℤ) (C : ℝ) (M : ℕ) [NeZero M]
    (x : (Σ t, B t × D) → ZMod M) : Prop :=
  ∃ t, ∃ w : B t → ZMod M, (∃ b, IsUnit (w b)) ∧
    (M : ℝ) ^ (-C) < vectorDesignatedRankFailureProbability M (n t) (S t)
      (fun b => (Q t b).map (Int.castRingHom (ZMod M))) w
      (fun b d => x ⟨t,(b,d)⟩)

theorem scalarCoefficientBad_probability_eq (n : T → ℕ)
    (S : ∀ t, B t → D → Finset I) (Q : ∀ t, B t → MvPolynomial I ℤ)
    (C : ℝ) (M : ℕ) [NeZero M] :
    (FiniteProbabilityWeights.uniform ((Σ t, B t × D) → ZMod M)).eventProbability
      (scalarCoefficientBad n S Q C M) =
    (FiniteProbabilityWeights.uniform (∀ t, B t → D → ZMod M)).eventProbability
      (fun c => ∃ t, ∃ w : B t → ZMod M, (∃ b, IsUnit (w b)) ∧
        (M : ℝ) ^ (-C) < vectorDesignatedRankFailureProbability M (n t) (S t)
          (fun b => (Q t b).map (Int.castRingHom (ZMod M))) w (c t)) := by
  classical
  let e := scalarCoefficientTupleEquiv (T := T) (B := B) (D := D) (V := ZMod M)
  have h := uniform_mean_surjective_hom e.toAddMonoidHom e.surjective
    (fun c => @ite ℝ (∃ t, ∃ w : B t → ZMod M, (∃ b, IsUnit (w b)) ∧
      (M : ℝ) ^ (-C) < vectorDesignatedRankFailureProbability M (n t) (S t)
        (fun b => (Q t b).map (Int.castRingHom (ZMod M))) w (c t)) (Classical.propDecidable _) 1 0)
  exact h

theorem scalarCoefficientBad_probability {p a s m : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a)
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (S : ∀ t, B t → D → Finset I) (Q : ∀ t, B t → MvPolynomial I ℤ)
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hlarge : modularCoefficientPrimeThreshold s ≤ p ^ a)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card D) :
    (FiniteProbabilityWeights.uniform ((Σ t, B t × D) → ZMod (p ^ a))).eventProbability
      (scalarCoefficientBad n S Q C (p ^ a)) ≤ 1 / ((p ^ a : ℕ) : ℝ) ^ 10 := by
  rw [scalarCoefficientBad_probability_eq]
  have h := taggedVectorDesignatedRank_exceptional_probability hp ha n hns hTs hBm S
    (fun t b => (Q t b).map (Int.castRingHom (ZMod (p ^ a)))) hcard hdisjoint hC
    (modularCoefficientPrimeThreshold_le_primePower hlarge) hJ
  simpa only [Nat.cast_pow, primePower_rpow_neg_ten] using h

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
open FiniteProbabilityWeights _root_.MvPolynomial _root_.OAI.MvPolynomial

private theorem uniform_eventProbability_instances (X : Type*) (f g : Fintype X)
    [Nonempty X] (E : X → Prop) :
    @eventProbability X f (@uniform X f _) E =
      @eventProbability X g (@uniform X g _) E := by
  cases Subsingleton.elim f g
  rfl

variable {T D I : Type*} [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {B : T → Type*} [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]

def smoothCoefficientRankBad (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (n : T → ℕ) (S : ∀ t, B t → D → Finset I)
    (Q : ∀ t, B t → MvPolynomial I ℤ) (C : ℝ) :
    ℕ → ℕ → ((Σ t, B t × D) → ℤ) → Prop :=
  smoothResiduePrimeBad P (fun p a => scalarCoefficientBad n S Q C (p.val ^ a))

theorem smoothCoefficientRank_bad_product_probability
    (center width : (Σ t, B t × D) → ℝ) (hwidth : ∀ j, 0 < width j)
    (hZ : 0 < shiftedSmoothProductMass center width)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) {s m Qbound R : ℕ}
    (hQ : 1 ≤ Qbound) (hR : 0 < R) (hdepth : ∀ p ∈ P, p ^ A p ≤ Qbound)
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (S : ∀ t, B t → D → Finset I) (Q : ∀ t, B t → MvPolynomial I ℤ)
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card D)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (max Qbound (R ^ 2) : ℕ) ≤ width j)
    {η : ℝ} (hη : 0 ≤ η)
    (herror : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
      (max Qbound (R ^ 2) : ℕ) / width j) ≤ η) :
    (shiftedSmoothProductFiniteWeights center width hwidth hZ).eventProbability
      (fun x => smallPrimePowerCorrection (modularCoefficientPrimeThreshold s) * R <
        ∏ p ∈ P, p ^ largestTestedBadDepth A
          (fun p a x => smoothCoefficientRankBad P n S Q C p a x.val) p x) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Qbound : ℝ) + (R : ℝ) ^ 2) * η := by
  apply smoothResidue_badPrimeProduct_probability center width hwidth hZ P A
    (fun p a => scalarCoefficientBad n S Q C (p.val ^ a)) hprime
    (modularCoefficientPrimeThreshold_two_le s) hQ hR hdepth
    ?_ hlarge hη herror
  intro p a ha _had hlargep
  convert scalarCoefficientBad_probability (hprime p p.property) ha n hns hTs hBm
    S Q hcard hdisjoint hC hlargep hJ using 1
  exact uniform_eventProbability_instances _ _ _ _

theorem exists_early_smoothCoefficientRank_bad_product_cutoff {s m : ℕ}
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (S : ∀ t, B t → D → Finset I)
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (Qbound : ℕ) (P : Finset ℕ) (A : ℕ → ℕ)
      [∀ p : P, NeZero p.val] (Q : ∀ t, B t → MvPolynomial I ℤ)
      (center width : (Σ t, B t × D) → ℝ) (hwidth : ∀ j, 0 < width j)
      (hZ : 0 < shiftedSmoothProductMass center width),
      1 ≤ Qbound → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ^ A p ≤ Qbound) →
      (∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (max Qbound (R ^ 2) : ℕ) ≤ width j) →
      (∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (max Qbound (R ^ 2) : ℕ) / width j) ≤
        δ / (2 * ((Qbound : ℝ) + (R : ℝ) ^ 2)) →
      (shiftedSmoothProductFiniteWeights center width hwidth hZ).eventProbability
        (fun x => smallPrimePowerCorrection (modularCoefficientPrimeThreshold s) * R <
          ∏ p ∈ P, p ^ largestTestedBadDepth A
            (fun p a x => smoothCoefficientRankBad P n S Q C p a x.val) p x) ≤ δ := by
  obtain ⟨R, hR, hradius⟩ := exists_early_badPrime_radius hδ
  refine ⟨R, hR, ?_⟩
  intro Qbound P A _ Q center width hwidth hZ hQ hprime hdepth hlarge herror
  exact (smoothCoefficientRank_bad_product_probability center width hwidth hZ P A hprime
    hQ hR hdepth n hns hTs hBm S Q hcard hdisjoint hC hJ hlarge
    (hradius Qbound hQ).1.le herror).trans (hradius Qbound hQ).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularHalfExponentExceptions
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem modularRank_half_exceptional_probability
    {Ω Row : Type*} [Fintype Ω] [Fintype Row]
    (w : FiniteProbabilityWeights Ω) (ρ : Row → Ω → ℝ)
    (hρ : ∀ r x, 0 ≤ ρ r x) {J : ℕ} {q C D : ℝ}
    (hq : 1 ≤ q) (hJ : 2 * (C + D + 10) ≤ (J : ℝ))
    (hrows : (Fintype.card Row : ℝ) ≤ q ^ D)
    (hmean : ∀ r, w.mean (ρ r) ≤ (q ^ (-(1 : ℝ) / 2)) ^ J) :
    w.eventProbability (fun x => ∃ r, q ^ (-C) < ρ r x) ≤ q ^ (-(10 : ℝ)) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hunion := w.eventProbability_union_bound
    (fun x => ∃ r, q ^ (-C) < ρ r x) (fun r x => q ^ (-C) < ρ r x)
    (fun _ h => h)
  have hrow (r : Row) : w.eventProbability (fun x => q ^ (-C) < ρ r x) ≤
      q ^ C * (q ^ (-(1 : ℝ) / 2)) ^ J :=
    (finiteProbability_rank_markov w (ρ r) (hρ r) hq0).trans
      (mul_le_mul_of_nonneg_left (hmean r) (Real.rpow_nonneg hq0.le C))
  calc
    _ ≤ ∑ _r : Row, q ^ C * (q ^ (-(1 : ℝ) / 2)) ^ J :=
      hunion.trans (Finset.sum_le_sum (fun r _ => hrow r))
    _ = (Fintype.card Row : ℝ) * (q ^ C * (q ^ (-(1 : ℝ) / 2)) ^ J) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ q ^ D * (q ^ C * (q ^ (-(1 : ℝ) / 2)) ^ J) :=
      mul_le_mul_of_nonneg_right hrows (by positivity)
    _ = q ^ (D + C + (-(1 : ℝ) / 2) * J) := by
      rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0,
        ← Real.rpow_add hq0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hJ])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankFullProductLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))

noncomputable def allocatedPrincipalRankCenter : ℝ :=
  (3 * principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card / 2) *
    ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))

noncomputable def allocatedPrincipalRankWidth : ℝ :=
  (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card / 2) *
    ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))

include hR in

theorem allocatedPrincipalRankWidth_pos : 0 < allocatedPrincipalRankWidth B U basis S j i := by
  apply mul_pos (div_pos (principalProfileSize_pos (hR j) _) (by norm_num))
  exact div_pos (by exact_mod_cast basisAxisScale_pos (basis j) i)
    (pow_pos (by exact_mod_cast S.positive) _)

include hR in

theorem allocatedPrincipalRankWidth_large
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i) :
    8 * (probabilityProfileLipschitz : ℝ) ≤ allocatedPrincipalRankWidth B U basis S j i :=
  integerAxisPrincipal_width (Nat.zero_lt_succ _) S.positive
    (principalProfileSize_pos (hR j) _) (S.gap j i hactive)

include hR in
theorem allocatedPrincipalRankMass_pos
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i) :
    0 < shiftedSmoothSampleSum (allocatedPrincipalRankCenter B U basis S j i)
      (allocatedPrincipalRankWidth B U basis S j i) :=
  shiftedSmoothSampleSum_pos _ (allocatedPrincipalRankWidth_large B U basis hR S j i hactive)

theorem allocatedLayerIntegerPMFs_principal_shiftedSmooth
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (b : B ⟨j, Sum.inr i⟩) :
    allocatedLayerIntegerPMFs B U basis hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) =
      shiftedSmoothCoefficientPMF (allocatedPrincipalRankCenter B U basis S j i)
        (allocatedPrincipalRankWidth B U basis S j i)
        (allocatedPrincipalRankWidth_pos B U basis hR S j i)
        (allocatedPrincipalRankMass_pos B U basis hR S j i hactive) := by
  have h := allocatedPrincipalNormalizedSource_law B U basis hR hσ S j i hactive b
  rw [allocatedPrincipalNormalizedSource, principalNormalizedSource_law] at h
  exact h.symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}

abbrev AllocatedFullSmoothCoefficientIndex (G X : Type*) (I : Fin m → Type*)
    (n : Fin m → ℕ) (B : LayerSamplerAxis I n → Type*) :=
  (Option (LayerSamplerVariables G I n B) × X) ⊕
    (Σ j : Fin m, BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) × Fin (n j))

abbrev AllocatedFullContinuousCoefficientIndex (G : Type*) (I : Fin m → Type*)
    (n : Fin m → ℕ) (B : LayerSamplerAxis I n → Type*) :=
  Σ j : Fin m, BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) × I j

def allocatedFullCoefficientSplit :
    AllocatedActualCoefficientIndex G X I E n B ≃
      AllocatedFullSmoothCoefficientIndex G X I n B ⊕
        (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E ⊕
          AllocatedFullContinuousCoefficientIndex G I n B) where
  toFun t := match t with
    | .inl x => .inl (.inl x)
    | .inr (.inl d) => .inr (.inl d)
    | .inr (.inr ⟨⟨j,.inl i⟩,q⟩) => .inr (.inr ⟨j,q,i⟩)
    | .inr (.inr ⟨⟨j,.inr i⟩,q⟩) => .inl (.inr ⟨j,q,i⟩)
  invFun t := match t with
    | .inl (.inl x) => .inl x
    | .inr (.inl d) => .inr (.inl d)
    | .inr (.inr ⟨j,q,i⟩) => .inr (.inr ⟨⟨j,.inl i⟩,q⟩)
    | .inl (.inr ⟨j,q,i⟩) => .inr (.inr ⟨⟨j,.inr i⟩,q⟩)
  left_inv := by rintro (x | d | ⟨⟨j,(i | i)⟩,q⟩) <;> rfl
  right_inv := by rintro ((x | ⟨j,q,i⟩) | d | ⟨j,q,i⟩) <;> rfl

noncomputable def allocatedSmoothFullSlot
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩) :
    AllocatedSmoothRankCoefficientIndex X inactive L → AllocatedFullSmoothCoefficientIndex G X I n B
  | ⟨_j,.inl x,l⟩ => .inl (some (.inl (spatial l)),x.val)
  | ⟨j,.inr i,l⟩ => .inr ⟨j,
      principalCoefficientSlot (layerSamplerDegree I n) ⟨j,.inr i.val⟩
        (block j ⟨.inr i.val,i.property⟩ l), i.val⟩

theorem allocatedSmoothFullSlot_injective
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩) :
    Function.Injective (allocatedSmoothFullSlot (X := X) inactive spatial block) := by
  rintro ⟨j,(x | i),l⟩ ⟨k,(y | a),q⟩ he
  · have hjk : j = k := Fin.ext (x.property.trans y.property.symm)
    subst k
    have hp := Sum.inl.inj he
    have hl : l = q := spatial.injective
      (Sum.inl.inj (Option.some.inj (congrArg Prod.fst hp)))
    have hxy : x = y := Subtype.ext (congrArg Prod.snd hp)
    subst q
    subst y
    rfl
  · cases he
  · cases he
  · have hh := Sum.inr.inj he
    have hjk : j = k := congrArg Sigma.fst hh
    subst k
    have hp := eq_of_heq (Sigma.mk.inj hh).2
    have hia : i = a := Subtype.ext (congrArg Prod.snd hp)
    subst a
    have hblocks := principalCoefficientSlot_injective (G := G)
      (layerSamplerDegree I n) ⟨j,.inr i.val⟩ (Nat.zero_lt_succ _) (congrArg Prod.fst hp)
    have hl : l = q := (block j ⟨.inr i.val,i.property⟩).injective hblocks
    subst q
    rfl

noncomputable def allocatedSmoothFullEmbedding
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩) :
    AllocatedSmoothRankCoefficientIndex X inactive L ↪ AllocatedFullSmoothCoefficientIndex G X I n B :=
  ⟨allocatedSmoothFullSlot inactive spatial block, allocatedSmoothFullSlot_injective inactive spatial block⟩

noncomputable def allocatedDeckFullSlot (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G) :
    AllocatedDeckRankCoefficientIndex E L → CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E
  | ⟨j,e,l⟩ => ⟨j,kernelRankCoefficientSlot (layerSamplerDegree I n) (kernel j) l,e⟩

theorem allocatedDeckFullSlot_injective (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G) :
    Function.Injective (allocatedDeckFullSlot (I := I) (E := E) (n := n) (B := B) kernel) := by
  rintro ⟨j,e,l⟩ ⟨k,f,q⟩ he
  have hjk : j = k := congrArg Sigma.fst he
  subst k
  have hp := eq_of_heq (Sigma.mk.inj he).2
  have hl : l = q := kernelRankCoefficientSlot_injective
    (layerSamplerDegree I n) (kernel j) (Nat.zero_lt_succ _) (congrArg Prod.fst hp)
  have hef : e = f := congrArg Prod.snd hp
  subst q
  subst f
  rfl

noncomputable def allocatedDeckFullEmbedding (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G) :
    AllocatedDeckRankCoefficientIndex E L ↪ CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E :=
  ⟨allocatedDeckFullSlot kernel, allocatedDeckFullSlot_injective kernel⟩

def allocatedMixedFullArray {R : Type*}
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → R)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → R)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → R) :
    AllocatedActualCoefficientIndex G X I E n B → R :=
  Sum.elim smooth (Sum.elim deck continuous) ∘ allocatedFullCoefficientSplit

@[simp] theorem allocatedMixedFullArray_noise {R : Type*}
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → R)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → R)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → R) (x) :
    allocatedReadNoise (allocatedMixedFullArray smooth deck continuous) x = smooth (.inl x) := rfl

@[simp] theorem allocatedMixedFullArray_deck {R : Type*}
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → R)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → R)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → R) (j) (q) (e) :
    allocatedReadDeck (allocatedMixedFullArray smooth deck continuous) j q e = deck ⟨j,q,e⟩ := rfl

@[simp] theorem allocatedMixedFullArray_integer {R : Type*}
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → R)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → R)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → R) (j) (q) (i) :
    allocatedReadProjection (allocatedMixedFullArray smooth deck continuous) ⟨j,.inr i⟩ q =
      smooth (.inr ⟨j,q,i⟩) := rfl

@[simp] theorem allocatedMixedFullArray_continuous {R : Type*}
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → R)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → R)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → R) (j) (q) (i) :
    allocatedReadProjection (allocatedMixedFullArray smooth deck continuous) ⟨j,.inl i⟩ q =
      continuous ⟨j,q,i⟩ := rfl

def allocatedReadFullSmooth {R : Type*}
    (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    AllocatedFullSmoothCoefficientIndex G X I n B → R
  | .inl x => allocatedReadNoise f x
  | .inr ⟨j,q,i⟩ => allocatedReadProjection f ⟨j,.inr i⟩ q

def allocatedReadFullDeck {R : Type*}
    (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → R :=
  fun ⟨j,q,e⟩ => allocatedReadDeck f j q e

def allocatedReadFullContinuous {R : Type*}
    (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    AllocatedFullContinuousCoefficientIndex G I n B → R :=
  fun ⟨j,q,i⟩ => allocatedReadProjection f ⟨j,.inl i⟩ q

theorem allocatedMixedFullArray_read {R : Type*}
    (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    allocatedMixedFullArray (allocatedReadFullSmooth f) (allocatedReadFullDeck f)
      (allocatedReadFullContinuous f) = f := by
  funext t
  rcases t with x | d | ⟨⟨j,(i | i)⟩,q⟩ <;> rfl

theorem allocatedMixedFullArray_reduce {N : ℕ} [NeZero N]
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → ℤ)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → ℤ) :
    (fun t => ((allocatedMixedFullArray (R := ℤ) smooth (fun k => (deck k).val) continuous t : ℤ) : ZMod N)) =
      allocatedMixedFullArray (fun k => (smooth k : ZMod N)) deck
        (fun k => (continuous k : ZMod N)) := by
  funext t
  rcases t with x | d | ⟨⟨j,(i | i)⟩,q⟩
  · rfl
  · change (((deck d).val : ℤ) : ZMod N) = deck d
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl
  · rfl

theorem allocatedFullCoefficientSplit_selected
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩)
    (s : AllocatedCongruenceCoefficientIndex X E inactive L) :
    allocatedFullCoefficientSplit (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block s) =
      mixedArrayEmbedding (allocatedSmoothFullEmbedding inactive spatial block)
        (allocatedDeckFullEmbedding kernel) (allocatedCongruenceCoefficientSplit inactive L s) := by
  rcases s with ⟨j,(x | e | i),l⟩ <;> rfl

theorem allocatedMixedFullArray_refresh {R : Type*}
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩)
    (selectedSmooth : AllocatedSmoothRankCoefficientIndex X inactive L → R)
    (selectedDeck : AllocatedDeckRankCoefficientIndex E L → R)
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → R)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → R)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → R) :
    allocatedMixedFullArray
      (Function.extend (allocatedSmoothFullEmbedding inactive spatial block) selectedSmooth smooth)
      (Function.extend (allocatedDeckFullEmbedding kernel) selectedDeck deck) continuous =
      Function.extend (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
        (Sum.elim selectedSmooth selectedDeck ∘ allocatedCongruenceCoefficientSplit inactive L)
        (allocatedMixedFullArray smooth deck continuous) :=
  mixedArray_extend_comp_equiv (allocatedSmoothFullEmbedding inactive spatial block)
    (allocatedDeckFullEmbedding kernel) (allocatedCongruenceCoefficientSplit inactive L)
    allocatedFullCoefficientSplit (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
    (allocatedFullCoefficientSplit_selected inactive spatial kernel block)
    selectedSmooth selectedDeck smooth deck continuous

theorem allocatedMixedFullArray_refresh_selected {N : ℕ}
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩)
    (selectedSmooth : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (selectedDeck : AllocatedDeckRankCoefficientIndex E L → ZMod N)
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → ℤ)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → ℤ) :
    allocatedMixedFullArray
      (Function.extend (allocatedSmoothFullEmbedding inactive spatial block) selectedSmooth smooth)
      (fun k => ((Function.extend (allocatedDeckFullEmbedding kernel) selectedDeck deck k).val : ℤ)) continuous =
      Function.extend (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
        (allocatedMixedSelectedValues inactive selectedSmooth selectedDeck)
        (allocatedMixedFullArray smooth (fun k => (deck k).val) continuous) := by
  have hdeck : (fun k => ((Function.extend (allocatedDeckFullEmbedding kernel) selectedDeck deck k).val : ℤ)) =
      Function.extend (allocatedDeckFullEmbedding kernel) (fun k => ((selectedDeck k).val : ℤ)) (fun k => ((deck k).val : ℤ)) := by
    funext k
    exact Function.apply_extend (fun z : ZMod N => (z.val : ℤ)) _ _ _
  rw [hdeck]
  exact allocatedMixedFullArray_refresh inactive spatial kernel block selectedSmooth
    (fun k => (selectedDeck k).val) smooth (fun k => (deck k).val) continuous

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ)

noncomputable def allocatedFullSmoothScalarPMF
    (noisePMF : Option (LayerSamplerVariables G I n B) × X → PMF ℤ) :
    AllocatedFullSmoothCoefficientIndex G X I n B → PMF ℤ
  | .inl x => noisePMF x
  | .inr ⟨j,q,i⟩ => allocatedLayerIntegerPMFs B U basis hR hσ S j i q

variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩)
    (noiseCenter noiseWidth : Fin L → X → ℝ)

noncomputable def allocatedSelectedSmoothCenter : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ
  | ⟨_j,.inl x,l⟩ => noiseCenter l x.val
  | ⟨j,.inr i,_l⟩ => allocatedPrincipalRankCenter B U basis S j i.val

noncomputable def allocatedSelectedSmoothWidth : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ
  | ⟨_j,.inl x,l⟩ => noiseWidth l x.val
  | ⟨j,.inr i,_l⟩ => allocatedPrincipalRankWidth B U basis S j i.val

include hR in
theorem allocatedSelectedSmoothWidth_pos (hnoise : ∀ l x, 0 < noiseWidth l x)
    (a : AllocatedSmoothRankCoefficientIndex X inactive L) :
    0 < allocatedSelectedSmoothWidth B U basis S inactive noiseWidth a := by
  rcases a with ⟨j,(x | i),l⟩
  · exact hnoise l x.val
  · exact allocatedPrincipalRankWidth_pos B U basis hR S j i.val

include hR in
theorem allocatedSelectedSmoothMass_pos
    (hnoise : ∀ l x, 0 < shiftedSmoothSampleSum (noiseCenter l x) (noiseWidth l x))
    (hactive : ∀ j (i : AllocatedCongruenceIntegerAxis inactive j),
      S.value ^ (j.val + 1) < basisAxisScale (basis j) i.val)
    (a : AllocatedSmoothRankCoefficientIndex X inactive L) :
    0 < shiftedSmoothSampleSum (allocatedSelectedSmoothCenter B U basis S inactive noiseCenter a)
      (allocatedSelectedSmoothWidth B U basis S inactive noiseWidth a) := by
  rcases a with ⟨j,(x | i),l⟩
  · exact hnoise l x.val
  · exact allocatedPrincipalRankMass_pos B U basis hR S j i.val (hactive j i)

theorem allocatedFullSmoothScalarPMF_selected
    (noisePMF : Option (LayerSamplerVariables G I n B) × X → PMF ℤ)
    (hnoiseWidth : ∀ l x, 0 < noiseWidth l x)
    (hnoiseMass : ∀ l x, 0 < shiftedSmoothSampleSum (noiseCenter l x) (noiseWidth l x))
    (hnoise : ∀ l x, noisePMF (some (.inl (spatial l)), x) =
      shiftedSmoothCoefficientPMF (noiseCenter l x) (noiseWidth l x)
        (hnoiseWidth l x) (hnoiseMass l x))
    (hactive : ∀ j (i : AllocatedCongruenceIntegerAxis inactive j),
      S.value ^ (j.val + 1) < basisAxisScale (basis j) i.val)
    (a : AllocatedSmoothRankCoefficientIndex X inactive L) :
    allocatedFullSmoothScalarPMF B U basis hR hσ S noisePMF
      (allocatedSmoothFullEmbedding inactive spatial block a) =
      shiftedSmoothCoefficientPMF
        (allocatedSelectedSmoothCenter B U basis S inactive noiseCenter a)
        (allocatedSelectedSmoothWidth B U basis S inactive noiseWidth a)
        (allocatedSelectedSmoothWidth_pos B U basis hR S inactive noiseWidth hnoiseWidth a)
        (allocatedSelectedSmoothMass_pos B U basis hR S inactive noiseCenter noiseWidth
          hnoiseMass hactive a) := by
  rcases a with ⟨j,(x | i),l⟩
  · exact hnoise l x.val
  · exact allocatedLayerIntegerPMFs_principal_shiftedSmooth B U basis hR hσ S j i.val
      (hactive j i) (block j ⟨.inr i.val,i.property⟩ l)

theorem allocatedGridPrincipalRank_active (j : Fin m)
    (i : AllocatedCongruenceIntegerAxis (allocatedGridAxis (I := I) U basis S.value) j) :
    S.value ^ (j.val + 1) < basisAxisScale (basis j) i.val := by
  have hlarge : S.value ^ (layerTailDegree m + 1) < basisAxisScale (basis j) i.val :=
    Nat.lt_of_not_ge i.property
  exact (Nat.pow_le_pow_right S.positive
    ((layerDegree_le_tailDegree j).trans (Nat.le_succ _))).trans_lt hlarge

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

theorem allocatedFullSmoothProductPMF_factorization
    {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ)
    (noisePMF : Option (LayerSamplerVariables G I n B) × X → PMF ℤ) :
    independentProductPMF (allocatedFullSmoothScalarPMF B U basis hR hσ S noisePMF) =
      (independentProductPMF noisePMF).bind (fun noise =>
        (allocatedCoefficientIntegerPMF B U basis hR hσ S).map (Sum.elim noise)) :=
  independentProductPMF_sum (allocatedFullSmoothScalarPMF B U basis hR hσ S noisePMF)

theorem coefficientDeckScalar_uniform_map {K : Type*} [Fintype K]
    {m : ℕ} {E : Fin m → Type*} [∀ j, Fintype (E j)]
    (N : ℕ) [NeZero N] :
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) E N)).map
      (coefficientDeckScalarEquiv (K := K) (E := E) (N := N)) =
      PMF.uniformOnFinite (CoefficientDeckScalarIndex K E → ZMod N) := by
  let e := coefficientDeckScalarEquiv (K := K) (E := E) (N := N)
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change (PMF.uniformOnFinite _).map e (e x) = _
  rw [pmf_map_injective_at _ _ e.injective]
  simp only [PMF.uniformOnFinite_apply, Fintype.card_congr e]

theorem coefficientDeckScalar_uniform_symm_map {K : Type*} [Fintype K]
    {m : ℕ} {E : Fin m → Type*} [∀ j, Fintype (E j)]
    (N : ℕ) [NeZero N] :
    (PMF.uniformOnFinite (CoefficientDeckScalarIndex K E → ZMod N)).map
      (coefficientDeckScalarEquiv (K := K) (E := E) (N := N)).symm =
      PMF.uniformOnFinite (CoefficientDeckResidues (K := K) E N) := by
  let e := (coefficientDeckScalarEquiv (K := K) (E := E) (N := N)).symm
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change (PMF.uniformOnFinite _).map e (e x) = _
  rw [pmf_map_injective_at _ _ e.injective]
  simp only [PMF.uniformOnFinite_apply, Fintype.card_congr e]

theorem coefficientDeckScalar_uniform_test {K : Type*}
    {m : ℕ} {E : Fin m → Type*} (N : ℕ)
    [Fintype (CoefficientDeckResidues (K := K) E N)]
    [Fintype (CoefficientDeckScalarIndex K E → ZMod N)]
    {Y : Type*} (test : (CoefficientDeckScalarIndex K E → ZMod N) → Y) :
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) E N)).map
      (fun deck => test (coefficientDeckScalarEquiv deck)) =
      (PMF.uniformOnFinite (CoefficientDeckScalarIndex K E → ZMod N)).map test := by
  let e := coefficientDeckScalarEquiv (K := K) (E := E) (N := N)
  have he : (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) E N)).map e =
      PMF.uniformOnFinite (CoefficientDeckScalarIndex K E → ZMod N) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [pmf_map_injective_at _ _ e.injective]
    simp only [PMF.uniformOnFinite_apply, Fintype.card_congr e]
  have h := congrArg (fun p => p.map test) he
  simpa only [PMF.map_comp, Function.comp_def] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SamplerSeparatedVariables
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {D G : Type*} {B : D → Type*}

noncomputable def samplerSeparatedVariable (inactive : D → Prop) (h : D → ℕ) :
    SamplerTupleIndex G B h →
      SamplerLongVariables inactive G B h ⊕ (PrincipalTupleIndex B h × Option Empty) := by
  classical
  exact fun
    | .inl g => .inl (.inl g)
    | .inr ⟨d, b, v⟩ =>
        if hd : inactive d then .inr (⟨d, b, v⟩, none)
        else .inl (.inr ⟨⟨d, hd⟩, b, v⟩)

@[simp] theorem samplerSeparatedVariable_common (inactive : D → Prop)
    (h : D → ℕ) (g : G) :
    samplerSeparatedVariable (B := B) inactive h (.inl g) = .inl (.inl g) := rfl

@[simp] theorem samplerSeparatedVariable_inactive (inactive : D → Prop)
    (h : D → ℕ) (d : D) (b : B d) (v : Fin (h d)) (hd : inactive d) :
    samplerSeparatedVariable (G := G) inactive h (.inr ⟨d, b, v⟩) =
      .inr (⟨d, b, v⟩, none) := by
  simp only [samplerSeparatedVariable, hd, dite_true]

@[simp] theorem samplerSeparatedVariable_active (inactive : D → Prop)
    (h : D → ℕ) (d : D) (b : B d) (v : Fin (h d)) (hd : ¬ inactive d) :
    samplerSeparatedVariable (G := G) inactive h (.inr ⟨d, b, v⟩) =
      .inl (.inr ⟨⟨d, hd⟩, b, v⟩) := by
  simp only [samplerSeparatedVariable, hd, dite_false]

def samplerFrozenRaw {R : Type*} [Zero R] (h : D → ℕ)
    (raw : PrincipalTupleIndex B h × Option Empty → R) :
    SamplerTupleIndex G B h → R :=
  fun
    | .inl _ => 0
    | .inr k => raw (k, none)

theorem samplerSeparatedValues_eq_extend {R : Type*} [Zero R]
    (inactive : D → Prop) (h : D → ℕ)
    (long : SamplerLongVariables inactive G B h → R)
    (raw : PrincipalTupleIndex B h × Option Empty → R) :
    Sum.elim long raw ∘ samplerSeparatedVariable inactive h =
      Function.extend (samplerLongEmbedding inactive h) long (samplerFrozenRaw h raw) := by
  funext k
  rcases k with g | ⟨d, b, v⟩
  · exact ((samplerLongEmbedding (B := B) inactive h).injective.extend_apply
      long (samplerFrozenRaw h raw) (.inl g)).symm
  · by_cases hd : inactive d
    · have hn : ¬ ∃ k, samplerLongEmbedding (G := G) inactive h k = .inr ⟨d, b, v⟩ := by
        intro hk
        exact ((samplerLongEmbedding_dedicated_mem_range inactive h d b v).mp hk) hd
      rw [Function.extend_apply' long (samplerFrozenRaw h raw) _ hn]
      simp only [Function.comp_apply, samplerSeparatedVariable_inactive inactive h d b v hd,
        Sum.elim_inr, samplerFrozenRaw]
    · simp only [Function.comp_apply, samplerSeparatedVariable_active inactive h d b v hd,
        Sum.elim_inl]
      exact ((samplerLongEmbedding (G := G) inactive h).injective.extend_apply
        long (samplerFrozenRaw h raw) (.inr ⟨⟨d, hd⟩, b, v⟩)).symm

theorem eval_rename_samplerSeparatedVariable {R : Type*} [CommRing R]
    (inactive : D → Prop) (h : D → ℕ)
    (P : MvPolynomial (SamplerTupleIndex G B h) R)
    (long : SamplerLongVariables inactive G B h → R)
    (raw : PrincipalTupleIndex B h × Option Empty → R) :
    eval (Sum.elim long raw) (rename (samplerSeparatedVariable inactive h) P) =
      eval long (conditionPolynomial (samplerLongEmbedding inactive h)
        (samplerLongEmbedding inactive h).injective (samplerFrozenRaw h raw) P) := by
  rw [eval_rename, samplerSeparatedValues_eq_extend, eval_conditionPolynomial]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ForecastSpatialCharacterSplit
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
variable (inactive : LayerSamplerAxis I n → Prop)

def forecastSpatialOutputHom {R : Type*} [AddCommMonoid R] :
    (X → R) →+ (Sigma (AllocatedCongruenceRankOutput X E inactive) → R) where
  toFun u o := match o.2 with
    | .inl x => u x.val
    | .inr _ => 0
  map_zero' := by
    funext o
    rcases o with ⟨j, x | i | a⟩ <;> rfl
  map_add' u v := by
    funext o
    rcases o with ⟨j, x | i | a⟩ <;> simp

def forecastCoefficientOutputHom {R : Type*} [AddCommMonoid R] :
    (∀ j, Fin (n j) ⊕ E j → R) →+
      (Sigma (AllocatedCongruenceRankOutput X E inactive) → R) where
  toFun label o := match o.2 with
    | .inl _ => 0
    | .inr (.inl i) => label o.1 (.inr i)
    | .inr (.inr a) => label o.1 (.inl a.val)
  map_zero' := by
    funext o
    rcases o with ⟨j, x | i | a⟩ <;> rfl
  map_add' u v := by
    funext o
    rcases o with ⟨j, x | i | a⟩ <;> simp

def forecastCongruenceOutput {R : Type*} (u : X → R)
    (label : ∀ j, Fin (n j) ⊕ E j → R) :
    Sigma (AllocatedCongruenceRankOutput X E inactive) → R := fun o =>
  match o.2 with
  | .inl x => u x.val
  | .inr (.inl i) => label o.1 (.inr i)
  | .inr (.inr a) => label o.1 (.inl a.val)

theorem forecastCongruenceOutput_eq_add {R : Type*} [AddCommMonoid R]
    (u : X → R) (label : ∀ j, Fin (n j) ⊕ E j → R) :
    forecastCongruenceOutput inactive u label =
      forecastSpatialOutputHom inactive u + forecastCoefficientOutputHom inactive label := by
  funext o
  rcases o with ⟨j, x | i | a⟩ <;>
    simp [forecastCongruenceOutput, forecastSpatialOutputHom, forecastCoefficientOutputHom]

theorem forecastCongruenceOutput_intCast (q : ℕ) (u : X → ℤ)
    (label : ∀ j, Fin (n j) ⊕ E j → ℤ) :
    (fun o => (forecastCongruenceOutput (R := ℤ) inactive u label o : ZMod q)) =
      forecastCongruenceOutput inactive (fun x => (u x : ZMod q))
        (fun j i => (label j i : ZMod q)) := by
  funext o
  rcases o with ⟨j, x | i | a⟩ <;> rfl

variable [Fintype X] [∀ j, Fintype (E j)]

theorem exists_forecastSpatialCharacterSplit
    {N : ℕ} [NeZero N]
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) → ZMod N) ℂ)
    (M : ℕ) [NeZero M] (hM : orderOf χ ∣ M) :
    ∃ mask : AddChar (X → ZMod M) ℂ,
      ∃ coeff : AddChar (∀ j, Fin (n j) ⊕ E j → ZMod M) ℂ,
        (∀ u, ‖mask u‖ = 1) ∧ (∀ label, ‖coeff label‖ = 1) ∧
        (∀ (u : X → ℤ) (label : ∀ j, Fin (n j) ⊕ E j → ℤ),
          χ (fun o => (forecastCongruenceOutput (R := ℤ) inactive u label o : ZMod N)) =
            mask (fun x => (u x : ZMod M)) * coeff (fun j i => (label j i : ZMod M))) ∧
        ∀ (u : X → ℤ) (label : ∀ j, Fin (n j) ⊕ E j → ℤ),
          star (χ (fun o => (forecastCongruenceOutput (R := ℤ) inactive u label o : ZMod N))) =
            star (mask (fun x => (u x : ZMod M))) *
              star (coeff (fun j i => (label j i : ZMod M))) := by
  obtain ⟨ψ, _, _, _, hψ⟩ := exists_characterOrder_descent χ
  let ψM := ψ.compAddMonoidHom (zmodPiReduction hM)
  let mask := ψM.compAddMonoidHom (forecastSpatialOutputHom (E := E) inactive)
  let coeff := ψM.compAddMonoidHom (forecastCoefficientOutputHom (X := X) inactive)
  have heq (u : X → ℤ) (label : ∀ j, Fin (n j) ⊕ E j → ℤ) :
      χ (fun o => (forecastCongruenceOutput (R := ℤ) inactive u label o : ZMod N)) =
        mask (fun x => (u x : ZMod M)) * coeff (fun j i => (label j i : ZMod M)) := by
    rw [hψ]
    change ψ _ = ψM (forecastSpatialOutputHom inactive _) *
      ψM (forecastCoefficientOutputHom inactive _)
    rw [← AddChar.map_add_eq_mul, ← forecastCongruenceOutput_eq_add]
    dsimp only [ψM, AddChar.compAddMonoidHom_apply]
    congr 1
    funext o
    rcases o with ⟨j, x | i | a⟩ <;>
      simp [zmodPiReduction, forecastCongruenceOutput]
  refine ⟨mask, coeff, (fun _ => AddChar.norm_apply _ _),
    (fun _ => AddChar.norm_apply _ _), heq, ?_⟩
  intro u label
  rw [heq]
  exact map_mul (starRingEnd ℂ) _ _

end Erdos3.VectorPolynomial

end

end OAI
end

