import Conjectures.Erdos.ProgressionsPort.G0156
import Conjectures.Erdos.ProgressionsPort.G0157

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.AllocatedProductCoarseNormalizedKernel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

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

def AllocatedProductCoarseKernelData (Psp E e pNum Pbase Qraw pAccuracy pSampling : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m pAccuracy e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m pSampling w v)
    (allocatedSeparatedGeometryLog m Psp pAccuracy pSampling w v (E + 2))
  ∀ {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (_hqDim : dim ≤ m + 1) (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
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
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (_hσ1 : ∀ j, σ j ≤ 1)
    (_hproductSmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets Cinv j)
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
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    ∀ (_hZ : 1 / 2 ≤ Z),
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedProductFullGridResidueProfile B U b hR hσ S (refined x) x.val hb o bW (d x)
        (witnesses (index x)) δ r (physicalCubeRowSample (O := fun j => (rowSets j : Type))
          U (d x) fullRows poly hmem input)
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW (mesh x) base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ∀ (kernelLaw : FiniteProbabilityWeights Kernel) {η : ℝ},
    kernelLaw.eventProbability (fun x => ¬Good x) ≤ η →
    ‖kernelLaw.complexMean (fun x => 𝔼 base ∈ bases,
        allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem) -
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E) + η

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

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

theorem allocatedProductCoarseKernelData_of_raw
    {Psp E e pNum Pbase Qraw pAccuracy pSampling : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (hcover : AllocatedProductCoarseRawData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses) :
    AllocatedProductCoarseKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses := by
  unfold AllocatedProductCoarseKernelData
  intro w v Pfinal Mk hMk selection hqDim hMkPsp Kernel Good GoodKernel
  have hstart (x : GoodKernel) := hcover x.val hMk selection x.property hqDim hMkPsp
  choose d hd hdb hstep using hstart
  let : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  have hperiod (x : GoodKernel) := goodKernel_common_period selection x.val x.property
    (m + 1) (by omega) (fun j : Fin m => j.val + 1) (fun j => by omega)
    jetRows (fun _ => Subtype.val_injective) (fun _ a => a.property)
  choose modulus hmodulus hmodulusSize hspatial hcoefficient using hperiod
  let : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  have hsteps (x : GoodKernel) := hstep x (modulus x) (hmodulus x)
    (hmodulusSize x) (hspatial x) (hcoefficient x)
  choose pivots hA hinverse hfamily using hsteps
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy Cinv hCinv hchart hsmall
    hσ1 hproductSmall μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z hZ H law
    coverValue wholeReference reconstruct weight cover
  have hZpos : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  have hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z :=
    selectedJointDensityMass_smooth_mass_pos bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem) hZpos
  refine ⟨hmass, ?_⟩
  intro kernelLaw η hbad
  have hpoint (x : GoodKernel) (base : X → ℤ) :
      ‖allocatedOriginalTupleSource B U b hR hσ S x.val X q hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem - cover x base‖ ≤ Real.exp (-E) := by
    obtain ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, hlocal⟩ :=
      hfamily x block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
        Cinv hCinv hchart hsmall hσ1 hproductSmall μ ν μsmall hXPsp q hq hqPsp
    obtain ⟨hmass', hestimate⟩ := hlocal hτ hτP N hN hsizeN poly hpoly hmem hrank hRank
      base cells hcells test htest Z hZ
    exact hestimate
  exact allocatedOriginal_kernel_average_of_bad_bound B U b hb o hR hσ S X poly hmem N hN
    hW hτ hξ q cells hmass bases hbases hZpos kernelLaw selection Mk
    (physicalCubeSiteTest test) (physicalCubeSiteTest_norm_le test htest)
    (fun x hx base => cover ⟨x, hx⟩ base) (Real.exp_pos _).le
    (fun x hx base _ => hpoint ⟨x, hx⟩ base) hbad

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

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

def AllocatedProductCoarseNormalizedKernelData (Psp E e pNum Pbase Qraw pAccuracy pSampling : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m pAccuracy e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m pSampling w v)
    (allocatedSeparatedGeometryLog m Psp pAccuracy pSampling w v (E + 2))
  ∀ {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (_hqDim : dim ≤ m + 1) (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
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
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (_hσ1 : ∀ j, σ j ≤ 1)
    (_hproductSmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets Cinv j)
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
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedProductFullGridResidueProfile B U b hR hσ S (refined x) x.val hb o bW (d x)
        (witnesses (index x)) δ r (physicalCubeRowSample (O := fun j => (rowSets j : Type))
          U (d x) fullRows poly hmem input)
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW (mesh x) base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    (|Z - 1| ≤ Real.exp (-Qraw) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
    ∀ (kernelLaw : FiniteProbabilityWeights Kernel) {η : ℝ},
    kernelLaw.eventProbability (fun x => ¬Good x) ≤ η →
    ‖kernelLaw.complexMean (fun x => 𝔼 base ∈ bases,
        allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem) -
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E) + η

theorem allocatedProductCoarseKernelData_normalized
    {Psp E e pNum Pbase pAccuracy pSampling l F : ℝ} (hP : 0 ≤ Psp) (hE : 0 ≤ E)
    (hPbase : Psp ≤ Pbase) (hpNum : pNum ≤ Pbase)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ Psp) (hdim : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hG : (Fintype.card G : ℝ) ≤ Psp) (hl : Pbase ≤ l) (hF : 0 ≤ F)
    (hnum : ∀ (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      (C V : Fin m → ℝ≥0), (∀ j, (C j : ℝ) ≤ Real.exp pNum) →
      (∀ j, (V j : ℝ) ≤ Real.exp pNum) → AllocatedSourceNumerics B U b S C V Pbase)
    {δ : ℝ≥0} {A Kraw Ksite Knorm : ℕ}
    (hKraw : 1 ≤ Kraw) (hKsite : 1 ≤ Ksite) (hKnorm : 1 ≤ Knorm)
    (hnorm : AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val) :
    let Qraw := allocatedSourceSamplingBudget m dim A Pbase (E + 2) l F
    AllocatedProductCoarseKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses →
    AllocatedProductCoarseNormalizedKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw (max Ksite Knorm) witnesses := by
  intro Qraw hKernel
  have hPbase0 : 0 ≤ Pbase := hP.trans hPbase
  have hEsource : 0 ≤ E + 2 := by linarith
  have hQraw1 : 1 ≤ Qraw :=
    (allocatedSourceSamplingBudget_bounds m dim A hPbase0 hEsource (hPbase0.trans hl) hF).1
  have hQraw0 : 0 ≤ Qraw := zero_le_one.trans hQraw1
  unfold AllocatedProductCoarseNormalizedKernelData
  intro w v Pfinal Mk hMk selection hqDim hMkPsp Kernel Good GoodKernel
  have hFinal := sourceCoverParameter_bounds dim Kraw (pNum := pNum) (Qraw := Qraw)
    (F := allocatedSiteErrorFourierOutput m pSampling w v)
    (G := allocatedSeparatedGeometryLog m Psp pAccuracy pSampling w v (E + 2)) hP
  have hFinal0 : 0 ≤ Pfinal := zero_le_one.trans hFinal.1
  have hRawPower : Qraw ≤ (Qraw + Kraw) ^ Kraw := by
    have h := shifted_power_self_mono hQraw0 (le_refl 1) hKraw
    simp only [Nat.cast_one, pow_one] at h
    linarith
  have hRawFinal : Qraw ≤ Pfinal := hRawPower.trans hFinal.2.2.2.2.1
  have hOldCut : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤
      Real.exp ((Pfinal + (max Ksite Knorm : ℕ)) ^ max Ksite Knorm) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hFinal0 hKsite (le_max_left _ _))
  have hNormCut : Real.exp ((Qraw + Knorm) ^ Knorm) ≤
      Real.exp ((Pfinal + (max Ksite Knorm : ℕ)) ^ max Ksite Knorm) := by
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (add_nonneg hQraw0 (Nat.cast_nonneg _))
      (add_le_add hRawFinal le_rfl) Knorm).trans
      (shifted_power_self_mono hFinal0 hKnorm (le_max_right _ _))
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hKernel⟩ :=
    hKernel hMk selection hqDim hMkPsp
  let _ : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let _ : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy Cinv hCinv hchart hsmall
    hσ1 hproductSmall μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z H law
    coverValue wholeReference reconstruct weight cover
  obtain ⟨_, hnormal⟩ := hnorm B U b S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart
    hsmall A (hnum o C V hCp hVp) hP hEsource hPbase hm hdim hG hl hF
    hXPsp selection hMk hMkPsp q hq hqPsp hτ (hτP.trans (Real.exp_le_exp.mpr hpNum))
    N (fun t => hNormCut.trans (hsizeN t)) poly hpoly hmem hrank (hNormCut.trans hRank) cells hcells
  have hZ := hnormal bases hbases
  obtain ⟨hmass, hcomparison⟩ := hKernel block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hsmall hσ1 hproductSmall μ ν μsmall hXPsp q hq hqPsp hτ hτP N hN
    (fun t => hOldCut.trans (hsizeN t)) poly hpoly hmem hrank (hOldCut.trans hRank)
    cells hcells test htest bases hbases hZ.2.1.1
  exact ⟨hmass, hZ, hcomparison⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedConstructedKernelMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

def AllocatedGenuineKernelData (Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (L : ℝ≥0) (Cc : activeAxes → ℝ) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m Psp p₁ w v (E + 1))
  ∀ {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (_hqDim : dim ≤ m + 1) (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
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
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (Qsite : ℝ≥0)
    (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Kcap : ℝ≥0) (_hKcap : ∀ j, (R j)⁻¹ ≤ Kcap) (_hσ1 : ∀ j, σ j ≤ 1)
    (_hcoverSmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (x : GoodKernel) → (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        (∀ a, ((witnesses q r).expansion a).Term) →
        Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ x q r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
        (Kcap * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses q r).expansion k)
          (4 * commonSitePeriod (witnesses q r).expansion k)) (g x q r k s) ∧
        ∀ z, ‖g x q r k s z‖ ≤ 1) ∧
      (∀ (_x : GoodKernel) q r, (∑ k, ‖coverSiteCoefficient (witnesses q r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      (∀ (_x : GoodKernel) q, allocatedResidueCoverCoefficientMass B U b S (q.val : ℕ) (witnesses q) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    ∀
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
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((E + 1) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((E + 1) + 2)
    let sourceMesh := normalizedTupleRadius X selection Mk Psp ((E + 1) + 2) W / 4
    let mesh := min sourceMesh (allocatedOriginalCoverMesh m Psp p₁ w v (E + 1))
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    ∀ (_hZ : 1 / 2 ≤ Z),
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedSupportedIdealCoverValue B U b hR hσ S (refined x) (witnesses (index x))
        hb o bW (d x) (g x (index x)) δ x.val poly hmem input r
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW mesh base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ∀ (kernelLaw : FiniteProbabilityWeights Kernel) {η : ℝ},
    kernelLaw.eventProbability (fun x => ¬Good x) ≤ η →
    ‖kernelLaw.complexMean (fun x => 𝔼 base ∈ bases,
        allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem) -
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E) + η

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

theorem allocatedGenuineKernelData_of_cover
    {Psp E e pNum Pbase Qraw p₁ : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {L : ℝ≥0} {Cc : activeAxes → ℝ}
    (hcover : AllocatedGenuineCoverData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc) :
    AllocatedGenuineKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc := by
  unfold AllocatedGenuineKernelData
  intro w v Pfinal Mk hMk selection hqDim hMkPsp Kernel Good GoodKernel
  have hstart (x : GoodKernel) := hcover x.val hMk selection x.property hqDim hMkPsp
  choose d hd hdb hstep using hstart
  let : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  have hperiod (x : GoodKernel) := goodKernel_common_period selection x.val x.property
    (m + 1) (by omega) (fun j : Fin m => j.val + 1) (fun j => by omega)
    jetRows (fun _ => Subtype.val_injective) (fun _ a => a.property)
  choose modulus hmodulus hmodulusSize hspatial hcoefficient using hperiod
  let : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  have hsteps (x : GoodKernel) := hstep x (modulus x) (hmodulus x)
    (hmodulusSize x) (hspatial x) (hcoefficient x)
  choose pivots hA hinverse hfamily using hsteps
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hsmall
    Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  have hgfam (x : GoodKernel) := hfamily x block hb o bW C V hC hV hCp hVp
    Cinv hCinv hchart hsmall Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  choose g hg hcoeff hmassCover hcompare using hgfam
  refine ⟨g, hg, hcoeff, hmassCover, ?_⟩
  intro μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ sourceMesh mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z hZ H law
    coverValue wholeReference reconstruct weight cover
  have hZpos : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  have hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z :=
    selectedJointDensityMass_smooth_mass_pos bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem) hZpos
  refine ⟨hmass, ?_⟩
  intro kernelLaw η hbad
  have hpoint (x : GoodKernel) (base : X → ℤ) :
      ‖allocatedOriginalTupleSource B U b hR hσ S x.val X q hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem - cover x base‖ ≤ Real.exp (-E) := by
    obtain ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, hlocal⟩ :=
      hcompare x μ ν μsmall hXPsp q hq hqPsp
    obtain ⟨hmass', hestimate⟩ := hlocal hτ hτP N hN hsizeN poly hpoly hmem hrank hRank
      base cells hcells test htest Z hZ
    exact hestimate
  exact allocatedOriginal_kernel_average_of_bad_bound B U b hb o hR hσ S X poly hmem N hN
    hW hτ hξ q cells hmass bases hbases hZpos kernelLaw selection Mk
    (physicalCubeSiteTest test) (physicalCubeSiteTest_norm_le test htest)
    (fun x hx base => cover ⟨x, hx⟩ base) (Real.exp_pos _).le
    (fun x hx base _ => hpoint ⟨x, hx⟩ base) hbad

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

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "hLayer" => layerSamplerDegree I n

def AllocatedCommonGenuineKernelAt (p Psp E e t : ℝ) (hP : 0 ≤ Psp) (δ : ℝ≥0)
    (A T Kproj Kideal Ksite : ℕ) : Prop :=
  ∀ {c : ℝ}, 0 ≤ c →
    ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j),
    (∀ j, σ j ≤ t) → (∀ j, R j ≤ 1) →
    (∀ j, (R j)⁻¹ ≤ Real.exp c) → (∀ j, (σ j)⁻¹ ≤ Real.exp c) →
    let Eraw := E + 1 + 4
    let Esite := allocatedOriginalCoverAccuracy Psp (E + 1)
    let D := allocatedComparisonDimension m p
    let pNum := allocatedCommonScaleNumeric m p c Psp Eraw
    let S := allocatedCommonScale (G := G) B U b hR hσ p c Psp e Eraw
    let p₁ := allocatedCommonRefinedSourceLog m p c Psp e Eraw Esite
    let w := allocatedSiteKernelMaskLog m Psp
    let v := allocatedIdealProfileLog m p₁ e
    let error := allocatedReferenceIdealError m D Psp Eraw
    let lengthLog := allocatedIdealScaleLog m D pNum e w error
    let gainLog := allocatedProfileGainLog m D Psp w
    let Pbase := allocatedIdealSourceBudget m D pNum e w error
    let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
    let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
    let Λ := allocatedSiteSpectrumLog m p₁ w v Esite
    let L : ℝ≥0 := NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4
    let Cc := fun a : {a : {a // allocatedGridAxis (I := I) U b S.value a} //
        allocatedActiveGrid B U b S a} =>
      allocatedGridPointCap B (canonicalScalarSourceEnvelope m (allocatedRefinedPeriodCutoff m Psp))
        (allocatedGridIntegerAxis B U b S a.val)
        (rowSets (allocatedGridIntegerAxis B U b S a.val).1) *
          Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ)
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m Psp => (q.val : ℕ)) witnesses L Cc ∧
      AllocatedGenuineKernelData.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S Psp E e pNum Pbase (allocatedSourceSamplingBudget m dim A Pbase (E + 1) lateLog F)
        p₁ hP δ A (max T (max Kproj Kideal)) Ksite witnesses L Cc

theorem allocatedCommonGenuineCoverAt_kernel
    {p P E e t : ℝ} (hP : 0 ≤ P) {δ : ℝ≥0} {A T Kproj Kideal Ksite : ℕ}
    (hcover : AllocatedCommonGenuineCoverAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A T Kproj Kideal Ksite) :
    AllocatedCommonGenuineKernelAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A T Kproj Kideal Ksite := by
  unfold AllocatedCommonGenuineKernelAt
  intro c hc J _ U b R σ hR hσ hσt hR1 hRi hσi
  obtain ⟨witnesses, hFamily, hData⟩ := hcover hc U b hR hσ hσt hR1 hRi hσi
  exact ⟨witnesses, hFamily, allocatedGenuineKernelData_of_cover B U b hR hσ _ hP witnesses hData⟩

def AllocatedRegularizedKernelMixture (p P E : ℝ) (hP : 0 ≤ P) (A T : ℝ≥0) (Ksite : ℕ) : Prop :=
  let D := allocatedComparisonDimension m p
  let target := profileReferenceErrorLog P (E + 1 + 4)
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
          AllocatedCommonGenuineKernelAt.{uG,uI,uB,uJ,uQ,uX}
            (G := G) (dim := dim) B p P E e t hP δ A₀ T₀ Kproj Kideal Ksite

theorem allocatedRegularizedCommonCover_kernel
    {p P E : ℝ} (hP : 0 ≤ P) {A T : ℝ≥0} {Ksite : ℕ}
    (hcover : AllocatedRegularizedCommonCover.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E hP A T Ksite) :
    AllocatedRegularizedKernelMixture.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E hP A T Ksite := by
  unfold AllocatedRegularizedKernelMixture
  intro D target w gainLog ε e eTail
  obtain ⟨he, heTail, Kideal, hKideal, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hti,
    A₀, T₀, Kproj, hA₀, hT₀, hKproj, hraw, hgenuine⟩ := hcover
  exact ⟨he, heTail, Kideal, hKideal, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hti,
    A₀, T₀, Kproj, hA₀, hT₀, hKproj, allocatedCommonGenuineCoverAt_kernel B hP hgenuine⟩

theorem exists_fixed_regularized_kernel_mixture :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ m dim : ℕ, ∃ Ksite : ℕ, 2 ≤ Ksite ∧
      ∀ {G : Type uG} [Fintype G] [DecidableEq G]
        {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
        {p P E : ℝ}, 0 ≤ p → ∀ hP : 0 ≤ P, 0 ≤ E →
        dim ≤ m + 1 → ((m + 2 : ℕ) : ℝ) ≤ P → p ≤ P →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) →
        AllocatedRegularizedKernelMixture.{uG,uI,uB,uJ,uQ,uX}
          (G := G) (dim := dim) B p P E hP A scalarSourceTransitionBound Ksite := by
  obtain ⟨A, hA, hfixed⟩ := exists_fixed_regularized_common_cover.{uG,uI,uB,uJ,uQ,uX}
  refine ⟨A, hA, ?_⟩
  intro m dim
  obtain ⟨Ksite, hKsite, hfixed⟩ := hfixed m dim
  refine ⟨Ksite, hKsite, ?_⟩
  intro G _ _ I _ n B _ p P E hp hP hE hdim hmP hpP hvars hI hn hBlocks
  exact allocatedRegularizedCommonCover_kernel B hP (hfixed B hp hP hE hdim hmP hpP hvars hI hn hBlocks)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedOriginalGenuineAffine
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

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

def AllocatedProductCoarseNormalizedAffineData (Psp E e pNum Pbase Qraw pAccuracy pSampling : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m pAccuracy e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m pSampling w v)
    (allocatedSeparatedGeometryLog m Psp pAccuracy pSampling w v (E + 2))
  let Mk := scalarKernelCutoff (Fin dim) G M Dwin η
  let hMk := (scalarKernelCutoff_bounds (Fin dim) G hM hDwin hη).1
  ∀ (selection : Fin dim ↪ G) (_hqDim : dim ≤ m + 1)
    (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
    (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp) (hlarge : Mk ≤ S.value),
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
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (_hσ1 : ∀ j, σ j ≤ 1)
    (_hproductSmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets Cinv j)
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
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedProductFullGridResidueProfile B U b hR hσ S (refined x) x.val hb o bW (d x)
        (witnesses (index x)) δ r (physicalCubeRowSample (O := fun j => (rowSets j : Type))
          U (d x) fullRows poly hmem input)
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW (mesh x) base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    (|Z - 1| ≤ Real.exp (-Qraw) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E) + η

theorem allocatedProductCoarseNormalizedAffineData_of_kernel
    {Psp E e pNum Pbase Qraw pAccuracy pSampling : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (hkernel : AllocatedProductCoarseNormalizedKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) :
    AllocatedProductCoarseNormalizedAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses
      M Dwin hM hDwin η hη := by
  unfold AllocatedProductCoarseNormalizedAffineData
  intro w v Pfinal Mk hMk selection hqDim hcard _ hMkPsp hlarge Kernel Good GoodKernel
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hkernel⟩ :=
    hkernel hMk selection hqDim hMkPsp
  let _ : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let _ : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy Cinv hCinv hchart hsmall
    hσ1 hproductSmall μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z H law
    coverValue wholeReference reconstruct weight cover
  obtain ⟨hmass, hZ, hcomparison⟩ := hkernel block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hsmall hσ1 hproductSmall μ ν μsmall hXPsp q hq hqPsp hτ hτP N hN hsizeN
    poly hpoly hmem hrank hRank cells hcells test htest bases hbases
  refine ⟨hmass, hZ, ?_⟩
  intro window hwindow hDwindow shift moduli residues hmoduli hmoduliM kernelLaw
  have hbad := affineKernel_explicit_probability_le_of_card_le (Fin dim) G
    (by simpa only [Fintype.card_fin] using hcard) selection hM hDwin hη S.positive hlarge
    window hwindow hDwindow shift moduli residues hmoduli hmoduliM
  exact hcomparison kernelLaw hbad

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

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

def AllocatedProductCoarseBoxAffineData (Psp E e pNum Pbase Qraw pAccuracy pSampling : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m pAccuracy e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m pSampling w v)
    (allocatedSeparatedGeometryLog m Psp pAccuracy pSampling w v (E + 2))
  let Mk := scalarKernelCutoff (Fin dim) G M Dwin η
  let hMk := (scalarKernelCutoff_bounds (Fin dim) G hM hDwin hη).1
  ∀ (selection : Fin dim ↪ G) (_hqDim : dim ≤ m + 1)
    (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
    (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp) (hlarge : Mk ≤ S.value),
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
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (_hσ1 : ∀ j, σ j ≤ 1)
    (_hproductSmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets Cinv j)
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
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (_hτ1 : τ ≤ 1 / 2)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (_hsizeBox : ∀ t, 4 ≤ τ * (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
    (_hbaseBox : ∀ base ∈ bases, base ∈ trimmedIntegerBox N (spatialTrimMargin τ N)),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedProductFullGridResidueProfile B U b hR hσ S (refined x) x.val hb o bW (d x)
        (witnesses (index x)) δ r (physicalCubeRowSample (O := fun j => (rowSets j : Type))
          U (d x) fullRows poly hmem input)
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW (mesh x) base cells (physicalCubeSiteTest (fun site => integerBoxTestExtension N (test site)))
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    (|Z - 1| ≤ Real.exp (-Qraw) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E) + η

theorem allocatedProductCoarseBoxAffineData_of_normalized
    {Psp E e pNum Pbase Qraw pAccuracy pSampling : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η)
    (haffine : AllocatedProductCoarseNormalizedAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses
      M Dwin hM hDwin η hη) :
    AllocatedProductCoarseBoxAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses
      M Dwin hM hDwin η hη := by
  unfold AllocatedProductCoarseBoxAffineData
  intro w v Pfinal Mk hMk selection hqDim hcard _ hMkPsp hlarge Kernel Good GoodKernel
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, haffine⟩ :=
    haffine selection hqDim hcard hMkPsp hlarge
  let _ : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let _ : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy Cinv hCinv hchart hsmall
    hσ1 hproductSmall μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ mesh τ hτ hτP hτ1 N hN hsizeN hsizeBox poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases hbaseBox V₀ Z H law
    coverValue wholeReference reconstruct weight cover
  have htestExt : ∀ site z, ‖integerBoxTestExtension N (test site) z‖ ≤ 1 :=
    fun site z => integerBoxTestExtension_norm_le_one N (test site) (htest site) z
  obtain ⟨hmass, hZ, hcomparison⟩ := haffine block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hsmall hσ1 hproductSmall μ ν μsmall hXPsp q hq hqPsp hτ hτP N hN hsizeN
    poly hpoly hmem hrank hRank cells hcells (fun site => integerBoxTestExtension N (test site)) htestExt bases hbases
  refine ⟨hmass, hZ, ?_⟩
  intro window hwindow hDwindow shift moduli residues hmoduli hmoduliM kernelLaw
  have h := hcomparison window hwindow hDwindow shift moduli residues hmoduli hmoduliM
  have hξ1 : ξ ≤ 1 := by
    dsimp only [ξ, normalizedTupleNarrowWidth, twoTermErrorWidth]
    exact min_le_left _ _
  have hext := allocatedOriginalTupleSource_affine_box_extension B U b hR hσ S X q hb o
    N hN hW hτ hξ hξ1 hτ1 hsizeBox (le_refl W) cells hmass test Z poly hmem
    M Dwin window shift hwindow hDwindow moduli residues hmoduli hmoduliM
    (fun g => scalarKernelCutoff_window_size (Fin dim) G hM hDwin hη hlarge (hDwindow g)) bases hbaseBox
  change ‖kernelLaw.complexMean (fun x => 𝔼 base ∈ bases,
      allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest (fun site => integerBoxTestExtension N (test site))) Z poly hmem) -
    kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E) + η at h
  dsimp only at hext
  rw [hext] at h
  exact h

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

def AllocatedOriginalGenuineAffineData (Psp E e pNum Pbase Qraw pAccuracy pSampling Dgeom cgeom O : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite Kgen : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) : Prop :=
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
    (_hG : (Fintype.card G : ℝ) ≤ Psp) (_hdimP : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hDexp : Dgeom ≤ Real.exp Psp) (_hpAccuracy : 0 ≤ pAccuracy) (_he : 0 ≤ e)
    (_hE : 0 ≤ E) (_hcgeom : 0 ≤ cgeom) (_hO : 0 ≤ O)
    (_hδ : 0 < δ) (_hδ1 : δ ≤ 1) (_hδe : (δ : ℝ)⁻¹ ≤ Real.exp e)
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
    (_hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) (fun j => (rowSets j : Type)) Dgeom)
    (_hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Dgeom)
    (_hIgeom : ∀ j, (Fintype.card (I j) : ℝ) ≤ Dgeom)
    (_hngeom : ∀ j, (n j : ℝ) ≤ Dgeom)
    (_hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ Dgeom)
    (_hCgeom : ∀ j, Cinv j ≤ Real.exp cgeom)
    (_hsmall : ∀ j, R j ≤ allocatedProductChartRadius m Dgeom cgeom)
    (_hσ1 : ∀ j, σ j ≤ 1)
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
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (_hτ1 : τ ≤ 1 / 2)
    {Psrc Psamp : ℝ} (_hnum : AllocatedSourceNumerics B U b S C V Psrc)
    (_hPsamp : Psp ≤ Psamp) (_hdimPsamp : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Psamp)
    (_hτPsamp : 1 / τ ≤ Real.exp Psamp)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (_hsizeBox : ∀ t, 4 ≤ τ * (N t : ℝ))
    (_hsizeG : ∀ t, Real.exp ((allocatedCutoffSamplingLog m dim Psrc
      (normalizedSiteCutoffBound : ℝ) 0 Psamp + Kgen) ^ Kgen) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (_hRankG : Real.exp ((allocatedCutoffSamplingLog m dim Psrc
      (normalizedSiteCutoffBound : ℝ) 0 Psamp + Kgen) ^ Kgen) ≤ rank)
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
    (|Z - 1| ≤ Real.exp (-Qraw) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
    ∃ t : GoodKernel → (X → ℤ) → Fin Mk,
      (∀ x base, kernelPeriodCandidate (m + 1) (t x base) ≤ Mk ^ (m + 1)) ∧
    ∃ F : GoodKernel → (X → ℤ) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
        AllocatedFiniteIdealData (Fin dim) I n,
      (∀ x base y₀, (F x base y₀).Bounds B U b S rowSets x.val y₀ (refined x) (d x)
        (kernelPeriodCandidate (m + 1) (t x base)) hb o bW hR δ (Real.exp (-idealLog))
        (allocatedFiniteIdealInputLog m Dgeom e idealLog) (layerKernelIndexBound m Mk)) ∧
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
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => genuine ⟨x, hx⟩ base)‖ ≤ 2 * Real.exp (-E) + η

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

theorem allocatedOriginalGenuineAffineData_of_coarse
    {Psp E e pNum Pbase Qraw pAccuracy pSampling Dgeom cgeom O : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite Kgen : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {Nt Vg Hs : (q : AllocatedRefinedPeriodIndex m Psp) →
      {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {L : ℝ≥0}
    (hgrid : ∀ q r a, ((witnesses q r).expansion a).Bounds
      (Nt q a) (Vg q a) (Real.exp O) L (Hs q a))
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η)
    (hcoarse : AllocatedProductCoarseBoxAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses
      M Dwin hM hDwin η hη) :
    AllocatedOriginalGenuineAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling Dgeom cgeom O hP δ
      A Kraw Ksite Kgen witnesses M Dwin hM hDwin η hη := by
  unfold AllocatedOriginalGenuineAffineData
  refine ⟨fun q r a k => (hgrid q r a).period_pos k, ?_⟩
  intro w v Pfinal Mk hMk selection hqDim hcard _ hMkPsp hlarge hG hdimP hDexp
    hpAccuracy he hE hcgeom hO hδ hδ1 hδe hKgen hSampling Kernel Good GoodKernel
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hcoarse⟩ :=
    hcoarse selection hqDim hcard hMkPsp hlarge
  let _ : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let _ : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hgeom hvars hIgeom hngeom hKcov hCgeom hsmall hσ1
    μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ mesh τ hτ hτP hτ1 Psrc Psamp hnum hPsamp hdimPsamp hτPsamp
    N hN hsizeN hsizeBox hsizeG poly hpoly hmem rank hrank hRank hRankG cells hcells
    bases hbases hbaseBox V₀ Z law wholeReference idealLog
  have hphysical (j : Fin m) : R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j :=
    (hsmall j).trans (allocatedProductChartRadius_le_charts B rowSets hgeom hcgeom
      hIgeom hngeom Cinv hCinv hCgeom j).2.1
  have hproduct (j : Fin m) : R j ≤ allocatedProductGridRadius (G := G) B rowSets Cinv j :=
    (hsmall j).trans (allocatedProductChartRadius_le_charts B rowSets hgeom hcgeom
      hIgeom hngeom Cinv hCinv hCgeom j).1
  obtain ⟨hmass, hZ, _⟩ := hcoarse block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hphysical hσ1 hproduct μ ν μsmall hXPsp q hq hqPsp hτ hτP hτ1
    N hN hsizeN hsizeBox poly hpoly hmem hrank hRank cells hcells
    (fun _ _ => 0) (by intros; simp) bases hbases hbaseBox
  have hw : 0 ≤ w := allocatedSiteKernelMaskLog_nonneg m hP
  have hv : 0 ≤ v := allocatedIdealProfileLog_nonneg m hpAccuracy he
  have hPsamp0 : 0 ≤ Psamp := hP.trans hPsamp
  have hone : (1 : ℝ) ≤ Real.exp Psamp := Real.one_le_exp_iff.mpr hPsamp0
  have hstride (z : X) : (q z : ℝ) ≤ Real.exp Psamp :=
    (hqPsp z).trans (Real.exp_le_exp.mpr hPsamp)
  have hfamily (x : GoodKernel) (base : X → ℤ) :=
    exists_allocated_coarse_genuine_source_comparison
      (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (hσ1 := hσ1) (S := S)
      (X := X) (modulus := modulus x) (q := q) (wholeReference := wholeReference x)
      (coverWitness := witnesses (index x)) (hb := hb) (o := o) (bW := bW) (d := d x)
      (δ := δ) (x := x.val) (hM := hMk) (selection := selection) (hx := x.property)
      (pAccuracy := pAccuracy) (w := w) (v := v) (Ecoarse := E + 2)
      (N := N) (base := base) (cells := cells) (p := poly) (hm := hmem)
      (C := Cinv) (hC := hCinv) (hchart := hchart) (hgeom := hgeom) (hcgeom := hcgeom)
      (hIgeom := hIgeom) (hngeom := hngeom) (hCgeom := hCgeom) (hsmall := hsmall)
      (D := C) (hD := hC) (Vcov := V) (hnum := hnum) (hVcov := fun j => (hV j).2)
      (Psp := Psp) (O := O) (E := E) (Z := Z) (P := Psamp) (Elog := 0)
      (εs := 1) (η := 1) (S₀ := Real.exp Psamp)
      hpAccuracy hw hv (by linarith) hG (hmodulusSize x)
      hP hDexp hdimP hXPsp hvars hKcov hO hE hMkPsp hZ.2.2.1 hZ.2.2.2
      (hgrid (index x)) hKgen hSampling hPsamp0 (hXPsp.trans hPsamp) hdimPsamp μsmall ν
      (Real.exp_pos _).le le_rfl (by norm_num) hτPsamp (by simpa using hone) hstride
      hsizeG hrank hRankG (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
      hq hτ (hspatial x (fun g => (0 : ℤ) + (x.val g none : ℤ))) hpoly hqDim hδ hδ1 hξ he hδe hmass
  choose t ht F hF happrox using hfamily
  refine ⟨hmass, hZ, t, ht, F, hF, ?_⟩
  intro test htest genuine window hwindow hDwindow shift moduli residues hmoduli hmoduliM kernelLaw
  obtain ⟨hmass', _, hsource⟩ := hcoarse block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hphysical hσ1 hproduct μ ν μsmall hXPsp q hq hqPsp hτ hτP hτ1
    N hN hsizeN hsizeBox poly hpoly hmem hrank hRank cells hcells test htest bases hbases hbaseBox
  have hsourceLaw := hsource window hwindow hDwindow shift moduli residues hmoduli hmoduliM
  let cover : GoodKernel → (X → ℤ) → ℂ := fun x base =>
    (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
      ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
        ∑ z ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x)
            x.val hMk selection x.property N hW (mesh x) base cells
            (physicalCubeSiteTest (fun site => integerBoxTestExtension N (test site))) r a z *
          allocatedProductFullGridResidueProfile B U b hR hσ S (refined x) x.val hb o bW (d x)
            (witnesses (index x)) δ r (physicalCubeRowSample (O := fun j => (rowSets j : Type))
              U (d x) fullRows poly hmem
              (allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x)
                x.val base r a.val z))) / (Z : ℂ)
  have hpoint (x : Kernel) (hx : Good x) (base : X → ℤ) (_hb : base ∈ bases) :
      ‖cover ⟨x, hx⟩ base - genuine ⟨x, hx⟩ base‖ ≤ Real.exp (-E) :=
    happrox ⟨x, hx⟩ base test htest
  have htransfer := kernelLaw.complexMean_goodPart_base_transfer bases hbases Good
    (fun x base => allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ
      base cells hmass (physicalCubeSiteTest test) Z poly hmem)
    (fun x hx base => cover ⟨x, hx⟩ base) (fun x hx base => genuine ⟨x, hx⟩ base)
    (Real.exp_pos (-E)).le hsourceLaw hpoint
  exact htransfer.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedCommonPrimitiveAffine
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

def AllocatedAffineGenuineKernelData (Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (L : ℝ≥0) (Cc : activeAxes → ℝ)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m Psp p₁ w v (E + 1))
  let Mk := scalarKernelCutoff (Fin dim) G M Dwin η
  let hMk := (scalarKernelCutoff_bounds (Fin dim) G hM hDwin hη).1
  ∀ (selection : Fin dim ↪ G) (_hqDim : dim ≤ m + 1)
    (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
    (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp) (hlarge : Mk ≤ S.value),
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
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (Qsite : ℝ≥0)
    (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Kcap : ℝ≥0) (_hKcap : ∀ j, (R j)⁻¹ ≤ Kcap) (_hσ1 : ∀ j, σ j ≤ 1)
    (_hcoverSmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (x : GoodKernel) → (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        (∀ a, ((witnesses q r).expansion a).Term) →
        Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ x q r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
        (Kcap * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses q r).expansion k)
          (4 * commonSitePeriod (witnesses q r).expansion k)) (g x q r k s) ∧
        ∀ z, ‖g x q r k s z‖ ≤ 1) ∧
      (∀ (_x : GoodKernel) q r, (∑ k, ‖coverSiteCoefficient (witnesses q r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      (∀ (_x : GoodKernel) q, allocatedResidueCoverCoefficientMass B U b S (q.val : ℕ) (witnesses q) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    ∀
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
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((E + 1) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((E + 1) + 2)
    let sourceMesh := normalizedTupleRadius X selection Mk Psp ((E + 1) + 2) W / 4
    let mesh := min sourceMesh (allocatedOriginalCoverMesh m Psp p₁ w v (E + 1))
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    ∀ (_hZ : 1 / 2 ≤ Z),
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedSupportedIdealCoverValue B U b hR hσ S (refined x) (witnesses (index x))
        hb o bW (d x) (g x (index x)) δ x.val poly hmem input r
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW mesh base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E) + η

theorem allocatedAffineGenuineKernelData_of_mixture
    {Psp E e pNum Pbase Qraw p₁ : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {L : ℝ≥0} {Cc : activeAxes → ℝ}
    (hmixture : AllocatedGenuineKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) :
    AllocatedAffineGenuineKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc M Dwin hM hDwin η hη := by
  unfold AllocatedAffineGenuineKernelData
  intro w v Pfinal Mk hMk selection hqDim hcard _ hMkPsp hlarge Kernel Good GoodKernel
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hmixture⟩ :=
    hmixture hMk selection hqDim hMkPsp
  let : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hsmall
    Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  obtain ⟨g, hg, hcoeff, hmassCover, hmixture⟩ := hmixture block hb o bW C V hC hV hCp hVp
    Cinv hCinv hchart hsmall Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  refine ⟨g, hg, hcoeff, hmassCover, ?_⟩
  intro μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ sourceMesh mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z hZ H law
    coverValue wholeReference reconstruct weight cover
  obtain ⟨hmass, hmixture⟩ := hmixture μ ν μsmall hXPsp q hq hqPsp hτ hτP N hN hsizeN
    poly hpoly hmem hrank hRank cells hcells test htest bases hbases hZ
  refine ⟨hmass, ?_⟩
  intro window hwindow hDwindow shift moduli residues hmoduli hmoduliM kernelLaw
  have hbad := affineKernel_explicit_probability_le_of_card_le (Fin dim) G
    (by simpa only [Fintype.card_fin] using hcard) selection hM hDwin hη S.positive hlarge
    window hwindow hDwindow shift moduli residues hmoduli hmoduliM
  exact hmixture kernelLaw hbad

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

def AllocatedAccurateAffineData (Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (L : ℝ≥0) (Cc : activeAxes → ℝ)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp)
    (hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value) : Prop :=
  let Epoint := E + 1
  let η := Real.exp (-(E + 1))
  let hη := Real.exp_pos (-(E + 1))
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m Psp p₁ w v (Epoint + 1))
  let Mk := scalarKernelCutoff (Fin dim) G M Dwin η
  let hMk := (scalarKernelCutoff_bounds (Fin dim) G hM hDwin hη).1
  ∀ (selection : Fin dim ↪ G) (_hqDim : dim ≤ m + 1)
    (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
    ,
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
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (Qsite : ℝ≥0)
    (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Kcap : ℝ≥0) (_hKcap : ∀ j, (R j)⁻¹ ≤ Kcap) (_hσ1 : ∀ j, σ j ≤ 1)
    (_hcoverSmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (x : GoodKernel) → (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        (∀ a, ((witnesses q r).expansion a).Term) →
        Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ x q r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
        (Kcap * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses q r).expansion k)
          (4 * commonSitePeriod (witnesses q r).expansion k)) (g x q r k s) ∧
        ∀ z, ‖g x q r k s z‖ ≤ 1) ∧
      (∀ (_x : GoodKernel) q r, (∑ k, ‖coverSiteCoefficient (witnesses q r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      (∀ (_x : GoodKernel) q, allocatedResidueCoverCoefficientMass B U b S (q.val : ℕ) (witnesses q) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    ∀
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
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((Epoint + 1) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((Epoint + 1) + 2)
    let sourceMesh := normalizedTupleRadius X selection Mk Psp ((Epoint + 1) + 2) W / 4
    let mesh := min sourceMesh (allocatedOriginalCoverMesh m Psp p₁ w v (Epoint + 1))
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    ∀ (_hZ : 1 / 2 ≤ Z),
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedSupportedIdealCoverValue B U b hR hσ S (refined x) (witnesses (index x))
        hb o bW (d x) (g x (index x)) δ x.val poly hmem input r
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW mesh base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E)

theorem allocatedAccurateAffineData_of_mixture
    {Psp E e pNum Pbase Qraw p₁ : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {L : ℝ≥0} {Cc : activeAxes → ℝ}
    (hmixture : AllocatedGenuineKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp (E + 1) e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp)
    (hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value) :
    AllocatedAccurateAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc M Dwin hM hDwin hMkPsp hlarge := by
  have herror : Real.exp (-(E + 1)) + Real.exp (-(E + 1)) ≤ Real.exp (-E) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * Real.exp (-(E + 1)) := by ring
      _ ≤ Real.exp 1 * Real.exp (-(E + 1)) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hAffine := allocatedAffineGenuineKernelData_of_mixture B U b hR hσ S hP witnesses hmixture
    M Dwin hM hDwin (Real.exp (-(E + 1))) (Real.exp_pos _)
  unfold AllocatedAccurateAffineData
  intro Epoint η hη w v Pfinal Mk hMk selection hqDim hcard _ Kernel Good GoodKernel
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hAffine⟩ :=
    hAffine selection hqDim hcard hMkPsp hlarge
  let : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hsmall
    Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  obtain ⟨g, hg, hcoeff, hmassCover, hAffine⟩ := hAffine block hb o bW C V hC hV hCp hVp
    Cinv hCinv hchart hsmall Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  refine ⟨g, hg, hcoeff, hmassCover, ?_⟩
  intro μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ sourceMesh mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z hZ H law
    coverValue wholeReference reconstruct weight cover
  obtain ⟨hmass, hAffine⟩ := hAffine μ ν μsmall hXPsp q hq hqPsp hτ hτP N hN hsizeN
    poly hpoly hmem hrank hRank cells hcells test htest bases hbases hZ
  refine ⟨hmass, ?_⟩
  intro window hwindow hDwindow shift moduli residues hmoduli hmoduliM kernelLaw
  exact (hAffine window hwindow hDwindow shift moduli residues hmoduli hmoduliM).trans herror

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

def AllocatedNormalizedAffineData (Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (L : ℝ≥0) (Cc : activeAxes → ℝ)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp)
    (hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value) : Prop :=
  let Epoint := E + 1
  let η := Real.exp (-(E + 1))
  let hη := Real.exp_pos (-(E + 1))
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m Psp p₁ w v (Epoint + 1))
  let Mk := scalarKernelCutoff (Fin dim) G M Dwin η
  let hMk := (scalarKernelCutoff_bounds (Fin dim) G hM hDwin hη).1
  ∀ (selection : Fin dim ↪ G) (_hqDim : dim ≤ m + 1)
    (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
    ,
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
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (Qsite : ℝ≥0)
    (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Kcap : ℝ≥0) (_hKcap : ∀ j, (R j)⁻¹ ≤ Kcap) (_hσ1 : ∀ j, σ j ≤ 1)
    (_hcoverSmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (x : GoodKernel) → (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        (∀ a, ((witnesses q r).expansion a).Term) →
        Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ x q r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
        (Kcap * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses q r).expansion k)
          (4 * commonSitePeriod (witnesses q r).expansion k)) (g x q r k s) ∧
        ∀ z, ‖g x q r k s z‖ ≤ 1) ∧
      (∀ (_x : GoodKernel) q r, (∑ k, ‖coverSiteCoefficient (witnesses q r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      (∀ (_x : GoodKernel) q, allocatedResidueCoverCoefficientMass B U b S (q.val : ℕ) (witnesses q) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    ∀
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
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((Epoint + 1) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((Epoint + 1) + 2)
    let sourceMesh := normalizedTupleRadius X selection Mk Psp ((Epoint + 1) + 2) W / 4
    let mesh := min sourceMesh (allocatedOriginalCoverMesh m Psp p₁ w v (Epoint + 1))
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedSupportedIdealCoverValue B U b hR hσ S (refined x) (witnesses (index x))
        hb o bW (d x) (g x (index x)) δ x.val poly hmem input r
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW mesh base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    (|Z - 1| ≤ Real.exp (-Qraw) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E)

theorem allocatedAccurateAffineData_normalized
    {Psp E e pNum Pbase p₁ l F : ℝ} (hP : 0 ≤ Psp) (hE : 0 ≤ E)
    (hPbase : Psp ≤ Pbase) (hpNum : pNum ≤ Pbase)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ Psp) (hdim : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hG : (Fintype.card G : ℝ) ≤ Psp) (hl : Pbase ≤ l) (hF : 0 ≤ F)
    (hnum : ∀ (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      (C V : Fin m → ℝ≥0), (∀ j, (C j : ℝ) ≤ Real.exp pNum) →
      (∀ j, (V j : ℝ) ≤ Real.exp pNum) → AllocatedSourceNumerics B U b S C V Pbase)
    {δ : ℝ≥0} {A Kraw Ksite Knorm : ℕ}
    (hKraw : 1 ≤ Kraw) (hKsite : 1 ≤ Ksite) (hKnorm : 1 ≤ Knorm)
    (hnorm : AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {L : ℝ≥0} {Cc : activeAxes → ℝ}
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp)
    (hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value) :
    let Qraw := allocatedSourceSamplingBudget m dim A Pbase ((E + 1) + 1) l F
    AllocatedAccurateAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc
      M Dwin hM hDwin hMkPsp hlarge →
    AllocatedNormalizedAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw (max Ksite Knorm) witnesses L Cc
      M Dwin hM hDwin hMkPsp hlarge := by
  intro Qraw hAffine
  have hPbase0 : 0 ≤ Pbase := hP.trans hPbase
  have hEsource : 0 ≤ (E + 1) + 1 := by linarith
  have hQraw1 : 1 ≤ Qraw :=
    (allocatedSourceSamplingBudget_bounds m dim A hPbase0 hEsource (hPbase0.trans hl) hF).1
  have hQraw0 : 0 ≤ Qraw := zero_le_one.trans hQraw1
  unfold AllocatedNormalizedAffineData
  intro Epoint η hη w v Pfinal Mk hMk selection hqDim hcard _ Kernel Good GoodKernel
  have hFinal := sourceCoverParameter_bounds dim Kraw (pNum := pNum) (Qraw := Qraw)
    (F := allocatedSiteErrorFourierOutput m p₁ w v)
    (G := allocatedOriginalGeometryLog m Psp p₁ w v (Epoint + 1)) hP
  have hFinal0 : 0 ≤ Pfinal := zero_le_one.trans hFinal.1
  have hRawPower : Qraw ≤ (Qraw + Kraw) ^ Kraw := by
    have h := shifted_power_self_mono hQraw0 (le_refl 1) hKraw
    simp only [Nat.cast_one, pow_one] at h
    linarith
  have hRawFinal : Qraw ≤ Pfinal := hRawPower.trans hFinal.2.2.2.2.1
  have hOldCut : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤
      Real.exp ((Pfinal + (max Ksite Knorm : ℕ)) ^ max Ksite Knorm) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hFinal0 hKsite (le_max_left _ _))
  have hNormCut : Real.exp ((Qraw + Knorm) ^ Knorm) ≤
      Real.exp ((Pfinal + (max Ksite Knorm : ℕ)) ^ max Ksite Knorm) := by
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (add_nonneg hQraw0 (Nat.cast_nonneg _))
      (add_le_add hRawFinal le_rfl) Knorm).trans
      (shifted_power_self_mono hFinal0 hKnorm (le_max_right _ _))
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hAffine⟩ :=
    hAffine selection hqDim hcard
  let : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hsmall
    Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  obtain ⟨g, hg, hcoeff, hmassCover, hAffine⟩ := hAffine block hb o bW C V hC hV hCp hVp
    Cinv hCinv hchart hsmall Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  refine ⟨g, hg, hcoeff, hmassCover, ?_⟩
  intro μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ sourceMesh mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z H law
    coverValue wholeReference reconstruct weight cover
  obtain ⟨_, hnormal⟩ := hnorm B U b S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart
    hsmall A (hnum o C V hCp hVp) hP hEsource hPbase hm hdim hG hl hF
    hXPsp selection hMk hMkPsp q hq hqPsp hτ (hτP.trans (Real.exp_le_exp.mpr hpNum))
    N (fun t => hNormCut.trans (hsizeN t)) poly hpoly hmem hrank (hNormCut.trans hRank) cells hcells
  have hZ := hnormal bases hbases
  obtain ⟨hmass, hAffine⟩ := hAffine μ ν μsmall hXPsp q hq hqPsp hτ hτP N hN
    (fun t => hOldCut.trans (hsizeN t)) poly hpoly hmem hrank (hOldCut.trans hRank)
    cells hcells test htest bases hbases hZ.2.1.1
  exact ⟨hmass, hZ, hAffine⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

def AllocatedPrimitiveAffineData (p c Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Ksize : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (L : ℝ≥0) (Cc : activeAxes → ℝ)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp)
    (hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value) : Prop :=
  let Epoint := E + 1
  let η := Real.exp (-(E + 1))
  let hη := Real.exp_pos (-(E + 1))
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let sizeLog := (p + c + Psp + E + Ksize) ^ Ksize
  let Mk := scalarKernelCutoff (Fin dim) G M Dwin η
  let hMk := (scalarKernelCutoff_bounds (Fin dim) G hM hDwin hη).1
  ∀ (selection : Fin dim ↪ G) (_hqDim : dim ≤ m + 1)
    (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
    ,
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
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hCinvP : ∀ j, Cinv j ≤ Real.exp p)
    (Qsite : ℝ≥0)
    (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Kcap : ℝ≥0) (_hKcap : ∀ j, (R j)⁻¹ ≤ Kcap) (_hσ1 : ∀ j, σ j ≤ 1),
    ∃ g : (x : GoodKernel) → (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        (∀ a, ((witnesses q r).expansion a).Term) →
        Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ x q r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
        (Kcap * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses q r).expansion k)
          (4 * commonSitePeriod (witnesses q r).expansion k)) (g x q r k s) ∧
        ∀ z, ‖g x q r k s z‖ ≤ 1) ∧
      (∀ (_x : GoodKernel) q r, (∑ k, ‖coverSiteCoefficient (witnesses q r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      (∀ (_x : GoodKernel) q, allocatedResidueCoverCoefficientMass B U b S (q.val : ℕ) (witnesses q) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    ∀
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
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((Epoint + 1) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((Epoint + 1) + 2)
    let sourceMesh := normalizedTupleRadius X selection Mk Psp ((Epoint + 1) + 2) W / 4
    let mesh := min sourceMesh (allocatedOriginalCoverMesh m Psp p₁ w v (Epoint + 1))
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp sizeLog ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp sizeLog ≤ rank)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V₀
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := fun (x : GoodKernel) input r =>
      allocatedSupportedIdealCoverValue B U b hR hσ S (refined x) (witnesses (index x))
        hb o bW (d x) (g x (index x)) δ x.val poly hmem input r
    let wholeReference := fun x => allocatedSupportedWholeReference (dim := dim) B U b S (refined x)
    let reconstruct := fun (x : GoodKernel) base =>
      allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x) x.val base
    let weight := fun (x : GoodKernel) base =>
      allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x) x.val hMk selection x.property
        N hW mesh base cells (physicalCubeSiteTest test)
    let cover := fun (x : GoodKernel) base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight x base r a z * coverValue x (reconstruct x base r a.val z) r) / (Z : ℂ)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    (|Z - 1| ≤ Real.exp (-Qraw) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => cover ⟨x, hx⟩ base)‖ ≤ Real.exp (-E)

theorem allocatedNormalizedAffineData_primitive
    {p c Psp E e pNum Pbase Qraw p₁ : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ Psp)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hRsmall : ∀ j, R j ≤ allocatedSourceCoverRadius m p p)
    {δ : ℝ≥0} {A Kraw Ksite Ksize : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {L : ℝ≥0} {Cc : activeAxes → ℝ}
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp)
    (hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value) :
    let w := allocatedSiteKernelMaskLog m Psp
    let v := allocatedIdealProfileLog m p₁ e
    let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
      (allocatedSiteErrorFourierOutput m p₁ w v)
      (allocatedOriginalGeometryLog m Psp p₁ w v ((E + 1) + 1))
    (Pfinal + Ksite) ^ Ksite ≤ (p + c + Psp + E + Ksize) ^ Ksize →
    AllocatedNormalizedAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc
      M Dwin hM hDwin hMkPsp hlarge →
    AllocatedPrimitiveAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S p c Psp E e pNum Pbase Qraw p₁ hP δ A Ksize witnesses L Cc
      M Dwin hM hDwin hMkPsp hlarge := by
  intro w v Pfinal hcut hSource
  have hCut := Real.exp_le_exp.mpr hcut
  unfold AllocatedPrimitiveAffineData
  intro Epoint η hη w' v' sizeLog Mk hMk selection hqDim hcard _ Kernel Good GoodKernel
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hSource⟩ :=
    hSource selection hqDim hcard
  let : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hCinvP
    Qsite hQsite Kcap hKcap hσ1
  have hcharts := fun j => allocatedSourceCoverRadius_le_charts B rowSets hp hp
    (by simpa only [Fintype.card_fin] using hqDim) hvars hI hn Cinv hCinv hCinvP j
  have hsmall := fun j => (hRsmall j).trans (hcharts j).1
  have hcoverSmall := fun j => (hRsmall j).trans (hcharts j).2
  obtain ⟨g, hg, hcoeff, hmassCover, hSource⟩ := hSource block hb o bW C V hC hV hCp hVp
    Cinv hCinv hchart hsmall Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  refine ⟨g, hg, hcoeff, hmassCover, ?_⟩
  intro μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ sourceMesh mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank cells hcells test htest bases hbases V₀ Z H law
    coverValue wholeReference reconstruct weight cover
  exact hSource μ ν μsmall hXPsp q hq hqPsp hτ hτP N hN
    (fun t => hCut.trans (hsizeN t)) poly hpoly hmem hrank (hCut.trans hRank)
    cells hcells test htest bases hbases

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

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "hLayer" => layerSamplerDegree I n

def AllocatedCommonAccurateAffineAt (p Psp E e t : ℝ) (hP : 0 ≤ Psp) (δ : ℝ≥0)
    (A T Kproj Kideal Ksite : ℕ) : Prop :=
  let Epoint := E + 1
  ∀ {c : ℝ}, 0 ≤ c →
    ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j),
    (∀ j, σ j ≤ t) → (∀ j, R j ≤ 1) →
    (∀ j, (R j)⁻¹ ≤ Real.exp c) → (∀ j, (σ j)⁻¹ ≤ Real.exp c) →
    let Eraw := Epoint + 1 + 4
    let Esite := allocatedOriginalCoverAccuracy Psp (Epoint + 1)
    let D := allocatedComparisonDimension m p
    let pNum := allocatedCommonScaleNumeric m p c Psp Eraw
    let S := allocatedCommonScale (G := G) B U b hR hσ p c Psp e Eraw
    let p₁ := allocatedCommonRefinedSourceLog m p c Psp e Eraw Esite
    let w := allocatedSiteKernelMaskLog m Psp
    let v := allocatedIdealProfileLog m p₁ e
    let error := allocatedReferenceIdealError m D Psp Eraw
    let lengthLog := allocatedIdealScaleLog m D pNum e w error
    let gainLog := allocatedProfileGainLog m D Psp w
    let Pbase := allocatedIdealSourceBudget m D pNum e w error
    let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
    let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
    let Λ := allocatedSiteSpectrumLog m p₁ w v Esite
    let L : ℝ≥0 := NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4
    let Cc := fun a : {a : {a // allocatedGridAxis (I := I) U b S.value a} //
        allocatedActiveGrid B U b S a} =>
      allocatedGridPointCap B (canonicalScalarSourceEnvelope m (allocatedRefinedPeriodCutoff m Psp))
        (allocatedGridIntegerAxis B U b S a.val)
        (rowSets (allocatedGridIntegerAxis B U b S a.val).1) *
          Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ)
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m Psp => (q.val : ℕ)) witnesses L Cc ∧
      ∀ (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
        (Tker : ℝ) (_hTker : 0 ≤ Tker)
        (_hbudget : allocatedKernelPrimitiveBudget p E Tker ≤ Psp)
        (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
        (_hMT : (M : ℝ) ≤ Real.exp Tker) (_hDwinP : (Dwin : ℝ) ≤ Real.exp p),
      ∃ hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp,
      ∃ hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value,
        AllocatedAccurateAffineData.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S Psp E e pNum Pbase (allocatedSourceSamplingBudget m dim A Pbase (Epoint + 1) lateLog F)
          p₁ hP δ A (max T (max Kproj Kideal)) Ksite witnesses L Cc M Dwin hM hDwin hMkPsp hlarge

theorem allocatedCommonGenuineKernelAt_accurate_affine
    {p P E e t : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    {δ : ℝ≥0} {A T Kproj Kideal Ksite : ℕ}
    (hkernel : AllocatedCommonGenuineKernelAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P (E + 1) e t hP δ A T Kproj Kideal Ksite) :
    AllocatedCommonAccurateAffineAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A T Kproj Kideal Ksite := by
  unfold AllocatedCommonAccurateAffineAt
  intro Epoint c hc J _ U b R σ hR hσ hσt hR1 hRi hσi
  obtain ⟨witnesses, hFamily, hData⟩ := hkernel hc U b hR hσ hσt hR1 hRi hσi
  refine ⟨witnesses, hFamily, ?_⟩
  intro hcard _ Tker hTker hbudget M Dwin hM hDwin hMT hDwinP
  have hG : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvars
  have hdimNat : dim ≤ Fintype.card G :=
    (show dim ≤ dim * (dim + 2) by nlinarith).trans hcard
  have hdim : (dim : ℝ) ≤ p := (Nat.cast_le.mpr hdimNat).trans hG
  have hcut := allocatedCommonScale_kernel_cutoff (dim := dim) B U b hR hσ
    hp hc hP he (show 0 ≤ (E + 1) + 1 + 4 by linarith) hE hTker hdim hG hbudget
    hM hDwin hMT hDwinP
  refine ⟨hcut.2.1, hcut.2.2, ?_⟩
  exact allocatedAccurateAffineData_of_mixture B U b hR hσ _ hP witnesses hData
    M Dwin hM hDwin hcut.2.1 hcut.2.2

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

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "hLayer" => layerSamplerDegree I n

def AllocatedCommonNormalizedAffineAt (p Psp E e t : ℝ) (hP : 0 ≤ Psp) (δ : ℝ≥0)
    (A T Kproj Kideal Ksite : ℕ) : Prop :=
  let Epoint := E + 1
  ∀ {c : ℝ}, 0 ≤ c →
    ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j),
    (∀ j, σ j ≤ t) → (∀ j, R j ≤ 1) →
    (∀ j, (R j)⁻¹ ≤ Real.exp c) → (∀ j, (σ j)⁻¹ ≤ Real.exp c) →
    let Eraw := Epoint + 1 + 4
    let Esite := allocatedOriginalCoverAccuracy Psp (Epoint + 1)
    let D := allocatedComparisonDimension m p
    let pNum := allocatedCommonScaleNumeric m p c Psp Eraw
    let S := allocatedCommonScale (G := G) B U b hR hσ p c Psp e Eraw
    let p₁ := allocatedCommonRefinedSourceLog m p c Psp e Eraw Esite
    let w := allocatedSiteKernelMaskLog m Psp
    let v := allocatedIdealProfileLog m p₁ e
    let error := allocatedReferenceIdealError m D Psp Eraw
    let lengthLog := allocatedIdealScaleLog m D pNum e w error
    let gainLog := allocatedProfileGainLog m D Psp w
    let Pbase := allocatedIdealSourceBudget m D pNum e w error
    let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
    let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
    let Λ := allocatedSiteSpectrumLog m p₁ w v Esite
    let L : ℝ≥0 := NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4
    let Cc := fun a : {a : {a // allocatedGridAxis (I := I) U b S.value a} //
        allocatedActiveGrid B U b S a} =>
      allocatedGridPointCap B (canonicalScalarSourceEnvelope m (allocatedRefinedPeriodCutoff m Psp))
        (allocatedGridIntegerAxis B U b S a.val)
        (rowSets (allocatedGridIntegerAxis B U b S a.val).1) *
          Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ)
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m Psp => (q.val : ℕ)) witnesses L Cc ∧
      ∀ (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
        (Tker : ℝ) (_hTker : 0 ≤ Tker)
        (_hbudget : allocatedKernelPrimitiveBudget p E Tker ≤ Psp)
        (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
        (_hMT : (M : ℝ) ≤ Real.exp Tker) (_hDwinP : (Dwin : ℝ) ≤ Real.exp p),
      ∃ hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp,
      ∃ hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value,
        AllocatedNormalizedAffineData.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S Psp E e pNum Pbase (allocatedSourceSamplingBudget m dim A Pbase (Epoint + 1) lateLog F)
          p₁ hP δ A (max T (max Kproj Kideal)) Ksite witnesses L Cc M Dwin hM hDwin hMkPsp hlarge

theorem allocatedCommonAccurateAffineAt_normalized
    {p P E e t : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hdim : dim ≤ m + 1) (hmP : ((m + 2 : ℕ) : ℝ) ≤ P) (hpP : p ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    {δ : ℝ≥0} {A T Kproj Kideal Ksite Knorm : ℕ}
    (hT : 1 ≤ T) (hKsite : 1 ≤ Ksite) (hKnorm : 1 ≤ Knorm)
    (hnorm : AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm)
    (hcover : AllocatedCommonAccurateAffineAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A T Kproj Kideal Ksite) :
    AllocatedCommonNormalizedAffineAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A T Kproj Kideal (max Ksite Knorm) := by
  unfold AllocatedCommonNormalizedAffineAt
  intro Epoint c hc J _ U b R σ hR hσ hσt hR1 hRi hσi
    Eraw Esite D pNum S p₁ w v error lengthLog gainLog Pbase lateLog F Λ L Cc
  have hdimensions : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D :=
    allocatedComparisonDimensions_of_primitive B
      (fun j => (Subtype.val : jets j → Finset (Fin dim)))
      (by simpa only [Fintype.card_fin] using hdim)
      (fun _ => Subtype.val_injective) hp hvars hI hn
  have hEraw : 0 ≤ Eraw := by dsimp only [Eraw, Epoint]; linarith
  obtain ⟨hNum, _, hcNum, hPNum, _⟩ := allocatedCommonScaleNumeric_bounds m hp hc hP hEraw
  have hw : 0 ≤ w := allocatedSiteKernelMaskLog_nonneg m hP
  have herror : 0 ≤ error := allocatedReferenceIdealError_nonneg m hdimensions.nonneg hP hEraw
  have hgain : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hdimensions.nonneg hP hw
  have hlength : 0 ≤ lengthLog := by
    have h := allocatedIdealScaleInput_bounds m hdimensions.nonneg hNum he hw herror
    exact h.2.1.trans h.2.2.2.2.2
  have hF : 0 ≤ F := allocatedActualProfileFourier_nonneg m hdimensions.nonneg hNum he hgain hlength
  obtain ⟨hBase1, _, hNumBase, _, _⟩ :=
    allocatedIdealSourceBudget_bounds m hdimensions.nonneg hNum he hw herror
  have hBase0 : 0 ≤ Pbase := zero_le_one.trans hBase1
  have hPBase : P ≤ Pbase := hPNum.trans hNumBase
  have hlate : Pbase ≤ lateLog := by
    have hcap : 0 ≤ (Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) : ℝ) *
        allocatedAmbientLog m Pbase := mul_nonneg (Nat.cast_nonneg _) (allocatedAmbientLog_nonneg m hBase0)
    dsimp only [lateLog, allocatedSpatialLateLog]
    linarith
  have hnum : ∀ (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      (C V : Fin m → ℝ≥0), (∀ j, (C j : ℝ) ≤ Real.exp pNum) →
      (∀ j, (V j : ℝ) ≤ Real.exp pNum) → AllocatedSourceNumerics B U b S C V Pbase := by
    intro o C V hCp hVp
    exact allocatedIdealSource_numerics B U b o hdimensions hNum he hw herror hR hσ
      (fun j => (hRi j).trans (Real.exp_le_exp.mpr hcNum))
      (fun j => (hσi j).trans (Real.exp_le_exp.mpr hcNum)) C V hCp hVp
  have hmNorm : ((m + 1 : ℕ) : ℝ) ≤ P :=
    (Nat.cast_le.mpr (show m + 1 ≤ m + 2 by omega)).trans hmP
  have hdimNorm : ((dim + 1 : ℕ) : ℝ) ≤ P :=
    (Nat.cast_le.mpr (show dim + 1 ≤ m + 2 by omega)).trans hmP
  have hG : (Fintype.card G : ℝ) ≤ P :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hvars.trans hpP)
  obtain ⟨witnesses, hFamily, hData⟩ := hcover hc U b hR hσ hσt hR1 hRi hσi
  refine ⟨witnesses, hFamily, ?_⟩
  intro hcard _ Tker hTker hbudget M Dwin hM hDwin hMT hDwinP
  obtain ⟨hMkP, hlarge, hAffine⟩ := hData hcard Tker hTker hbudget M Dwin hM hDwin hMT hDwinP
  refine ⟨hMkP, hlarge, ?_⟩
  exact allocatedAccurateAffineData_normalized B U b hR hσ S hP hE hPBase hNumBase
    hmNorm hdimNorm hG hlate hF hnum (hT.trans (le_max_left _ _)) hKsite hKnorm hnorm
    witnesses M Dwin hM hDwin hMkP hlarge hAffine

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

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "hLayer" => layerSamplerDegree I n

def AllocatedCommonPrimitiveAffineAt (p Psp E e t : ℝ) (hP : 0 ≤ Psp) (δ : ℝ≥0)
    (A Ksize : ℕ) : Prop :=
  let Epoint := E + 1
  ∀ {c : ℝ}, 0 ≤ c →
    ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j),
    (∀ j, σ j ≤ t) → (∀ j, R j ≤ allocatedSourceCoverRadius m p p) →
    (∀ j, (R j)⁻¹ ≤ Real.exp c) → (∀ j, (σ j)⁻¹ ≤ Real.exp c) →
    let Eraw := Epoint + 1 + 4
    let Esite := allocatedOriginalCoverAccuracy Psp (Epoint + 1)
    let D := allocatedComparisonDimension m p
    let pNum := allocatedCommonScaleNumeric m p c Psp Eraw
    let S := allocatedCommonScale (G := G) B U b hR hσ p c Psp e Eraw
    let p₁ := allocatedCommonRefinedSourceLog m p c Psp e Eraw Esite
    let w := allocatedSiteKernelMaskLog m Psp
    let v := allocatedIdealProfileLog m p₁ e
    let error := allocatedReferenceIdealError m D Psp Eraw
    let lengthLog := allocatedIdealScaleLog m D pNum e w error
    let gainLog := allocatedProfileGainLog m D Psp w
    let Pbase := allocatedIdealSourceBudget m D pNum e w error
    let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
    let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
    let Λ := allocatedSiteSpectrumLog m p₁ w v Esite
    let L : ℝ≥0 := NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4
    let Cc := fun a : {a : {a // allocatedGridAxis (I := I) U b S.value a} //
        allocatedActiveGrid B U b S a} =>
      allocatedGridPointCap B (canonicalScalarSourceEnvelope m (allocatedRefinedPeriodCutoff m Psp))
        (allocatedGridIntegerAxis B U b S a.val)
        (rowSets (allocatedGridIntegerAxis B U b S a.val).1) *
          Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ)
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m Psp => (q.val : ℕ)) witnesses L Cc ∧
      ∀ (_hcard : dim * (dim + 2) ≤ Fintype.card G) [Nonempty (Fin dim)]
        (Tker : ℝ) (_hTker : 0 ≤ Tker)
        (_hbudget : allocatedKernelPrimitiveBudget p E Tker ≤ Psp)
        (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
        (_hMT : (M : ℝ) ≤ Real.exp Tker) (_hDwinP : (Dwin : ℝ) ≤ Real.exp p),
      ∃ hMkPsp : (scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) : ℝ) ≤ Real.exp Psp,
      ∃ hlarge : scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(E + 1))) ≤ S.value,
        AllocatedPrimitiveAffineData.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S p c Psp E e pNum Pbase (allocatedSourceSamplingBudget m dim A Pbase (Epoint + 1) lateLog F)
          p₁ hP δ A Ksize witnesses L Cc M Dwin hM hDwin hMkPsp hlarge

theorem allocatedCommonNormalizedAffineAt_primitive
    {p P E e t : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    {δ : ℝ≥0} {A T Kproj Kideal Ksite Ksize : ℕ}
    (hsize : ∀ {c : ℝ}, 0 ≤ c →
      (allocatedCommonCoverParameter (G := G) B dim A (max T (max Kproj Kideal)) p c P e (E + 1)
        + Ksite) ^ Ksite ≤ (p + c + P + E + Ksize) ^ Ksize)
    (hsource : AllocatedCommonNormalizedAffineAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A T Kproj Kideal Ksite) :
    AllocatedCommonPrimitiveAffineAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A Ksize := by
  unfold AllocatedCommonPrimitiveAffineAt
  intro Epoint c hc J _ U b R σ hR hσ hσt hRsmall hRi hσi
  have hR1 := fun j => (hRsmall j).trans (allocatedSourceCoverRadius_bounds (m := m) hp hp).2.2.1
  obtain ⟨witnesses, hFamily, hData⟩ := hsource hc U b hR hσ hσt hR1 hRi hσi
  refine ⟨witnesses, hFamily, ?_⟩
  intro hcard _ Tker hTker hbudget M Dwin hM hDwin hMT hDwinP
  obtain ⟨hMkP, hlarge, hData⟩ := hData hcard Tker hTker hbudget M Dwin hM hDwin hMT hDwinP
  refine ⟨hMkP, hlarge, ?_⟩
  exact allocatedNormalizedAffineData_primitive B U b hR hσ _ hp hP hvars hI hn hRsmall
    witnesses M Dwin hM hDwin hMkP hlarge (hsize hc) hData

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductCoarseSourceAssembly
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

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

theorem allocatedProductCoarseRawData_normalized_box_affine
    {Psp E e pNum Pbase pAccuracy pSampling l F : ℝ} (hP : 0 ≤ Psp) (hE : 0 ≤ E)
    (hPbase : Psp ≤ Pbase) (hpNum : pNum ≤ Pbase)
    (hm : ((m + 1 : ℕ) : ℝ) ≤ Psp) (hdim : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hG : (Fintype.card G : ℝ) ≤ Psp) (hl : Pbase ≤ l) (hF : 0 ≤ F)
    (hnum : ∀ (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      (C V : Fin m → ℝ≥0), (∀ j, (C j : ℝ) ≤ Real.exp pNum) →
      (∀ j, (V j : ℝ) ≤ Real.exp pNum) → AllocatedSourceNumerics B U b S C V Pbase)
    {δ : ℝ≥0} {A Kraw Ksite Knorm : ℕ}
    (hKraw : 1 ≤ Kraw) (hKsite : 1 ≤ Ksite) (hKnorm : 1 ≤ Knorm)
    (hnorm : AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) :
    let Qraw := allocatedSourceSamplingBudget m dim A Pbase (E + 2) l F
    AllocatedProductCoarseRawData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses →
    AllocatedProductCoarseBoxAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw (max Ksite Knorm) witnesses
      M Dwin hM hDwin η hη := by
  intro Qraw hraw
  have hkernel : AllocatedProductCoarseKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses :=
    allocatedProductCoarseKernelData_of_raw B U b hR hσ S hP witnesses hraw
  have hnormalized : AllocatedProductCoarseNormalizedKernelData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw (max Ksite Knorm) witnesses :=
    allocatedProductCoarseKernelData_normalized B U b hR hσ S hP hE hPbase hpNum
      hm hdim hG hl hF hnum hKraw hKsite hKnorm hnorm witnesses hkernel
  have haffine : AllocatedProductCoarseNormalizedAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw (max Ksite Knorm) witnesses
      M Dwin hM hDwin η hη :=
    allocatedProductCoarseNormalizedAffineData_of_kernel B U b hR hσ S hP witnesses
      hnormalized M Dwin hM hDwin η hη
  exact allocatedProductCoarseBoxAffineData_of_normalized B U b hR hσ S hP witnesses M Dwin hM hDwin η hη haffine

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCoarseContinuousBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

noncomputable def allocatedConstructedContinuousLog {A : Type*} [Semiring A]
    (m dim : ℕ) (D pI p0 E0 O Pτ c : A) : A :=
  (D + 1) + p0 + (3 * (coarseSpatialReciprocalLog (allocatedEarlyCoarseInput m dim (p0 + E0)) + 4) + 6) +
    (Pτ + 8) + (D + O + (D + 8) + allocatedFiniteIdealLipschitzLog D pI c + 1) + 1

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value) (N : X → ℕ) {τ : ℝ} (base : X → ℤ)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
variable (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d period : ℕ) [NeZero d] [NeZero period]
variable (hR : ∀ j, 0 < R j)
variable {M : ℕ} (selection : Fin dim ↪ G)
variable (F : AllocatedFiniteIdealData (Fin dim) I n)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "gridAxes" => {i // allocatedGridAxis (I := I) U b S.value i}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets

theorem allocatedConstructedContinuousSiteFactor_pre_bounds
    {δ : ℝ≥0} {ε pI p0 E0 O Pτ D : ℝ}
    (hF : F.Bounds B U b S rowSets x (coverWitness r).representative
      (residueRefinedPeriod modulus q) d period hb o bW hR δ ε pI (layerKernelIndexBound m M))
    {T C A H : gridAxes → ℝ}
    (hgrid : ∀ i, ((coverWitness r).expansion i).Bounds (T i) (C i) (A i)
      ⟨Real.exp O, Real.exp_nonneg _⟩ (H i))
    (hpI : 0 ≤ pI) (hp0 : 0 ≤ p0) (hE0 : 0 ≤ E0) (hO : 0 ≤ O) (hPτ : 0 ≤ Pτ)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hG : (Fintype.card G : ℝ) ≤ p0) (hX : (Fintype.card X : ℝ) ≤ p0)
    (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp p0) (hmod : modulus ≤ M ^ (m + 1))
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hτexp : 1 / τ ≤ Real.exp Pτ) :
    let meshR := allocatedEarlyRecenteredMesh X selection M modulus p0 E0
    let mesh : ℝ≥0 := ⟨meshR, (allocatedEarlyRecenteredMesh_partition_budget m X selection
      hp0 hE0 hG hX hM hMP hmod).1.le⟩
    ∀ (spatial : X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
      (kg : ∀ i, ((coverWitness r).expansion i).Term) (i : F.Term) (s : Finset (Fin dim))
      (gridLabel : ∀ j, ZMod (((coverWitness r).expansion j).period (kg j))),
      (∀ v, ‖allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
        coverWitness x N mesh base r a spatial kg (F.factor i s) s gridLabel v‖ ≤ 1) ∧
      LipschitzWith
        ⟨Real.exp (allocatedConstructedContinuousLog m dim D pI p0 E0 O Pτ (normalizedSiteCutoffBound : ℝ)),
          Real.exp_nonneg _⟩
        (allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
          coverWitness x N mesh base r a spatial kg (F.factor i s) s gridLabel) := by
  intro meshR mesh spatial kg i s gridLabel
  rcases hgeom with ⟨hD, _, _, hcube, haxes, _, _, hout, _, hcoeff, hprofile⟩
  have hdim : (dim : ℝ) ≤ D := by simpa only [Fintype.card_fin] using hcube
  have hgridAxes : (Fintype.card gridAxes : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans haxes
  let Q : ℝ≥0 := ⟨8 * (D + 1), mul_nonneg (by norm_num) (by linarith only [hD])⟩
  have hQ (j : gridAxes) :
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B (ig j).1 (ig j).2) : ℝ) + 1) ≤ Q := by
    have hc : ((layerIntegerPrincipalSlots (G := G) B (ig j).1 (ig j).2).card : ℝ) ≤ D :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (hcoeff (ig j).1)
    change 8 * (_ + 1) ≤ 8 * (D + 1)
    linarith only [hc]
  have hQexp : (Q : ℝ) ≤ Real.exp (D + 8) := by
    change 8 * (D + 1) ≤ _
    calc
      _ ≤ 8 * Real.exp D := mul_le_mul_of_nonneg_left (Real.add_one_le_exp D) (by norm_num)
      _ ≤ Real.exp 8 * Real.exp D := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let eI := allocatedFiniteIdealLipschitzLog D pI (normalizedSiteCutoffBound : ℝ)
  have heI : 0 ≤ eI := (allocatedFiniteIdeal_budget_nonneg m hD hpI normalizedSiteCutoffBound.coe_nonneg).2.2
  have hI : LipschitzWith ⟨Real.exp eI, Real.exp_nonneg _⟩
      (bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value)
        radius positiveRadius (F.factor i s)) := by
    exact allocatedFiniteIdeal_buffered_lipschitz_budget B U b S rowSets x (coverWitness r).representative
      (residueRefinedPeriod modulus q) d period hb o bW hR F hF hpI hD hdim haxes
      (by simpa only [← Nat.card_eq_fintype_card] using hout) hprofile i s
  have hearly := allocatedEarlyRecenteredMesh_partition_budget m X selection hp0 hE0 hG hX hM hMP hmod
  have hinput := (allocatedEarlyCoarseInput_bounds m dim (add_nonneg hp0 hE0)).1
  have hreciprocal := (coarseSpatialLogs_nonneg hinput).1
  let Pmesh := coarseSpatialReciprocalLog (allocatedEarlyCoarseInput m dim (p0 + E0)) + 4
  have hPmesh : 0 ≤ Pmesh := by dsimp [Pmesh]; linarith only [hreciprocal]
  have hbox : (4 : ℝ) ≤ Real.exp Pmesh := by
    apply (show (4 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)]).trans
    exact Real.exp_le_exp.mpr (by dsimp [Pmesh]; linarith only [hreciprocal])
  have hmeshValue : (mesh : ℝ) = meshR := rfl
  have hinv : 1 / (mesh : ℝ) ≤ Real.exp Pmesh := by
    rw [hmeshValue, one_div]
    apply hearly.2.2.1.trans
    exact Real.exp_le_exp.mpr (by dsimp [Pmesh]; linarith)
  have hXexp : (Fintype.card X : ℝ) ≤ Real.exp p0 :=
    hX.trans (by linarith [Real.add_one_le_exp p0])
  have hSexp : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ Real.exp (D + 1) := by
    have hc : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ D + 1 := by
      simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      linarith only [hdim]
    exact hc.trans (by linarith [Real.add_one_le_exp (D + 1)])
  have hresult := allocatedRecenteredContinuousSiteFactor_pre_bounds (τ := τ)
    B U b S X modulus q wholeReference coverWitness x N mesh base r a spatial kg (F.factor i s) s gridLabel
    hR hgrid Q hQ (hF.2.2.2.1 i s) hI hearly.1 hq hN hτ
    hD hO (by linarith only [hD] : 0 ≤ D + 8) heI hPmesh hp0
    (by linarith only [hD] : 0 ≤ D + 1) hPτ hgridAxes (le_refl (Real.exp O)) hQexp
    (le_refl (Real.exp eI)) hbox hinv hXexp hSexp hτexp
  simpa only [allocatedConstructedContinuousLog, eI, Pmesh] using hresult

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

noncomputable def allocatedCoarseContinuousLog {A : Type*} [Semiring A]
    (m dim : ℕ) (D pI p0 pAccuracy w v E0 O Pτ c : A) : A :=
  (D + 1) + p0 + (3 * (coarseSpatialReciprocalLog (allocatedProductCoarseInput m dim p0 pAccuracy w v E0) + 4) + 6) +
    (Pτ + 8) + (D + O + (D + 8) + allocatedFiniteIdealLipschitzLog D pI c + 1) + 1

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value) (N : X → ℕ) {τ : ℝ} (base : X → ℤ)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
variable (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d period : ℕ) [NeZero d] [NeZero period]
variable (hR : ∀ j, 0 < R j)
variable {M : ℕ} (selection : Fin dim ↪ G)
variable (F : AllocatedFiniteIdealData (Fin dim) I n)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "gridAxes" => {i // allocatedGridAxis (I := I) U b S.value i}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets

theorem allocatedCoarseContinuousSiteFactor_bounds
    {δ : ℝ≥0} {ε pI p0 pAccuracy w v E0 O Pτ D : ℝ}
    (hF : F.Bounds B U b S rowSets x (coverWitness r).representative
      (residueRefinedPeriod modulus q) d period hb o bW hR δ ε pI (layerKernelIndexBound m M))
    {T C A H : gridAxes → ℝ}
    (hgrid : ∀ i, ((coverWitness r).expansion i).Bounds (T i) (C i) (A i)
      ⟨Real.exp O, Real.exp_nonneg _⟩ (H i))
    (hpI : 0 ≤ pI) (hp0 : 0 ≤ p0) (hpAccuracy : 0 ≤ pAccuracy)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hE0 : 0 ≤ E0) (hO : 0 ≤ O) (hPτ : 0 ≤ Pτ)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hG : (Fintype.card G : ℝ) ≤ p0) (hX : (Fintype.card X : ℝ) ≤ p0)
    (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp p0) (hmod : modulus ≤ M ^ (m + 1))
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hτexp : 1 / τ ≤ Real.exp Pτ) :
    let meshR := allocatedProductCoarseMesh m X selection M modulus p0 pAccuracy w v E0
    let mesh : ℝ≥0 := ⟨meshR, (allocatedProductCoarseMesh_partition_budget m X selection
      hp0 hpAccuracy hw hv hE0 hG hX hM hMP hmod).1.le⟩
    ∀ (spatial : X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
      (kg : ∀ i, ((coverWitness r).expansion i).Term) (i : F.Term) (s : Finset (Fin dim))
      (gridLabel : ∀ j, ZMod (((coverWitness r).expansion j).period (kg j))),
      (∀ v, ‖allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
        coverWitness x N mesh base r a spatial kg (F.factor i s) s gridLabel v‖ ≤ 1) ∧
      LipschitzWith
        ⟨Real.exp (allocatedCoarseContinuousLog m dim D pI p0 pAccuracy w v E0 O Pτ (normalizedSiteCutoffBound : ℝ)),
          Real.exp_nonneg _⟩
        (allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
          coverWitness x N mesh base r a spatial kg (F.factor i s) s gridLabel) := by
  intro meshR mesh spatial kg i s gridLabel
  rcases hgeom with ⟨hD, _, _, hcube, haxes, _, _, hout, _, hcoeff, hprofile⟩
  have hdim : (dim : ℝ) ≤ D := by simpa only [Fintype.card_fin] using hcube
  have hgridAxes : (Fintype.card gridAxes : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans haxes
  let Q : ℝ≥0 := ⟨8 * (D + 1), mul_nonneg (by norm_num) (by linarith only [hD])⟩
  have hQ (j : gridAxes) :
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B (ig j).1 (ig j).2) : ℝ) + 1) ≤ Q := by
    have hc : ((layerIntegerPrincipalSlots (G := G) B (ig j).1 (ig j).2).card : ℝ) ≤ D :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (hcoeff (ig j).1)
    change 8 * (_ + 1) ≤ 8 * (D + 1)
    linarith only [hc]
  have hQexp : (Q : ℝ) ≤ Real.exp (D + 8) := by
    change 8 * (D + 1) ≤ _
    calc
      _ ≤ 8 * Real.exp D := mul_le_mul_of_nonneg_left (Real.add_one_le_exp D) (by norm_num)
      _ ≤ Real.exp 8 * Real.exp D := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let eI := allocatedFiniteIdealLipschitzLog D pI (normalizedSiteCutoffBound : ℝ)
  have heI : 0 ≤ eI := (allocatedFiniteIdeal_budget_nonneg m hD hpI normalizedSiteCutoffBound.coe_nonneg).2.2
  have hI : LipschitzWith ⟨Real.exp eI, Real.exp_nonneg _⟩
      (bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value)
        radius positiveRadius (F.factor i s)) := by
    exact allocatedFiniteIdeal_buffered_lipschitz_budget B U b S rowSets x (coverWitness r).representative
      (residueRefinedPeriod modulus q) d period hb o bW hR F hF hpI hD hdim haxes
      (by simpa only [← Nat.card_eq_fintype_card] using hout) hprofile i s
  have hearly := allocatedProductCoarseMesh_partition_budget m X selection hp0 hpAccuracy hw hv hE0 hG hX hM hMP hmod
  have hinput := allocatedProductCoarseInput_nonneg m dim hp0 hpAccuracy hw hv hE0
  have hreciprocal := (coarseSpatialLogs_nonneg hinput).1
  let Pmesh := coarseSpatialReciprocalLog (allocatedProductCoarseInput m dim p0 pAccuracy w v E0) + 4
  have hPmesh : 0 ≤ Pmesh := by dsimp [Pmesh]; linarith only [hreciprocal]
  have hbox : (4 : ℝ) ≤ Real.exp Pmesh := by
    apply (show (4 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)]).trans
    exact Real.exp_le_exp.mpr (by dsimp [Pmesh]; linarith only [hreciprocal])
  have hmeshValue : (mesh : ℝ) = meshR := rfl
  have hinv : 1 / (mesh : ℝ) ≤ Real.exp Pmesh := by
    rw [hmeshValue, one_div]
    apply hearly.2.2.1.trans
    exact Real.exp_le_exp.mpr (by dsimp [Pmesh]; linarith)
  have hXexp : (Fintype.card X : ℝ) ≤ Real.exp p0 :=
    hX.trans (by linarith [Real.add_one_le_exp p0])
  have hSexp : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ Real.exp (D + 1) := by
    have hc : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ D + 1 := by
      simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      linarith only [hdim]
    exact hc.trans (by linarith [Real.add_one_le_exp (D + 1)])
  have hresult := allocatedRecenteredContinuousSiteFactor_pre_bounds (τ := τ)
    B U b S X modulus q wholeReference coverWitness x N mesh base r a spatial kg (F.factor i s) s gridLabel
    hR hgrid Q hQ (hF.2.2.2.1 i s) hI hearly.1 hq hN hτ
    hD hO (by linarith only [hD] : 0 ≤ D + 8) heI hPmesh hp0
    (by linarith only [hD] : 0 ≤ D + 1) hPτ hgridAxes (le_refl (Real.exp O)) hQexp
    (le_refl (Real.exp eI)) hbox hinv hXexp hSexp hτexp
  simpa only [allocatedCoarseContinuousLog, eI, Pmesh] using hresult

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedOriginalCoarseBoxSource
noncomputable section
namespace OAI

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p cEarly cLate P e E : ℝ}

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

theorem exists_original_common_coarse_box_source
    (hp : 0 ≤ p) (hcEarly : 0 ≤ cEarly) (hcLate : 0 ≤ cLate) (hEarlyLate : cEarly ≤ cLate)
    (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1) (hmP : ((m + 2 : ℕ) : ℝ) ≤ P) (hpP : p ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ 2 * p)
    (hR1 : ∀ j, R j ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp cEarly) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp cLate)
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
      ∀ (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η),
        AllocatedProductCoarseBoxAffineData.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S P E e pNum Pbase
          (allocatedSourceSamplingBudget m dim A Pbase (E + 2) lateLog rawFourier)
          pAccuracy pSampling hP δ A (max T (max Kproj Kideal)) (max Ksite Knorm) witnesses
          M Dwin hM hDwin η hη := by
  let jets := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  have hdimensions : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D :=
    allocatedComparisonDimensions_of_primitive B
      (fun j => (Subtype.val : jets j → Finset (Fin dim)))
      (by simpa only [Fintype.card_fin] using hdimSmall)
      (fun _ => Subtype.val_injective) hp hvars hI hn
  have hEraw : 0 ≤ Eraw := by linarith only [hE]
  obtain ⟨hNum, _, hcNum, hPNum, _⟩ := allocatedCommonScaleNumeric_bounds m hp hcLate hP hEraw
  have hw : 0 ≤ maskLog := allocatedSiteKernelMaskLog_nonneg m hP
  have herror : 0 ≤ error := allocatedReferenceIdealError_nonneg m hdimensions.nonneg hP hEraw
  have hgain : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hdimensions.nonneg hP hw
  have hlength : 0 ≤ lengthLog := by
    have h := allocatedIdealScaleInput_bounds m hdimensions.nonneg hNum he hw herror
    exact h.2.1.trans h.2.2.2.2.2
  have hF : 0 ≤ rawFourier := allocatedActualProfileFourier_nonneg m hdimensions.nonneg hNum he hgain hlength
  obtain ⟨hBase1, _, hNumBase, _, _⟩ :=
    allocatedIdealSourceBudget_bounds m hdimensions.nonneg hNum he hw herror
  have hBase0 : 0 ≤ Pbase := zero_le_one.trans hBase1
  have hPBase : P ≤ Pbase := hPNum.trans hNumBase
  have hlate : Pbase ≤ lateLog := by
    have hcap : 0 ≤ (Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) : ℝ) *
        allocatedAmbientLog m Pbase := mul_nonneg (Nat.cast_nonneg _) (allocatedAmbientLog_nonneg m hBase0)
    unfold allocatedSpatialLateLog
    linarith only [hcap, hBase0]
  have hnum : ∀ (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      (C V : Fin m → ℝ≥0), (∀ j, (C j : ℝ) ≤ Real.exp pNum) →
      (∀ j, (V j : ℝ) ≤ Real.exp pNum) → AllocatedSourceNumerics B U b S C V Pbase := by
    intro o C V hCp hVp
    exact allocatedIdealSource_numerics B U b o hdimensions hNum he hw herror hR hσ
      (fun j => ((hRi j).trans (Real.exp_le_exp.mpr hEarlyLate)).trans (Real.exp_le_exp.mpr hcNum))
      (fun j => (hσi j).trans (Real.exp_le_exp.mpr hcNum)) C V hCp hVp
  have hmNorm : ((m + 1 : ℕ) : ℝ) ≤ P :=
    (Nat.cast_le.mpr (show m + 1 ≤ m + 2 by omega)).trans hmP
  have hdimNorm : ((dim + 1 : ℕ) : ℝ) ≤ P :=
    (Nat.cast_le.mpr (show dim + 1 ≤ m + 2 by omega)).trans hmP
  have hG : (Fintype.card G : ℝ) ≤ P :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hvars.trans hpP)
  obtain ⟨witnesses, hBounds, hWitnesses, hData⟩ :=
    exists_original_common_early_coarse_raw_cover B U b hR hσ hp hcEarly hcLate hEarlyLate hP he hE
      hdimSmall hmP hpP hvars hI hn hJ hR1 hσ1 hRi hσi hBlocks hδ hδ1 hδe hKsite hSampling hraw
  refine ⟨witnesses, hBounds, hWitnesses, ?_⟩
  intro M Dwin hM hDwin η hη
  exact allocatedProductCoarseRawData_normalized_box_affine B U b hR hσ S hP hE hPBase hNumBase
    hmNorm hdimNorm hG hlate hF hnum (hT.trans (le_max_left _ _)) (by omega) hKnorm hnorm
    witnesses M Dwin hM hDwin η hη hData

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedUniformCommonCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uGeom uCover uSpace

theorem exists_uniform_allocated_original_mesh (m dim : ℕ) :
    ∃ A T Kproj : ℕ, 2 ≤ A ∧ 2 ≤ T ∧ 2 ≤ Kproj ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
      {D Psp E e t : ℝ} {δ : ℝ≥0} {Kideal : ℕ},
      AllocatedComparisonDimensions (G := G) B (Fin dim)
        (fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) D →
      0 ≤ Psp → 0 ≤ E → 0 ≤ e → t ≤ 1 → 2 ≤ Kideal →
      AllocatedReferencePrescribedIdealAt.{uG,uI,uB,uGeom,uCover,uSpace}
        (G := G) (dim := dim) B D Psp (E + 4) e t δ Kideal →
      AllocatedOriginalPrescribedMeshAt.{uG,uI,uB,uGeom,uCover,uSpace}
        (G := G) (dim := dim) B D Psp E e t δ A T Kproj Kideal := by
  obtain ⟨A, T, Kproj, hA, hT, hKproj, hfamily⟩ :=
    exists_allocated_ideal_density_source_family.{uSpace,uG,uI,uB,uGeom} m dim
  refine ⟨A, T, Kproj, hA, hT, hKproj, ?_⟩
  intro G _ _ I _ n B _ D Psp E e t δ Kideal hdim hPsp hE he ht1 hKideal hselected
  exact allocatedReferencePrescribedIdealAt_original_mesh_of_family B
    hdim hPsp hE he ht1 hKideal hselected hT hKproj hfamily

theorem exists_uniform_allocated_common_residue_weighted_original_mesh (m dim : ℕ) :
    ∃ K A₀ T₀ Kproj : ℕ, 2 ≤ K ∧ 2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
    (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → (∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) →
    (∀ t, |t| ≤ 1 → ψ t = 0) → (∀ t, 2 ≤ |t| → ψ t = 1) →
    ∀ A T : ℝ≥0, LipschitzWith A ψ → LipschitzWith T Real.smoothTransition →
    ∀ {p Psp E : ℝ}, 0 ≤ p → 0 ≤ Psp → 0 ≤ E →
    dim ≤ m + 1 → ((m + 2 : ℕ) : ℝ) ≤ Psp → p ≤ Psp →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
    (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
      let D := allocatedComparisonDimension m p
      let target := profileReferenceErrorLog Psp (E + 4)
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (a.1.val + 1))
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (a.1.val + 1)) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (a.1.val + 1)) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a))
          (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
            AllocatedCommonResidueWeightedOriginalMeshAt.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim)
              B p Psp E e t δ A₀ T₀ Kproj K := by
  obtain ⟨K, hK, hreference⟩ :=
    exists_uniform_allocated_reference_prescribed_ideal.{uG,uI,uB,uGeom,uCover,uSpace} m dim
  obtain ⟨A₀, T₀, Kproj, hA₀, hT₀, hKproj, hfamily⟩ :=
    exists_allocated_ideal_density_source_family.{uSpace,uG,uI,uB,uGeom} m dim
  refine ⟨K, A₀, T₀, Kproj, hK, hA₀, hT₀, hKproj, ?_⟩
  intro G _ _ I _ n B _ ψ hψ hrange hzero hone A T hLip hTransition p Psp E
    hp hPsp hE hdim hmPsp hpPsp hvars hI hn
  let jets := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  let jetRows := fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim))
  have hdimensions := allocatedComparisonDimensions_of_primitive B jetRows
    (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) hp hvars hI hn
  have hE4 : 0 ≤ E + 4 := by linarith
  have htarget : 0 ≤ profileReferenceErrorLog Psp (E + 4) := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    unfold profileReferenceErrorLog
    linarith
  have hw : 0 ≤ (m * 2 ^ (m + 1) : ℕ) * Psp := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdimensions.nonneg hPsp hw
  have he := physicalIdealSmoothingLog_nonneg (B := B)
    (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
    (layerSamplerDegree I n) A T htarget hgain
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    hreference B
      ψ hψ hrange hzero hone A T hLip hTransition hdimensions hPsp hE4
  have horiginal := allocatedReferencePrescribedIdealAt_original_mesh_of_family B
    hdimensions hPsp hE he ht1 hK hcompare hT₀ hKproj hfamily
  exact ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1,
    allocatedCommonOriginalMeshAt_residue_weighted B
      (allocatedOriginalPrescribedMeshAt_commonScale B hp hPsp hE hdim hmPsp hpPsp hvars horiginal)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

section Data

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "hLayer" => layerSamplerDegree I n

def AllocatedUniformCommonCoverData (p P E : ℝ) (hP : 0 ≤ P) (A T : ℝ≥0)
    (A₀ T₀ Kproj Kideal Ksite : ℕ) : Prop :=
  let D := allocatedComparisonDimension m p
  let target := profileReferenceErrorLog P (E + 1 + 4)
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * P
  let gainLog := allocatedProfileGainLog m D P w
  let ε := physicalIdealErrorShare target gainLog
  let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) hLayer A T target gainLog
  let eTail := physicalIdealTailLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
    (α := Fin dim) G (G × Option (Fin dim)) hLayer A T m target gainLog
  let t := booleanMassPerturbationScale (B := B)
    (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
    ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
    (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
    A T m 1 (ε / 2)
  0 ≤ e ∧ 0 ≤ eTail ∧ 0 < t ∧ t ≤ 1 ∧ t⁻¹ ≤ Real.exp eTail ∧
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
        (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
        A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
      AllocatedCommonRawCoverAt.{uG,uI,uB,uJ,uQ,uX}
        (G := G) (dim := dim) B p P E e t hP δ A₀ T₀ Kproj Kideal Ksite ∧
      AllocatedCommonGenuineCoverAt.{uG,uI,uB,uJ,uQ,uX}
        (G := G) (dim := dim) B p P E e t hP δ A₀ T₀ Kproj Kideal Ksite

end Data

theorem exists_uniform_common_cover :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ m dim : ℕ, ∃ A₀ T₀ Kproj Kideal Ksite : ℕ,
      2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧ 2 ≤ Kideal ∧ 2 ≤ Ksite ∧
      ∀ {G : Type uG} [Fintype G] [DecidableEq G]
        {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
        {p P E : ℝ}, 0 ≤ p → ∀ hP : 0 ≤ P, 0 ≤ E →
        dim ≤ m + 1 → ((m + 2 : ℕ) : ℝ) ≤ P → p ≤ P →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) →
        AllocatedUniformCommonCoverData.{uG,uI,uB,uJ,uQ,uX}
          (G := G) (dim := dim) B p P E hP A scalarSourceTransitionBound A₀ T₀ Kproj Kideal Ksite := by
  obtain ⟨A, hA, ψ, hψ, hrange, hzero, hone, hLip⟩ := exists_smooth_sublevel_cutoff
  refine ⟨A, hA, ?_⟩
  intro m dim
  obtain ⟨A₀, T₀, Kproj, hA₀, hT₀, hKproj, horiginal⟩ :=
    exists_uniform_allocated_original_mesh.{uG,uI,uB,uJ,uQ,uX} m dim
  obtain ⟨Kideal, hKideal, hselected⟩ :=
    exists_uniform_allocated_reference_prescribed_ideal.{uG,uI,uB,uJ,uQ,uX} m dim
  obtain ⟨Ksite, hKsite, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  refine ⟨A₀, T₀, Kproj, Kideal, Ksite, hA₀, hT₀, hKproj, hKideal, hKsite, ?_⟩
  intro G _ _ I _ n B _ p P E hp hP hE hdim hmP hpP hvars hI hn hBlocks
  unfold AllocatedUniformCommonCoverData
  intro D target w gainLog ε e eTail t
  let jets := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  let rows := fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim))
  have hdimensions := allocatedComparisonDimensions_of_primitive B rows
    (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) hp hvars hI hn
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hP
    dsimp only [target, profileReferenceErrorLog]
    linarith
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hP
  have hgain : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hdimensions.nonneg hP hw
  have he : 0 ≤ e := physicalIdealSmoothingLog_nonneg (layerSamplerDegree I n)
    A scalarSourceTransitionBound htarget hgain
  have heTail : 0 ≤ eTail := physicalIdealTailLog_nonneg G (G × Option (Fin dim))
    (layerSamplerDegree I n) A scalarSourceTransitionBound m htarget hgain
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hselected⟩ :=
    hselected B ψ hψ hrange hzero hone A scalarSourceTransitionBound hLip
      scalarSourceTransitionBound_spec.2 hdimensions hP (show 0 ≤ E + 1 + 4 by linarith)
  have hsource : AllocatedOriginalPrescribedMeshAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B D P (E + 1) e t δ A₀ T₀ Kproj Kideal :=
    horiginal B hdimensions hP (show 0 ≤ E + 1 by linarith) he ht1 hKideal hselected
  have hcommon : AllocatedCommonOriginalMeshAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P (E + 1) e t δ A₀ T₀ Kproj Kideal :=
    allocatedOriginalPrescribedMeshAt_commonScale B hp hP (by linarith) hdim hmP hpP hvars hsource
  have hraw : AllocatedCommonResidueWeightedOriginalMeshAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P (E + 1) e t δ A₀ T₀ Kproj Kideal :=
    allocatedCommonOriginalMeshAt_residue_weighted B hcommon
  have hcover : AllocatedCommonRawCoverAt.{uG,uI,uB,uJ,uQ,uX}
      (G := G) (dim := dim) B p P E e t hP δ A₀ T₀ Kproj Kideal Ksite :=
    allocatedCommonRawCoverAt_of_source B hp hP hE he hdim hmP hpP hvars hI hn hBlocks
      hδ hδe hKsite (hSampling (fun j => fullBooleanRowSetFintype dim (j.val + 1))) hraw
  have htBound : t⁻¹ ≤ Real.exp eTail := by
    let : ∀ a : LayerSamplerAxis I n, Nonempty (jets a.1) := fun _ => ⟨⟨∅, by simp⟩⟩
    exact physicalIdeal_tail_inverse_le_exp G (G × Option (Fin dim))
      (layerSamplerDegree I n) (fun _ => Nat.succ_pos _) A scalarSourceTransitionBound m htarget hgain
  exact ⟨he, heTail, ht, ht1, htBound, δ, hδ, hδ1, hδeq, hδe, hcover,
    allocatedCommonRawCoverAt_genuine B hP hδ hδ1 hcover⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalCommonResources
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq
variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (hR : ∀ j, 0 < R j)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W)
variable (period : ℕ) [NeZero period]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "tuples" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)
local notation "refined" => residueRefinedPeriod modulus q
local notation "positive" => AllocatedPositiveResidue (dim := dim) B U b S refined
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "law" => FiniteProbabilityWeights.fiberLaw
  (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)) (principalResidueLabel refined)

variable (F : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S) → AllocatedFiniteIdealData (Fin dim) I n)

variable [gridPeriodNeZero : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
  (a : {a // allocatedGridAxis (I := I) U b S.value a}) (ki : ((coverWitness r).expansion a).Term),
  NeZero (((coverWitness r).expansion a).period ki)]

theorem allocatedRefinedConstructedSpatialCoefficient_coarse_bound
    {δ : ℝ≥0} {ε pI p0 pAccuracy w v E0 D O Og : ℝ}
    (hF : ∀ y₀ : tuples, (F y₀).Bounds B U b S rowSets x y₀ refined d period
      hb o bW hR δ ε pI (layerKernelIndexBound m M))
    {T C H : gridAxes → ℝ} {L : ℝ≥0}
    (hgrid : ∀ (r : positive) (a : gridAxes), ((coverWitness r).expansion a).Bounds (T a) (C a) (Real.exp O) L (H a))
    (hOg : 0 ≤ Og) (hperiodCap : ∀ a, C a ≤ Real.exp Og)
    (hpI : 0 ≤ pI) (hp0 : 0 ≤ p0) (hpAccuracy : 0 ≤ pAccuracy)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hE0 : 0 ≤ E0) (hO : 0 ≤ O)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hn : ∀ j, (n j : ℝ) ≤ D) (hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ D)
    (hdim : dim ≤ m + 1) (hG : (Fintype.card G : ℝ) ≤ p0) (hX : (Fintype.card X : ℝ) ≤ p0)
    (hMP : (M : ℝ) ≤ Real.exp p0) (hmod : modulus ≤ M ^ (m + 1))
    (hperiodM : period ≤ M ^ (m + 1))
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection)) :
    let mesh : ℝ := allocatedProductCoarseMesh m X selection M modulus p0 pAccuracy w v E0
    let volume : ℝ := ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
    let cost : ℝ := coarseSpatialPartitionLog (allocatedProductCoarseInput m dim p0 pAccuracy w v E0) +
      allocatedFullGridCoefficientPreLog m D O +
      allocatedFiniteIdealMaskedLog m D pI ((m * 2 ^ (m + 1) : ℕ) * p0) ((m + 1 : ℕ) * p0) +
      (2 ^ (m + 1) : ℕ) * D * Og
    let cap : ℝ := ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ * Real.exp cost / volume
    let mass := allocatedRefinedConstructedSpatialCoefficientAt (Kcov := Kcov)
      B U b S X modulus q wholeReference coverWitness d x hM selection hx hW period F mesh volume
    (∀ r, mass r ≤ cap) ∧
      (law).mean (fun r => if hr : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
          (Finset.univ.filter (fun y => principalResidueLabel refined y = r))
        then mass ⟨r, hr⟩ else 0) ≤ cap := by
  intro mesh volume cost cap mass
  have hbase := allocatedConstructedSpatialCoefficient_coarse_bound
    (B := B) (U := U) (b := b) (S := S) (X := X) (modulus := modulus) (q := q)
    (wholeReference := wholeReference) (coverWitness := coverWitness) (hb := hb) (o := o) (bW := bW)
    (d := d) (hR := hR) (x := x) (hM := hM) (selection := selection) (hx := hx)
    (N := N) (hW := hW) (period := period) (F := F)
    hF hgrid hpI hp0 hpAccuracy hw hv hE0 hO hgeom hn hKcov hdim hG hX hMP hmod hperiodM hq hN hτ hbudget hperiod
  rcases hgeom with ⟨hD, _, _, _, haxes, _, _, _, _, _, _⟩
  have hrefine := allocatedRefinedConstructedSpatialCoefficientAt_le
    (B := B) (U := U) (b := b) (S := S) (X := X) (modulus := modulus) (q := q)
    (wholeReference := wholeReference) (coverWitness := coverWitness) (Kcov := Kcov)
    (d := d) (x := x) (hM := hM) (selection := selection) (hx := hx)
    (hW := hW) (period := period) (F := F) mesh volume hgrid hD hOg haxes hdim hperiodCap
  have hlocal (r : positive) : mass r ≤ cap := by
    apply (hrefine r).trans
    apply (mul_le_mul_of_nonneg_left (hbase.1 r) (Real.exp_pos _).le).trans_eq
    change Real.exp ((2 ^ (m + 1) : ℕ) * D * Og) *
      (‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ *
        Real.exp (coarseSpatialPartitionLog (allocatedProductCoarseInput m dim p0 pAccuracy w v E0) +
          allocatedFullGridCoefficientPreLog m D O +
          allocatedFiniteIdealMaskedLog m D pI ((m * 2 ^ (m + 1) : ℕ) * p0) ((m + 1 : ℕ) * p0)) / volume) = cap
    dsimp only [cap, cost]
    rw [Real.exp_add (coarseSpatialPartitionLog (allocatedProductCoarseInput m dim p0 pAccuracy w v E0) +
      allocatedFullGridCoefficientPreLog m D O +
      allocatedFiniteIdealMaskedLog m D pI ((m * 2 ^ (m + 1) : ℕ) * p0) ((m + 1 : ℕ) * p0))
      ((2 ^ (m + 1) : ℕ) * D * Og)]
    ring
  have hscales (z : X) : 0 < trimmedSpatialRootScale τ N q z ∧
      0 < trimmedSpatialSlopeScale W τ N q z := trimmedSpatial_scales_pos hW hτ N q z (hN z) (hq z)
  have hvolume : 0 < volume := Finset.prod_pos (fun z _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales z).1 (hscales z).2 (Nat.cast_pos.mpr S.positive) i))
  refine ⟨hlocal, ?_⟩
  have hcap : 0 ≤ cap := div_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hvolume.le
  apply ((law).mean_mono (g := fun _ => cap) ?_).trans_eq ((law).mean_const cap)
  intro r
  split_ifs with hr
  · exact hlocal ⟨r, hr⟩
  · exact hcap

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq

theorem genuineCube_rescale_coefficient_bound
    {mass normalizer volume count C A B : ℝ}
    (hcount : 0 ≤ count) (hvolume : 0 < volume)
    (hraw : mass ≤ normalizer * Real.exp C / volume)
    (hinv : normalizer ≤ Real.exp A) (hratio : count / volume ≤ Real.exp B) :
    count * mass ≤ Real.exp (C + A + B) := by
  calc
    _ ≤ count * (normalizer * Real.exp C / volume) := mul_le_mul_of_nonneg_left hraw hcount
    _ = (normalizer * Real.exp C) * (count / volume) := by ring
    _ ≤ (Real.exp A * Real.exp C) * Real.exp B := mul_le_mul
      (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) hratio
      (div_nonneg hcount hvolume.le) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (hR : ∀ j, 0 < R j)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ}
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (period : ℕ) [NeZero period]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "tuples" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)
local notation "refined" => residueRefinedPeriod modulus q
local notation "positive" => AllocatedPositiveResidue (dim := dim) B U b S refined
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "law" => FiniteProbabilityWeights.fiberLaw
  (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)) (principalResidueLabel refined)

variable (F : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S) → AllocatedFiniteIdealData (Fin dim) I n)

variable [gridPeriodNeZero : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
  (a : {a // allocatedGridAxis (I := I) U b S.value a}) (ki : ((coverWitness r).expansion a).Term),
  NeZero (((coverWitness r).expansion a).period ki)]

theorem allocatedGenuineCubeCoefficient_pre_bound
    {δ : ℝ≥0} {ε pI p0 E0 D O Og pc gc V Q E : ℝ}
    (hF : ∀ y₀ : tuples, (F y₀).Bounds B U b S rowSets x y₀ refined d period
      hb o bW hR δ ε pI (layerKernelIndexBound m M))
    {T C H : gridAxes → ℝ} {L : ℝ≥0}
    (hgrid : ∀ (r : positive) (a : gridAxes), ((coverWitness r).expansion a).Bounds (T a) (C a) (Real.exp O) L (H a))
    (hOg : 0 ≤ Og) (hperiodCap : ∀ a, C a ≤ Real.exp Og)
    (hpI : 0 ≤ pI) (hp0 : 0 ≤ p0) (hE0 : 0 ≤ E0) (hO : 0 ≤ O)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hn : ∀ j, (n j : ℝ) ≤ D) (hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ D)
    (hdim : dim ≤ m + 1) (hG : (Fintype.card G : ℝ) ≤ p0) (hX : (Fintype.card X : ℝ) ≤ p0)
    (hMP : (M : ℝ) ≤ Real.exp p0) (hmod : modulus ≤ M ^ (m + 1))
    (hperiodM : period ≤ M ^ (m + 1))
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    (hpc : 0 ≤ pc) (hgc : 0 ≤ gc) (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m pc gc)
    (hCov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp gc)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ V)
    (hqexp : ∀ z, (q z : ℝ) ≤ Real.exp Q) (hτexp : 1 / τ ≤ Real.exp E)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection)) :
    let mesh : ℝ := allocatedEarlyRecenteredMesh X selection M modulus p0 E0
    let volume : ℝ := ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
    let cost : ℝ := coarseSpatialPartitionLog (allocatedEarlyCoarseInput m dim (p0 + E0)) +
      allocatedFullGridCoefficientPreLog m D O +
      allocatedFiniteIdealMaskedLog m D pI ((m * 2 ^ (m + 1) : ℕ) * p0) ((m + 1 : ℕ) * p0) +
      (2 ^ (m + 1) : ℕ) * D * Og + allocatedCanonicalNormalizerLog m D pc gc +
      allocatedAmbientNormalizationLog dim p0 V Q E
    let mass := allocatedRefinedConstructedSpatialCoefficientAt (Kcov := Kcov)
      B U b S X modulus q wholeReference coverWitness d x hM selection hx hW period F mesh volume
    (∀ r, (integerBoxCubeCount N dim : ℝ) * mass r ≤ Real.exp cost) ∧
      (law).mean (fun r => if hr : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
          (Finset.univ.filter (fun y => principalResidueLabel refined y = r))
        then (integerBoxCubeCount N dim : ℝ) * mass ⟨r, hr⟩ else 0) ≤ Real.exp cost := by
  intro mesh volume cost mass
  have hbase := allocatedRefinedConstructedSpatialCoefficient_pre_bound
    (B := B) (U := U) (b := b) (S := S) (X := X) (modulus := modulus) (q := q)
    (wholeReference := wholeReference) (coverWitness := coverWitness) (hb := hb) (o := o) (bW := bW)
    (d := d) (hR := hR) (x := x) (hM := hM) (selection := selection) (hx := hx)
    (N := N) (τ := τ) (period := period) (F := F)
    hW hF hgrid hOg hperiodCap hpI hp0 hE0 hO hgeom hn hKcov hdim hG hX hMP hmod hperiodM
    hq hN hτ (le_refl _) hperiod
  have hinv := allocatedCanonicalIdealNormalizer_pre_bound B U b S hpc hgc hgeom hRadius hCov
  have hratio := (allocatedAmbientVolume_pre_bound (dim := dim) (τ := τ) B U b S N q
    hV hQ hE hvars hX hN hq hτ hqexp hτexp).2
  have hscales (z : X) : 0 < trimmedSpatialRootScale τ N q z ∧
      0 < trimmedSpatialSlopeScale W τ N q z := trimmedSpatial_scales_pos hW hτ N q z (hN z) (hq z)
  have hvolume : 0 < volume := Finset.prod_pos (fun z _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales z).1 (hscales z).2 (Nat.cast_pos.mpr S.positive) i))
  have hlocal (r : positive) : (integerBoxCubeCount N dim : ℝ) * mass r ≤ Real.exp cost := by
    exact genuineCube_rescale_coefficient_bound (Nat.cast_nonneg _) hvolume (hbase.1 r) hinv hratio
  refine ⟨hlocal, ?_⟩
  apply ((law).mean_mono (g := fun _ => Real.exp cost) ?_).trans_eq ((law).mean_const (Real.exp cost))
  intro r
  split_ifs with hr
  · exact hlocal ⟨r, hr⟩
  · exact (Real.exp_pos _).le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq

theorem genuineCube_rescale_joint_coefficient_bound
    {mass normalizer volume count C A B Z : ℝ}
    (hcount : 0 ≤ count) (hvolume : 0 < volume)
    (hraw : mass ≤ normalizer * Real.exp C / volume)
    (hinv : normalizer ≤ Real.exp A) (hratio : count / volume ≤ Real.exp B)
    (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2) :
    count * mass / Z ≤ Real.exp (C + A + B + 1) := by
  have hraw' := genuineCube_rescale_coefficient_bound hcount hvolume hraw hinv hratio
  calc
    _ = (count * mass) * Z⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp (C + A + B) * 2 :=
      mul_le_mul hraw' hZi (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le
    _ ≤ Real.exp (C + A + B) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (hR : ∀ j, 0 < R j)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ}
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (period : ℕ) [NeZero period]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "tuples" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)
local notation "refined" => residueRefinedPeriod modulus q
local notation "positive" => AllocatedPositiveResidue (dim := dim) B U b S refined
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "law" => FiniteProbabilityWeights.fiberLaw
  (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)) (principalResidueLabel refined)

variable (F : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S) → AllocatedFiniteIdealData (Fin dim) I n)

variable [gridPeriodNeZero : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
  (a : {a // allocatedGridAxis (I := I) U b S.value a}) (ki : ((coverWitness r).expansion a).Term),
  NeZero (((coverWitness r).expansion a).period ki)]

theorem allocatedGenuineCubeCoefficient_coarse_bound
    {δ : ℝ≥0} {ε pI p0 pAccuracy w v E0 D O Og pc gc V Q E Z : ℝ}
    (hF : ∀ y₀ : tuples, (F y₀).Bounds B U b S rowSets x y₀ refined d period
      hb o bW hR δ ε pI (layerKernelIndexBound m M))
    {T C H : gridAxes → ℝ} {L : ℝ≥0}
    (hgrid : ∀ (r : positive) (a : gridAxes), ((coverWitness r).expansion a).Bounds (T a) (C a) (Real.exp O) L (H a))
    (hOg : 0 ≤ Og) (hperiodCap : ∀ a, C a ≤ Real.exp Og)
    (hpI : 0 ≤ pI) (hp0 : 0 ≤ p0) (hpAccuracy : 0 ≤ pAccuracy)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hE0 : 0 ≤ E0) (hO : 0 ≤ O)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hn : ∀ j, (n j : ℝ) ≤ D) (hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ D)
    (hdim : dim ≤ m + 1) (hG : (Fintype.card G : ℝ) ≤ p0) (hX : (Fintype.card X : ℝ) ≤ p0)
    (hMP : (M : ℝ) ≤ Real.exp p0) (hmod : modulus ≤ M ^ (m + 1))
    (hperiodM : period ≤ M ^ (m + 1))
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    (hpc : 0 ≤ pc) (hgc : 0 ≤ gc) (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m pc gc)
    (hCov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp gc)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ V)
    (hqexp : ∀ z, (q z : ℝ) ≤ Real.exp Q) (hτexp : 1 / τ ≤ Real.exp E)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection)) :
    let mesh : ℝ := allocatedProductCoarseMesh m X selection M modulus p0 pAccuracy w v E0
    let volume : ℝ := ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
    let cost : ℝ := coarseSpatialPartitionLog (allocatedProductCoarseInput m dim p0 pAccuracy w v E0) +
      allocatedFullGridCoefficientPreLog m D O +
      allocatedFiniteIdealMaskedLog m D pI ((m * 2 ^ (m + 1) : ℕ) * p0) ((m + 1 : ℕ) * p0) +
      (2 ^ (m + 1) : ℕ) * D * Og + allocatedCanonicalNormalizerLog m D pc gc +
      allocatedAmbientNormalizationLog dim p0 V Q E + 1
    let mass := allocatedRefinedConstructedSpatialCoefficientAt (Kcov := Kcov)
      B U b S X modulus q wholeReference coverWitness d x hM selection hx hW period F mesh volume
    (∀ r, (integerBoxCubeCount N dim : ℝ) * mass r / Z ≤ Real.exp cost) ∧
      (law).mean (fun r => if hr : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
          (Finset.univ.filter (fun y => principalResidueLabel refined y = r))
        then (integerBoxCubeCount N dim : ℝ) * mass ⟨r, hr⟩ / Z else 0) ≤ Real.exp cost := by
  intro mesh volume cost mass
  have hbase := allocatedRefinedConstructedSpatialCoefficient_coarse_bound
    (B := B) (U := U) (b := b) (S := S) (X := X) (modulus := modulus) (q := q)
    (wholeReference := wholeReference) (coverWitness := coverWitness) (hb := hb) (o := o) (bW := bW)
    (d := d) (hR := hR) (x := x) (hM := hM) (selection := selection) (hx := hx)
    (N := N) (τ := τ) (period := period) (F := F)
    hW hF hgrid hOg hperiodCap hpI hp0 hpAccuracy hw hv hE0 hO hgeom hn hKcov hdim hG hX hMP hmod hperiodM
    hq hN hτ (le_refl _) hperiod
  have hinv := allocatedCanonicalIdealNormalizer_pre_bound B U b S hpc hgc hgeom hRadius hCov
  have hratio := (allocatedAmbientVolume_pre_bound (dim := dim) (τ := τ) B U b S N q
    hV hQ hE hvars hX hN hq hτ hqexp hτexp).2
  have hscales (z : X) : 0 < trimmedSpatialRootScale τ N q z ∧
      0 < trimmedSpatialSlopeScale W τ N q z := trimmedSpatial_scales_pos hW hτ N q z (hN z) (hq z)
  have hvolume : 0 < volume := Finset.prod_pos (fun z _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales z).1 (hscales z).2 (Nat.cast_pos.mpr S.positive) i))
  have hlocal (r : positive) : (integerBoxCubeCount N dim : ℝ) * mass r / Z ≤ Real.exp cost := by
    exact genuineCube_rescale_joint_coefficient_bound (Nat.cast_nonneg _) hvolume
      (hbase.1 r) hinv hratio hZ hZi
  refine ⟨hlocal, ?_⟩
  apply ((law).mean_mono (g := fun _ => Real.exp cost) ?_).trans_eq ((law).mean_const (Real.exp cost))
  intro r
  split_ifs with hr
  · exact hlocal ⟨r, hr⟩
  · exact (Real.exp_pos _).le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (hR : ∀ j, 0 < R j)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ}
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (period : ℕ) [NeZero period]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "tuples" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)
local notation "refined" => residueRefinedPeriod modulus q
local notation "positive" => AllocatedPositiveResidue (dim := dim) B U b S refined
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "law" => FiniteProbabilityWeights.fiberLaw
  (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)) (principalResidueLabel refined)

variable (F : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S) → AllocatedFiniteIdealData (Fin dim) I n)

variable [gridPeriodNeZero : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
  (a : {a // allocatedGridAxis (I := I) U b S.value a}) (ki : ((coverWitness r).expansion a).Term),
  NeZero (((coverWitness r).expansion a).period ki)]

variable (base : X → ℤ)

def AllocatedCoarseFamilyResources
    (pI p0 pAccuracy w v E0 D O pc gc Pτ Z : ℝ) : Prop :=
  let meshR := allocatedProductCoarseMesh m X selection M modulus p0 pAccuracy w v E0
  let mesh : ℝ≥0 := ⟨meshR,
    (allocatedProductCoarseMesh_pos m X selection M modulus p0 pAccuracy w v E0).le⟩
  let volume : ℝ := ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
  let cost : ℝ := coarseSpatialPartitionLog (allocatedProductCoarseInput m dim p0 pAccuracy w v E0) +
    allocatedFullGridCoefficientPreLog m D O +
    allocatedFiniteIdealMaskedLog m D pI ((m * 2 ^ (m + 1) : ℕ) * p0) ((m + 1 : ℕ) * p0) +
    (2 ^ (m + 1) : ℕ) * D * O + allocatedCanonicalNormalizerLog m D pc gc +
    allocatedAmbientNormalizationLog dim p0 D p0 Pτ + 1
  let mass := allocatedRefinedConstructedSpatialCoefficientAt (Kcov := Kcov)
    B U b S X modulus q wholeReference coverWitness d x hM selection hx hW period F meshR volume
  (∀ r, (integerBoxCubeCount N dim : ℝ) * mass r / Z ≤ Real.exp cost) ∧
  (law).mean (fun r => if hr : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
      (Finset.univ.filter (fun y => principalResidueLabel refined y = r))
    then (integerBoxCubeCount N dim : ℝ) * mass ⟨r, hr⟩ / Z else 0) ≤ Real.exp cost ∧
  ∀ (r : positive)
    (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
    (spatial : X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
    (kg : ∀ i, ((coverWitness r).expansion i).Term)
    (i : (F (coverWitness r).representative).Term) (s : Finset (Fin dim))
    (gridLabel : ∀ j, ZMod (((coverWitness r).expansion j).period (kg j))),
    (∀ z, ‖allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
      coverWitness x N mesh base r a spatial kg ((F (coverWitness r).representative).factor i s) s gridLabel z‖ ≤ 1) ∧
    LipschitzWith
      ⟨Real.exp (allocatedCoarseContinuousLog m dim D pI p0 pAccuracy w v E0 O Pτ
        (normalizedSiteCutoffBound : ℝ)), Real.exp_nonneg _⟩
      (allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
        coverWitness x N mesh base r a spatial kg ((F (coverWitness r).representative).factor i s) s gridLabel)

theorem allocatedCoarseFamilyResources_of_bounds
    {δ : ℝ≥0} {ε pI p0 pAccuracy w v E0 D O pc gc Pτ Z : ℝ}
    (hF : ∀ y₀ : tuples, (F y₀).Bounds B U b S rowSets x y₀ refined d period
      hb o bW hR δ ε pI (layerKernelIndexBound m M))
    {T H : gridAxes → ℝ}
    (hgrid : ∀ (r : positive) (a : gridAxes), ((coverWitness r).expansion a).Bounds
      (T a) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (H a))
    (hpI : 0 ≤ pI) (hp0 : 0 ≤ p0) (hpAccuracy : 0 ≤ pAccuracy)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hE0 : 0 ≤ E0) (hO : 0 ≤ O)
    (hpc : 0 ≤ pc) (hgc : 0 ≤ gc) (hPτ : 0 ≤ Pτ)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hn : ∀ j, (n j : ℝ) ≤ D) (hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ D)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ D)
    (hdim : dim ≤ m + 1) (hG : (Fintype.card G : ℝ) ≤ p0) (hX : (Fintype.card X : ℝ) ≤ p0)
    (hMP : (M : ℝ) ≤ Real.exp p0) (hmod : modulus ≤ M ^ (m + 1))
    (hperiodM : period ≤ M ^ (m + 1))
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m pc gc)
    (hCov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp gc)
    (hqexp : ∀ z, (q z : ℝ) ≤ Real.exp p0) (hτexp : 1 / τ ≤ Real.exp Pτ)
    (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection)) :
    AllocatedCoarseFamilyResources (Kcov := Kcov) (τ := τ)
      B U b S X modulus q wholeReference coverWitness d x hM selection hx N period F base
      pI p0 pAccuracy w v E0 D O pc gc Pτ Z := by
  unfold AllocatedCoarseFamilyResources
  intro meshR mesh volume cost mass
  have hD : 0 ≤ D := by
    obtain ⟨hD, _⟩ := hgeom
    exact hD
  have hcoeff := allocatedGenuineCubeCoefficient_coarse_bound
    (B := B) (U := U) (b := b) (S := S) (X := X) (modulus := modulus) (q := q)
    (wholeReference := wholeReference) (coverWitness := coverWitness) (hb := hb) (o := o) (bW := bW)
    (d := d) (hR := hR) (x := x) (hM := hM) (selection := selection) (hx := hx)
    (N := N) (τ := τ) (period := period) (F := F)
    hF hgrid hO (fun _ => le_rfl) hpI hp0 hpAccuracy hw hv hE0 hO hgeom hn hKcov hdim hG hX
    hMP hmod hperiodM hq hN hτ hpc hgc hD hp0 hPτ hZ hZi hRadius hCov hvars hqexp hτexp hperiod
  refine ⟨hcoeff.1, hcoeff.2, ?_⟩
  intro r a
  exact allocatedCoarseContinuousSiteFactor_bounds
    (B := B) (U := U) (b := b) (S := S) (X := X) (modulus := modulus) (q := q)
    (wholeReference := wholeReference) (coverWitness := coverWitness) (x := x) (N := N)
    (τ := τ) (base := base) (r := r) (a := a) (hb := hb) (o := o) (bW := bW)
    (d := d) (period := period) (hR := hR) (selection := selection)
    (F := F (coverWitness r).representative)
    (hF _) (hgrid r) hpI hp0 hpAccuracy hw hv hE0 hO hPτ hgeom hG hX hM hMP hmod hq hN hτ hτexp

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

def AllocatedOriginalGenuineResourcesData (Psp E e pNum Pbase Qraw pAccuracy pSampling Dgeom cgeom O pc gc Pτ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite Kgen : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η) : Prop :=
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
    (_hG : (Fintype.card G : ℝ) ≤ Psp) (_hdimP : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hDexp : Dgeom ≤ Real.exp Psp) (_hpAccuracy : 0 ≤ pAccuracy) (_he : 0 ≤ e)
    (_hE : 0 ≤ E) (_hcgeom : 0 ≤ cgeom) (_hO : 0 ≤ O)
    (_hpc : 0 ≤ pc) (_hgc : 0 ≤ gc) (_hPτ : 0 ≤ Pτ)
    (_hδ : 0 < δ) (_hδ1 : δ ≤ 1) (_hδe : (δ : ℝ)⁻¹ ≤ Real.exp e)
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
    (_hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) (fun j => (rowSets j : Type)) Dgeom)
    (_hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Dgeom)
    (_hIgeom : ∀ j, (Fintype.card (I j) : ℝ) ≤ Dgeom)
    (_hngeom : ∀ j, (n j : ℝ) ≤ Dgeom)
    (_hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ Dgeom)
    (_hCgeom : ∀ j, Cinv j ≤ Real.exp cgeom)
    (_hsmall : ∀ j, R j ≤ allocatedProductChartRadius m Dgeom cgeom)
    (_hRadius : ∀ j, R j = allocatedCommonProductRadius m pc gc)
    (_hCovEarly : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp gc)
    (_hσ1 : ∀ j, σ j ≤ 1)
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
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (_hτEarly : 1 / τ ≤ Real.exp Pτ) (_hτ1 : τ ≤ 1 / 2)
    {Psrc Psamp : ℝ} (_hnum : AllocatedSourceNumerics B U b S C V Psrc)
    (_hPsamp : Psp ≤ Psamp) (_hdimPsamp : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Psamp)
    (_hτPsamp : 1 / τ ≤ Real.exp Psamp)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (_hsizeBox : ∀ t, 4 ≤ τ * (N t : ℝ))
    (_hsizeG : ∀ t, Real.exp ((allocatedCutoffSamplingLog m dim Psrc
      (normalizedSiteCutoffBound : ℝ) 0 Psamp + Kgen) ^ Kgen) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (_hRankG : Real.exp ((allocatedCutoffSamplingLog m dim Psrc
      (normalizedSiteCutoffBound : ℝ) 0 Psamp + Kgen) ^ Kgen) ≤ rank)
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
    (|Z - 1| ≤ Real.exp (-Qraw) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2) ∧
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
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value)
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
      kernelLaw.goodPartBaseMean bases Good (fun x hx base => genuine ⟨x, hx⟩ base)‖ ≤ 2 * Real.exp (-E) + η

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem allocatedCanonicalTrim_bounds {P : ℝ} (hP : 1 ≤ P) :
    0 < Real.exp (-P) ∧ Real.exp (-P) ≤ 1 / 2 ∧ 1 / Real.exp (-P) = Real.exp P := by
  have htwo : (2 : ℝ) ≤ Real.exp P := by linarith [Real.add_one_le_exp P]
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · simpa only [Real.exp_neg, one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) htwo)
  · rw [Real.exp_neg, one_div, inv_inv]

theorem allocatedCanonicalSampling_bounds (dim : ℕ) (X : Type*) [Fintype X]
    {P : ℝ} (hP : 0 ≤ P) (hX : (Fintype.card X : ℝ) ≤ P) :
    let Psamp : ℝ := (dim + 2 : ℕ) * P
    P ≤ Psamp ∧ (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Psamp ∧
      1 / Real.exp (-P) ≤ Real.exp Psamp := by
  intro Psamp
  have hd : (0 : ℝ) ≤ dim := Nat.cast_nonneg _
  have hPP : P ≤ Psamp := by dsimp [Psamp]; push_cast; nlinarith
  refine ⟨hPP, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    dsimp [Psamp]
    push_cast
    nlinarith
  · rw [Real.exp_neg, one_div, inv_inv]
    exact Real.exp_le_exp.mpr hPP

def allocatedCanonicalCubeThreshold (P original genuine : ℝ) : ℝ :=
  max original (max genuine (P + 4))

theorem allocatedCanonicalCubeThreshold_bounds (P original genuine : ℝ) {N : ℝ}
    (hN : Real.exp (allocatedCanonicalCubeThreshold P original genuine) ≤ N) :
    Real.exp original ≤ N ∧ Real.exp genuine ≤ N ∧ 4 ≤ Real.exp (-P) * N := by
  have ho : original ≤ allocatedCanonicalCubeThreshold P original genuine := le_max_left _ _
  have hg : genuine ≤ allocatedCanonicalCubeThreshold P original genuine :=
    (le_max_left _ _).trans (le_max_right _ _)
  have htrim : P + 4 ≤ allocatedCanonicalCubeThreshold P original genuine :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(Real.exp_le_exp.mpr ho).trans hN, (Real.exp_le_exp.mpr hg).trans hN, ?_⟩
  calc
    (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    _ = Real.exp (-P) * Real.exp (P + 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-P) * N := mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr htrim).trans hN) (Real.exp_pos _).le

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

theorem allocatedOriginalGenuineResourcesData_of_coarse
    {Psp E e pNum Pbase Qraw pAccuracy pSampling Dgeom cgeom O pc gc Pτ : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} {A Kraw Ksite Kgen : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {Nt Hs : (q : AllocatedRefinedPeriodIndex m Psp) →
      {a // allocatedGridAxis (I := I) U b S.value a} → ℝ}
    (hgrid : ∀ q r a, ((witnesses q r).expansion a).Bounds
      (Nt q a) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (Hs q a))
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η)
    (hcoarse : AllocatedProductCoarseBoxAffineData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling hP δ A Kraw Ksite witnesses
      M Dwin hM hDwin η hη) :
    AllocatedOriginalGenuineResourcesData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw pAccuracy pSampling Dgeom cgeom O pc gc Pτ hP δ
      A Kraw Ksite Kgen witnesses M Dwin hM hDwin η hη := by
  unfold AllocatedOriginalGenuineResourcesData
  refine ⟨fun q r a k => (hgrid q r a).period_pos k, ?_⟩
  intro w v Pfinal Mk hMk selection hqDim hcard _ hMkPsp hlarge hG hdimP hDexp
    hpAccuracy he hE hcgeom hO hpc hgc hPτ hδ hδ1 hδe hKgen hSampling Kernel Good GoodKernel
  obtain ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, hcoarse⟩ :=
    hcoarse selection hqDim hcard hMkPsp hlarge
  let _ : ∀ x, NeZero (d x) := fun x => ⟨(hd x).ne'⟩
  let _ : ∀ x, NeZero (modulus x) := fun x => ⟨(hmodulus x).ne'⟩
  refine ⟨d, hd, hdb, modulus, hmodulus, hmodulusSize, hspatial, hcoefficient, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hgeom hvars hIgeom hngeom hKcov hCgeom hsmall hRadius hCovEarly hσ1
    μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index _
    W hW indices ξ hξ mesh τ hτ hτP hτEarly hτ1 Psrc Psamp hnum hPsamp hdimPsamp hτPsamp
    N hN hsizeN hsizeBox hsizeG poly hpoly hmem rank hrank hRank hRankG cells hcells
    bases hbases hbaseBox V₀ Z law wholeReference idealLog
  have hphysical (j : Fin m) : R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j :=
    (hsmall j).trans (allocatedProductChartRadius_le_charts B rowSets hgeom hcgeom
      hIgeom hngeom Cinv hCinv hCgeom j).2.1
  have hproduct (j : Fin m) : R j ≤ allocatedProductGridRadius (G := G) B rowSets Cinv j :=
    (hsmall j).trans (allocatedProductChartRadius_le_charts B rowSets hgeom hcgeom
      hIgeom hngeom Cinv hCinv hCgeom j).1
  obtain ⟨hmass, hZ, _⟩ := hcoarse block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
    Cinv hCinv hchart hphysical hσ1 hproduct μ ν μsmall hXPsp q hq hqPsp hτ hτP hτ1
    N hN hsizeN hsizeBox poly hpoly hmem hrank hRank cells hcells
    (fun _ _ => 0) (by intros; simp) bases hbases hbaseBox
  have hw : 0 ≤ w := allocatedSiteKernelMaskLog_nonneg m hP
  have hv : 0 ≤ v := allocatedIdealProfileLog_nonneg m hpAccuracy he
  have hPsamp0 : 0 ≤ Psamp := hP.trans hPsamp
  have hone : (1 : ℝ) ≤ Real.exp Psamp := Real.one_le_exp_iff.mpr hPsamp0
  have hstride (z : X) : (q z : ℝ) ≤ Real.exp Psamp :=
    (hqPsp z).trans (Real.exp_le_exp.mpr hPsamp)
  have hfamily (x : GoodKernel) (base : X → ℤ) :=
    exists_allocated_coarse_genuine_source_comparison
      (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (hσ1 := hσ1) (S := S)
      (X := X) (modulus := modulus x) (q := q) (wholeReference := wholeReference x)
      (coverWitness := witnesses (index x)) (hb := hb) (o := o) (bW := bW) (d := d x)
      (δ := δ) (x := x.val) (hM := hMk) (selection := selection) (hx := x.property)
      (pAccuracy := pAccuracy) (w := w) (v := v) (Ecoarse := E + 2)
      (N := N) (base := base) (cells := cells) (p := poly) (hm := hmem)
      (C := Cinv) (hC := hCinv) (hchart := hchart) (hgeom := hgeom) (hcgeom := hcgeom)
      (hIgeom := hIgeom) (hngeom := hngeom) (hCgeom := hCgeom) (hsmall := hsmall)
      (D := C) (hD := hC) (Vcov := V) (hnum := hnum) (hVcov := fun j => (hV j).2)
      (Psp := Psp) (O := O) (E := E) (Z := Z) (P := Psamp) (Elog := 0)
      (εs := 1) (η := 1) (S₀ := Real.exp Psamp)
      hpAccuracy hw hv (by linarith) hG (hmodulusSize x)
      hP hDexp hdimP hXPsp hvars hKcov hO hE hMkPsp hZ.2.2.1 hZ.2.2.2
      (hgrid (index x)) hKgen hSampling hPsamp0 (hXPsp.trans hPsamp) hdimPsamp μsmall ν
      (Real.exp_pos _).le le_rfl (by norm_num) hτPsamp (by simpa using hone) hstride
      hsizeG hrank hRankG (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
      hq hτ (hspatial x (fun g => (0 : ℤ) + (x.val g none : ℤ))) hpoly hqDim hδ hδ1 hξ he hδe hmass
  choose t ht F hF happrox using hfamily
  have hDgeom : 0 ≤ Dgeom := by
    obtain ⟨hD, _⟩ := hgeom
    exact hD
  have hlog : 0 ≤ idealLog := allocatedGenuineComparisonErrorLog_nonneg m hP hDgeom hcgeom
    (coarseSpatialLogs_nonneg (allocatedProductCoarseInput_nonneg m dim hP hpAccuracy hw hv
      (by linarith : 0 ≤ E + 2))).2 hO hE
  have hpI := (allocatedFiniteIdealInputLog_bounds m hDgeom he hlog).1
  refine ⟨hmass, hZ, t, ht, F, hF, ?_, ?_⟩
  · intro x base gridPeriod
    exact allocatedCoarseFamilyResources_of_bounds
      (B := B) (U := U) (b := b) (S := S) (X := X) (modulus := modulus x) (q := q)
      (wholeReference := wholeReference x) (coverWitness := witnesses (index x))
      (hb := hb) (o := o) (bW := bW) (d := d x) (hR := hR) (x := x.val)
      (hM := hMk) (selection := selection) (hx := x.property) (N := N) (τ := τ)
      (period := kernelPeriodCandidate (m + 1) (t x base)) (F := F x base) (base := base)
      (hF x base) (hgrid (index x)) hpI hP hpAccuracy hw hv (by linarith) hO hpc hgc hPτ
      (by convert hgeom using 1)
      hngeom hKcov hvars hqDim hG hXPsp hMkPsp (hmodulusSize x) (ht x base)
      hq hN hτ hRadius hCovEarly hqPsp hτEarly hZ.2.2.1 hZ.2.2.2
      (hspatial x (fun g => (0 : ℤ) + (x.val g none : ℤ)))
  · intro test htest genuine window hwindow hDwindow shift moduli residues hmoduli hmoduliM kernelLaw
    obtain ⟨hmass', _, hsource⟩ := hcoarse block hb o bW C V hC hV hCp hVp hCpAccuracy hVpAccuracy
      Cinv hCinv hchart hphysical hσ1 hproduct μ ν μsmall hXPsp q hq hqPsp hτ hτP hτ1
      N hN hsizeN hsizeBox poly hpoly hmem hrank hRank cells hcells test htest bases hbases hbaseBox
    have hsourceLaw := hsource window hwindow hDwindow shift moduli residues hmoduli hmoduliM
    let cover : GoodKernel → (X → ℤ) → ℂ := fun x base =>
      (law.fiberLaw (principalResidueLabel (refined x))).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
            allocatedRecenteredResidueWeight (τ := τ) B U b S X (modulus x) q (wholeReference x)
              x.val hMk selection x.property N hW (mesh x) base cells
              (physicalCubeSiteTest (fun site => integerBoxTestExtension N (test site))) r a z *
            allocatedProductFullGridResidueProfile B U b hR hσ S (refined x) x.val hb o bW (d x)
              (witnesses (index x)) δ r (physicalCubeRowSample (O := fun j => (rowSets j : Type))
                U (d x) fullRows poly hmem
                (allocatedWholeResidueReconstruction B U b S X (modulus x) q (wholeReference x)
                  x.val base r a.val z))) / (Z : ℂ)
    have hpoint (x : Kernel) (hx : Good x) (base : X → ℤ) (_hb : base ∈ bases) :
        ‖cover ⟨x, hx⟩ base - genuine ⟨x, hx⟩ base‖ ≤ Real.exp (-E) :=
      happrox ⟨x, hx⟩ base test htest
    have htransfer := kernelLaw.complexMean_goodPart_base_transfer bases hbases Good
      (fun x base => allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ
        base cells hmass (physicalCubeSiteTest test) Z poly hmem)
      (fun x hx base => cover ⟨x, hx⟩ base) (fun x hx base => genuine ⟨x, hx⟩ base)
      (Real.exp_pos (-E)).le hsourceLaw hpoint
    exact htransfer.trans_eq (by ring)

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p cEarly cLate P e E : ℝ}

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

theorem exists_original_common_genuine_resource_source
    (hp : 0 ≤ p) (hcEarly : 0 ≤ cEarly) (hcLate : 0 ≤ cLate) (hEarlyLate : cEarly ≤ cLate)
    (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1) (hmP : ((m + 2 : ℕ) : ℝ) ≤ P) (hpP : p ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ 2 * p)
    (hR1 : ∀ j, R j ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp cEarly) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp cLate)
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
      ∀ (Dgeom cgeom pc gc Pτ : ℝ) (Kgen : ℕ) (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin) (η : ℝ) (hη : 0 < η),
        AllocatedOriginalGenuineResourcesData.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S P E e pNum Pbase
          (allocatedSourceSamplingBudget m dim A Pbase (E + 2) lateLog rawFourier)
          pAccuracy pSampling Dgeom cgeom resourceLog pc gc Pτ hP δ A
          (max T (max Kproj Kideal)) (max Ksite Knorm) Kgen witnesses
          M Dwin hM hDwin η hη := by
  obtain ⟨witnesses, hBounds, hWitnesses, hData⟩ :=
    exists_original_common_coarse_box_source B U b hR hσ hp hcEarly hcLate hEarlyLate hP he hE
      hdimSmall hmP hpP hvars hI hn hJ hR1 hσ1 hRi hσi hBlocks hδ hδ1 hδe
      hT hKsite hKnorm hnorm hSampling hraw
  refine ⟨witnesses, hBounds, hWitnesses, ?_⟩
  intro Dgeom cgeom pc gc Pτ Kgen M Dwin hM hDwin η hη
  exact allocatedOriginalGenuineResourcesData_of_coarse B U b hR hσ S hP witnesses hBounds
    M Dwin hM hDwin η hη (hData M Dwin hM hDwin η hη)

end Erdos3.VectorPolynomial

end

end OAI
end

