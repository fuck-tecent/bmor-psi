import Conjectures.Erdos.ProgressionsPort.G0151
import Conjectures.Erdos.ProgressionsPort.G0152

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductSourceCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uE uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (q : ℕ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type uE} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (δ : ℝ≥0)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "labelType" => PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d radius
  (allocatedProductIdealSiteRadius_pos B rowSets)
local notation "ideal" => allocatedPhysicalLongIdeal B U b hR S rowSets δ
variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
  (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) C j)
variable (hδ : 0 < δ) (hδ1 : δ ≤ 1)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
include hσ1 hC hchart hsmall hδ hδ1 in
theorem allocatedProductSource_fixed
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
    (y : EuclideanJetLayers U rowTypes) :
    cutoff y * (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q ideal y : ℂ) =
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q ideal y : ℂ) := by
  exact allocatedProductSiteCutoff_fixes_source B U b S rowSets o hb bW d radius
    (allocatedProductIdealSiteRadius_pos B rowSets) hR hσ
    (allocatedIdealCoverSupport (G := G) B rowSets)
    (allocatedIdealCoverSupport_nonneg B rowSets) (allocatedIdealCoverSupport_inactive B rowSets)
    (allocatedProductIdealSiteRadius_dominates B rowSets) C hC hchart
    (allocatedProductGridRadius_source_budget B rowSets C hC (fun j => (hR j).le) hsmall)
    hσ1 x y₀ q ideal (allocatedPhysicalLongIdeal_cover_support B U b hR S rowSets δ hδ hδ1) y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type*}
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedRecenteredResidueWeight_test_mul
    (mask : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    (r : labels) (a : cells) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x
        hM selection hx N hW mesh base cells (fun u => test u * mask u) r a v =
      allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x
        hM selection hx N hW mesh base cells test r a v *
        mask (allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r a.val v) := by
  dsimp only [allocatedRecenteredResidueWeight]
  exact (mul_assoc _ _ _).symm

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedRecenteredProfileTerm_test_mask
    (mask : EuclideanJetLayers U O → ℂ)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    (hfix : ∀ y z, mask z * profile y z = profile y z) (y : fullTuple) :
    allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ) B U b S X modulus q wholeReference x
        hM selection hx N hW mesh base cells point (fun u => test u * mask (point u)) profile y =
      allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ) B U b S X modulus q wholeReference x
        hM selection hx N hW mesh base cells point test profile y := by
  dsimp only [allocatedRecenteredProfileTerm]
  simp only [mul_assoc, hfix]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_recentered_primitive_comparison
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (δideal : ℝ≥0) (_hδideal : 0 < δideal) (_hδideal1 : δideal ≤ 1)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |(allocatedPhysicalLongIdeal B U b hR S rowSets δideal) v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W),
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (M : ℕ) (hM : 0 < M) (selection : Fin dim ↪ G)
      (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
      (mesh : ℝ), 0 < mesh →
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ‖(law.complexMean (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
        B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      (cap * factor * Real.exp (-E)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall
    CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial test htest Z hZ
    profile reconstruct weight cap factor
  let ideal := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
  let radius := allocatedProductIdealSiteRadius (G := G) B rowSets
  let cutoff := allocatedProductSiteCutoff B U b S rowSets o hb bW d radius
    (allocatedProductIdealSiteRadius_pos B rowSets)
  let maskedTest := fun u => test u * cutoff (point u)
  have hmaskedTest (u) : ‖maskedTest u‖ ≤ 1 := by
    dsimp only [maskedTest]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (htest u)).trans
      (allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d radius
        (allocatedProductIdealSiteRadius_pos B rowSets) (point u))
  have hfix (y) (z) : cutoff z * profile y z = profile y z :=
    allocatedProductSource_fixed B U b hR hσ S modulus x hb o bW d δideal
      hσ1 Cinv hCinv hchartinv hsmall hδideal hδideal1 y z
  have hsource (y) :
      allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ) B U b S X modulus stride reference x
        hM selection hx N hW mesh base cells point maskedTest profile y =
      allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ) B U b S X modulus stride reference x
        hM selection hx N hW mesh base cells point test profile y :=
    allocatedRecenteredProfileTerm_test_mask B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells point test cutoff profile hfix y
  have hprevious := allocated_full_grid_recentered_primitive_comparison
    B U b hR hσ S stride hs modulus δ witnesses hWitness
    hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ ideal CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial maskedTest hmaskedTest Z hZ
  dsimp only at hbound
  have hsourceMean := congrArg law.complexMean (funext hsource)
  rw [hsourceMean] at hbound
  simpa only [maskedTest, allocatedRecenteredResidueWeight_test_mul, target, weight,
    allocatedProductFullGridResidueProfile, ideal, cutoff, radius, law, V₀, H, point,
    reconstruct, reference, cap, factor, mul_assoc] using hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_recentered_separated_comparison
    {pAccuracy pSampling w v E : ℝ} (hpAccuracy : 0 ≤ pAccuracy)
    (hAccuracySampling : pAccuracy ≤ pSampling) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pAccuracy)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pAccuracy) (hn₁ : ∀ j, (n j : ℝ) ≤ pAccuracy)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pAccuracy)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp pAccuracy)
    (hS₁ : (S.value : ℝ) ≤ Real.exp pSampling)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m pAccuracy w v E) (hEbudget : E + 4 ≤ pAccuracy) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (δideal : ℝ≥0) (_hδideal : 0 < δideal) (_hδideal1 : δideal ≤ 1)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |(allocatedPhysicalLongIdeal B U b hR S rowSets δideal) v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp pAccuracy) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp pAccuracy)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m pSampling w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W),
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (M : ℕ) (hM : 0 < M) (selection : Fin dim ↪ G)
      (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
      (mesh : ℝ), 0 < mesh →
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ‖(law.complexMean (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
        B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      (cap * factor * Real.exp (-E)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall
    CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial test htest Z hZ
    profile reconstruct weight cap factor
  let ideal := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
  let radius := allocatedProductIdealSiteRadius (G := G) B rowSets
  let cutoff := allocatedProductSiteCutoff B U b S rowSets o hb bW d radius
    (allocatedProductIdealSiteRadius_pos B rowSets)
  let maskedTest := fun u => test u * cutoff (point u)
  have hmaskedTest (u) : ‖maskedTest u‖ ≤ 1 := by
    dsimp only [maskedTest]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (htest u)).trans
      (allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d radius
        (allocatedProductIdealSiteRadius_pos B rowSets) (point u))
  have hfix (y) (z) : cutoff z * profile y z = profile y z :=
    allocatedProductSource_fixed B U b hR hσ S modulus x hb o bW d δideal
      hσ1 Cinv hCinv hchartinv hsmall hδideal hδideal1 y z
  have hsource (y) :
      allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ) B U b S X modulus stride reference x
        hM selection hx N hW mesh base cells point maskedTest profile y =
      allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ) B U b S X modulus stride reference x
        hM selection hx N hW mesh base cells point test profile y :=
    allocatedRecenteredProfileTerm_test_mask B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells point test cutoff profile hfix y
  have hprevious := allocated_full_grid_recentered_separated_comparison
    B U b hR hσ S stride hs modulus δ witnesses hWitness
    hpAccuracy hAccuracySampling hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ ideal CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial maskedTest hmaskedTest Z hZ
  dsimp only at hbound
  have hsourceMean := congrArg law.complexMean (funext hsource)
  rw [hsourceMean] at hbound
  simpa only [maskedTest, allocatedRecenteredResidueWeight_test_mul, target, weight,
    allocatedProductFullGridResidueProfile, ideal, cutoff, radius, law, V₀, H, point,
    reconstruct, reference, cap, factor, mul_assoc] using hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_original_primitive_comparison
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (δideal : ℝ≥0) (_hδideal : 0 < δideal) (_hδideal1 : δideal ≤ 1)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |(allocatedPhysicalLongIdeal B U b hR S rowSets δideal) v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W),
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (M : ℕ) (hM : 0 < M) (selection : Fin dim ↪ G)
      (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
      (mesh : ℝ), 0 < mesh →
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (Qratio : ℝ≥0), 1 ≤ Qratio → (1 + W) / (S.value : ℝ) ≤ Qratio →
    ∀ (εshift : ℝ), 0 ≤ εshift → (3 + 2 * mesh) + 2 * εshift ≤ 4 →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ εshift * H t) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    let mass := law.mean (allocatedRecenteredProfileMass (W := W) (τ := ρ) (ξ := ξ)
      B U b S X modulus stride reference x N base cells point profile)
    let shiftError := Fintype.card X *
      ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
        (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Qratio) * (8 * mesh + εshift)) *
      (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X
    ‖(law.complexMean (allocatedResidueWeightedProfileTerm (τ := ρ) (ξ := ξ)
        B U b S x X hM selection hx modulus stride longReference N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      (shiftError * mass + cap * factor * Real.exp (-E)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial
    Qratio hQratio hratio εshift hεshift hmargin hshiftSize longReference href test htest Z hZ
    profile reconstruct weight cap factor mass shiftError
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hshift := allocatedResidueWeightedReference_recenter_supported (ξ := ξ) B U b S X modulus stride
    longReference x hM selection hx N hW mesh base cells point test
    hs hN hρ href Qratio hQratio hratio hroot hspatial hmesh hεshift hmargin hshiftSize htest profile Z hZ
  have hprevious := allocated_product_recentered_primitive_comparison B U b hR hσ S stride hs modulus δ witnesses
    hWitness hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcover := @hprevious x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial test htest Z hZ
  dsimp only at hcover
  rw [sub_div] at hcover ⊢
  calc
    _ ≤ ‖law.complexMean (allocatedResidueWeightedProfileTerm (τ := ρ) (ξ := ξ)
          B U b S x X hM selection hx modulus stride longReference N hW mesh base cells point test profile) / (Z : ℂ) -
        law.complexMean (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
          B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)‖ +
        ‖law.complexMean (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
          B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ) -
        (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
          ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
            ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ shiftError * mass / Z + (cap * factor * Real.exp (-E)) / Z := add_le_add hshift hcover
    _ = _ := (add_div _ _ _).symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_original_bounded_comparison
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (δideal : ℝ≥0) (_hδideal : 0 < δideal) (_hδideal1 : δideal ≤ 1)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |(allocatedPhysicalLongIdeal B U b hR S rowSets δideal) v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W),
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (M : ℕ) (hM : 0 < M) (selection : Fin dim ↪ G)
      (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
      (mesh : ℝ), 0 < mesh →
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (Qratio : ℝ≥0), 1 ≤ Qratio → (1 + W) / (S.value : ℝ) ≤ Qratio →
    ∀ (εshift : ℝ), 0 ≤ εshift → (3 + 2 * mesh) + 2 * εshift ≤ 4 →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ εshift * H t) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    let shiftError := Fintype.card X *
      ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
        (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Qratio) * (8 * mesh + εshift)) *
      (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X
    ‖(law.complexMean (allocatedResidueWeightedProfileTerm (τ := ρ) (ξ := ξ)
        B U b S x X hM selection hx modulus stride longReference N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      (shiftError * (factor * Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1)) + cap * factor * Real.exp (-E)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial
    Qratio hQratio hratio εshift hεshift hmargin hshiftSize longReference href test htest Z hZ
    profile reconstruct weight cap factor shiftError
  have hprevious := allocated_product_original_primitive_comparison B U b hR hσ S stride hs modulus δ witnesses
    hWitness hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcomparison := @hprevious x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial
    Qratio hQratio hratio εshift hεshift hmargin hshiftSize longReference href test htest Z hZ
  have hdiv : modulus ∣ refined := ⟨∏ t, stride t, rfl⟩
  have hperiodRef (j : Fin m) : integerScalarLattice (rowTypes j) (refined : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range :=
    (integerScalarLattice_nat_refinement (rowTypes j) hdiv).trans (hperiod j)
  have hmaskCoarse (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S)) (j : Fin m) (z : rowTypes j → ℤ) :
      0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x (rows) j modulus
        (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
          (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y) (rows) j
          (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y)) modulus) z ∧
      allocatedIntegerKernelMask (O := rowTypes) B U b S x (rows) j modulus
        (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
          (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y) (rows) j
          (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y)) modulus) z ≤ CM := by
    have heq := coefficientResidueMultiplier_eq_of_periods (scalarKernelIntegerJet x (j.val + 1) (rows j))
      (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
        (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y) (rows) j
        (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y))
      modulus refined _ _ (hperiod j) (hperiodRef j) rfl rfl z
    simpa only [allocatedIntegerKernelMask, heq] using hmask y j z
  have hcoarse : modulus ≤ M₀ ^ (m + 1) :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne refined)) hdiv).trans hqM
  have hmassPrevious := allocatedWholeProfile_recentered_primitive_mass B U b hR hσ S modulus
    hp₁ hw hv (by linarith) hdimSmall hvars hI hn₁ hJ M₀ hcoarse hM₀ hS₁ (K := K) hSampling
  have hmass := @hmassPrevious x hb o Q _ bW d _ _ (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) CM Cf hCM hfb hCMexp hCfexp
    hmaskCoarse hperiod C V hC hV hCexp hVexp X _ _ P₀ hP₀ hn hdim hbudget
    _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ hS hSP hρ hρP hstride N hsize₁ hrank hR₁
    W hW ξ hξ reference base cells hZ₀ hrows hscale
  have hshift0 : 0 ≤ shiftError := by
    have hκ : 0 ≤ 1 / (M : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg M)
    have hLip := anisotropicSpatialDensityLip_nonneg selection hκ
    have hCap := anisotropicSpatialDensityCap_nonneg selection hκ
    positivity
  exact hcomparison.trans (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hmass hshift0) le_rfl) hZ.le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_original_exponential_comparison_mesh
    {p₁ w v E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp E))
    (hEbudget : allocatedOriginalCoverAccuracy Psp E + 4 ≤ p₁) :
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v E
  ∀ (mesh : ℝ), 0 < mesh → mesh ≤ shiftSize →
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (δideal : ℝ≥0) (_hδideal : 0 < δideal) (_hδideal1 : δideal ≤ 1)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |(allocatedPhysicalLongIdeal B U b hR S rowSets δideal) v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v E ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    ‖(law.complexMean (allocatedResidueWeightedProfileTerm (τ := ρ) (ξ := ξ)
        B U b S x X hM selection hx modulus stride longReference N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      Real.exp (-E) := by
  intro shiftSize mesh hmeshPos hmeshLe K hK hSampling x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW D hD hWD H point law target reference
    base cells ξ hξ V₀ hZ₀ M hM hMP selection hx hroot hspatial
    longReference href test htest Z hZ hZi profile reconstruct weight
  have hmesh := allocatedOriginalCoverMesh_spec m hPsp hp₁ hw hv hE
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hH (t : X) : 0 < H t :=
    (trimmedSpatial_scales_pos hW hρ N stride t (hN t) (hs t)).1
  have hgeom := allocatedOriginalCover_geometry m (Fintype.card (LayerSamplerVariables G I n B))
    N stride hPsp hp₁ hw hv hE hgeometry hK hvars (Nat.cast_nonneg S.value) hS₁
    hρ hρP hs (fun t => (hstride t).trans hSP) hsize₁
  have hentry : allocatedPhysicalEntryBudget B U b S (fun _ => 0) =
      1 + ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 1) * S.value := by
    simp only [allocatedPhysicalEntryBudget, allocatedPhysicalRootBudget, Int.cast_zero,
      abs_zero, Finset.sum_const_zero, zero_add]
    ring
  have hshiftSize (t : X) : Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ shiftSize * H t := by
    simpa only [hentry, Fintype.card_option, Nat.cast_add, Nat.cast_one] using (hgeom t).1
  have hscale (t : X) : 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t := (hgeom t).2
  have hmesh1 : shiftSize ≤ 1 := by linarith [hmesh.2.1]
  have hrows (t : X) : Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t := by
    have hsmall := mul_le_mul_of_nonneg_right hmesh1 (hH t).le
    nlinarith [hshiftSize t, hH t]
  have hnum := allocatedOriginalCover_error_bound_mesh m dim selection
    hPsp hp₁ hw hv hE hM hMP hperiodSp hdimSp hGsp hXsp
    (by exact_mod_cast S.positive) hW hD hWD hZ hZi mesh hmeshPos hmeshLe
  have hEcover : 0 ≤ allocatedOriginalCoverAccuracy Psp E := by
    have := coefficientErrorSpatialLog_nonneg hPsp
    unfold allocatedOriginalCoverAccuracy
    positivity
  have hprevious := allocated_product_original_bounded_comparison B U b hR hσ S stride hs modulus δ witnesses
    hWitness hp₁ hw hv hEcover hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcomparison := @hprevious x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmeshPos hroot hspatial
    (Real.toNNReal (1 + D)) hnum.1 hnum.2.1 shiftSize hmesh.1.le
    (show (3 + 2 * mesh) + 2 * shiftSize ≤ 4 by linarith [hmesh.2.1]) hshiftSize
    longReference href test htest Z hZ
  exact hcomparison.trans hnum.2.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_ideal_exponential_comparison
    {p₁ w v e E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp E))
    (hEbudget : allocatedOriginalCoverAccuracy Psp E + 4 ≤ p₁)
    (hmaskLog : allocatedSiteKernelMaskLog m Psp ≤ w)
    (hidealLog : allocatedIdealProfileLog m p₁ e ≤ v) :
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v E
  ∀ (mesh : ℝ), 0 < mesh → mesh ≤ shiftSize →
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) →
    ∀ (δideal : ℝ≥0), 0 < δideal → δideal ≤ 1 → (δideal : ℝ)⁻¹ ≤ Real.exp e →
    (∀ j, (R j)⁻¹ ≤ Real.exp p₁) →
    let _f := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v E ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    ‖allocatedWholeIdealReference (τ := ρ) (ξ := ξ)
        B U b hR hσ S x
        (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
        X hM selection hx modulus stride longReference hb o bW d
        N hW mesh base cells (physicalCubeEuclideanSample U d p hmp) test Z δideal -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)‖ ≤
      Real.exp (-E) := by
  intro shiftSize mesh hmeshPos hmeshLe K hK hSampling δideal hδideal hδideal1 hδe hRi f
    x hb o Q _ bW d _ _ hσ1 Cinv hCinv hchartinv hsmall hperiod C V hC hV hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry
    _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ hS hSP hρ hρP hstride N hsize₁ hrank hR₁
    W hW D hD hWD H point law target reference base cells ξ hξ V₀ hZ₀ M hM hMP selection hx
    hroot hspatial longReference href test htest Z hZ hZi reconstruct weight
  let CM : ℝ≥0 := ⟨Real.exp (allocatedSiteKernelMaskLog m Psp), (Real.exp_pos _).le⟩
  let Cf : ℝ≥0 := ⟨Real.exp (allocatedIdealProfileLog m p₁ e), (Real.exp_pos _).le⟩
  have hCM : 1 ≤ (CM : ℝ) := Real.one_le_exp_iff.mpr (allocatedSiteKernelMaskLog_nonneg m hPsp)
  have hfb := allocatedPhysicalLongIdeal_primitive_bound B U b hR S rowSets hp₁ he
    (by simpa only [Fintype.card_fin] using hdimSmall) hvars hI hn₁ hRi δideal hδideal hδe
  have hrows (j : Fin m) (r : rowSets j) : r.val.card ≤ j.val + 1 :=
    (mem_boundedBooleanJetRows (j.val + 1) r.val).mp r.property
  have hqdim : Fintype.card (Fin dim) ≤ m + 1 := by simpa only [Fintype.card_fin] using hdimSmall
  have hprevious := allocated_product_original_exponential_comparison_mesh B U b hR hσ S stride hs modulus δ
    witnesses hWitness hp₁ hw hv hE hPsp hdimSp hGsp hXsp hperiodSp hdimSmall
    hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget mesh hmeshPos hmeshLe hK hSampling
  have hcomparison := @hprevious x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall CM Cf hCM hfb
    (Real.exp_le_exp.mpr hmaskLog) (Real.exp_le_exp.mpr hidealLog)
    (fun y j z => ⟨(allocatedIntegerKernelMask_bound B U b S x rows hM selection hx hqdim
      (fun _ => Subtype.val_injective) hrows j _ _ z).1,
      allocatedIntegerKernelMask_le_exp B U b S x rows hM selection hx hqdim
        (fun _ => Subtype.val_injective) hrows hMP j _ _ z⟩)
    hperiod C V hC hV hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry _ _ _ μ _ _ ν _ _
    p hp hmp R₁ S₀ ρ hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW D hD hWD
    base cells ξ hξ hZ₀ M hM hMP selection hx hroot hspatial longReference href test htest Z hZ hZi
  rw [allocatedWholeIdealReference_full_rows B U b hR hσ S x X hM selection hx modulus stride
    longReference hb o bW d N hW mesh base cells test Z p hmp δideal]
  simpa only [allocatedWholeIdealReference, sub_div, f, allocatedPhysicalLongIdeal,
    law, V₀, H, weight, target, point, reconstruct, reference] using hcomparison

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_source_exponential_comparison
    {p₁ w v e E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp (E + 1)))
    (hEbudget : allocatedOriginalCoverAccuracy Psp (E + 1) + 4 ≤ p₁)
    (hmaskLog : allocatedSiteKernelMaskLog m Psp ≤ w)
    (hidealLog : allocatedIdealProfileLog m p₁ e ≤ v) :
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v (E + 1)
  ∀ (sourceMesh : ℝ), 0 < sourceMesh →
  let mesh := min sourceMesh shiftSize
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) →
    ∀ (δideal : ℝ≥0), 0 < δideal → δideal ≤ 1 → (δideal : ℝ)⁻¹ ≤ Real.exp e →
    (∀ j, (R j)⁻¹ ≤ Real.exp p₁) →
    let _f := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v (E + 1) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ) (hξ : 0 < ξ),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    ∀ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z),
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let hN : ∀ t, 0 < N t := fun t => Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize t))
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      allocatedWholeIdealReference (τ := ρ) (ξ := ξ)
        B U b hR hσ S x
        (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
        X hM selection hx modulus stride longReference hb o bW d
        N hW mesh base cells (physicalCubeEuclideanSample U d p hmp) test Z δideal‖ ≤ Real.exp (-(E + 1)) →
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)‖ ≤
      Real.exp (-E) := by
  intro shiftSize sourceMesh hsourceMesh mesh K hK hSampling δideal hδideal hδideal1 hδe hRi f
    x hb o Q _ bW d _ _ hσ1 Cinv hCinv hchartinv hsmall hperiod C V hC hV hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry
    _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ hS hSP hρ hρP hstride N hsize hrank hR₁
    W hW D hD hWD H point law target reference base cells ξ hξ V₀ hmass M hM hMP selection hx
    hroot hspatial longReference href test htest Z hZ hZi reconstruct weight hN hsource
  have hshift := (allocatedOriginalCoverMesh_spec m hPsp hp₁ hw hv (by linarith : 0 ≤ E + 1)).1
  have hmesh : 0 < mesh := lt_min hsourceMesh hshift
  have hmeshLe : mesh ≤ shiftSize := min_le_right _ _
  have hprevious := allocated_product_ideal_exponential_comparison B U b hR hσ S stride hs modulus δ
    witnesses hWitness hp₁ hw hv he (by linarith : 0 ≤ E + 1) hPsp hdimSp hGsp hXsp hperiodSp hdimSmall
    hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget hmaskLog hidealLog
    mesh hmesh hmeshLe hK hSampling δideal hδideal hδideal1 hδe hRi
  have hcomparison := @hprevious x hb o Q _ bW d _ _ hσ1 Cinv hCinv hchartinv hsmall hperiod C V hC hV hCexp hVexp
    P₀ hP₀ hn hdim hbudget hgeometry _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize hrank hR₁ W hW D hD hWD
    base cells ξ hξ hmass M hM hMP selection hx hroot hspatial longReference href test htest Z hZ hZi
  have hsum : Real.exp (-(E + 1)) + Real.exp (-(E + 1)) ≤ Real.exp (-E) := by
    calc
      _ = 2 * Real.exp (-(E + 1)) := by ring
      _ ≤ Real.exp 1 * Real.exp (-(E + 1)) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hsource hcomparison)).trans hsum

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductEarlyCoarsening
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_coarse_comparison
    {pAccuracy pSampling w v E : ℝ} (hpAccuracy : 0 ≤ pAccuracy)
    (hAccuracySampling : pAccuracy ≤ pSampling) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pAccuracy)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pAccuracy) (hn₁ : ∀ j, (n j : ℝ) ≤ pAccuracy)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pAccuracy)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp pAccuracy)
    (hS₁ : (S.value : ℝ) ≤ Real.exp pSampling)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m pAccuracy w v E) (hEbudget : E + 4 ≤ pAccuracy) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (δideal : ℝ≥0) (_hδideal : 0 < δideal) (_hδideal1 : δideal ≤ 1)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |(allocatedPhysicalLongIdeal B U b hR S rowSets δideal) v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp pAccuracy) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp pAccuracy)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m pSampling w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W),
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (M : ℕ) (hM : 0 < M) (selection : Fin dim ↪ G)
      (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (Qratio : ℝ≥0), 1 ≤ Qratio → (1 + W) / (S.value : ℝ) ≤ Qratio →
    ∀ (Z Vmass ε : ℝ), 0 < Z → 0 < ε →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    law.mean (allocatedRecenteredProfileMass (W := W) (τ := ρ) (ξ := ξ)
      B U b S X modulus stride reference x N base cells point profile) / Z ≤ Vmass →
    let coarse := allocatedRecenteredCoarseMesh (M := M) X modulus selection Qratio Vmass ε
    0 < coarse ∧ coarse ≤ 1 / 4 ∧
      ∀ (fine : ℝ), 0 < fine → fine ≤ coarse →
      ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
      let weight := fun mesh => allocatedRecenteredResidueWeight (τ := ρ)
        B U b S X modulus stride reference x hM selection hx N hW mesh base cells test
      let value := fun mesh =>
        (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
          ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
            ∑ v ∈ spatialWindow H 4, weight mesh r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)
      ‖value fine - value coarse‖ ≤ 2 * ((cap * factor * Real.exp (-E)) / Z) + ε := by
  intro K hSampling x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall
    CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx hrootBudget hspatial
    Qratio hQratio hratio Z Vmass ε hZ hε profile reconstruct cap factor hMass coarse
  have hN (t : X) : 0 < N t := by
    exact Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  obtain ⟨y, _hy⟩ := law.exists_weight_pos
  have hroot (g : G) : |((x g none : ℤ) : ℝ)| ≤ 1 + W := by
    have h := (allocatedPhysicalCube_root_budget B U b S (fun _ => 0) x y (.inl g)).trans hrootBudget
    have h' : |((x g none : ℤ) : ℝ)| ≤ W := by
      simpa only [allocatedPhysicalCubeRoot, Sum.elim_inl, zero_add] using h
    linarith only [h']
  have hstage := allocatedRecenteredReference_coarse_comparison (O := rowTypes) (ξ := ξ) (τ := ρ)
    B U b S X modulus stride reference x hM selection hx N hW base cells point
  have hstage2 := hstage hs hN hρ profile Qratio hQratio hratio hroot hspatial Z Vmass ε hZ hε
  dsimp only [law] at hMass
  have hcoarse := hstage2 hMass
  refine ⟨hcoarse.1, hcoarse.2.1, ?_⟩
  intro fine hfine hle test htest weight value
  let source := fun mesh => law.complexMean (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
    B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)
  have hprevious := allocated_product_recentered_separated_comparison
    B U b hR hσ S stride hs modulus δ witnesses hWitness
    hpAccuracy hAccuracySampling hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcompare (mesh : ℝ) (hmesh : 0 < mesh) :
      ‖source mesh - value mesh‖ ≤ (cap * factor * Real.exp (-E)) / Z := by
    have hbound := @hprevious x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall
      CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV hCexp hVexp
      P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
      hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
      base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmesh hrootBudget hspatial test htest Z hZ
    dsimp only at hbound
    change ‖(law.complexMean (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
      B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight mesh r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      (cap * factor * Real.exp (-E)) / Z at hbound
    simpa only [source, value, sub_div] using hbound
  have hmid : ‖source fine - source coarse‖ ≤ ε := by
    dsimp only [source, law, coarse]
    exact hcoarse.2.2 fine hfine hle test htest
  have hleft : ‖value fine - source fine‖ ≤ (cap * factor * Real.exp (-E)) / Z := by
    rw [norm_sub_rev]
    exact hcompare fine hfine
  calc
    ‖value fine - value coarse‖ ≤ ‖value fine - source fine‖ + ‖source fine - value coarse‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (cap * factor * Real.exp (-E)) / Z +
        (‖source fine - source coarse‖ + ‖source coarse - value coarse‖) :=
      add_le_add hleft (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ (cap * factor * Real.exp (-E)) / Z +
        (ε + (cap * factor * Real.exp (-E)) / Z) :=
      add_le_add le_rfl (add_le_add hmid (hcompare coarse hcoarse.1))
    _ = 2 * ((cap * factor * Real.exp (-E)) / Z) + ε := by ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_product_early_coarse_comparison
    {pAccuracy pSampling w v E : ℝ} (hpAccuracy : 0 ≤ pAccuracy)
    (hAccuracySampling : pAccuracy ≤ pSampling) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pAccuracy)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pAccuracy) (hn₁ : ∀ j, (n j : ℝ) ≤ pAccuracy)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pAccuracy)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp pAccuracy)
    (hS₁ : (S.value : ℝ) ≤ Real.exp pSampling)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m pAccuracy w v E) (hEbudget : E + 4 ≤ pAccuracy) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (δideal : ℝ≥0) (_hδideal : 0 < δideal) (_hδideal1 : δideal ≤ 1)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |(allocatedPhysicalLongIdeal B U b hR S rowSets δideal) v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp pAccuracy) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp pAccuracy)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m pSampling w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W),
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (M : ℕ) (hM : 0 < M) (selection : Fin dim ↪ G)
      (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ {P D Ecoarse : ℝ}, 0 ≤ P → ((dim + 1 : ℕ) : ℝ) ≤ P →
    (Fintype.card X : ℝ) ≤ P → D ≤ Real.exp P → W ≤ D * S.value →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    let coarse := allocatedProductCoarseMesh m X selection M modulus P pAccuracy w v Ecoarse
    0 < coarse ∧ coarse ≤ 1 / 4 ∧
      ∀ (fine : ℝ), 0 < fine → fine ≤ coarse →
      ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
      let weight := fun mesh => allocatedRecenteredResidueWeight (τ := ρ)
        B U b S X modulus stride reference x hM selection hx N hW mesh base cells test
      let value := fun mesh =>
        (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
          ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
            ∑ v ∈ spatialWindow H 4, weight mesh r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)
      ‖value fine - value coarse‖ ≤ 2 * ((cap * factor * Real.exp (-E)) / Z) + Real.exp (-Ecoarse) := by
  intro K hSampling x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall
    CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx hrootBudget hspatial
    P D Ecoarse hP hdimP hXP hD hWD Z hZ hZi reconstruct cap factor coarse
  have hdiv : modulus ∣ refined := ⟨∏ t, stride t, rfl⟩
  have hperiodRef (j : Fin m) : integerScalarLattice (rowTypes j) (refined : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range :=
    (integerScalarLattice_nat_refinement (rowTypes j) hdiv).trans (hperiod j)
  have hmaskCoarse (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S)) (j : Fin m) (z : rowTypes j → ℤ) :
      0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x (rows) j modulus
        (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
          (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y) (rows) j
          (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y)) modulus) z ∧
      allocatedIntegerKernelMask (O := rowTypes) B U b S x (rows) j modulus
        (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
          (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y) (rows) j
          (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y)) modulus) z ≤ CM := by
    have heq := coefficientResidueMultiplier_eq_of_periods (scalarKernelIntegerJet x (j.val + 1) (rows j))
      (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
        (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y) (rows) j
        (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y))
      modulus refined _ _ (hperiod j) (hperiodRef j) rfl rfl z
    simpa only [allocatedIntegerKernelMask, heq] using hmask y j z
  have hcoarse : modulus ≤ M₀ ^ (m + 1) :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne refined)) hdiv).trans hqM
  have hmassPrevious := allocatedWholeProfile_recentered_separated_mass B U b hR hσ S modulus
    hpAccuracy hAccuracySampling hw hv (by linarith) hdimSmall hvars hI hn₁ hJ M₀ hcoarse hM₀ hS₁ (K := K) hSampling
  have hmass := @hmassPrevious x hb o Q _ bW d _ _ (allocatedPhysicalLongIdeal B U b hR S rowSets δideal) CM Cf hCM hfb hCMexp hCfexp
    hmaskCoarse hperiod C V hC hV hCexp hVexp X _ _ P₀ hP₀ hn hdim hbudget
    _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ hS hSP hρ hρP hstride N hsize₁ hrank hR₁
    W hW ξ hξ reference base cells hZ₀ hrows hscale
  have hSpos : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hSone : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hMass := allocatedOriginalProfile_normalized_mass_bound m dim X hP hdimP hXP
    hSone hW hD hWD hZ hZi hmass
  have hratio : (1 + W) / (S.value : ℝ) ≤ allocatedPrimitiveRootRatio (Real.exp P) := by
    rw [(allocatedPrimitiveRootRatio_bounds (Real.exp_pos P).le).1]
    apply (div_le_iff₀ hSpos).mpr
    have hWExp := hWD.trans (mul_le_mul_of_nonneg_right hD hSpos.le)
    nlinarith only [hWExp, hSone]
  have hprevious := allocated_product_coarse_comparison
    B U b hR hσ S stride hs modulus δ witnesses hWitness
    hpAccuracy hAccuracySampling hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ δideal hδideal hδideal1 hσ1 Cinv hCinv hchartinv hsmall
    CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV hCexp hVexp
    P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx hrootBudget hspatial
    (allocatedPrimitiveRootRatio (Real.exp P)) (allocatedPrimitiveRootRatio_bounds (Real.exp_pos P).le).2.1
    hratio Z (Real.exp (allocatedOriginalMassLog m P pAccuracy w v + 1)) (Real.exp (-Ecoarse))
    hZ (Real.exp_pos _) hMass
  simpa only [coarse, allocatedProductCoarseMesh, target, reconstruct, reference, cap, factor,
    law, V₀, H, point] using hbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedGenuineSpatialReindex
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ≥0) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) (a : cells)

local notation "refined" => residueRefinedPeriod modulus q
local notation "terms" => (X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "point" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r.val a.val
local notation "volume" => ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
  (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
local notation "coeff" => allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh
local notation "twist" => allocatedRecenteredSpatialTwist (τ := τ) B U b S X modulus q wholeReference x N mesh base

variable (period : ℕ) [NeZero period]
variable {K : Type*} [Fintype K] (cI : K → ℂ)
variable (fI : K → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets

noncomputable def allocatedAmbientSpatialWeight (u : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
  ∑ t : terms, (coeff (principalResidueLabel modulus (wholeReference r.val)) t / ((volume : ℝ) : ℂ)) *
    ∏ s, twist r.val a.val t s (physicalCubeVertexValue u s)

noncomputable def allocatedAmbientGridIdealValue
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
  ∑ kg : ∀ i, ((coverWitness r).expansion i).Term,
    ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)),
      ∑ k : K,
        (coverSiteCoefficient (coverWitness r).expansion kg *
          allocatedProductMaskedIdealCoefficient B U b S rowSets x
            (coverWitness r).representative refined d period cI label k) *
          ∏ s, test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
            (g r kg s (fun j => (((eval (fun z => (physicalCubeVertexValue u s z : ℝ)) (p j.1) j.2) /
                commonSitePeriod (coverWitness r).expansion kg : ℝ) : UnitAddCircle)) *
              allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period
                (label s) (fI k s) (physicalSingleSiteValue U d p hm
                  (fun z => (physicalCubeVertexValue u s z : ℝ))))

local notation "weight" => allocatedAmbientSpatialWeight (τ := τ) B U b S X modulus q wholeReference
  x hM selection hx N hW mesh base cells r a
local notation "gridIdeal" => allocatedAmbientGridIdealValue B U b S X modulus q coverWitness
  hb o bW d g x p hm r period cI fI
local notation "ambient" => allocatedAmbientMaskedSpatialApproximation (τ := τ) B U b S X modulus q
  wholeReference coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI

theorem allocatedAmbientMaskedSpatialApproximation_factor
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ) :
    ambient test u = weight u * gridIdeal test u := by
  unfold allocatedAmbientMaskedSpatialApproximation allocatedAmbientSpatialWeight allocatedAmbientGridIdealValue
  dsimp only
  rw [Finset.sum_mul]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro kg _
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem allocatedAmbientSpatialWeight_reconstruction (hq : ∀ z, 0 < q z)
    (v : X → (Unit ⊕ Fin dim) → ℤ) :
    weight (point v) =
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
        (trimmedSpatialRootScale τ N q) hW mesh
        (principalResidueLabel modulus (wholeReference r.val)) v / ((volume : ℝ) : ℂ) := by
  have h := allocatedRecenteredResidueWeight_expansion (τ := τ) B U b S X modulus q
    wholeReference x N mesh base hM selection hx hW cells hq r.val a v (fun _ _ => 1)
  simpa only [allocatedAmbientSpatialWeight, allocatedRecenteredResidueWeight,
    physicalCubeSiteTest, Finset.prod_const_one, mul_one, one_mul] using h.symm

theorem allocatedAmbientSpatialWeight_zero_off_image (u : X → (Unit ⊕ Fin dim) → ℤ)
    (hu : u ∉ Set.range point) : weight u = 0 := by
  unfold allocatedAmbientSpatialWeight
  apply Finset.sum_eq_zero
  intro t _
  have hz : (∏ s, twist r.val a.val t s (physicalCubeVertexValue u s)) = 0 := by
    by_contra hn
    apply hu
    exact physicalResidueSpatialSiteFactor_prod_nonzero_mem_range
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r.val))
      (allocatedPhysicalCubeDirections B U b S x (wholeReference r.val)) base
      (boundedColumnResidueRepresentative q a.val) q 4 mesh (trimmedSpatialRootScale τ N q) t u hn
  rw [hz, mul_zero]

theorem allocatedAmbientSpatialWeight_zero_outside_window
    (hq : ∀ z, 0 < q z) (hH : ∀ z, 0 < trimmedSpatialRootScale τ N q z)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hmesh : 0 < (mesh : ℝ)) (hmargin : 3 + 2 * (mesh : ℝ) ≤ 4)
    (v : X → (Unit ⊕ Fin dim) → ℤ)
    (hv : v ∉ spatialWindow (trimmedSpatialRootScale τ N q) 4) :
    weight (point v) = 0 := by
  rw [allocatedAmbientSpatialWeight_reconstruction B U b S X modulus q wholeReference x hM
    selection hx N hW mesh base cells r a hq]
  have hv' : v ∉ spatialWindow (trimmedSpatialRootScale τ N q) (3 + 2 * (mesh : ℝ)) :=
    fun h => hv (spatialWindow_radius_mono _ (fun z => (hH z).le) hmargin h)
  rw [allocatedResidueSpatialKernel_zero_outside B U b S x X hM selection hx modulus
    (trimmedSpatialRootScale τ N q) hW mesh hbudget hH hmesh
    (principalResidueLabel modulus (wholeReference r.val)) v hv', zero_div]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

theorem finiteNestedCubeMixtureMean
    {T L K Ω : Type*} [Fintype T] [Fintype L] [Fintype K] [Fintype Ω]
    {D : T → Type*} [∀ t, Fintype (D t)] (a : ℂ) (c : T → L → K → ℂ)
    (value : ∀ t, L → K → D t → Ω → ℂ) :
    a * (𝔼 ω, ∑ t, ∑ l, ∑ k, ∑ d, c t l k * value t l k d ω) =
      ∑ t, ∑ l, ∑ k, ∑ d, (a * c t l k) * (𝔼 ω, value t l k d ω) := by
  simp only [Finset.expect_sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_expect, mul_assoc]

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ≥0) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) (a : cells)

local notation "refined" => residueRefinedPeriod modulus q
local notation "terms" => (X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "point" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r.val a.val
local notation "volume" => ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
  (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
local notation "coeff" => allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh
local notation "twist" => allocatedRecenteredSpatialTwist (τ := τ) B U b S X modulus q wholeReference x N mesh base

variable (period : ℕ) [NeZero period]
variable {K : Type*} [Fintype K] (cI : K → ℂ)
variable (fI : K → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets

variable [∀ (i : {i // allocatedGridAxis (I := I) U b S.value i})
  (ki : ((coverWitness r).expansion i).Term), NeZero (((coverWitness r).expansion i).period ki)]

local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "ambient" => allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q
  wholeReference coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI
local notation "recentered" => allocatedRecenteredNormalizedSpatialApproximation (τ := τ) B U b S X modulus q
  wholeReference coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI

theorem allocatedAmbientNormalizedSpatialApproximation_mixture [DecidableEq X]
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) :
    (integerBoxCubeCount N dim : ℂ) *
      (𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
        ambient test ((physicalCubeParametersEquiv X dim).symm cube.val)) =
      ∑ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
        ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)),
          ∑ k : K,
            ∑ gridLabel : Finset (Fin dim) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)),
              ((integerBoxCubeCount N dim : ℂ) *
                ((coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
                  coverSiteCoefficient (coverWitness r).expansion t.2 *
                  allocatedProductMaskedIdealCoefficient B U b S rowSets x
                    (coverWitness r).representative refined d period cI label k)) *
                𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
                  let u : X → (Unit ⊕ Fin dim) → ℤ := (physicalCubeParametersEquiv X dim).symm cube.val
                  ∏ s, test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
                    allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
                      hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s
                      (gridLabel s) (physicalCubeVertexValue u s) := by
  let coefficient (t : terms × (∀ i, ((coverWitness r).expansion i).Term))
      (label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)))
      (k : K) : ℂ :=
    (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
      coverSiteCoefficient (coverWitness r).expansion t.2 *
      allocatedProductMaskedIdealCoefficient B U b S rowSets x
        (coverWitness r).representative refined d period cI label k
  let value (t : terms × (∀ i, ((coverWitness r).expansion i).Term))
      (label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)))
      (k : K)
      (gridLabel : Finset (Fin dim) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)))
      (cube : SupportedCube dim (integerBox N : Set (X → ℤ))) : ℂ :=
    let u : X → (Unit ⊕ Fin dim) → ℤ := (physicalCubeParametersEquiv X dim).symm cube.val
    ∏ s, test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
      allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
        hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s
        (gridLabel s) (physicalCubeVertexValue u s)
  have h := finiteNestedCubeMixtureMean (integerBoxCubeCount N dim : ℂ) coefficient value
  dsimp only [coefficient, value] at h
  unfold allocatedAmbientNormalizedSpatialApproximation
  dsimp only
  convert h using 1
  apply congrArg (fun z : ℂ => (integerBoxCubeCount N dim : ℂ) * z)
  refine Finset.expect_congr (by ext z; simp only [Finset.mem_univ]) ?_
  intro cube _
  refine Finset.sum_congr (by ext z; simp only [Finset.mem_univ]) ?_
  intro t _
  refine Finset.sum_congr (by ext z; simp only [Finset.mem_univ]) ?_
  intro label _
  refine Finset.sum_congr (by ext z; simp only [Finset.mem_univ]) ?_
  intro k _
  refine Finset.sum_congr (by ext z; simp only [Finset.mem_univ]) ?_
  intro gridLabel _
  rfl

variable
    (hsite : ∀ (kg : ∀ i, ((coverWitness r).expansion i).Term)
      (s : Finset (Fin dim)) (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g r kg s (fun v => ((((u₀ v.1).val v.2) / commonSitePeriod (coverWitness r).expansion kg : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) (coverWitness r).expansion (allocatedGridIntegerAxis B U b S) kg s
          (fun i => ((w₀ (allocatedGridIntegerAxis B U b S i).1).2 (allocatedGridIntegerAxis B U b S i).2 : ZMod (((coverWitness r).expansion i).period (kg i))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ C j * ‖w‖)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1)) C j)
    (hN : ∀ z, 0 < N z)

include hR hsite hC hchart hsmall hN

theorem allocatedAmbientNormalizedSpatialApproximation_zero_off_image
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ)
    (hu : u ∉ Set.range point) : ambient test u = 0 := by
  rw [← allocatedAmbientMaskedSpatialApproximation_normalized (τ := τ) B U b hR S X modulus q
    wholeReference coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period
    cI fI hsite C hC hchart hsmall hN test u]
  rw [allocatedAmbientMaskedSpatialApproximation_factor,
    allocatedAmbientSpatialWeight_zero_off_image B U b S X modulus q wholeReference x hM
      selection hx N hW mesh base cells r a u hu, zero_mul]

theorem allocatedAmbientNormalizedSpatialApproximation_zero_outside_window
    (hq : ∀ z, 0 < q z) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hmesh : 0 < (mesh : ℝ)) (hmargin : 3 + 2 * (mesh : ℝ) ≤ 4)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (v : X → (Unit ⊕ Fin dim) → ℤ)
    (hv : v ∉ spatialWindow (trimmedSpatialRootScale τ N q) 4) : ambient test (point v) = 0 := by
  rw [← allocatedAmbientMaskedSpatialApproximation_normalized (τ := τ) B U b hR S X modulus q
    wholeReference coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period
    cI fI hsite C hC hchart hsmall hN test (point v)]
  rw [allocatedAmbientMaskedSpatialApproximation_factor,
    allocatedAmbientSpatialWeight_zero_outside_window B U b S X modulus q wholeReference x hM
      selection hx N hW mesh base cells r a hq
      (fun z => (trimmedSpatial_scales_pos hW hτ N q z (hN z) (hq z)).1)
      hbudget hmesh hmargin v hv, zero_mul]

variable [DecidableEq X]

theorem allocatedNormalizedSpatial_sum_eq_genuine_cube_mean
    (hq : ∀ z, 0 < q z) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hmesh : 0 < (mesh : ℝ)) (hmargin : 3 + 2 * (mesh : ℝ) ≤ 4)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) :
    (∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
      recentered (fun s => integerBoxTestExtension N (test s)) v) =
      (integerBoxCubeCount N dim : ℂ) *
        𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
          ambient test ((physicalCubeParametersEquiv X dim).symm cube.val) := by
  have hbox : ∀ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
      ambient (fun s => integerBoxTestExtension N (test s)) (point v) ≠ 0 →
        ∀ s, physicalCubeVertexValue (point v) s ∈ integerBox N := by
    intro v _ hv
    apply (mem_physicalIntegerBoxCubes N dim (point v)).mp
    exact allocatedAmbientNormalizedSpatialApproximation_testExtension_nonzero_mem_box
      B U b S X modulus q wholeReference coverWitness hb o bW d x hM selection hx N hW mesh
      base cells p hm r a period cI fI test (point v) hv
  have hwindow : ∀ v, v ∉ spatialWindow (trimmedSpatialRootScale τ N q) 4 →
      ambient (fun s => integerBoxTestExtension N (test s)) (point v) = 0 := by
    intro v hv
    exact allocatedAmbientNormalizedSpatialApproximation_zero_outside_window
      B U b hR S X modulus q wholeReference coverWitness hb o bW d g x hM selection hx N hW mesh
      base cells p hm r a period cI fI hsite C hC hchart hsmall hN hq hτ hbudget hmesh hmargin
      (fun s => integerBoxTestExtension N (test s)) v hv
  have hresidue : ∀ u, ambient (fun s => integerBoxTestExtension N (test s)) u ≠ 0 →
      u ∈ Set.range point := by
    intro u hu
    by_contra hn
    apply hu
    exact allocatedAmbientNormalizedSpatialApproximation_zero_off_image
      B U b hR S X modulus q wholeReference coverWitness hb o bW d g x hM selection hx N hW mesh
      base cells p hm r a period cI fI hsite C hC hchart hsmall hN
      (fun s => integerBoxTestExtension N (test s)) u hn
  have hsum := physicalResidueWindow_sum_eq_count_mul_mean
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r.val))
    (allocatedPhysicalCubeDirections B U b S x (wholeReference r.val)) base
    (boundedColumnResidueRepresentative q a.val) q N hq
    (spatialWindow (trimmedSpatialRootScale τ N q) 4)
    (ambient (fun s => integerBoxTestExtension N (test s))) hbox hwindow hresidue
  calc
    _ = ∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
        ambient (fun s => integerBoxTestExtension N (test s)) (point v) := by
      simp only [allocatedAmbientNormalizedSpatialApproximation_reconstruction]
    _ = (integerBoxCubeCount N dim : ℂ) *
        𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
          ambient (fun s => integerBoxTestExtension N (test s))
            ((physicalCubeParametersEquiv X dim).symm cube.val) := hsum
    _ = _ := by
      apply congrArg (fun z : ℂ => (integerBoxCubeCount N dim : ℂ) * z)
      apply Finset.expect_congr rfl
      intro cube _
      apply allocatedAmbientNormalizedSpatialApproximation_testExtension_eq
      exact Finset.mem_image.mpr ⟨cube, Finset.mem_univ _, rfl⟩

theorem allocatedNormalizedSpatial_sum_eq_genuine_cube_mixture
    (hq : ∀ z, 0 < q z) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hmesh : 0 < (mesh : ℝ)) (hmargin : 3 + 2 * (mesh : ℝ) ≤ 4)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) :
    (∑ v ∈ spatialWindow (trimmedSpatialRootScale τ N q) 4,
      recentered (fun s => integerBoxTestExtension N (test s)) v) =
      ∑ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
        ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)),
          ∑ k : K,
            ∑ gridLabel : Finset (Fin dim) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)),
              ((integerBoxCubeCount N dim : ℂ) *
                ((coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
                  coverSiteCoefficient (coverWitness r).expansion t.2 *
                  allocatedProductMaskedIdealCoefficient B U b S rowSets x
                    (coverWitness r).representative refined d period cI label k)) *
                𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
                  let u : X → (Unit ⊕ Fin dim) → ℤ := (physicalCubeParametersEquiv X dim).symm cube.val
                  ∏ s, test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
                    allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
                      hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s
                      (gridLabel s) (physicalCubeVertexValue u s) := by
  exact (allocatedNormalizedSpatial_sum_eq_genuine_cube_mean B U b hR S X modulus q wholeReference
    coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI
    hsite C hC hchart hsmall hN hq hτ hbudget hmesh hmargin test).trans
      (allocatedAmbientNormalizedSpatialApproximation_mixture B U b S X modulus q wholeReference
        coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI test)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedEarlyNormalizedMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

universe uX uJ

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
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
variable (d : ℕ) [NeZero d]
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

local notation "refined" => residueRefinedPeriod modulus q
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "H" => trimmedSpatialRootScale τ N q
local notation "factor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X)
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d radius positiveRadius
local notation "spatialCap" => allocatedSpatialCoefficientCap X selection M modulus mesh
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "residueLaw" => FiniteProbabilityWeights.fiberLaw (law) (principalResidueLabel refined)
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)
local notation "reconstruct" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base

local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets radius *
  (2 * ((2 : ℝ) ^ dim * (2 * (radius : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable {Dgeom cgeom : ℝ}
variable (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim)
  (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type)) Dgeom)
variable (hcgeom : 0 ≤ cgeom)
variable (hIgeom : ∀ j, (Fintype.card (I j) : ℝ) ≤ Dgeom)
variable (hngeom : ∀ j, (n j : ℝ) ≤ Dgeom)
variable (hCgeom : ∀ j, C j ≤ Real.exp cgeom)
variable (hsmall : ∀ j, R j ≤ allocatedProductChartRadius m Dgeom cgeom)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
variable (Vcov : Fin m → ℝ≥0) {Psrc Elog P : ℝ}
variable (hnum : AllocatedSourceNumerics B U b S D Vcov Psrc)
variable (hVcov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vcov j)
variable {Pearly : ℝ} (hPearly : 0 ≤ Pearly)
variable (hvarsEarly : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pearly)
local notation "Qbudget" => allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P
local notation "earlyFactor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  ((Pearly + 1) ^ dim) ^ Fintype.card X)

include hσ1 hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall hD hnum hVcov hPearly hvarsEarly in
theorem exists_allocated_early_normalized_spatial_mixture
    {Nt Vg Cc Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {L : ℝ≥0}
    (hgrid : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
      (a : {a // allocatedGridAxis (I := I) U b S.value a}),
      ((coverWitness r).expansion a).Bounds (Nt a) (Vg a) (Cc a) L (Hs a))
    {Ksample : ℕ} (hKsample : 2 ≤ Ksample)
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim Ksample rowTypes rows)
    (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {Rrank S₀ εs η : ℝ} (hS : 0 ≤ S₀) (hSP : S₀ ≤ Real.exp P)
    (hεs : 0 < εs) (hτP : 1 / τ ≤ Real.exp P) (hεsP : 1 / εs ≤ Real.exp P)
    (hstride : ∀ z, (q z : ℝ) ≤ S₀)
    (hsize : ∀ z, Real.exp ((Qbudget + Ksample) ^ Ksample) ≤ (N z : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun z => (N z : ℝ)) Rrank (U j) (p j))
    (hRrank : Real.exp ((Qbudget + Ksample) ^ Ksample) ≤ Rrank)
    (hη : 0 < η) (hElog : 0 ≤ Elog) (hηE : η⁻¹ ≤ Real.exp Elog)
    (hq : ∀ z, 0 < q z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hdimSmall : dim ≤ m + 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε ξ eδ eε : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (heδ : 0 ≤ eδ) (heε : 0 ≤ eε)
    (hδexp : (δ : ℝ)⁻¹ ≤ Real.exp eδ) (hεexp : ε⁻¹ ≤ Real.exp eε)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
        (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s u, ‖g r k s u‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (coverWitness r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      (∀ r k s (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g r k s (fun a => ((((u a.1).val a.2) / commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) (coverWitness r).expansion ig k s
            (fun a => ((w (ig a).1).2 (ig a).2 : ZMod (((coverWitness r).expansion a).period (k a))))
            (allocatedFullMixedSiteValue (R := R) U b w) / 2) ∧
    ∃ t : Fin M, kernelPeriodCandidate (m + 1) t ≤ M ^ (m + 1) ∧
      ∃ F : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
          (allocatedPrincipalSides B U b S) → AllocatedFiniteIdealData (Fin dim) I n,
      (∀ y₀, (F y₀).Bounds B U b S rowSets x y₀ refined d (kernelPeriodCandidate (m + 1) t)
        hb o bW hR δ ε (allocatedFiniteIdealInputLog m Dgeom eδ eε) (layerKernelIndexBound m M)) ∧
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d coverWitness δ r
              (physicalCubeRowSample U d rows p hm (reconstruct r a.val v))
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (kernelPeriodCandidate (m + 1) t) (F ((coverWitness rr).representative)).coefficient
                (F ((coverWitness rr).representative)).factor test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (((layerKernelIndexBound m M : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
            coefficientDeckPeriodCap
              (fun j : Fin m => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)})
              Kcov (kernelPeriodCandidate (m + 1) t)) * ε) * (earlyFactor * (massCap + 2 * η + εs)) := by
  let Qsite : ℝ≥0 := ⟨8 * (Dgeom + 1), mul_nonneg (by norm_num) (by linarith [hgeom.nonneg])⟩
  have hQsite (a : {a // allocatedGridAxis (I := I) U b S.value a}) :
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a).1 (ig a).2) : ℝ) + 1) ≤ Qsite := by
    have hc : ((layerIntegerPrincipalSlots (G := G) B (ig a).1 (ig a).2).card : ℝ) ≤ Dgeom :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (hgeom.coefficients (ig a).1)
    change 8 * (_ + 1) ≤ 8 * (Dgeom + 1)
    linarith only [hc]
  let Kcover : ℝ≥0 := ⟨Real.exp Psrc, Real.exp_nonneg _⟩
  have hsmallCover (j : Fin m) : R j ≤ allocatedProductGridRadius (G := G) B rowSets C j :=
    (hsmall j).trans (allocatedProductChartRadius_le_charts B rowSets hgeom hcgeom hIgeom hngeom
      C hC hCgeom j).1
  obtain ⟨g, hg, hc, hmass, hsite, hcover⟩ :=
    exists_allocated_normalized_product_full_grid_residue_cover B U b hR hσ S refined coverWitness
      hb o bW d hgrid Qsite hQsite D hD Kcover hnum.radius_inv C hC hchart hsmallCover
  have hgn : ∀ r k s u, ‖g r k s u‖ ≤ 1 := fun r k s => (hg r k s).2
  refine ⟨g, hgn, hc, hmass, hsite, ?_⟩
  obtain ⟨t, ht, F, hF, happrox⟩ :=
    exists_allocated_early_spatial_ideal_approximation
      (B := B) (U := U) (b := b) (hR := hR) (hσ1 := hσ1) (S := S)
      (X := X) (modulus := modulus) (q := q) (wholeReference := wholeReference)
      (coverWitness := coverWitness) (hb := hb) (o := o) (bW := bW) (d := d) (g := g)
      (δ := δ) (x := x) (hM := hM) (selection := selection) (hx := hx) (N := N) (mesh := mesh)
      (base := base) (cells := cells) (p := p) (hm := hm) (C := C) (hC := hC) (hchart := hchart)
      (hgeom := hgeom) (hcgeom := hcgeom) (hIgeom := hIgeom) (hngeom := hngeom)
      (hCgeom := hCgeom) (hsmall := hsmall) (D := D) (hD := hD) (Vcov := Vcov)
      (hnum := hnum) (hVcov := hVcov) (hPearly := hPearly) (hvarsEarly := hvarsEarly)
      hKsample hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride hsize hrank hRrank
      hη hElog hηE hq hτ hmesh hperiod hp hgn hdimSmall hδ hδ1 hε hξ heδ heε hδexp hεexp hZ
  refine ⟨t, ht, F, hF, ?_⟩
  intro V test htest
  have hsource :
      (fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d coverWitness δ r
              (physicalCubeRowSample U d rows p hm (reconstruct r a.val v))) =
      (fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r) := by
    funext r
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg (fun z : ℂ => (selectedResidueCellWeight q cells V a : ℂ) * z)
    apply Finset.sum_congr rfl
    intro v _
    rw [hcover δ x p hp hm (reconstruct r a.val v) r]
  change ‖(residueLaw).complexMean _ - (residueLaw).complexMean _‖ ≤ _
  rw [hsource]
  exact happrox test htest

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFullGridCoefficientBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedFullGridPrimitiveResourceLog {A : Type*} [Semiring A]
    (m : ℕ) (p w v E : A) : A :=
  let D := allocatedComparisonDimension m p
  allocatedMixedJointSiteLog m D p ((m + 1 : ℕ) * p)
    (E + allocatedSiteSpatialMassLog D w v + 3 + allocatedFullGridWindowLog D)

theorem allocatedFullGridPrimitiveResourceLog_nonneg (m : ℕ) {p w v E : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedFullGridPrimitiveResourceLog m p w v E := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hmass := allocatedSiteSpatialMassLog_nonneg hD hw hv
  have hwindow := allocatedFullGridWindowLog_nonneg hD
  exact (allocatedMixedJointLogs_nonneg m hD hp (by positivity)
    (by positivity : 0 ≤ E + allocatedSiteSpatialMassLog (allocatedComparisonDimension m p) w v + 3 +
      allocatedFullGridWindowLog (allocatedComparisonDimension m p))).2

theorem exists_allocatedFullGridPrimitiveResourceLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedFullGridPrimitiveResourceLog m p p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedFullGridPrimitiveResourceLog m
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedFullGridPrimitiveResourceLog, allocatedMixedJointSiteLog,
    allocatedMixedSiteOutputLog, allocatedMixedAccuracyLog, uniformProductAccuracyLog,
    allocatedActiveSiteOutputLog_eval, allocatedInactiveSiteOutputLog_eval,
    allocatedMixedPointCapLog_eval, allocatedComparisonDimension, allocatedSiteSpatialMassLog,
    coefficientMajorantMassLog, allocatedFullGridWindowLog, allocatedFullGridCoefficientLog,
    Polynomial.eval₂_pow] using hbound p hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (q : ℕ) [NeZero q]

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
theorem allocated_full_grid_primitive_error
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    let error := fun y : EuclideanJetLayers U (rowTypes) =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => target r y)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)) * φ z)‖
          ≤ Real.exp (-E) := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth law target error
  have hδnn : Real.toNNReal δ ≤ 1 := Real.toNNReal_le_one.mpr
    (hδ.trans (allocatedSitePrimitiveTolerance_le_one m hp₁ hw hv hE))
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hshare : (physicalIdealErrorShare E 1)⁻¹ ≤ Real.exp p₁ := by
    rw [physicalIdealErrorShare_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hLF, hpP, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedSiteErrorPrimitive_fourier_budget B U b S (rows) hrowdim
      (fun _ => Subtype.val_injective) hb bW M₀ q hqM (Real.toNNReal δ) CM Cf C V
      hp₁ hw hv hvars hI hn₁ hJ hδnn hM₀ hS₁ hCexp hVexp hCMexp hCfexp hshare
  have heP := Real.exp_le_exp.mpr hbudget
  have hεP : 1 / physicalIdealErrorShare E 1 ≤ Real.exp P₀ := by
    simpa only [one_div] using hshare.trans (Real.exp_le_exp.mpr (hpP.trans hbudget))
  have hprevious := allocated_full_grid_sampled_error B U b hR hσ S q δ witnesses hWitness
    (K := K) hSampling
  obtain ⟨hZ, hmean, htest⟩ := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ (physicalIdealErrorShare E 1)
    hS hSP hρ (physicalIdealErrorShare_pos E 1) hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    (physicalIdealErrorShare E 1) (allocatedSiteErrorFourierInput m p₁ w v)
    (physicalIdealErrorShare_pos E 1) hLF hamb hδL hLip (hfreq.trans heP) (hcoeff.trans heP)
  have hmass := allocatedSiteSpatial_primitive_error_budget B U b (rows) hrowdim
    (fun _ => Subtype.val_injective) hb bW M₀ q hqM CM Cf C hp₁ hw hvars hI hn₁ hJ
    hM₀ hCexp hCMexp hCfexp hδ (le_refl (physicalIdealErrorShare E 1))
    (le_refl (physicalIdealErrorShare E 1))
  exact ⟨hZ, hmean.trans hmass, fun φ hφ => (htest φ hφ).trans hmass⟩

theorem exists_allocated_full_grid_primitive_error
    {D P pSite vSite δ ESite : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B (Fin dim) (fun j : Fin m => (rowSets j : Type)) D)
    (hα : Fintype.card (Fin dim) ≤ m + 1) (hP : 1 ≤ P) (hpSite : 0 ≤ pSite) (hvSite : 0 ≤ vSite)
    (hPpSite : P ≤ Real.exp pSite) (hq : 0 < q) (hqvSite : (q : ℝ) ≤ Real.exp vSite)
    (hδ : 0 < δ) (hESite : 0 ≤ ESite) (hδESite : δ⁻¹ ≤ Real.exp ESite)
    (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
    (hgamma : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, principalProfileSize (R (allocatedGridIntegerAxis B U b S a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2)) ≤ 1)
    (hσ1 : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, σ (allocatedGridIntegerAxis B U b S a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, max
      (positiveModerateSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        ((layerTailDegree m + 2) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card))
      (uniformSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        (((allocatedGridIntegerAxis B U b S a).1.val + 1) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card)) ≤
      Fintype.card (B ⟨(allocatedGridIntegerAxis B U b S a).1, Sum.inr (allocatedGridIntegerAxis B U b S a).2⟩))
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδbudget : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁) :
    let O := allocatedMixedJointSiteLog m D pSite vSite (ESite + allocatedFullGridWindowLog D)
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val,
      (∀ r a, ((witnesses r).expansion a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    let error := fun y : EuclideanJetLayers U (rowTypes) =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => target r y)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)) * φ z)‖
          ≤ Real.exp (-E) := by
  obtain ⟨K, hK, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  obtain ⟨witnesses, hBounds, hWitnesses⟩ := exists_allocated_full_grid_residue_sampling
    B U b hR hσ S q hD hα hP hpSite hvSite hPpSite hq hqvSite hδ hESite hδESite
    hsize hgamma hσ1 L hL hcP hsP hrows hB
  have hdimSmall : dim ≤ m + 1 := by simpa only [Fintype.card_fin] using hα
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  exact allocated_full_grid_primitive_error B U b hR hσ S q δ witnesses hWitnesses
    hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδbudget hEbudget
    (K := K) (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (q : ℕ) [NeZero q]

theorem exists_allocated_full_grid_primitive_sampling
    {p w v E : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hα : Fintype.card (Fin dim) ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p)
    (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
    (hgamma : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      principalProfileSize (R (allocatedGridIntegerAxis B U b S a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B
          (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2)) ≤ 1)
    (hσ1 : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      σ (allocatedGridIntegerAxis B U b S a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ Real.exp p)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ Real.exp p)
    (hB : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, max
      (positiveModerateSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val
        (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        ((layerTailDegree m + 2) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card))
      (uniformSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val
        (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        (((allocatedGridIntegerAxis B U b S a).1.val + 1) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card)) ≤
      Fintype.card (B ⟨(allocatedGridIntegerAxis B U b S a).1, Sum.inr (allocatedGridIntegerAxis B U b S a).2⟩)) :
    let O := allocatedFullGridPrimitiveResourceLog m p w v E
    ∃ W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val,
      (∀ r a, ((W r).expansion a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩
        (Real.exp (allocatedInactiveSupportLog (allocatedComparisonDimension m p)))) ∧
      ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX} B U b hR hσ S q (W r)
        (allocatedSitePrimitiveTolerance m p w v E) := by
  let D : ℝ := allocatedComparisonDimension m p
  have hD := allocatedComparisonDimensions_of_primitive B
    (O := fun j => (rowSets j : Type)) (rows) hα (fun _ => Subtype.val_injective) hp hvars hI hn
  have hmass := allocatedSiteSpatialMassLog_nonneg hD.nonneg hw hv
  have hP : 1 ≤ Real.exp p := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hp
  have hqv : (q : ℝ) ≤ Real.exp ((m + 1 : ℕ) * p) := by
    calc
      _ ≤ (M₀ : ℝ) ^ (m + 1) := by exact_mod_cast hqM
      _ ≤ Real.exp p ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀ _
      _ = _ := (Real.exp_nat_mul p (m + 1)).symm
  have hrows (j : Fin m) (t : Finset (Fin dim)) (ht : t ∈ rowSets j) : t.card ≤ j.val + 1 :=
    (mem_boundedBooleanJetRows (j.val + 1) t).mp ht
  exact exists_allocated_full_grid_residue_sampling B U b hR hσ S q hD hα hP hp (by positivity)
    (le_refl (Real.exp p)) (NeZero.pos q) hqv (allocatedSitePrimitiveTolerance_pos m p w v E)
    (by positivity : 0 ≤ E + allocatedSiteSpatialMassLog D w v + 3)
    (allocatedSitePrimitiveTolerance_inv m p w v E).le hsize hgamma hσ1 L hL hcP hsP hrows hB

theorem exists_allocated_full_grid_primitive_comparison
    {p w v E : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hα : Fintype.card (Fin dim) ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p)
    (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
    (hgamma : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      principalProfileSize (R (allocatedGridIntegerAxis B U b S a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B
          (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2)) ≤ 1)
    (hσ1 : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      σ (allocatedGridIntegerAxis B U b S a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ Real.exp p)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ Real.exp p)
    (hB : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, max
      (positiveModerateSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val
        (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        ((layerTailDegree m + 2) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card))
      (uniformSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val
        (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        (((allocatedGridIntegerAxis B U b S a).1.val + 1) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card)) ≤
      Fintype.card (B ⟨(allocatedGridIntegerAxis B U b S a).1, Sum.inr (allocatedGridIntegerAxis B U b S a).2⟩))
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hS : (S.value : ℝ) ≤ Real.exp p) (hEbudget : E + 4 ≤ p) :
    let O := allocatedFullGridPrimitiveResourceLog m p w v E
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val,
      (∀ r a, ((witnesses r).expansion a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩
        (Real.exp (allocatedInactiveSupportLog (allocatedComparisonDimension m p)))) ∧
      ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (polys : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (polys j))
    (hmp : ∀ j e, coefficients (polys j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (polys j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    let error := fun y : EuclideanJetLayers U (rowTypes) =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => target r y)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) polys hmp (standardPhysicalCubeOutput z))‖)
        ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error (physicalCubeRowSample (O := rowTypes) U d (rows) polys hmp (standardPhysicalCubeOutput z)) * φ z)‖
          ≤ Real.exp (-E) := by
  obtain ⟨K, hK, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  obtain ⟨witnesses, hBounds, hWitnesses⟩ := exists_allocated_full_grid_primitive_sampling
    B U b hR hσ S q hp hw hv hE hα hvars hI hn M₀ hqM hM₀ hsize hgamma hσ1 L hL hcP hsP hB
  have hdim : dim ≤ m + 1 := by simpa only [Fintype.card_fin] using hα
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  exact allocated_full_grid_primitive_error B U b hR hσ S q
    (allocatedSitePrimitiveTolerance m p w v E) witnesses hWitnesses
    hp hw hv hE hdim hvars hI hn hJ M₀ hqM hM₀ hS (le_refl _) hEbudget
    (K := K) (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

theorem exists_allocated_early_full_grid_family
    {Psp p w v E : ℝ} (hPsp : 0 ≤ Psp) (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hα : Fintype.card (Fin dim) ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hcutoff : (allocatedRefinedPeriodCutoff m Psp : ℝ) ≤ Real.exp p)
    (hsize : (Fintype.card (Fin dim) + 1) * allocatedRefinedPeriodCutoff m Psp ≤ S.value)
    (hgamma : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      principalProfileSize (R (allocatedGridIntegerAxis B U b S a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B
          (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2)) ≤ 1)
    (hσ1 : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      σ (allocatedGridIntegerAxis B U b S a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ Real.exp p)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 (allocatedRefinedPeriodCutoff m Psp) ≤ Real.exp p)
    (hB : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, max
      (positiveModerateSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val
        (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        ((layerTailDegree m + 2) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card))
      (uniformSpectrumBlockCount (allocatedGridIntegerAxis B U b S a).1.val
        (rowSets (allocatedGridIntegerAxis B U b S a).1).card
        (((allocatedGridIntegerAxis B U b S a).1.val + 1) * (rowSets (allocatedGridIntegerAxis B U b S a).1).card)) ≤
      Fintype.card (B ⟨(allocatedGridIntegerAxis B U b S a).1, Sum.inr (allocatedGridIntegerAxis B U b S a).2⟩)) :
    let O := allocatedFullGridPrimitiveResourceLog m p w v E
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r a, ((witnesses q r).expansion a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩
        (Real.exp (allocatedInactiveSupportLog (allocatedComparisonDimension m p)))) ∧
      ∀ q r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) (allocatedSitePrimitiveTolerance m p w v E) := by
  have hEach (q : AllocatedRefinedPeriodIndex m Psp) :
      ∃ W : (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
          AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val,
        (∀ r a, ((W r).expansion a).Bounds
          (Real.exp (allocatedFullGridPrimitiveResourceLog m p w v E))
          (Real.exp (allocatedFullGridPrimitiveResourceLog m p w v E))
          (Real.exp (allocatedFullGridPrimitiveResourceLog m p w v E))
          ⟨Real.exp (allocatedFullGridPrimitiveResourceLog m p w v E), Real.exp_nonneg _⟩
          (Real.exp (allocatedInactiveSupportLog (allocatedComparisonDimension m p)))) ∧
        ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S (q.val : ℕ) (W r) (allocatedSitePrimitiveTolerance m p w v E) := by
    let _ : NeZero (q.val : ℕ) := ⟨q.val.property.ne'⟩
    have hsizeq : (Fintype.card (Fin dim) + 1) * (q.val : ℕ) ≤ S.value :=
      (Nat.mul_le_mul_left _ q.property).trans hsize
    have hsPq : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 (q.val : ℕ) ≤ Real.exp p :=
      (scalarCubePrimitiveEnvelope_mono (Fin dim) L le_rfl le_rfl q.property).trans hsP
    exact exists_allocated_full_grid_primitive_sampling B U b hR hσ S (q.val : ℕ)
      hp hw hv hE hα hvars hI hn (allocatedRefinedPeriodCutoff m Psp)
      (allocatedRefinedPeriodIndex_power m hPsp q) hcutoff hsizeq hgamma hσ1 L hL hcP hsPq hB
  choose witnesses hBounds hSampling using hEach
  exact ⟨witnesses, hBounds, hSampling⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

def allocatedFullGridCoefficientPreLog {A : Type*} [Semiring A]
    (m : ℕ) (D O : A) : A := (2 ^ (m + 1) : ℕ) + D * O

theorem coverSiteCoefficient_uniform_exp_bound {A V : Type*} [Fintype A] [Fintype V]
    (e : A → ScalarSiteExpansion V) {T C H : A → ℝ} {L : ℝ≥0} {O : ℝ}
    (he : ∀ a, (e a).Bounds (T a) (C a) (Real.exp O) L (H a)) :
    (∑ k, ‖coverSiteCoefficient e k‖) ≤
      Real.exp ((Fintype.card V : ℝ) + Fintype.card A * O) := by
  apply (coverSiteCoefficient_bound e he).trans
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ Fintype.card V ≤ Real.exp (Fintype.card V : ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo (Fintype.card V)
  simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (q : ℕ) [NeZero q]
variable (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}

theorem allocatedFullGrid_coefficient_pre_bound
    {T C H : gridAxes → ℝ} {L : ℝ≥0} {O D : ℝ}
    (he : ∀ r a, ((W r).expansion a).Bounds (T a) (C a) (Real.exp O) L (H a))
    (hO : 0 ≤ O) (hdim : dim ≤ m + 1)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D) :
    (∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
      Real.exp (allocatedFullGridCoefficientPreLog m D O)) ∧
    allocatedClippedFullGridCoverCoefficientMass B U b S q W ≤
      Real.exp (allocatedFullGridCoefficientPreLog m D O) := by
  have hgrid : (Fintype.card gridAxes : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans haxes
  have hsites : (Fintype.card (Finset (Fin dim)) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by
    simp only [Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdim
  have hlocal (r : AllocatedPositiveResidue (dim := dim) B U b S q) :
      (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
        Real.exp (allocatedFullGridCoefficientPreLog m D O) := by
    apply (coverSiteCoefficient_uniform_exp_bound (W r).expansion (he r)).trans
    apply Real.exp_le_exp.mpr
    exact add_le_add hsites (mul_le_mul_of_nonneg_right hgrid hO)
  exact ⟨hlocal, allocatedClippedFullGridCoverCoefficientMass_le B U b S q W _ hlocal⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductRawCoverData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

def AllocatedProductSourceContract
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (p₁ w v e E Psp : ℝ) : Prop :=
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v (E + 1)
  ∀ (sourceMesh : ℝ), 0 < sourceMesh →
  let mesh := min sourceMesh shiftSize
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) →
    ∀ (δideal : ℝ≥0), 0 < δideal → δideal ≤ 1 → (δideal : ℝ)⁻¹ ≤ Real.exp e →
    (∀ j, (R j)⁻¹ ≤ Real.exp p₁) →
    let _f := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchartinv : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (_hproductSmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
      (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) Cinv j)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v (E + 1) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d witnesses δideal
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ) (hξ : 0 < ξ),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    ∀ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z),
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let hN : ∀ t, 0 < N t := fun t => Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize t))
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      allocatedWholeIdealReference (τ := ρ) (ξ := ξ)
        B U b hR hσ S x
        (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
        X hM selection hx modulus stride longReference hb o bW d
        N hW mesh base cells (physicalCubeEuclideanSample U d p hmp) test Z δideal‖ ≤ Real.exp (-(E + 1)) →
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)‖ ≤
      Real.exp (-E)

include hWitness hs in
theorem allocatedProductSourceContract_of_sampling
    {p₁ w v e E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp (E + 1)))
    (hEbudget : allocatedOriginalCoverAccuracy Psp (E + 1) + 4 ≤ p₁)
    (hmaskLog : allocatedSiteKernelMaskLog m Psp ≤ w)
    (hidealLog : allocatedIdealProfileLog m p₁ e ≤ v)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))) :
    AllocatedProductSourceContract.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S stride modulus witnesses o p₁ w v e E Psp := by
  have hprevious := allocated_product_source_exponential_comparison B U b hR hσ S stride hs modulus δ
    witnesses hWitness hp₁ hw hv he hE hPsp hdimSp hGsp hXsp hperiodSp hdimSmall
    hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget hmaskLog hidealLog
  unfold AllocatedProductSourceContract
  intro shiftSize sourceMesh hsourceMesh mesh K hK hSampling δideal hδideal hδideal1 hδe hRi f x hb Q instQ
  exact @hprevious sourceMesh hsourceMesh K hK (@hSampling) δideal hδideal hδideal1 hδe hRi x hb o Q instQ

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

def AllocatedProductRawCoverData (Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S (q.val : ℕ) r.val) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m Psp p₁ w v (E + 1))
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1) (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
  ∃ (d : ℕ) (hd : 0 < d),
    let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((Pbase + A) ^ A) ∧
  ∀ (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    ∀ (hmodulusSize : modulus ≤ Mk ^ (m + 1))
      (_hspatialPeriod : ∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection))
      (_hcoefficientPeriod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range),
    ∃ (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0),
    (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (jetRows j) (s j) (hA j) (1 / (Mk : ℝ))) ∧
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
    let refined := residueRefinedPeriod modulus q
    let index := allocatedRefinedPeriodIndex m hP hMkPsp hmodulusSize hXPsp hmodulus q hq hqPsp
    ∃ hRefined : 0 < refined,
    let : NeZero refined := ⟨hRefined.ne'⟩
    (∀ t, q t * modulus ∣ refined) ∧
    (refined : ℝ) ≤ Real.exp ((m + 1 : ℕ) * Psp + Fintype.card X * Psp) ∧
    ∃ hsize : ∀ a, (Fintype.card (Fin dim) + 1) * refined ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S) a,
    ∃ (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
    (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
    (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
      ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u jetRows j v) modulus = residue u r j) ∧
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
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (Z : ℝ) (_hZ : 1 / 2 ≤ Z),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let H := trimmedSpatialRootScale τ N q
    let point := physicalCubeRowSample U d fullRows poly hmem
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d
      (witnesses index) δ
    let wholeReference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    let weight := allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hMk selection hx
      N hW mesh base cells (physicalCubeSiteTest test)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ‖allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest test) Z poly hmem -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight r a z * target r (point (reconstruct r a.val z))) / (Z : ℂ)‖ ≤
      Real.exp (-E)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedEarlyGenuineSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

universe uX uJ

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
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
variable (d : ℕ) [NeZero d]
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

local notation "refined" => residueRefinedPeriod modulus q
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "H" => trimmedSpatialRootScale τ N q
local notation "factor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X)
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d radius positiveRadius
local notation "spatialCap" => allocatedSpatialCoefficientCap X selection M modulus mesh
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "residueLaw" => FiniteProbabilityWeights.fiberLaw (law) (principalResidueLabel refined)
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)
local notation "reconstruct" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base

local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets radius *
  (2 * ((2 : ℝ) ^ dim * (2 * (radius : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable {Dgeom cgeom : ℝ}
variable (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim)
  (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type)) Dgeom)
variable (hcgeom : 0 ≤ cgeom)
variable (hIgeom : ∀ j, (Fintype.card (I j) : ℝ) ≤ Dgeom)
variable (hngeom : ∀ j, (n j : ℝ) ≤ Dgeom)
variable (hCgeom : ∀ j, C j ≤ Real.exp cgeom)
variable (hsmall : ∀ j, R j ≤ allocatedProductChartRadius m Dgeom cgeom)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
variable (Vcov : Fin m → ℝ≥0) {Psrc Elog P : ℝ}
variable (hnum : AllocatedSourceNumerics B U b S D Vcov Psrc)
variable (hVcov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vcov j)
variable {Pearly : ℝ} (hPearly : 0 ≤ Pearly)
variable (hvarsEarly : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pearly)
local notation "Qbudget" => allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P
local notation "earlyFactor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  ((Pearly + 1) ^ dim) ^ Fintype.card X)

include hσ1 hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall hD hnum hVcov hPearly hvarsEarly in
theorem exists_allocated_early_genuine_source_comparison
    {Nt Vg Cc Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {L : ℝ≥0}
    (hgrid : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
      (a : {a // allocatedGridAxis (I := I) U b S.value a}),
      ((coverWitness r).expansion a).Bounds (Nt a) (Vg a) (Cc a) L (Hs a))
    {Ksample : ℕ} (hKsample : 2 ≤ Ksample)
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim Ksample rowTypes rows)
    (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {Rrank S₀ εs η : ℝ} (hS : 0 ≤ S₀) (hSP : S₀ ≤ Real.exp P)
    (hεs : 0 < εs) (hτP : 1 / τ ≤ Real.exp P) (hεsP : 1 / εs ≤ Real.exp P)
    (hstride : ∀ z, (q z : ℝ) ≤ S₀)
    (hsize : ∀ z, Real.exp ((Qbudget + Ksample) ^ Ksample) ≤ (N z : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun z => (N z : ℝ)) Rrank (U j) (p j))
    (hRrank : Real.exp ((Qbudget + Ksample) ^ Ksample) ≤ Rrank)
    (hη : 0 < η) (hElog : 0 ≤ Elog) (hηE : η⁻¹ ≤ Real.exp Elog)
    (hq : ∀ z, 0 < q z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hmargin : 3 + 2 * mesh ≤ 4)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hdimSmall : dim ≤ m + 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε ξ eδ eε : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (heδ : 0 ≤ eδ) (heε : 0 ≤ eε)
    (hδexp : (δ : ℝ)⁻¹ ≤ Real.exp eδ) (hεexp : ε⁻¹ ≤ Real.exp eε)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z) :
    let _ : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
      (a : {a // allocatedGridAxis (I := I) U b S.value a}) (k : ((coverWitness r).expansion a).Term),
      NeZero (((coverWitness r).expansion a).period k) :=
      fun r a k => ⟨((hgrid r a).period_pos k).ne'⟩
    let normalizedMesh : ℝ≥0 := ⟨mesh, hmesh.le⟩
    ∃ t : Fin M, kernelPeriodCandidate (m + 1) t ≤ M ^ (m + 1) ∧
      ∃ F : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
          (allocatedPrincipalSides B U b S) → AllocatedFiniteIdealData (Fin dim) I n,
      (∀ y₀, (F y₀).Bounds B U b S rowSets x y₀ refined d (kernelPeriodCandidate (m + 1) t)
        hb o bW hR δ ε (allocatedFiniteIdealInputLog m Dgeom eδ eε) (layerKernelIndexBound m M)) ∧
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))) r a v *
            allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d coverWitness δ r
              (physicalCubeRowSample U d rows p hm (reconstruct r a.val v))
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ((integerBoxCubeCount N dim : ℂ) *
              𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
                allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                  coverWitness hb o bW d x hM selection hx N hW normalizedMesh base cells p hm rr a
                  (kernelPeriodCandidate (m + 1) t) (F ((coverWitness rr).representative)).coefficient
                  (F ((coverWitness rr).representative)).factor test
                  ((physicalCubeParametersEquiv X dim).symm cube.val))
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (((layerKernelIndexBound m M : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
            coefficientDeckPeriodCap
              (fun j : Fin m => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)})
              Kcov (kernelPeriodCandidate (m + 1) t)) * ε) * (earlyFactor * (massCap + 2 * η + εs)) := by
  intro gridPeriod normalizedMesh
  obtain ⟨g, _, _, _, hsite, t, ht, F, hF, happrox⟩ :=
    exists_allocated_early_normalized_spatial_mixture
      (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (hσ1 := hσ1) (S := S)
      (X := X) (modulus := modulus) (q := q) (wholeReference := wholeReference)
      (coverWitness := coverWitness) (hb := hb) (o := o) (bW := bW) (d := d)
      (δ := δ) (x := x) (hM := hM) (selection := selection) (hx := hx) (N := N) (mesh := mesh)
      (base := base) (cells := cells) (p := p) (hm := hm) (C := C) (hC := hC) (hchart := hchart)
      (hgeom := hgeom) (hcgeom := hcgeom) (hIgeom := hIgeom) (hngeom := hngeom)
      (hCgeom := hCgeom) (hsmall := hsmall) (D := D) (hD := hD) (Vcov := Vcov)
      (hnum := hnum) (hVcov := hVcov) (hPearly := hPearly) (hvarsEarly := hvarsEarly)
      hgrid hKsample hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride hsize hrank hRrank
      hη hElog hηE hq hτ hmesh hperiod hp hdimSmall hδ hδ1 hε hξ heδ heε hδexp hεexp hZ
  refine ⟨t, ht, F, hF, ?_⟩
  intro V test htest
  let boxTest : Finset (Fin dim) → (X → ℝ) → ℂ :=
    fun s => integerBoxTestExtension N (test s)
  have hboxTest : ∀ s u, ‖boxTest s u‖ ≤ 1 :=
    fun s u => integerBoxTestExtension_norm_le_one N (test s) (htest s) u
  have hN (z : X) : 0 < N z := by
    exact_mod_cast (Real.exp_pos _).trans_le (hsize z)
  have hsmallCover (j : Fin m) : R j ≤ allocatedProductGridRadius (G := G) B rowSets C j :=
    (hsmall j).trans (allocatedProductChartRadius_le_charts B rowSets hgeom hcgeom hIgeom hngeom
      C hC hCgeom j).1
  have htarget :
      (fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (kernelPeriodCandidate (m + 1) t) (F ((coverWitness rr).representative)).coefficient
                (F ((coverWitness rr).representative)).factor boxTest v
        else 0) =
      (fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ((integerBoxCubeCount N dim : ℂ) *
              𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
                allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                  coverWitness hb o bW d x hM selection hx N hW normalizedMesh base cells p hm rr a
                  (kernelPeriodCandidate (m + 1) t) (F ((coverWitness rr).representative)).coefficient
                  (F ((coverWitness rr).representative)).factor test
                  ((physicalCubeParametersEquiv X dim).symm cube.val))
        else 0) := by
    funext r
    split_ifs with hr
    · apply Finset.sum_congr rfl
      intro a _
      apply congrArg (fun z : ℂ => (selectedResidueCellWeight q cells V a : ℂ) * z)
      calc
        _ = ∑ v ∈ spatialWindow H 4,
            allocatedRecenteredNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
              coverWitness hb o bW d x hM selection hx N hW normalizedMesh base cells p hm ⟨r, hr⟩ a
              (kernelPeriodCandidate (m + 1) t) (F ((coverWitness ⟨r, hr⟩).representative)).coefficient
              (F ((coverWitness ⟨r, hr⟩).representative)).factor boxTest v := by
          apply Finset.sum_congr rfl
          intro v _
          exact allocatedRecenteredMaskedSpatialApproximation_normalized (τ := τ)
            B U b hR S X modulus q wholeReference coverWitness hb o bW d g x hM selection hx
            N hW normalizedMesh base cells p hm ⟨r, hr⟩ a (kernelPeriodCandidate (m + 1) t)
            (F ((coverWitness ⟨r, hr⟩).representative)).coefficient
            (F ((coverWitness ⟨r, hr⟩).representative)).factor
            (hsite ⟨r, hr⟩) C hC hchart hsmallCover hN boxTest v
        _ = _ := allocatedNormalizedSpatial_sum_eq_genuine_cube_mean (τ := τ)
          B U b hR S X modulus q wholeReference coverWitness hb o bW d g x hM selection hx
          N hW normalizedMesh base cells p hm ⟨r, hr⟩ a (kernelPeriodCandidate (m + 1) t)
          (F ((coverWitness ⟨r, hr⟩).representative)).coefficient
          (F ((coverWitness ⟨r, hr⟩).representative)).factor
          (hsite ⟨r, hr⟩) C hC hchart hsmallCover hN hq hτ le_rfl hmesh hmargin test
    · rfl
  change ‖(residueLaw).complexMean _ - (residueLaw).complexMean _‖ ≤ _
  rw [← htarget]
  exact happrox boxTest hboxTest

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedBudgetedGenuineSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

def allocatedGenuineComparisonErrorLog {A : Type*} [Semiring A]
    (m : ℕ) (P D c s O E : A) : A :=
  s + allocatedFullGridCoefficientPreLog m D O + allocatedGenuineKernelErrorLog m D P +
    coefficientErrorVolumeLog P + allocatedProductCutoffMassLog m D c + E + 1

theorem allocatedGenuineComparisonErrorLog_nonneg (m : ℕ) {P D c s O E : ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hc : 0 ≤ c) (hs : 0 ≤ s) (hO : 0 ≤ O) (hE : 0 ≤ E) :
    0 ≤ allocatedGenuineComparisonErrorLog m P D c s O E := by
  have hkernel := allocatedGenuineKernelErrorLog_nonneg m hD hP
  have hmass := allocatedProductCutoffMassLog_nonneg m hD hc
  unfold allocatedGenuineComparisonErrorLog allocatedFullGridCoefficientPreLog coefficientErrorVolumeLog
  positivity

theorem exists_allocatedGenuineComparisonErrorLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {P D c s O E : ℝ},
      0 ≤ P → 0 ≤ D → 0 ≤ c → 0 ≤ s → 0 ≤ O → 0 ≤ E →
      allocatedGenuineComparisonErrorLog m P D c s O E ≤ (P + D + c + s + O + E + a) ^ a := by
  let poly : Polynomial ℕ := allocatedGenuineComparisonErrorLog m
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P D c s O E hP hD hc hs hO hE
  let T : ℝ := P + D + c + s + O + E
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPT : P ≤ T := by dsimp [T]; linarith
  have hDT : D ≤ T := by dsimp [T]; linarith
  have hcT : c ≤ T := by dsimp [T]; linarith
  have hsT : s ≤ T := by dsimp [T]; linarith
  have hOT : O ≤ T := by dsimp [T]; linarith
  have hET : E ≤ T := by dsimp [T]; linarith
  have hmono : allocatedGenuineComparisonErrorLog m P D c s O E ≤
      allocatedGenuineComparisonErrorLog m T T T T T T := by
    unfold allocatedGenuineComparisonErrorLog allocatedFullGridCoefficientPreLog
      allocatedGenuineKernelErrorLog coefficientErrorVolumeLog allocatedProductCutoffMassLog
      allocatedCutoffMassLog allocatedIdealCoverInputLog allocatedSiteCoefficientLog
    gcongr
  apply hmono.trans
  simpa [poly, allocatedGenuineComparisonErrorLog, allocatedFullGridCoefficientPreLog,
    allocatedGenuineKernelErrorLog, coefficientErrorVolumeLog, allocatedProductCutoffMassLog,
    allocatedCutoffMassLog, allocatedIdealCoverInputLog, allocatedSiteCoefficientLog,
    Polynomial.eval₂_pow] using hpoly T hT

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]

local notation "refined" => residueRefinedPeriod modulus q
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets radius *
  (2 * ((2 : ℝ) ^ dim * (2 * (radius : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

theorem allocatedGenuineComparison_error_bound
    {P D c s O E mesh Z η εs : ℝ} {M period : ℕ} (selection : Fin dim ↪ G)
    (hP : 0 ≤ P) (hDexp : D ≤ Real.exp P)
    (hdimP : ((dim + 1 : ℕ) : ℝ) ≤ P) (hX : (Fintype.card X : ℝ) ≤ P)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ D)
    (hc : 0 ≤ c) (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ D) (hn : ∀ j, (n j : ℝ) ≤ D)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCc : ∀ j, C j ≤ Real.exp c)
    (hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ D)
    {T V Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {L : ℝ≥0}
    (hgrid : ∀ r a, ((coverWitness r).expansion a).Bounds (T a) (V a) (Real.exp O) L (Hs a))
    (hO : 0 ≤ O) (hdim : dim ≤ m + 1) (hM : (M : ℝ) ≤ Real.exp P)
    (hperiod : period ≤ M ^ (m + 1))
    (hspatial : allocatedSpatialCoefficientCap X selection M modulus mesh ≤ Real.exp s)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1)
    (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2) :
    (allocatedSpatialCoefficientCap X selection M modulus mesh *
        allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness *
      (((layerKernelIndexBound m M : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
          coefficientDeckPeriodCap rowTypes Kcov period) *
        Real.exp (-allocatedGenuineComparisonErrorLog m P D c s O E)) *
      (((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
          ((D + 1) ^ dim) ^ Fintype.card X) * (massCap + 2 * η + εs))) / Z ≤ Real.exp (-E) := by
  have hgrid0 : 0 ≤ allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness := by
    apply FiniteProbabilityWeights.mean_nonneg
    intro r
    split_ifs
    · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    · exact le_rfl
  have hgridBound := (allocatedFullGrid_coefficient_pre_bound B U b S refined coverWitness
    hgrid hO hdim hgeom.axes).2
  have hkernel0 : 0 ≤ (layerKernelIndexBound m M : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
      coefficientDeckPeriodCap rowTypes Kcov period :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (coefficientDeckPeriodCap_nonneg _ _ _)
  have hkernel := allocatedGenuineKernelError_exp_bound I n rowTypes Kcov hgeom.nonneg hP hM
    hperiod hgeom.degree hgeom.axes hgeom.rows hKcov
  have hmass0 : 0 ≤ massCap + 2 * η + εs := by
    have hcap : 0 ≤ allocatedUniformGridVolumeCap B rowSets radius :=
      zero_le_one.trans (allocatedUniformGridVolumeCap_one_le B rowSets radius)
    positivity
  have hmass : massCap + 2 * η + εs ≤ Real.exp (allocatedProductCutoffMassLog m D c) := by
    simpa only [Fintype.card_fin] using allocatedProductCutoffMass_exp_bound B rowSets
      hgeom hvars hc hI hn C hC hCc hη1 hεs1
  exact allocatedEarlyGenuineError_exp_bound dim X hgeom.nonneg hP hDexp hdimP hX
    hgrid0 hkernel0 hmass0 hspatial hgridBound hkernel hmass hZ hZi

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

universe uX uJ

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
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
variable (d : ℕ) [NeZero d]
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

local notation "refined" => residueRefinedPeriod modulus q
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "H" => trimmedSpatialRootScale τ N q
local notation "factor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X)
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d radius positiveRadius
local notation "spatialCap" => allocatedSpatialCoefficientCap X selection M modulus mesh
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "residueLaw" => FiniteProbabilityWeights.fiberLaw (law) (principalResidueLabel refined)
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)
local notation "reconstruct" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base

local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets radius *
  (2 * ((2 : ℝ) ^ dim * (2 * (radius : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable {Dgeom cgeom : ℝ}
variable (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim)
  (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type)) Dgeom)
variable (hcgeom : 0 ≤ cgeom)
variable (hIgeom : ∀ j, (Fintype.card (I j) : ℝ) ≤ Dgeom)
variable (hngeom : ∀ j, (n j : ℝ) ≤ Dgeom)
variable (hCgeom : ∀ j, C j ≤ Real.exp cgeom)
variable (hsmall : ∀ j, R j ≤ allocatedProductChartRadius m Dgeom cgeom)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
variable (Vcov : Fin m → ℝ≥0) {Psrc Elog P : ℝ}
variable (hnum : AllocatedSourceNumerics B U b S D Vcov Psrc)
variable (hVcov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vcov j)
variable {Psp s O E Z : ℝ}
local notation "elog" => allocatedGenuineComparisonErrorLog m Psp Dgeom cgeom s O E
local notation "precision" => Real.exp (-elog)
local notation "Qbudget" => allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P

include hσ1 hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall hD hnum hVcov in
theorem exists_allocated_budgeted_genuine_source_comparison
    (hPsp : 0 ≤ Psp) (hDexp : Dgeom ≤ Real.exp Psp)
    (hdimP : ((dim + 1 : ℕ) : ℝ) ≤ Psp) (hXP : (Fintype.card X : ℝ) ≤ Psp)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Dgeom)
    (hKcov : ∀ j, (Fintype.card (Kcov j) : ℝ) ≤ Dgeom)
    (hs : 0 ≤ s) (hO : 0 ≤ O) (hE : 0 ≤ E) (hMP : (M : ℝ) ≤ Real.exp Psp)
    (hspatial : allocatedSpatialCoefficientCap X selection M modulus mesh ≤ Real.exp s)
    (hJoint : 0 < Z) (hJointInv : Z⁻¹ ≤ 2)
    {Nt Vg Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {L : ℝ≥0}
    (hgrid : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
      (a : {a // allocatedGridAxis (I := I) U b S.value a}),
      ((coverWitness r).expansion a).Bounds (Nt a) (Vg a) (Real.exp O) L (Hs a))
    {Ksample : ℕ} (hKsample : 2 ≤ Ksample)
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim Ksample rowTypes rows)
    (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {Rrank S₀ εs η : ℝ} (hS : 0 ≤ S₀) (hSP : S₀ ≤ Real.exp P)
    (hεs : 0 < εs) (hτP : 1 / τ ≤ Real.exp P) (hεsP : 1 / εs ≤ Real.exp P)
    (hstride : ∀ z, (q z : ℝ) ≤ S₀)
    (hsize : ∀ z, Real.exp ((Qbudget + Ksample) ^ Ksample) ≤ (N z : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun z => (N z : ℝ)) Rrank (U j) (p j))
    (hRrank : Real.exp ((Qbudget + Ksample) ^ Ksample) ≤ Rrank)
    (hη : 0 < η) (hη1 : η ≤ 1) (hεs1 : εs ≤ 1) (hElog : 0 ≤ Elog) (hηE : η⁻¹ ≤ Real.exp Elog)
    (hq : ∀ z, 0 < q z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hmargin : 3 + 2 * mesh ≤ 4)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hdimSmall : dim ≤ m + 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ξ eδ : ℝ} (hξ : 0 < ξ)
    (heδ : 0 ≤ eδ)
    (hδexp : (δ : ℝ)⁻¹ ≤ Real.exp eδ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z) :
    let _ : ∀ (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
      (a : {a // allocatedGridAxis (I := I) U b S.value a}) (k : ((coverWitness r).expansion a).Term),
      NeZero (((coverWitness r).expansion a).period k) :=
      fun r a k => ⟨((hgrid r a).period_pos k).ne'⟩
    let normalizedMesh : ℝ≥0 := ⟨mesh, hmesh.le⟩
    ∃ t : Fin M, kernelPeriodCandidate (m + 1) t ≤ M ^ (m + 1) ∧
      ∃ F : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
          (allocatedPrincipalSides B U b S) → AllocatedFiniteIdealData (Fin dim) I n,
      (∀ y₀, (F y₀).Bounds B U b S rowSets x y₀ refined d (kernelPeriodCandidate (m + 1) t)
        hb o bW hR δ precision (allocatedFiniteIdealInputLog m Dgeom eδ elog) (layerKernelIndexBound m M)) ∧
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest (fun s => integerBoxTestExtension N (test s))) r a v *
            allocatedProductFullGridResidueProfile B U b hR hσ S refined x hb o bW d coverWitness δ r
              (physicalCubeRowSample U d rows p hm (reconstruct r a.val v))
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ((integerBoxCubeCount N dim : ℂ) *
              𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
                allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                  coverWitness hb o bW d x hM selection hx N hW normalizedMesh base cells p hm rr a
                  (kernelPeriodCandidate (m + 1) t) (F ((coverWitness rr).representative)).coefficient
                  (F ((coverWitness rr).representative)).factor test
                  ((physicalCubeParametersEquiv X dim).symm cube.val))
        else 0
      ‖(residueLaw).complexMean source / (Z : ℂ) -
          (residueLaw).complexMean target / (Z : ℂ)‖ ≤ Real.exp (-E) := by
  intro gridPeriod normalizedMesh
  have helog : 0 ≤ elog := allocatedGenuineComparisonErrorLog_nonneg m
    hPsp hgeom.nonneg hcgeom hs hO hE
  have hprecision : precision⁻¹ ≤ Real.exp elog := by
    simp only [Real.exp_neg, inv_inv, le_refl]
  obtain ⟨t, ht, F, hF, happrox⟩ :=
    exists_allocated_early_genuine_source_comparison
      (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (hσ1 := hσ1) (S := S)
      (X := X) (modulus := modulus) (q := q) (wholeReference := wholeReference)
      (coverWitness := coverWitness) (hb := hb) (o := o) (bW := bW) (d := d)
      (δ := δ) (x := x) (hM := hM) (selection := selection) (hx := hx) (N := N) (mesh := mesh)
      (base := base) (cells := cells) (p := p) (hm := hm) (C := C) (hC := hC) (hchart := hchart)
      (hgeom := hgeom) (hcgeom := hcgeom) (hIgeom := hIgeom) (hngeom := hngeom)
      (hCgeom := hCgeom) (hsmall := hsmall) (D := D) (hD := hD) (Vcov := Vcov)
      (hnum := hnum) (hVcov := hVcov) (hPearly := hgeom.nonneg) (hvarsEarly := hvars)
      hgrid hKsample hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride hsize hrank hRrank
      hη hElog hηE hq hτ hmesh hmargin hperiod hp hdimSmall hδ hδ1 (Real.exp_pos _) hξ
      heδ helog hδexp hprecision hZ
  refine ⟨t, ht, F, hF, ?_⟩
  intro V test htest source target
  have hraw := happrox test htest
  have herror := allocatedGenuineComparison_error_bound (Kcov := Kcov) (E := E)
    B U b S X modulus q coverWitness selection hPsp hDexp hdimP hXP hgeom hvars
    hcgeom hIgeom hngeom C hC hCgeom hKcov hgrid hO hdimSmall hMP ht hspatial
    hη.le hη1 hεs.le hεs1 hJoint hJointInv
  have hnorm : ‖(Z : ℂ)‖ = Z := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJoint]
  rw [← sub_div, norm_div, hnorm]
  exact (div_le_div_of_nonneg_right hraw hJoint.le).trans herror

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedGenuineNativePartner
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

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
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ≥0) (base : X → ℤ)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
variable (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
variable (spatial : X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
variable (kg : ∀ i, ((coverWitness r).expansion i).Term)
variable (fi : (LayerSamplerAxis I n → ℝ) → ℂ) (s : Finset (Fin dim))
variable (gridLabel : ∀ i, ZMod (((coverWitness r).expansion i).period (kg i)))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "expansion" => AllocatedFullGridResidueWitness.expansion (coverWitness r)
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r.val)
local notation "directions" => allocatedPhysicalCubeDirections B U b S x (wholeReference r.val)
local notation "residue" => boundedColumnResidueRepresentative q a

noncomputable def allocatedRecenteredContinuousSiteFactor :
    ((X → ℝ) × (LayerSamplerAxis I n → ℝ)) → ℂ :=
  normalizedSiteTwistProduct
    (physicalResidueSpatialSmooth root directions base residue q 4 mesh
      (trimmedSpatialRootScale τ N q) (fun z => (N z : ℝ)) spatial s)
    (allocatedNormalizedGridIdealFactor B U b S expansion ig radius positiveRadius kg s gridLabel fi)

theorem nonneg_exp_sum_le_exp_add_one {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.exp A + Real.exp B ≤ Real.exp (A + B + 1) := by
  have ha : Real.exp A ≤ Real.exp (A + B) := Real.exp_le_exp.mpr (by linarith only [hB])
  have hb : Real.exp B ≤ Real.exp (A + B) := Real.exp_le_exp.mpr (by linarith only [hA])
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ 2 * Real.exp (A + B) := by linarith only [ha, hb]
    _ ≤ Real.exp 1 * Real.exp (A + B) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem allocatedRecenteredContinuousSiteFactor_pre_bounds
    (hR : ∀ j, 0 < R j)
    {T Vg Cg Hg : {i // allocatedGridAxis (I := I) U b S.value i} → ℝ} {L LI : ℝ≥0}
    (he : ∀ i, ((coverWitness r).expansion i).Bounds (T i) (Vg i) (Cg i) L (Hg i))
    (Q : ℝ≥0) (hQ : ∀ i, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig i).1 (ig i).2) : ℝ) + 1) ≤ Q)
    (hf : ∀ y, ‖fi y‖ ≤ 1)
    (hI : LipschitzWith LI (bufferedCoordinateProjection
      (allocatedGridAxis (I := I) U b S.value) radius positiveRadius fi))
    (hmesh : 0 < mesh) (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    {D eL eQ eI Pmesh EX ES Pτ : ℝ}
    (hD : 0 ≤ D) (heL : 0 ≤ eL) (heQ : 0 ≤ eQ) (heI : 0 ≤ eI)
    (hPmesh : 0 ≤ Pmesh) (hEX : 0 ≤ EX) (hES : 0 ≤ ES) (hPτ : 0 ≤ Pτ)
    (haxes : (Fintype.card {i // allocatedGridAxis (I := I) U b S.value i} : ℝ) ≤ D)
    (hL : (L : ℝ) ≤ Real.exp eL) (hQexp : (Q : ℝ) ≤ Real.exp eQ) (hIexp : (LI : ℝ) ≤ Real.exp eI)
    (hbox : (4 : ℝ) ≤ Real.exp Pmesh) (hinv : 1 / (mesh : ℝ) ≤ Real.exp Pmesh)
    (hX : (Fintype.card X : ℝ) ≤ Real.exp EX)
    (hS : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ Real.exp ES)
    (hτexp : 1 / τ ≤ Real.exp Pτ) :
    (∀ v, ‖allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
      coverWitness x N mesh base r a spatial kg fi s gridLabel v‖ ≤ 1) ∧
    LipschitzWith
      ⟨Real.exp (ES + EX + (3 * Pmesh + 6) + (Pτ + 8) + (D + eL + eQ + eI + 1) + 1),
        Real.exp_nonneg _⟩
      (allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
        coverWitness x N mesh base r a spatial kg fi s gridLabel) := by
  let Lscale : ℝ≥0 := ⟨8 / τ, div_nonneg (by norm_num) hτ.le⟩
  have hscale (z : X) : |(N z : ℝ) / ((q z : ℝ) * trimmedSpatialRootScale τ N q z)| ≤ Lscale := by
    rw [trimmedSpatialRootScale_normalized_ratio N q hτ hN hq z]
    exact (abs_of_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hτ.le)).le
  have hscaleExp : (Lscale : ℝ) ≤ Real.exp (Pτ + 8) := by
    change 8 / τ ≤ _
    calc
      _ = 8 * (1 / τ) := by ring
      _ ≤ 8 * Real.exp Pτ := mul_le_mul_of_nonneg_left hτexp (by norm_num)
      _ ≤ Real.exp 8 * Real.exp Pτ := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsp := physicalResidueSpatialSmooth_bounds root directions base residue q 4 mesh
    (trimmedSpatialRootScale τ N q) (fun z => (N z : ℝ)) spatial s hmesh hscale
  have hspL := physicalResidueSpatialSmooth_pre_lipschitz root directions base residue q 4 mesh
    (trimmedSpatialRootScale τ N q) (fun z => (N z : ℝ)) spatial s hmesh hscale
    hPmesh (by norm_num) hbox hinv hX hS hscaleExp
  have hgrid := allocatedNormalizedGridIdealFactor_bounds B U b S expansion ig radius positiveRadius
    kg s gridLabel fi hR he Q hQ hf hI
  have hgridL := allocatedNormalizedGridIdealFactor_pre_lipschitz B U b S expansion ig radius positiveRadius
    kg s gridLabel fi hR he Q hQ hf hI hD heL heQ heI haxes hL hQexp hIexp
  have hprod := normalizedSiteTwistProduct_bounds _ _ hspL hgridL hsp.1 hgrid.1
  refine ⟨hprod.1, hprod.2.weaken ?_⟩
  apply NNReal.coe_le_coe.mp
  exact nonneg_exp_sum_le_exp_add_one (by positivity) (by positivity)

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (period : ℕ)
variable (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))

local notation "common" => siteTwistCommonModulus modulus q expansion kg period

theorem allocatedRecenteredNormalizedSiteFactor_continuous (u : X → ℤ) :
    allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
      hb o bW d x N mesh base p hm r a period spatial kg label fi s gridLabel u =
    restrictedComplexChartDensity (mixedCoveredJetChart (O := fun _ => Unit) U o b hb bW d)
      (mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeSmallBox (J j))) 1
      (fun w =>
        allocatedCommonResidueMask expansion kg ig root directions base residue q 4 mesh
          (siteTwistCommonModulus_spatial_dvd modulus q expansion kg period)
          (siteTwistCommonModulus_grid_dvd modulus q expansion kg period)
          (siteTwistCommonModulus_ideal_dvd modulus q expansion kg period)
          spatial s label gridLabel (fun z => (u z : ZMod common)) (mixedCoveredSiteResidue d common w) *
        allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
          coverWitness x N mesh base r a spatial kg fi s gridLabel
          ((fun z => (u z : ℝ) / N z), allocatedFullMixedSiteValue (R := R) U b
            (fun j => mixedArrayRegroup (I j) (Fin (n j)) Unit (w.1 j) ())))
      (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ))) := by
  rfl

theorem allocatedRecenteredNormalizedSiteFactor_norm_le
    (hf : ∀ v, ‖allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q
      wholeReference coverWitness x N mesh base r a spatial kg fi s gridLabel v‖ ≤ 1)
    (u : X → ℤ) :
    ‖allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
      hb o bW d x N mesh base p hm r a period spatial kg label fi s gridLabel u‖ ≤ 1 := by
  rw [allocatedRecenteredNormalizedSiteFactor_continuous]
  apply restrictedComplexChartDensity_norm_le _ _
    (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Set.Subset.rfl)) _ zero_le_one
  intro w
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hf _)
  exact allocatedCommonResidueMask_norm expansion kg ig root directions base residue q 4 mesh
    (siteTwistCommonModulus_spatial_dvd modulus q expansion kg period)
    (siteTwistCommonModulus_grid_dvd modulus q expansion kg period)
    (siteTwistCommonModulus_ideal_dvd modulus q expansion kg period)
    spatial s label gridLabel _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ≥0) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) (a : cells)

local notation "refined" => residueRefinedPeriod modulus q
local notation "terms" => (X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "point" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r.val a.val
local notation "volume" => ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
  (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
local notation "coeff" => allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh
local notation "twist" => allocatedRecenteredSpatialTwist (τ := τ) B U b S X modulus q wholeReference x N mesh base

variable (period : ℕ) [NeZero period]
variable {K : Type*} [Fintype K] (cI : K → ℂ)
variable (fI : K → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets

variable [∀ (i : {i // allocatedGridAxis (I := I) U b S.value i})
  (ki : ((coverWitness r).expansion i).Term), NeZero (((coverWitness r).expansion i).period ki)]

local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "ambient" => allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q
  wholeReference coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI
local notation "recentered" => allocatedRecenteredNormalizedSpatialApproximation (τ := τ) B U b S X modulus q
  wholeReference coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI

theorem allocated_genuine_cube_expansion [DecidableEq X]
    (hunit : ∀ spatial kg k s gridLabel z,
      ‖allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S X modulus q wholeReference
        coverWitness x N mesh base r a.val spatial kg (fI k s) s gridLabel z‖ ≤ 1) :
    let Index := Σ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
      (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))) ×
        K × (Finset (Fin dim) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)))
    letI : Fintype Index := by
      letI : Fintype (terms × (∀ i, ((coverWitness r).expansion i).Term)) := inferInstance
      letI : ∀ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
          Fintype ((Finset (Fin dim) →
            ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))) ×
            K × (Finset (Fin dim) → ∀ i,
              ZMod (((coverWitness r).expansion i).period (t.2 i)))) := fun t => inferInstance
      dsimp only [Index]
      infer_instance
    let raw := fun t label k =>
      (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2 *
        allocatedProductMaskedIdealCoefficient B U b S rowSets x
          (coverWitness r).representative refined d period cI label k
    let c : Index → ℂ := fun i => (integerBoxCubeCount N dim : ℂ) * raw i.1 i.2.1 i.2.2.1
    let Ψ : Index → Finset (Fin dim) → (X → ℤ) → ℂ := fun i s u =>
      allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
        hb o bW d x N mesh base p hm r a.val period i.1.1 i.1.2 (i.2.1 s) (fI i.2.2.1 s) s
        (i.2.2.2 s) u
    (∀ i s u, ‖Ψ i s u‖ ≤ 1) ∧
    (∑ i, ‖c i‖) = (integerBoxCubeCount N dim : ℝ) *
      ∑ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
        ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)),
          ∑ k : K,
            ∑ _gridLabel : Finset (Fin dim) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)),
              ‖raw t label k‖ ∧
    ∀ test : Finset (Fin dim) → (X → ℝ) → ℂ,
      (integerBoxCubeCount N dim : ℂ) *
        (𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
          ambient test ((physicalCubeParametersEquiv X dim).symm cube.val)) =
        ∑ i, c i * (𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
          let u := (physicalCubeParametersEquiv X dim).symm cube.val
          ∏ s, test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
            Ψ i s (physicalCubeVertexValue u s)) := by
  intro Index raw c Ψ
  refine ⟨?_, ?_, ?_⟩
  · intro i s u
    exact allocatedRecenteredNormalizedSiteFactor_norm_le B U b S X modulus q wholeReference
      coverWitness x N mesh base r a.val i.1.1 i.1.2 (fI i.2.2.1 s) s (i.2.2.2 s)
      hb o bW d p hm period (i.2.1 s) (hunit _ _ _ _ _) u
  · simp only [Index, c, Fintype.sum_sigma, Fintype.sum_prod_type, norm_mul,
      Complex.norm_natCast, Finset.mul_sum]
  · intro test
    simpa only [Index, c, Ψ, raw, Fintype.sum_sigma, Fintype.sum_prod_type] using
      allocatedAmbientNormalizedSpatialApproximation_mixture B U b S X modulus q wholeReference
        coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI test

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m s nX : ℕ}
variable {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (modulus : ℕ) [NeZero modulus] (q : (Fin nX) → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin (s + 1)) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin (s + 1)) (allocatedPrincipalSides B U b S))
variable (coverWitness : (r : AllocatedPositiveResidue (dim := (s + 1)) B U b S (residueRefinedPeriod modulus q)) →
  AllocatedFullGridResidueWitness (dim := (s + 1)) B U b S (residueRefinedPeriod modulus q) r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : (r : AllocatedPositiveResidue (dim := (s + 1)) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin (s + 1)) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin (s + 1)) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin (s + 1) ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : (Fin nX) → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ≥0) (base : (Fin nX) → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) q))
variable (p : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (r : AllocatedPositiveResidue (dim := (s + 1)) B U b S (residueRefinedPeriod modulus q)) (a : cells)

local notation "refined" => residueRefinedPeriod modulus q
local notation "terms" => ((Fin nX) → SpatialSiteLabel (Fin (s + 1)) modulus 4 mesh)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
local notation "point" => allocatedWholeResidueReconstruction B U b S (Fin nX) modulus q wholeReference x base r.val a.val
local notation "volume" => ∏ z, ∏ i, physicalSpatialOutputScale (Fin (s + 1))
  (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
local notation "coeff" => allocatedSpatialExpansionCoefficient B U b S x (Fin nX) hM selection hx modulus hW mesh
local notation "twist" => allocatedRecenteredSpatialTwist (τ := τ) B U b S (Fin nX) modulus q wholeReference x N mesh base

variable (period : ℕ) [NeZero period]
variable {K : Type} [Fintype K] (cI : K → ℂ)
variable (fI : K → Finset (Fin (s + 1)) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets

variable [∀ (i : {i // allocatedGridAxis (I := I) U b S.value i})
  (ki : ((coverWitness r).expansion i).Term), NeZero (((coverWitness r).expansion i).period ki)]

local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "ambient" => allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S (Fin nX) modulus q
  wholeReference coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI
local notation "recentered" => allocatedRecenteredNormalizedSpatialApproximation (τ := τ) B U b S (Fin nX) modulus q
  wholeReference coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem allocated_genuine_cube_native_partner [∀ z, NeZero (N z)]
    (hunit : ∀ spatial kg k site gridLabel z,
      ‖allocatedRecenteredContinuousSiteFactor (τ := τ) B U b S (Fin nX) modulus q wholeReference
        coverWitness x N mesh base r a.val spatial kg (fI k site) site gridLabel z‖ ≤ 1)
    {budget Z : ℝ} (hbudget : 0 ≤ budget) (hdimension : (nX : ℝ) ≤ budget) (hZ : 0 < Z)
    (hmass : (integerBoxCubeCount N (s + 1) : ℝ) *
      (∑ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
        ∑ label : Finset (Fin (s + 1)) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)),
          ∑ k : K,
            ∑ _gridLabel : Finset (Fin (s + 1)) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)),
              ‖(coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
                coverSiteCoefficient (coverWitness r).expansion t.2 *
                allocatedProductMaskedIdealCoefficient B U b S rowSets x
                  (coverWitness r).representative refined d period cI label k‖) / Z ≤ Real.exp budget)
    (f : ((Fin nX) → ℤ) → ℂ) (hf : ∀ u ∈ integerBox N, ‖f u‖ ≤ 1)
    (hpositive : Real.exp (-budget) ≤
      (((integerBoxCubeCount N (s + 1) : ℂ) *
        (𝔼 cube : SupportedCube (s + 1) (integerBox N : Set ((Fin nX) → ℤ)),
          ambient (fun site y => conjugationPower site.card (f (fun z => ⌊y z⌋)))
            ((physicalCubeParametersEquiv (Fin nX) (s + 1)).symm cube.val))) / (Z : ℂ)).re) :
    ∃ (spatial : terms) (kg : ∀ i, ((coverWitness r).expansion i).Term)
      (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))
      (k : K) (gridLabel : ∀ i, ZMod (((coverWitness r).expansion i).period (kg i)))
      (V : NativeSampleCorrelation (fun _ : (Fin nX) => 1) s
        ((budget + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))
        (integerBox N) id
        (fun u => f u * allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S (Fin nX) modulus q
          wholeReference coverWitness hb o bW d x N mesh base p hm r a.val period
          spatial kg label (fI k ∅) ∅ gridLabel u)),
      V.test.normBound ≤ 1 := by
  let Index := Σ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
    (Finset (Fin (s + 1)) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))) ×
      K × (Finset (Fin (s + 1)) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)))
  let : Fintype Index := by
    letI : Fintype (terms × (∀ i, ((coverWitness r).expansion i).Term)) := inferInstance
    letI : ∀ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
        Fintype ((Finset (Fin (s + 1)) →
          ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))) ×
          K × (Finset (Fin (s + 1)) → ∀ i,
            ZMod (((coverWitness r).expansion i).period (t.2 i)))) := fun t => inferInstance
    dsimp only [Index]
    infer_instance
  let raw := fun (t : terms × (∀ i, ((coverWitness r).expansion i).Term))
      (label : Finset (Fin (s + 1)) →
        ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))) (k : K) =>
    (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
      coverSiteCoefficient (coverWitness r).expansion t.2 *
      allocatedProductMaskedIdealCoefficient B U b S rowSets x
        (coverWitness r).representative refined d period cI label k
  let c : Index → ℂ := fun i => (integerBoxCubeCount N (s + 1) : ℂ) * raw i.1 i.2.1 i.2.2.1
  let Ψ : Index → Finset (Fin (s + 1)) → ((Fin nX) → ℤ) → ℂ := fun i s u =>
    allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S (Fin nX) modulus q wholeReference coverWitness
      hb o bW d x N mesh base p hm r a.val period i.1.1 i.1.2 (i.2.1 s) (fI i.2.2.1 s) s
      (i.2.2.2 s) u
  have hexp := allocated_genuine_cube_expansion B U b S (Fin nX) modulus q wholeReference
    coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI hunit
  change (∀ i site u, ‖Ψ i site u‖ ≤ 1) ∧
    (∑ i, ‖c i‖) = _ ∧ _ at hexp
  rcases hexp with ⟨hΨ, hcoeff, hexp⟩
  let normalized : Index → ℂ := fun i => c i / (Z : ℂ)
  have hnormalized : (∑ i, ‖normalized i‖) ≤ Real.exp budget := by
    simp only [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le,
      ← Finset.sum_div, hcoeff]
    exact hmass
  let test : Finset (Fin (s + 1)) → ((Fin nX) → ℝ) → ℂ :=
    fun site y => conjugationPower site.card (f (fun z => ⌊y z⌋))
  have hvalue := hexp test
  simp only [test, Int.floor_intCast] at hvalue
  let z : ℂ := ((integerBoxCubeCount N (s + 1) : ℂ) *
    (𝔼 cube : SupportedCube (s + 1) (integerBox N : Set ((Fin nX) → ℤ)),
      ambient test ((physicalCubeParametersEquiv (Fin nX) (s + 1)).symm cube.val))) / (Z : ℂ)
  have herr : ‖z - ∑ i, normalized i *
      (𝔼 cube : SupportedCube (s + 1) (integerBox N : Set ((Fin nX) → ℤ)),
        let u := (physicalCubeParametersEquiv (Fin nX) (s + 1)).symm cube.val
        ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
          Ψ i site (physicalCubeVertexValue u site))‖ ≤ Real.exp (-budget) / 2 := by
    dsimp only [z]
    rw [hvalue]
    simp only [normalized, c, raw, Ψ, div_mul_eq_mul_div, ← Finset.sum_div]
    refine (le_of_eq ?_).trans (half_pos (Real.exp_pos (-budget))).le
    rw [norm_eq_zero, sub_eq_zero]
  obtain ⟨i, V, hV, _⟩ := (Classical.choose_spec
    (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s)).2
    N budget hbudget hdimension f normalized Ψ hf (fun i site u _ => hΨ i site u)
    hnormalized z hpositive herr
  exact ⟨i.1.1, i.1.2, i.2.1 ∅, i.2.2.1, i.2.2.2 ∅, V, hV⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSupportedSlicedAmbientGrid
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value

theorem exists_allocated_grid_mean_ambient_factor
    {A : Type*} [Fintype A] (p : FiniteProbabilityWeights A)
    (us : A → PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U b S))
    (C : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖) :
    let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
    let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    ∃ g : (JetAmbientIndex O J → UnitAddCircle) → ℝ,
      LipschitzWith ((Fintype.card {a // grid a} * (D * (2 * K ^ 2))) *
        (∑ j, C j * Fintype.card (J j))) g ∧
      (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U b S))
        (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
        (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (d : ℕ) [NeZero d] (z : MixedCoveredJetSource I O Q n d),
        z ∈ mixedCoveredJetRegion U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)) →
        g (coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z)) =
          p.mean (fun a => allocatedGridJetDensity B U b hR hσ S x (us a) v rows
            (fun a => coefficientJetAxisEquiv O I n z.1 a.val)) := by
  intro K D
  have hex (a : A) := exists_allocated_ambient_grid_factor_uniform
    B U b hR hσ S (us a) rows o C hC
  choose g hg hgb hgv using hex
  refine ⟨fun z => p.mean (fun a => g a z), p.mean_lipschitz_uniform _ hg, ?_, ?_⟩
  · intro z
    exact ⟨p.mean_nonneg (fun a => (hgb a z).1),
      (p.mean_mono (fun a => (hgb a z).2)).trans_eq (p.mean_const 1)⟩
  · intro x v hb Q _ bW d _ z hz
    unfold FiniteProbabilityWeights.mean
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (fun t : ℝ => p.weight a * t)
      (allocatedAmbientGridFactor_chart B U b hR hσ S (us a) rows o (g a) (hgv a) x v hb bW d z hz)

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem exists_allocated_grid_times_ambient_lift
    (gridDensity : AllocatedFrozenJetRows B U b S O → ℝ)
    (g : (JetAmbientIndex O J → UnitAddCircle) → ℝ) {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (hgb : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1)
    (hgv : ∀ z : MixedCoveredJetSource I O Q n d,
      z ∈ mixedCoveredJetRegion U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)) →
      g (coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z)) =
        gridDensity ((coefficientJetAxisSplit O I n grid z.1).1))
    (model : EuclideanJetLayers U O → ℂ)
    (F : (JetAmbientIndex O J → UnitAddCircle) → ℂ) {Lf Cf : ℝ≥0}
    (hF : LipschitzWith Lf F) (hFb : ∀ z, ‖F z‖ ≤ Cf)
    (hFv : ∀ y, model y = F (coveredJetAmbientTorus U 1 y))
    (hzero : ∀ y, y ∉ mixedCoveredJetChart U o b hb bW d ''
      mixedCoveredJetRegion U o b d (fun j _ => standardLatticeClosedQuarterBox (J j)) → model y = 0) :
    ∃ G : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
      LipschitzWith (Cf * (Lg * d) + Lf) G ∧ (∀ z, ‖G z‖ ≤ Cf) ∧
      ∀ y, model y * (allocatedChartGridMultiplier B U b S O hb o bW d gridDensity y : ℂ) =
        G (coveredJetAmbientTorus U 1 y) := by
  have hgC : LipschitzWith (Lg * d)
      (fun z : JetAmbientIndex O J → UnitAddCircle => (g (d • z) : ℂ)) := by
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp (hg.comp (ambient_nsmul_lipschitz d))
  have hgbC (z : JetAmbientIndex O J → UnitAddCircle) : ‖(g (d • z) : ℂ)‖ ≤ (1 : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgb _).1]
    exact (hgb _).2
  refine ⟨fun z => F z * (g (d • z) : ℂ), ?_, ?_, ?_⟩
  · simpa only [one_mul] using lipschitz_mul_of_bounds _ _ hF hgC hFb hgbC
  · intro z
    rw [norm_mul]
    exact (mul_le_mul (hFb z) (hgbC z) (norm_nonneg _) (NNReal.coe_nonneg _)).trans_eq (mul_one _)
  · intro y
    dsimp only
    by_cases hy : y ∈ mixedCoveredJetChart U o b hb bW d ''
        mixedCoveredJetRegion U o b d (fun j _ => standardLatticeClosedQuarterBox (J j))
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [← coveredJetAmbientTorus_nsmul_output, hgv z hz,
        allocatedChartGridMultiplier_apply B U b S O hb o bW d gridDensity z hz, hFv]
    · rw [← hFv, hzero y hy, zero_mul, zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid
local notation "height" => (fun a : gridAxes => basisAxisScale (b (Sigma.fst (ig a))) (Sigma.snd (ig a)))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (u₀ : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (hu₀ : ((containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (allocatedGridAxis (I := I) U b S.value))).weight u₀ ≠ 0)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]
variable (hperiod : ∀ j, integerScalarLattice ((fun j : Fin m => {t : Finset α // t ∈ rowSets j}) j) (q : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) ((fun j => (Subtype.val : rowSets j → Finset α)) j)).mulVecLin.range)
local notation "root" u => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀)
local notation "dirs" u => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)
local notation "residue" u:max => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) q)

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "quarter" => (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter
local notation "y₀" => principalAxisJoin grid u₀ v₀
local notation "gridDensity" => allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x

include v₀ in
theorem exists_allocated_supported_sliced_ambient_grid
    (C : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖) :
    let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
    let D := Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)
    ∃ g : (JetAmbientIndex rowTypes J → UnitAddCircle) → ℝ,
      LipschitzWith ((Fintype.card gridAxes * (D * (2 * K ^ 2))) *
        (∑ j, C j * Fintype.card (J j))) g ∧
      (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ z : MixedCoveredJetSource I rowTypes Q n d, z ∈ region →
        g (coveredJetAmbientTorus U d (chart z)) =
          gridDensity ((coefficientJetAxisSplit rowTypes I n grid z.1).1) := by
  classical
  intro K D
  obtain ⟨g, hg, hgb, hgv⟩ := exists_allocated_grid_mean_ambient_factor
    B U b hR hσ S rows o gridLaw id C hC
  refine ⟨g, hg, hgb, ?_⟩
  intro z hz
  exact (hgv x v₀ hb bW d z hz).trans
    (allocatedSupportedSlicedFullGridDensity_mean B U b hR hσ S rowSets H step c hH hsubset q r hcell
      x v₀ _)

include hu₀ hperiod in

theorem allocatedSupportedSlicedProfile_ambient_surrogate_error
    (f : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    (rad : ℝ≥0) (hrad : 0 < rad)
    (g : (JetAmbientIndex rowTypes J → UnitAddCircle) → ℝ)
    (hgb : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1)
    (hgv : ∀ z : MixedCoveredJetSource I rowTypes Q n d, z ∈ region →
      g (coveredJetAmbientTorus U d (chart z)) =
        gridDensity ((coefficientJetAxisSplit rowTypes I n grid z.1).1))
    (model : EuclideanJetLayers U rowTypes → ℂ)
    (F : (JetAmbientIndex rowTypes J → UnitAddCircle) → ℂ)
    (hFv : ∀ y, model y = F (coveredJetAmbientTorus U 1 y))
    (hzero : ∀ y, y ∉ chart '' region → model y = 0)
    {η : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ y, ‖allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f y -
      model y‖ ≤ η)
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad y *
      ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
        (principalAxisJoin grid u v₀) q f y) : ℂ) -
      (allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
        F (coveredJetAmbientTorus U 1 y) * (g (coveredJetAmbientTorus U d y) : ℂ)‖ ≤
      allocatedFullGridNaturalVolume B U b S rowSets * η := by
  let N : ℂ := (allocatedFullGridNaturalVolume B U b S rowSets : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).ne'
  have hNnorm : ‖N‖ = allocatedFullGridNaturalVolume B U b S rowSets := by
    rw [Complex.norm_real, Real.norm_of_nonneg (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).le]
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedSupportedSlicedMaskedProfile_chart_mean B U b hR hσ S rowSets
      H step c hH hsubset q r hcell x u₀ hu₀ v₀ Q d hperiod hb o bW f z hz,
      Complex.ofReal_mul, ← hFv, hgv z hz]
    have heq : allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad (chart z) *
        ((gridDensity (allocatedFullGridRowsOfMixed B U b S rowSets z.1) : ℂ) *
          (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) : ℂ)) -
        N * model (chart z) * (gridDensity ((coefficientJetAxisSplit rowTypes I n grid z.1).1) : ℂ) =
        N * (allocatedProductFullGridPrefactor B U b S rowSets d rad hrad x hb o bW q y₀ f (chart z) -
          model (chart z)) * (gridDensity ((coefficientJetAxisSplit rowTypes I n grid z.1).1) : ℂ) := by
      unfold allocatedProductFullGridPrefactor
      let cv := allocatedProductSiteCutoff B U b S rowSets o hb bW d rad hrad (chart z)
      let wv : ℂ := allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z)
      let gv : ℂ := gridDensity ((coefficientJetAxisSplit rowTypes I n grid z.1).1)
      change cv * (gv * wv) - N * model (chart z) * gv =
        N * (cv * (1 / N * wv) - model (chart z)) * gv
      field_simp
    rw [heq, norm_mul, norm_mul, hNnorm]
    have hg1 : ‖(gridDensity ((coefficientJetAxisSplit rowTypes I n grid z.1).1) : ℂ)‖ ≤ 1 := by
      rw [← hgv z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgb _).1]
      exact (hgb _).2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (happrox _) (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).le)
      hg1 (norm_nonneg _) (mul_nonneg (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).le hη)).trans_eq (mul_one _)
  · have hpzero (u) : allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
        (principalAxisJoin grid u v₀) q f y = 0 := by
      unfold allocatedWholeMaskedCoveredProfile allocatedCoveredProfileDensity
      exact restrictedChartDensity_zero _ _ _ _ hy
    rw [← hFv, hzero y hy]
    simp only [hpzero, FiniteProbabilityWeights.mean_const, Complex.ofReal_zero,
      mul_zero, zero_mul, sub_self, norm_zero]
    exact mul_nonneg (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).le hη

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.EarlyAllocatedAffineL1Scales
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j a, (rows j a).card ≤ j.val + 1)

include hrows hcard in
theorem exists_early_allocated_affine_l1_scales
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ target Pk F Tmod D : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (htarget : 0 ≤ target) (hPk : 0 ≤ Pk) (hF : 0 ≤ F) (hTmod : 0 ≤ Tmod)
    (hδF : (δ / 2)⁻¹ ≤ Real.exp F) :
    let maskLog := D * ((m * 2 ^ (m + 1) : ℕ) * Pk)
    let E := target + maskLog + 5
    let η := Real.exp (-E)
    let Prho := 2 * affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F + 2
    let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1) (A : ℝ) (T : ℝ) E F
    let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
    0 ≤ Prho ∧ 0 ≤ Ptail ∧
    ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ partition, 0 < ρ partition ∧ ρ partition ≤ 1 ∧ (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho) ∧
    ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
      t⁻¹ ≤ Real.exp Ptail ∧
      AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B rows δ η ρ t htone ∧
      ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        (R : Fin m → ℝ), (∀ j, 0 < R j) →
        ∀ {p : ℝ}, 0 ≤ p → (∀ j, (R j)⁻¹ ≤ Real.exp p) →
        let P := p + Ptail
        ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => t),
          (∀ j, (R j)⁻¹ ≤ Real.exp P) ∧ (∀ j : Fin m, ((fun _ => t) j)⁻¹ ≤ Real.exp P) ∧
          Real.exp (allocatedAffineLengthLog m D P Prho Pk target F Tmod) ≤ S.value ∧
          (S.value : ℝ) ≤ Real.exp ((D + P + Prho + Pk + target + F + Tmod + K) ^ K) := by
  intro maskLog E η Prho Ptail K
  have hD := hdim.nonneg
  have hm : 0 ≤ maskLog := by dsimp [maskLog]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcoeff : 0 ≤ affineProfileCoefficientEnvelope D (A : ℝ) (T : ℝ) := by
    unfold affineProfileCoefficientEnvelope; positivity
  have hinput : 0 ≤ affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F :=
    jointAffineSourceEnvelope_nonneg hD hcoeff (by positivity) hF
  have hr : 0 ≤ Prho := by dsimp [Prho]; positivity
  have htail : 0 ≤ Ptail := by
    dsimp [Ptail, affineProfileToleranceEnvelope]
    positivity
  obtain ⟨ρ, hρ, _, t, ht, htone, htlog, _, hs⟩ :=
    exists_early_allocated_affine_bounded_source.{uJ,uQ} B rows hrows hcard ψ hψ hrange hzero hone
      A T hLip hTransition block hblock hdim hδ hδone htarget hm hF hδF
  refine ⟨hr, htail, ρ, ?_, t, ht, htone, htlog, hs, ?_⟩
  · intro partition
    refine ⟨(hρ partition).1, (hρ partition).2.1, ?_⟩
    have hlow := (hρ partition).2.2
    rw [Real.exp_neg] at hlow
    exact (inv_le_comm₀ (show 0 < (ρ partition : ℝ) from (hρ partition).1) (Real.exp_pos Prho)).mpr hlow
  · intro J _ U basis R hR p hp hRi P
    have hP : 0 ≤ P := add_nonneg hp htail
    have hRbound (j) : (R j)⁻¹ ≤ Real.exp P :=
      (hRi j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right htail))
    have htbound : t⁻¹ ≤ Real.exp P :=
      htlog.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hp))
    let S := allocatedAffineScale (G := G) B U basis hR (fun _ => ht) D P Prho Pk target F Tmod
    refine ⟨S, hRbound, fun _ => htbound,
      allocatedAffineScale_lower B U basis hR (fun _ => ht) D P Prho Pk target F Tmod, ?_⟩
    exact (allocatedAffineScale_upper B U basis hR (fun _ => ht) hdim hP hr hPk htarget hF hTmod
      hRbound (fun _ => htbound)).trans (Real.exp_le_exp.mpr
        ((Classical.choose_spec (exists_allocatedAffineScaleLog_bound m)).2
          D P Prho Pk target F Tmod hD hP hr hPk htarget hF hTmod))

end Erdos3.VectorPolynomial

end

end OAI
end

