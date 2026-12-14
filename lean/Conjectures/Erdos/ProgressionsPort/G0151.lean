import Conjectures.Erdos.ProgressionsPort.G0148
import Conjectures.Erdos.ProgressionsPort.G0149

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFullGridSpatialWeighted
noncomputable section
namespace OAI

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
theorem allocated_full_grid_weighted_sampled_error :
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
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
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
    {R₁ S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P₀) (_hεP : 1 / ε ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      ∀ (Cweight : ℝ), 0 ≤ Cweight →
      ∀ weight : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
          (Option (Fin dim) × X → ℤ) → ℂ,
      (∀ r z, ‖weight r z‖ ≤ Cweight) →
      let sample := fun z : Option (Fin dim) × X → ℤ =>
        physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)
      let error := fun z : Option (Fin dim) × X → ℤ =>
        law.complexMean (fun y₀ => weight (principalResidueLabel q y₀) z *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f (sample z) : ℂ)) -
        (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => weight r z * target r (sample z))
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Cweight * (mass + 2 * δFourier + ε) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Cweight * (mass + 2 * δFourier + ε) := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP law target mass
  let sample := fun z : Option (Fin dim) × X → ℤ =>
    physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)
  let source := fun (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S)) (z : Option (Fin dim) × X → ℤ) =>
    (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f (sample z) : ℂ)
  let targetSample := fun r (z : Option (Fin dim) × X → ℤ) => target r (sample z)
  have hlocal (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)
      (hr : 0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
        selectedResidueDensityMass stride cells W
          (fun z => ‖(law.condition _ hr).complexMean (fun y => source y z) - targetSample r z‖)
          ≤ mass + 2 * δFourier + ε := by
    let rr : AllocatedPositiveResidue (dim := dim) B U b S q := ⟨r, hr⟩
    have hc := @hWitness rr
    dsimp only [AllocatedFullGridResidueSampling] at hc
    obtain ⟨hZ, hbound⟩ := @hc K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb
      (hmask (witnesses rr).representative) hperiod C V hC hV
      X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
      hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
      δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
    refine ⟨hZ, ?_⟩
    have hid := allocatedSupportedFullGridResidueProfile_error B U b hR hσ S q x hb o bW d f witnesses rr
    have hfun :
        (fun z => ‖(law.condition _ hr).complexMean (fun y => source y z) - targetSample r z‖) =
        (fun z => ‖allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
          hb o bW d q (witnesses rr).representative (witnesses rr).positive
          (fun _ => True) f
          (allocatedFullGridSelectedApproximation B U b S rowSets (witnesses rr).expansion)
          (allocatedFullGridNaturalVolume B U b S rowSets) (sample z)‖) := by
      funext z
      exact congrArg norm (congrFun hid (sample z))
    rw [hfun]
    exact hbound
  obtain ⟨r₀, hr₀⟩ := (law.fiberLaw (principalResidueLabel q)).exists_weight_pos
  rw [law.fiberLaw_weight_eq_mass] at hr₀
  obtain ⟨hZ, _⟩ := hlocal r₀ hr₀
  have heach r hr := (hlocal r hr).choose_spec
  refine ⟨hZ, ?_⟩
  intro Cweight hCweight weight hweight sample' error
  refine ⟨?_, ?_⟩
  · have h := selectedResidue_supported_fiber_weighted_error law (principalResidueLabel q)
      stride cells W hW hZ source targetSample weight hCweight hweight
      (fun _ => mass + 2 * δFourier + ε) heach
    simpa only [FiniteProbabilityWeights.mean_const] using h
  · intro φ hφ
    have h := selectedResidue_supported_fiber_weighted_test_error law (principalResidueLabel q)
      stride cells W hW hZ source targetSample weight hCweight hweight
      (fun _ => mass + 2 * δFourier + ε) heach φ hφ
    simpa only [FiniteProbabilityWeights.mean_const] using h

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

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) ((Sigma.fst (Subtype.val a)).val + 1)}) → ℝ) → ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (T : Fin m → ℝ)

local notation "labelType" => PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "mask" => allocatedPhysicalGridMask B U b S (rowTypes) T hb o bW d
local notation "rawProfile" => allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses

noncomputable def allocatedClippedFullGridResidueProfile (r : labelType) (y : EuclideanJetLayers U (rowTypes)) : ℂ :=
  mask y * rawProfile r y

noncomputable def allocatedFullGridWeightedProfileError (weight : labelType → ℂ)
    (y : EuclideanJetLayers U (rowTypes)) : ℂ :=
  (law).complexMean (fun y₀ => weight (principalResidueLabel q y₀) *
    (allocatedWholeMaskedCoveredProfile B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
    ((law).fiberLaw (principalResidueLabel q)).complexMean (fun r => weight r * rawProfile r y)

noncomputable def allocatedClippedFullGridWeightedError (weight : labelType → ℂ)
    (y : EuclideanJetLayers U (rowTypes)) : ℂ :=
  (law).complexMean (fun y₀ => weight (principalResidueLabel q y₀) *
    (allocatedWholeMaskedCoveredProfile B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
    ((law).fiberLaw (principalResidueLabel q)).complexMean (fun r => weight r *
      allocatedClippedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses T r y)

variable (hT : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
  ((2 : ℝ) ^ Fintype.card (Fin dim) * ((Fintype.card (Fin dim) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
variable (hσ1 : ∀ j, σ j ≤ 1)

include hT hσ1 in
theorem allocatedClippedFullGridWeightedError_eq (weight : labelType → ℂ)
    (y : EuclideanJetLayers U (rowTypes)) :
    allocatedClippedFullGridWeightedError B U b hR hσ S q x hb o bW d f witnesses T weight y =
      mask y * allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d f witnesses weight y := by
  exact supportMask_weighted_complexMean_difference (law) ((law).fiberLaw (principalResidueLabel q))
    (principalResidueLabel q) weight
    (fun y₀ => (allocatedWholeMaskedCoveredProfile B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ))
    (fun r => rawProfile r y) (mask y)
    (fun y₀ => allocatedPhysicalGridMask_fixes_source B U b S (rowTypes) T hb o bW d hR hσ x
      (rows) hT hσ1 y₀ q f y)

include hT hσ1 in
theorem allocatedClippedFullGridWeightedError_norm (weight : labelType → ℂ)
    (y : EuclideanJetLayers U (rowTypes)) :
    ‖allocatedClippedFullGridWeightedError B U b hR hσ S q x hb o bW d f witnesses T weight y‖ ≤
      ‖allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d f witnesses weight y‖ := by
  rw [allocatedClippedFullGridWeightedError_eq B U b hR hσ S q x hb o bW d f witnesses T hT hσ1,
    norm_mul]
  exact (mul_le_mul_of_nonneg_right (allocatedPhysicalGridMask_norm B U b S (rowTypes) T hb o bW d y)
    (norm_nonneg _)).trans_eq (one_mul _)

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride))
variable (widths : Option (Fin dim) × X → ℝ) (hwidths : ∀ z, 0 < widths z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z)
variable (sample : (Option (Fin dim) × X → ℤ) → EuclideanJetLayers U
  (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)))
variable (weight : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
  (Option (Fin dim) × X → ℤ) → ℂ)

omit [DecidableEq X] in
include hT hσ1 hwidths hZ in
theorem allocatedClippedFullGridWeightedError_sampled {η : ℝ}
    (hraw : selectedResidueDensityMass stride cells widths (fun z =>
      ‖allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d f witnesses
        (fun r => weight r z) (sample z)‖) ≤ η) :
    selectedResidueDensityMass stride cells widths (fun z =>
      ‖allocatedClippedFullGridWeightedError B U b hR hσ S q x hb o bW d f witnesses T
        (fun r => weight r z) (sample z)‖) ≤ η := by
  exact (selectedResidueDensityMass_mono stride cells widths hwidths hZ
    (fun z => allocatedClippedFullGridWeightedError_norm B U b hR hσ S q x hb o bW d f witnesses T
      hT hσ1 (fun r => weight r z) (sample z))).trans hraw

omit [DecidableEq X] in
include hT hσ1 in
set_option maxHeartbeats 840000 in
theorem allocatedClippedFullGridWeightedError_test {η : ℝ}
    (hraw : ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
      ‖∑' z, ((selectedResidueSmoothPMF stride cells widths hwidths hZ z).toReal : ℂ) *
        (allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d f witnesses
          (fun r => weight r z) (sample z) * φ z)‖ ≤ η)
    (φ : (Option (Fin dim) × X → ℤ) → ℂ) (hφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖∑' z, ((selectedResidueSmoothPMF stride cells widths hwidths hZ z).toReal : ℂ) *
      (allocatedClippedFullGridWeightedError B U b hR hσ S q x hb o bW d f witnesses T
        (fun r => weight r z) (sample z) * φ z)‖ ≤ η := by
  have hmask (z : Option (Fin dim) × X → ℤ) : ‖mask (sample z) * φ z‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (allocatedPhysicalGridMask_norm B U b S (rowTypes) T hb o bW d (sample z))).trans (hφ z)
  have h := hraw (fun z => mask (sample z) * φ z) hmask
  refine le_of_eq_of_le ?_ h
  apply congrArg (fun a : ℂ => ‖a‖)
  apply tsum_congr
  intro z
  rw [allocatedClippedFullGridWeightedError_eq B U b hR hσ S q x hb o bW d f witnesses T hT hσ1]
  exact congrArg (fun w : ℂ => ((selectedResidueSmoothPMF stride cells widths hwidths hZ z).toReal : ℂ) * w)
    ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))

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
theorem allocated_full_grid_spatial_weighted_error :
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
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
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
    {R₁ S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P₀) (_hεP : 1 / ε ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      ∀ (Mkernel : ℕ) (hMkernel : 0 < Mkernel) (selection : Fin dim ↪ G)
        (hx : GoodScalarKernelTuple selection (1 / (Mkernel : ℝ)) Mkernel x)
        (Hsp : X → ℝ) (_hHsp : ∀ t, 0 < Hsp t)
        (Wsp : ℝ) (hWsp : 0 ≤ Wsp)
        (_hRoot : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ Wsp)
        (mesh : ℝ) (_hmesh : 0 < mesh)
        (_hSp : integerScalarLattice (Unit ⊕ Fin dim) (q : ℤ) ≤
          pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
            (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
              (scalarCubeDifferenceMatrix x) selection)),
      let Cweight := ((q : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (Mkernel : ℝ))) ^ Fintype.card X
      let weight := fun r (z : Option (Fin dim) × X → ℤ) =>
        allocatedResidueSpatialWindowWeight B U b S x X hMkernel selection hx q Hsp hWsp mesh r
          (standardPhysicalCubeOutput z)
      let sample := fun z : Option (Fin dim) × X → ℤ =>
        physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)
      let error := fun z : Option (Fin dim) × X → ℤ =>
        law.complexMean (fun y₀ => weight (principalResidueLabel q y₀) z *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f (sample z) : ℂ)) -
        (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => weight r z * target r (sample z))
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Cweight * (mass + 2 * δFourier + ε) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Cweight * (mass + 2 * δFourier + ε) := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP law target mass
  have hprevious := allocated_full_grid_weighted_sampled_error B U b hR hσ S q δ witnesses hWitness (K := K)
  obtain ⟨hZ, hbound⟩ := @hprevious hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  intro Mkernel hMkernel selection hx Hsp hHsp Wsp hWsp hRoot mesh hmesh hSp Cweight weight sample error
  have hCweight : 0 ≤ Cweight :=
    pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _)
      (anisotropicSpatialDensityCap_nonneg selection (one_div_nonneg.mpr (Nat.cast_nonneg Mkernel)))) _
  exact hbound Cweight hCweight weight (fun r z =>
    allocatedResidueSpatialWindowWeight_norm_le B U b S x X hMkernel selection hx q Hsp hWsp mesh
      hHsp hRoot hmesh hSp r (standardPhysicalCubeOutput z))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCutoffLipschitzBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α]
variable (rowSets : Fin m → Finset (Finset α))
variable (C V : Fin m → ℝ≥0) {P : ℝ} (hnum : AllocatedSourceNumerics B U b S C V P)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "H" => (2 : ℝ) ^ Fintype.card α

include hnum in
theorem allocatedNormalizedCutoff_dimensions :
    (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ 2 * m * P ∧
      (∑ j, (Finset.card (rowSets j) : ℝ)) ≤ m * H ∧
      (∑ j, (C j : ℝ) * Fintype.card (J j)) ≤ m * (Real.exp P * P) ∧
      (Fintype.card (JetAmbientIndex rowTypes J) : ℝ) ≤ (m * H) * P := by
  have haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ 2 * m * P := by
    simp only [LayerSamplerAxis, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin,
      Nat.cast_sum, Nat.cast_add]
    calc
      _ ≤ ∑ _j : Fin m, 2 * P := Finset.sum_le_sum (fun j _ => by
        linarith [hnum.real_axes j, hnum.integer_axes j])
      _ = _ := by simp; ring
  have hrows : (∑ j, (Finset.card (rowSets j) : ℝ)) ≤ m * H := by
    simpa only [Nat.cast_sum, Fintype.card_coe] using
      (allocatedIdealNormalizer_row_counts (I := I) (n := n) rowSets
        hnum.nonneg hnum.real_axes hnum.integer_axes).1
  refine ⟨haxes, hrows, ?_, ?_⟩
  · calc
      _ ≤ ∑ _j : Fin m, Real.exp P * P := Finset.sum_le_sum (fun j _ =>
        mul_le_mul (hnum.chart j) (hnum.ambient_axes j) (Nat.cast_nonneg _) (Real.exp_pos P).le)
      _ = _ := by simp
  · simp only [JetAmbientIndex, Fintype.card_sigma, Fintype.card_prod,
      Nat.cast_sum, Nat.cast_mul, Fintype.card_coe]
    calc
      _ ≤ ∑ j, (Finset.card (rowSets j) : ℝ) * P := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hnum.ambient_axes j) (Nat.cast_nonneg _))
      _ = (∑ j, (Finset.card (rowSets j) : ℝ)) * P := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hrows hnum.nonneg

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "ampN" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖₊

include hnum in
theorem allocatedNormalizedCutoff_lipschitz_budget
    (hR : ∀ j, 0 < R j)
    (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (r : ℝ≥0) (hr : 1 ≤ r) :
    ((ampN * (Fintype.card (Finset α) *
      (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
        ((⟨Real.exp P, (Real.exp_pos P).le⟩ : ℝ≥0) * ∑ j, C j * Fintype.card (J j))) *
          ∑ j, (Finset.card (rowSets j) : ℝ≥0)))) : ℝ) ≤
      Real.exp (allocatedCutoffLipschitzLog m (Fintype.card α) P (normalizedSiteCutoffBound : ℝ)) := by
  obtain ⟨haxes, hrows, hchart, _⟩ := allocatedNormalizedCutoff_dimensions B U b S rowSets C V hnum
  have hamp : amp ≤ Real.exp (allocatedCutoffAmplitudeLog m (Fintype.card α) P) := by
    simpa only [allocatedCutoffAmplitudeLog, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      allocatedProductIdealNormalizer_source_budget B U b S rowSets hR C V hnum hV
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : (1 : ℝ) ≤ 2 * r := by linarith
  have hcut : (Fintype.card (LayerSamplerAxis I n) : ℝ) * normalizedSiteCutoffBound / (2 * r) ≤
      (2 * m * P) * normalizedSiteCutoffBound :=
    (div_le_self (by positivity) hden).trans
      (mul_le_mul_of_nonneg_right haxes normalizedSiteCutoffBound.coe_nonneg)
  let F : ℝ := 2 * normalizedSiteCutoffBound * (m : ℝ) ^ 3 * H ^ 2 * P ^ 2
  have hF : F ≤ Real.exp F := by linarith [Real.add_one_le_exp F]
  have hexp : Real.exp (2 * P) = Real.exp P * Real.exp P := by
    rw [show 2 * P = P + P by ring, Real.exp_add]
  simp only [NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_natCast, coe_nnnorm]
  change amp * ((Fintype.card (Finset α) : ℝ) *
    ((((Fintype.card (LayerSamplerAxis I n) : ℝ) * normalizedSiteCutoffBound / (2 * r)) *
      (Real.exp P * ∑ j, (C j : ℝ) * Fintype.card (J j))) *
        ∑ j, (Finset.card (rowSets j) : ℝ))) ≤ _
  simp only [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ Real.exp (allocatedCutoffAmplitudeLog m (Fintype.card α) P) *
        (H * ((((2 * m * P) * normalizedSiteCutoffBound) *
          (Real.exp P * (m * (Real.exp P * P)))) * (m * H))) := by
      exact normalizedCutoff_product_bound hamp hcut
        (mul_le_mul_of_nonneg_left hchart (Real.exp_pos P).le) hrows
        (Real.exp_pos _).le (pow_nonneg (by norm_num) _)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) normalizedSiteCutoffBound.coe_nonneg)
          (mul_nonneg (by norm_num) r.coe_nonneg))
        (mul_nonneg (Real.exp_pos P).le (Finset.sum_nonneg (fun j _ =>
          mul_nonneg (C j).coe_nonneg (Nat.cast_nonneg _))))
        (Finset.sum_nonneg (fun j _ => Nat.cast_nonneg (Finset.card (rowSets j))))
    _ = Real.exp (allocatedCutoffAmplitudeLog m (Fintype.card α) P + 2 * P) * F := by
      rw [Real.exp_add, hexp]
      dsimp only [F]
      ring
    _ ≤ Real.exp (allocatedCutoffAmplitudeLog m (Fintype.card α) P + 2 * P) * Real.exp F :=
      mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedCommonResidueMask
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {n : Fin m → ℕ} {E : Fin m → Type*}

noncomputable def mixedSiteResidueReduction {period M : ℕ} (h : period ∣ M)
    (w : (∀ j, Fin (n j) → ZMod M) × (∀ j, E j → ZMod M)) :
    (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period) :=
  (fun j i => ZMod.castHom h (ZMod period) (w.1 j i),
   fun j i => ZMod.castHom h (ZMod period) (w.2 j i))

theorem mixedSiteResidueReduction_cast {I : Fin m → Type*} (d period M : ℕ) (h : period ∣ M)
    (w : MixedCoveredJetSource I (fun _ => Unit) E n d) :
    mixedSiteResidueReduction h (mixedCoveredSiteResidue d M w) = mixedCoveredSiteResidue d period w := by
  simp only [mixedSiteResidueReduction, mixedCoveredSiteResidue, map_intCast, map_natCast]

variable {A V : Type*} (e : A → ScalarSiteExpansion V) (k : ∀ a, (e a).Term)
variable (selected : A → Σ j : Fin m, Fin (n j))

noncomputable def mixedSiteGridResidue {M : ℕ} (h : ∀ a, (e a).period (k a) ∣ M)
    (w : (∀ j, Fin (n j) → ZMod M) × (∀ j, E j → ZMod M)) : ∀ a, ZMod ((e a).period (k a)) :=
  fun a => ZMod.castHom (h a) (ZMod ((e a).period (k a))) (w.1 (selected a).1 (selected a).2)

theorem mixedSiteGridResidue_cast {I : Fin m → Type*} (d M : ℕ)
    (h : ∀ a, (e a).period (k a) ∣ M)
    (w : MixedCoveredJetSource I (fun _ => Unit) E n d) :
    mixedSiteGridResidue e k selected h (mixedCoveredSiteResidue d M w) =
      fun a => ((w.1 (selected a).1).2 (selected a).2 () : ZMod ((e a).period (k a))) := by
  funext a
  change ZMod.castHom (h a) (ZMod ((e a).period (k a)))
    (((w.1 (selected a).1).2 (selected a).2 () : ℤ) : ZMod M) = _
  exact map_intCast _ _

variable {K X α : Type*} [Fintype K] [Fintype X] [Fintype α]
variable (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
variable (residue : Option K × X → ℤ) (q : X → ℕ)
variable (b : ℝ) (r : ℝ≥0) {spatialPeriod period M : ℕ}
variable (hs : ∀ x, q x * spatialPeriod ∣ M)
variable (hg : ∀ a, (e a).period (k a) ∣ M) (hi : period ∣ M)
variable (t : X → SpatialSiteLabel α spatialPeriod b r) (s : Finset α)
variable (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
variable (gridLabel : ∀ a, ZMod ((e a).period (k a)))

variable [DecidableEq (∀ a, ZMod ((e a).period (k a)))]

noncomputable def allocatedCommonResidueMask (u : X → ZMod M)
    (w : (∀ j, Fin (n j) → ZMod M) × (∀ j, E j → ZMod M)) : ℂ :=
  (physicalResidueSpatialMaskMod root D base residue q b r hs t s u *
    (if mixedSiteResidueReduction hi w = label then (1 : ℂ) else 0)) *
    (if mixedSiteGridResidue e k selected hg w = gridLabel then (1 : ℂ) else 0)

theorem allocatedCommonResidueMask_eval {I : Fin m → Type*} (d : ℕ)
    (u : X → ℤ) (w : MixedCoveredJetSource I (fun _ => Unit) E n d) :
    allocatedCommonResidueMask e k selected root D base residue q b r hs hg hi t s label gridLabel
      (fun x => (u x : ZMod M)) (mixedCoveredSiteResidue d M w) =
    (physicalResidueSpatialMask root D base residue q b r t s u *
      (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0)) *
      (if (fun a => ((w.1 (selected a).1).2 (selected a).2 () : ZMod ((e a).period (k a)))) = gridLabel
        then (1 : ℂ) else 0) := by
  simp only [allocatedCommonResidueMask, physicalResidueSpatialMaskMod_eval,
    mixedSiteResidueReduction_cast, mixedSiteGridResidue_cast]

theorem allocatedCommonResidueMask_norm (u : X → ZMod M)
    (w : (∀ j, Fin (n j) → ZMod M) × (∀ j, E j → ZMod M)) :
    ‖allocatedCommonResidueMask e k selected root D base residue q b r hs hg hi t s label gridLabel u w‖ ≤ 1 := by
  unfold allocatedCommonResidueMask
  split_ifs <;> simp only [mul_one, mul_zero, norm_zero, zero_le_one]
  exact physicalResidueSpatialMaskMod_norm root D base residue q b r hs t s u

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedNormalizedProductResidueCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (q : ℕ) [NeZero q]
variable (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

noncomputable def allocatedClippedFullGridCoverCoefficientMass : ℝ :=
  ((law).fiberLaw (principalResidueLabel q)).mean (fun r =>
    if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) then
      ∑ k, ‖coverSiteCoefficient (W ⟨r, hr⟩).expansion k‖
    else 0)

theorem allocatedClippedFullGridCoverCoefficientMass_le (C : ℝ)
    (h : ∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤ C) :
    allocatedClippedFullGridCoverCoefficientMass B U b S q W ≤ C := by
  let weights := (law).fiberLaw (principalResidueLabel q)
  apply (weights.mean_mono_on_support (g := fun _ => C) ?_).trans_eq (weights.mean_const C)
  intro r hr
  have hp : 0 < weights.weight r := lt_of_le_of_ne (weights.nonneg r) (Ne.symm hr)
  change 0 < ((law).fiberLaw (principalResidueLabel q)).weight r at hp
  rw [FiniteProbabilityWeights.fiberLaw_weight_eq_mass] at hp
  simpa only [dite_eq_left hp] using h ⟨r, hp⟩

noncomputable def allocatedClippedFullGridCoverValue
    (g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
      (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
    (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) : ℂ :=
  if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) then
    let rr : AllocatedPositiveResidue (dim := dim) B U b S q := ⟨r, hr⟩
    allocatedClippedFullGridGlobalPrefactor B U b S rowSets d (allocatedIdealCoverSupport (G := G) B rowSets)
        x hb o bW q (W rr).representative
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
        (physicalCubeRowSample U d rows p hm v) *
      ∑ k, coverSiteCoefficient (W rr).expansion k * ∏ s,
        g rr k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
          (p a.1) a.2) / commonSitePeriod (W rr).expansion k : ℝ) : UnitAddCircle))
  else 0

theorem exists_allocated_clipped_full_grid_residue_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ r a, ((W r).expansion a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets C j) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod (W r).expansion k)
          (4 * commonSitePeriod (W r).expansion k)) (g r k s) ∧ ∀ v, ‖g r k s v‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedClippedFullGridCoverCoefficientMass B U b S q W ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (δ : ℝ≥0), 0 < δ → δ ≤ 1 →
        ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            ∀ r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q,
              allocatedClippedFullGridResidueProfile B U b hR hσ S q x hb o bW d
                (allocatedPhysicalLongIdeal B U b hR S rowSets δ) W
                (allocatedIdealCoverSupport (G := G) B rowSets) r
                (physicalCubeRowSample U d rows p hm v) =
              allocatedClippedFullGridCoverValue B U b hR S q W hb o bW d g δ x p hm v r := by
  have hlocal (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_clipped_full_grid_ideal_cover B U b hR hσ S d q
      (W r).representative (W r).positive hb o bW (W r).expansion (he r)
      Q hQ Cforward hforward K hK C hC hchart hsmall
  choose g hg hc hv using hlocal
  refine ⟨g, hg, hc, allocatedClippedFullGridCoverCoefficientMass_le B U b S q W _ hc, ?_⟩
  intro δ hδ hδ1 x X p hp hm v r
  by_cases hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))
  · simp only [allocatedClippedFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedClippedFullGridCoverValue, dite_eq_left hr]
    simpa only [allocatedClippedFullGridSiteProfile, allocatedFullGridResidueWitnessProfile] using
      hv ⟨r, hr⟩ δ hδ hδ1 x p hp hm v
  · simp only [allocatedClippedFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedClippedFullGridCoverValue, dite_eq_right hr, mul_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (q : ℕ) [NeZero q]
variable (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

theorem exists_allocated_normalized_full_grid_residue_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ r a, ((W r).expansion a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets C j) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod (W r).expansion k)
          (4 * commonSitePeriod (W r).expansion k)) (g r k s) ∧ ∀ v, ‖g r k s v‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedClippedFullGridCoverCoefficientMass B U b S q W ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      (∀ r k s (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g r k s (fun a => ((((u a.1).val a.2) / commonSitePeriod (W r).expansion k : ℝ) : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) (W r).expansion ig k s
            (fun a => ((w (ig a).1).2 (ig a).2 : ZMod (((W r).expansion a).period (k a))))
            (allocatedFullMixedSiteValue (R := R) U b w) / 2) ∧
      ∀ (δ : ℝ≥0), 0 < δ → δ ≤ 1 →
        ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            ∀ r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q,
              allocatedClippedFullGridResidueProfile B U b hR hσ S q x hb o bW d
                (allocatedPhysicalLongIdeal B U b hR S rowSets δ) W
                (allocatedIdealCoverSupport (G := G) B rowSets) r
                (physicalCubeRowSample U d rows p hm v) =
              allocatedClippedFullGridCoverValue B U b hR S q W hb o bW d g δ x p hm v r := by
  have hlocal (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_normalized_full_grid_ideal_cover B U b hR hσ S d q
      (W r).representative (W r).positive hb o bW (W r).expansion (he r)
      Q hQ Cforward hforward K hK C hC hchart hsmall
  choose g hg hc hsite hv using hlocal
  refine ⟨g, hg, hc, allocatedClippedFullGridCoverCoefficientMass_le B U b S q W _ hc, hsite, ?_⟩
  intro δ hδ hδ1 x X p hp hm v r
  by_cases hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))
  · simp only [allocatedClippedFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedClippedFullGridCoverValue, dite_eq_left hr]
    simpa only [allocatedClippedFullGridSiteProfile, allocatedFullGridResidueWitnessProfile] using
      hv ⟨r, hr⟩ δ hδ hδ1 x p hp hm v
  · simp only [allocatedClippedFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedClippedFullGridCoverValue, dite_eq_right hr, mul_zero]

end Erdos3.VectorPolynomial

end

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
variable (S : LayerSamplerScale (G := G) B U b R σ) (q : ℕ) [NeZero q]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type uE} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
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
local notation "rawProfile" => allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d ideal W

noncomputable def allocatedProductFullGridResidueProfile (r : labelType)
    (y : EuclideanJetLayers U (rowTypes)) : ℂ := cutoff y * rawProfile r y

noncomputable def allocatedProductFullGridWeightedError (weight : labelType → ℂ)
    (y : EuclideanJetLayers U (rowTypes)) : ℂ :=
  (law).complexMean (fun y₀ => weight (principalResidueLabel q y₀) *
    (allocatedWholeMaskedCoveredProfile B U b hR hσ S x (rows) hb o bW d y₀ q ideal y : ℂ)) -
    ((law).fiberLaw (principalResidueLabel q)).complexMean (fun r => weight r *
      allocatedProductFullGridResidueProfile B U b hR hσ S q x hb o bW d W δ r y)

variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B
  (fun k : Fin m => boundedBooleanJetRows (Fin dim) (k.val + 1)) C j)
variable (hδ : 0 < δ) (hδ1 : δ ≤ 1)

include hσ1 hC hchart hsmall hδ hδ1 in
theorem allocatedProductFullGridWeightedError_eq (weight : labelType → ℂ)
    (y : EuclideanJetLayers U (rowTypes)) :
    allocatedProductFullGridWeightedError B U b hR hσ S q x hb o bW d W δ weight y =
      cutoff y * allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d ideal W weight y := by
  have hfix (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S)) :
      cutoff y * (allocatedWholeMaskedCoveredProfile B U b hR hσ S x (rows) hb o bW d y₀ q ideal y : ℂ) =
        (allocatedWholeMaskedCoveredProfile B U b hR hσ S x (rows) hb o bW d y₀ q ideal y : ℂ) := by
    exact allocatedProductSiteCutoff_fixes_source B U b S rowSets o hb bW d radius
      (allocatedProductIdealSiteRadius_pos B rowSets) hR hσ
      (allocatedIdealCoverSupport (G := G) B rowSets)
      (allocatedIdealCoverSupport_nonneg B rowSets) (allocatedIdealCoverSupport_inactive B rowSets)
      (allocatedProductIdealSiteRadius_dominates B rowSets) C hC hchart
      (allocatedProductGridRadius_source_budget B rowSets C hC (fun j => (hR j).le) hsmall)
      hσ1 x y₀ q ideal (allocatedPhysicalLongIdeal_cover_support B U b hR S rowSets δ hδ hδ1) y
  exact supportMask_weighted_complexMean_difference (law) ((law).fiberLaw (principalResidueLabel q))
    (principalResidueLabel q) weight
    (fun y₀ => (allocatedWholeMaskedCoveredProfile B U b hR hσ S x (rows) hb o bW d y₀ q ideal y : ℂ))
    (fun r => rawProfile r y) (cutoff y) hfix

include hσ1 hC hchart hsmall hδ hδ1 in
theorem allocatedProductFullGridWeightedError_norm (weight : labelType → ℂ)
    (y : EuclideanJetLayers U (rowTypes)) :
    ‖allocatedProductFullGridWeightedError B U b hR hσ S q x hb o bW d W δ weight y‖ ≤
      ‖allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d ideal W weight y‖ := by
  rw [allocatedProductFullGridWeightedError_eq B U b hR hσ S q x hb o bW d W δ
    hσ1 C hC hchart hsmall hδ hδ1, norm_mul]
  exact (mul_le_mul_of_nonneg_right (allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d radius
    (allocatedProductIdealSiteRadius_pos B rowSets) y) (norm_nonneg _)).trans_eq (one_mul _)

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride))
variable (widths : Option (Fin dim) × X → ℝ) (hwidths : ∀ z, 0 < widths z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z)
variable (sample : (Option (Fin dim) × X → ℤ) → EuclideanJetLayers U
  (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)))
variable (weight : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
  (Option (Fin dim) × X → ℤ) → ℂ)

omit [DecidableEq X] in
include hσ1 hC hchart hsmall hδ hδ1 hwidths hZ in
theorem allocatedProductFullGridWeightedError_sampled {η : ℝ}
    (hraw : selectedResidueDensityMass stride cells widths (fun z =>
      ‖allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d ideal W
        (fun r => weight r z) (sample z)‖) ≤ η) :
    selectedResidueDensityMass stride cells widths (fun z =>
      ‖allocatedProductFullGridWeightedError B U b hR hσ S q x hb o bW d W δ
        (fun r => weight r z) (sample z)‖) ≤ η := by
  exact (selectedResidueDensityMass_mono stride cells widths hwidths hZ (fun z =>
    allocatedProductFullGridWeightedError_norm B U b hR hσ S q x hb o bW d W δ hσ1 C hC hchart hsmall
      hδ hδ1 (fun r => weight r z) (sample z))).trans hraw

omit [DecidableEq X] in
include hσ1 hC hchart hsmall hδ hδ1 in
set_option maxHeartbeats 840000 in
theorem allocatedProductFullGridWeightedError_test {η : ℝ}
    (hraw : ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
      ‖∑' z, ((selectedResidueSmoothPMF stride cells widths hwidths hZ z).toReal : ℂ) *
        (allocatedFullGridWeightedProfileError B U b hR hσ S q x hb o bW d ideal W
          (fun r => weight r z) (sample z) * φ z)‖ ≤ η)
    (φ : (Option (Fin dim) × X → ℤ) → ℂ) (hφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖∑' z, ((selectedResidueSmoothPMF stride cells widths hwidths hZ z).toReal : ℂ) *
      (allocatedProductFullGridWeightedError B U b hR hσ S q x hb o bW d W δ
        (fun r => weight r z) (sample z) * φ z)‖ ≤ η := by
  have hcut (z : Option (Fin dim) × X → ℤ) : ‖cutoff (sample z) * φ z‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d radius
      (allocatedProductIdealSiteRadius_pos B rowSets) (sample z)) (norm_nonneg _)).trans
        (by simpa using hφ z)
  have h := hraw (fun z => cutoff (sample z) * φ z) hcut
  refine le_of_eq_of_le ?_ h
  apply congrArg (fun a : ℂ => ‖a‖)
  apply tsum_congr
  intro z
  rw [allocatedProductFullGridWeightedError_eq B U b hR hσ S q x hb o bW d W δ
    hσ1 C hC hchart hsmall hδ hδ1]
  exact congrArg (fun w : ℂ => ((selectedResidueSmoothPMF stride cells widths hwidths hZ z).toReal : ℂ) * w)
    ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (q : ℕ) [NeZero q]
variable (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets

noncomputable def allocatedProductFullGridCoverValue
    (g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
      (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
    (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) : ℂ :=
  if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) then
    let rr : AllocatedPositiveResidue (dim := dim) B U b S q := ⟨r, hr⟩
    allocatedProductFullGridPrefactor B U b S rowSets d radius (allocatedProductIdealSiteRadius_pos B rowSets)
        x hb o bW q (W rr).representative
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
        (physicalCubeRowSample U d rows p hm v) *
      ∑ k, coverSiteCoefficient (W rr).expansion k * ∏ s,
        g rr k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
          (p a.1) a.2) / commonSitePeriod (W rr).expansion k : ℝ) : UnitAddCircle))
  else 0

theorem exists_allocated_product_full_grid_residue_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ r a, ((W r).expansion a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets C j) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod (W r).expansion k)
          (4 * commonSitePeriod (W r).expansion k)) (g r k s) ∧ ∀ v, ‖g r k s v‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedClippedFullGridCoverCoefficientMass B U b S q W ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            ∀ r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q,
              allocatedProductFullGridResidueProfile B U b hR hσ S q x hb o bW d W δ r
                (physicalCubeRowSample U d rows p hm v) =
              allocatedProductFullGridCoverValue B U b hR S q W hb o bW d g δ x p hm v r := by
  have hlocal (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_product_full_grid_cover B U b hR hσ S d q
      (W r).representative (W r).positive hb o bW (W r).expansion (he r)
      Q hQ Cforward hforward K hK radius (allocatedProductIdealSiteRadius_pos B rowSets) C hC hchart
      (allocatedProductGridRadius_recovery_budget B rowSets C hC (fun j => (hR j).le) hsmall)
  choose g hg hc hv using hlocal
  refine ⟨g, hg, hc, allocatedClippedFullGridCoverCoefficientMass_le B U b S q W _ hc, ?_⟩
  intro δ x X p hp hm v r
  by_cases hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))
  · simp only [allocatedProductFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedProductFullGridCoverValue, dite_eq_left hr]
    simpa only [allocatedProductFullGridProfile, allocatedFullGridResidueWitnessProfile] using
      hv ⟨r, hr⟩ x (allocatedPhysicalLongIdeal B U b hR S rowSets δ) p hp hm v
  · simp only [allocatedProductFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedProductFullGridCoverValue, dite_eq_right hr, mul_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (q : ℕ) [NeZero q]
variable (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets

theorem exists_allocated_normalized_product_full_grid_residue_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ r a, ((W r).expansion a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets C j) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod (W r).expansion k)
          (4 * commonSitePeriod (W r).expansion k)) (g r k s) ∧ ∀ v, ‖g r k s v‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedClippedFullGridCoverCoefficientMass B U b S q W ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      (∀ r k s (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g r k s (fun a => ((((u a.1).val a.2) / commonSitePeriod (W r).expansion k : ℝ) : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) (W r).expansion ig k s
            (fun a => ((w (ig a).1).2 (ig a).2 : ZMod (((W r).expansion a).period (k a))))
            (allocatedFullMixedSiteValue (R := R) U b w) / 2) ∧
      ∀ (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            ∀ r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q,
              allocatedProductFullGridResidueProfile B U b hR hσ S q x hb o bW d W δ r
                (physicalCubeRowSample U d rows p hm v) =
              allocatedProductFullGridCoverValue B U b hR S q W hb o bW d g δ x p hm v r := by
  have hlocal (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_normalized_product_full_grid_cover B U b hR hσ S d q
      (W r).representative (W r).positive hb o bW (W r).expansion (he r)
      Q hQ Cforward hforward K hK radius (allocatedProductIdealSiteRadius_pos B rowSets) C hC hchart
      (allocatedProductGridRadius_recovery_budget B rowSets C hC (fun j => (hR j).le) hsmall)
  choose g hg hc hsite hv using hlocal
  refine ⟨g, hg, hc, allocatedClippedFullGridCoverCoefficientMass_le B U b S q W _ hc, hsite, ?_⟩
  intro δ x X p hp hm v r
  by_cases hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))
  · simp only [allocatedProductFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedProductFullGridCoverValue, dite_eq_left hr]
    simpa only [allocatedProductFullGridProfile, allocatedFullGridResidueWitnessProfile] using
      hv ⟨r, hr⟩ x (allocatedPhysicalLongIdeal B U b hR S rowSets δ) p hp hm v
  · simp only [allocatedProductFullGridResidueProfile, allocatedSupportedFullGridResidueProfile,
      allocatedProductFullGridCoverValue, dite_eq_right hr, mul_zero]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedCutoffFourierBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α]
variable (rowSets : Fin m → Finset (Finset α))
variable (C V : Fin m → ℝ≥0) {P : ℝ} (hnum : AllocatedSourceNumerics B U b S C V P)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "H" => (2 : ℝ) ^ Fintype.card α

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "ampN" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖₊

include hnum in
theorem allocatedNormalizedCutoff_fourier_budget
    (hR : ∀ j, 0 < R j)
    (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (r : ℝ≥0) (hr : 1 ≤ r) {η E Psp : ℝ}
    (hE : 0 ≤ E) (hPsp : 0 ≤ Psp) (hηE : η⁻¹ ≤ Real.exp E) :
    let L := allocatedCutoffFourierLog m (Fintype.card α) P (normalizedSiteCutoffBound : ℝ) E
    let Q := allocatedCutoffSamplingLog m (Fintype.card α) P (normalizedSiteCutoffBound : ℝ) E Psp
    0 ≤ L ∧ 0 ≤ Q ∧ Psp ≤ Q ∧ P ≤ Q ∧
      (Fintype.card (JetAmbientIndex rowTypes J) : ℝ) ≤ L ∧ η⁻¹ ≤ Real.exp L ∧
      ((ampN * (Fintype.card (Finset α) *
        (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
          ((⟨Real.exp P, (Real.exp_pos P).le⟩ : ℝ≥0) * ∑ j, C j * Fintype.card (J j))) *
            ∑ j, (Finset.card (rowSets j) : ℝ≥0)))) : ℝ) ≤ Real.exp L ∧
      Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp Q ∧
      Real.exp (2 * L * (2 * L + 2) ^ 4) * amp ≤ Real.exp Q := by
  intro L Q
  obtain ⟨hL, haL, hlL, hdL, heL, hpL⟩ := allocatedCutoffFourierLog_bounds m (Fintype.card α)
    hnum.nonneg normalizedSiteCutoffBound.coe_nonneg hE
  obtain ⟨hQ, hspQ, hLQ, hfQ, hcQ⟩ := allocatedCutoffSamplingLog_bounds m (Fintype.card α)
    hnum.nonneg normalizedSiteCutoffBound.coe_nonneg hE hPsp
  have hd := (allocatedNormalizedCutoff_dimensions B U b S rowSets C V hnum).2.2.2
  have hl := allocatedNormalizedCutoff_lipschitz_budget B U b S rowSets C V hnum hR hV r hr
  have ha : amp ≤ Real.exp (allocatedCutoffAmplitudeLog m (Fintype.card α) P) := by
    simpa only [allocatedCutoffAmplitudeLog, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      allocatedProductIdealNormalizer_source_budget B U b S rowSets hR C V hnum hV
  refine ⟨hL, hQ, hspQ, hpL.trans hLQ, hd.trans hdL,
    hηE.trans (Real.exp_le_exp.mpr heL), hl.trans (Real.exp_le_exp.mpr hlL),
    Real.exp_le_exp.mpr hfQ, ?_⟩
  calc
    _ ≤ Real.exp (2 * L * (2 * L + 2) ^ 4) * Real.exp L :=
      mul_le_mul_of_nonneg_left (ha.trans (Real.exp_le_exp.mpr haL)) (Real.exp_pos _).le
    _ = Real.exp (2 * L * (2 * L + 2) ^ 4 + L) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hcQ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedBufferedSiteTwist
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {A α : Type*} [Fintype A] [Fintype α] (e : A → ScalarSiteExpansion (Finset α))
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (r : ℝ≥0) (hr : 0 < r) (k : ∀ a, (e a).Term) (s : Finset α)
variable (f : (LayerSamplerAxis I n → ℝ) → ℂ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j a, coefficients (p j) a ∈ U j)

local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "base" => (fun w : MixedCoveredJetSource I single E n d =>
  fun j => mixedArrayRegroup (I j) (Fin (n j)) Unit ((Prod.fst w) j) ())

variable {Ksp : Type*} [Fintype Ksp]
variable (root : Ksp → ℤ) (spatialD : Matrix α Ksp ℤ) (spatialBase : X → ℤ)
variable [Fintype X] (spatialResidue : Option Ksp × X → ℤ) (q : X → ℕ)
variable (box : ℝ) (mesh : ℝ≥0) (H N : X → ℝ) {spatialModulus : ℕ}
variable (t : X → SpatialSiteLabel α spatialModulus box mesh)
variable [∀ a, NeZero ((e a).period (k a))]

variable {M period : ℕ}
variable (hs : ∀ x, q x * spatialModulus ∣ M)
variable (hgM : ∀ a, (e a).period (k a) ∣ M) (hi : period ∣ M)
variable (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))

noncomputable def allocatedNormalizedCommonSiteFactor
    (gridLabel : ∀ a, ZMod ((e a).period (k a))) (u : X → ℤ)
    (w : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d) : ℂ :=
  allocatedCommonResidueMask e k selected root spatialD spatialBase spatialResidue q box mesh
    hs hgM hi t s label gridLabel (fun x => (u x : ZMod M)) (mixedCoveredSiteResidue d M w) *
    normalizedSiteTwistProduct
      (physicalResidueSpatialSmooth root spatialD spatialBase spatialResidue q box mesh H N t s)
      (allocatedNormalizedGridIdealFactor B U b S e selected r hr k s gridLabel f)
      ((fun x => (u x : ℝ) / N x), allocatedFullMixedSiteValue (R := R) U b (base w))

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedPhysicalSiteTwist_common_smallBox
    (g : (((Σ j, J j) → UnitAddCircle) → ℂ))
    (hg : ∀ (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g (fun a => ((((u₀ a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
          (fun a => ((w₀ (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (u : X → ℤ) (w : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d)
    (hw : w ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeSmallBox (J j)))
    (hphysical : chart w = physicalSingleSiteValue U d p hm (fun x => (u x : ℝ)))
    (hN : ∀ x, N x ≠ 0) :
    (physicalResidueSpatialSiteFactor root spatialD spatialBase spatialResidue q box mesh H t s u *
      g (fun a => (((eval (fun x => (u x : ℝ)) (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle))) *
      allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f
        (physicalSingleSiteValue U d p hm (fun x => (u x : ℝ))) =
      ∑ gridLabel : ∀ a, ZMod ((e a).period (k a)),
        allocatedNormalizedCommonSiteFactor B U b S e selected r hr k s f d
          root spatialD spatialBase spatialResidue q box mesh H N t hs hgM hi label gridLabel u w := by
  simp only [allocatedNormalizedCommonSiteFactor, allocatedCommonResidueMask_eval, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  conv_rhs =>
    arg 2
    arg 2
    simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  rw [allocatedNormalizedGridIdealFactor_smallBox B U b S e selected r hr k s f
    o hb bW d p hm (fun x => (u x : ℝ)) hR C hC hchart hbudget g hg period label w hw hphysical]
  rw [physicalResidueSpatialSiteFactor_normalized root spatialD spatialBase spatialResidue q
    box mesh H N t s hN u]
  dsimp only [normalizedSiteTwistProduct, mixedArrayRegroup_apply]
  ring_nf

include hR hC hchart hbudget in
theorem allocatedPhysicalSiteTwist_common_global
    (g : (((Σ j, J j) → UnitAddCircle) → ℂ))
    (hg : ∀ (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g (fun a => ((((u₀ a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
          (fun a => ((w₀ (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (hN : ∀ x, N x ≠ 0) (u : X → ℤ) :
    (physicalResidueSpatialSiteFactor root spatialD spatialBase spatialResidue q box mesh H t s u *
      g (fun a => (((eval (fun x => (u x : ℝ)) (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle))) *
      allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f
        (physicalSingleSiteValue U d p hm (fun x => (u x : ℝ))) =
      ∑ gridLabel : ∀ a, ZMod ((e a).period (k a)),
        restrictedComplexChartDensity chart
          (mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeSmallBox (J j))) 1
          (allocatedNormalizedCommonSiteFactor B U b S e selected r hr k s f d
            root spatialD spatialBase spatialResidue q box mesh H N t hs hgM hi label gridLabel u)
          (physicalSingleSiteValue U d p hm (fun x => (u x : ℝ))) := by
  let region := mixedCoveredJetRegion (I := I) (E := E) U o b d
    (fun j (_ : Unit) => standardLatticeSmallBox (J j))
  let y := physicalSingleSiteValue U d p hm (fun x => (u x : ℝ))
  by_cases hmem : y ∈ chart '' region
  · obtain ⟨w, hw, hy⟩ := hmem
    dsimp only [y] at hy
    have heq := allocatedPhysicalSiteTwist_common_smallBox B U b S e selected r hr k s f
      o hb bW d p hm root spatialD spatialBase spatialResidue q box mesh H N t hs hgM hi label
      hR C hC hchart hbudget g hg u w hw hy hN
    apply heq.trans
    apply Finset.sum_congr rfl
    intro gridLabel _
    symm
    rw [← hy]
    rw [restrictedComplexChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Set.Subset.rfl)) hw]
    simp only [Complex.ofReal_one, one_mul]
  · have hquarter : y ∉ chart '' mixedCoveredJetRegion U o b d
        (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
      intro h
      apply hmem
      exact Set.image_mono (mixedCoveredJetRegion_mono U o b d
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) h
    have hz : allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f y = 0 :=
      restrictedComplexChartDensity_zero _ _ _ _ hquarter
    change (_ * _) * allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f y = _
    rw [hz, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro gridLabel _
    exact restrictedComplexChartDensity_zero _ _ _ _ hmem

omit [∀ j, Fintype (E j)] [NeZero d] [∀ a, NeZero ((e a).period (k a))] in
include hR in
theorem allocatedNormalizedCommonSiteFactor_norm
    {T Vg Cg Hg : A → ℝ} {L LI Lsp : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (Vg a) (Cg a) L (Hg a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (hf : ∀ y, ‖f y‖ ≤ 1)
    (hI : LipschitzWith LI (bufferedCoordinateProjection
      (allocatedGridAxis (I := I) U b S.value) r hr f))
    (hmesh : 0 < mesh) (hscale : ∀ x, |N x / ((q x : ℝ) * H x)| ≤ Lsp)
    (gridLabel : ∀ a, ZMod ((e a).period (k a))) (u : X → ℤ)
    (w : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d) :
    ‖allocatedNormalizedCommonSiteFactor B U b S e selected r hr k s f d
      root spatialD spatialBase spatialResidue q box mesh H N t hs hgM hi label gridLabel u w‖ ≤ 1 := by
  have hsp := physicalResidueSpatialSmooth_bounds root spatialD spatialBase spatialResidue q
    box mesh H N t s hmesh hscale
  have hgrid := allocatedNormalizedGridIdealFactor_bounds B U b S e selected r hr k s gridLabel f
    hR he Q hQ hf hI
  have hprod := normalizedSiteTwistProduct_bounds _ _ hsp.2 hgrid.2 hsp.1 hgrid.1
  rw [allocatedNormalizedCommonSiteFactor, norm_mul]
  exact (mul_le_mul
    (allocatedCommonResidueMask_norm e k selected root spatialD spatialBase spatialResidue q
      box mesh hs hgM hi t s label gridLabel _ _) (hprod.1 _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCutoffWindowBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators NNReal

theorem allocatedCutoffSamplingLog_window_bounds (m dim : ℕ) {P c E S : ℝ}
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    let Q := allocatedCutoffSamplingLog m dim P c E S
    2 ≤ Q ∧ 2 * P + 2 ≤ Q ∧ S ≤ Q := by
  let L := allocatedCutoffFourierLog m dim P c E
  have ha := (allocatedCutoffLipschitzLog_bounds m dim hP hc).1
  have hterm : 0 ≤ 2 * c * (m : ℝ) ^ 3 * ((2 : ℝ) ^ dim) ^ 2 * P ^ 2 := by positivity
  have hdim : 0 ≤ (m * (2 : ℝ) ^ dim) * P := by positivity
  have hL : 2 * P + 1 ≤ L := by
    dsimp only [L, allocatedCutoffFourierLog, allocatedCutoffLipschitzLog]
    linarith only [ha, hterm, hdim, hE]
  have hL0 : 0 ≤ L := by linarith
  have hpow : 1 ≤ (2 * L + 2) ^ 4 := one_le_pow₀ (by linarith)
  have hprod : 0 ≤ 2 * L * (2 * L + 2) ^ 4 := by positivity
  have hsource : 2 * P + 2 ≤ allocatedCutoffSamplingLog m dim P c E S := by
    change 2 * P + 2 ≤ S + 2 * L * (2 * L + 2) ^ 4 + L + (2 * L + 2) ^ 4
    linarith only [hS, hL, hpow, hprod]
  exact ⟨by linarith, hsource, (allocatedCutoffSamplingLog_bounds m dim hP hc hE hS).2.1⟩

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0) {Psrc Elog P : ℝ}
variable (hnum : AllocatedSourceNumerics B U b S C V Psrc)

include hnum in
theorem allocatedCutoffSampling_physical_window {X : Type*} (N q : X → ℕ)
    {K : ℕ} (hK : 2 ≤ K) (hElog : 0 ≤ Elog) (hP : 0 ≤ P)
    {τ : ℝ} (hτ : 0 < τ) (hτP : 1 / τ ≤ Real.exp P)
    (hq : ∀ z, 0 < q z) (hqP : ∀ z, (q z : ℝ) ≤ Real.exp P)
    (hsize : ∀ z, Real.exp ((allocatedCutoffSamplingLog m dim Psrc
      (normalizedSiteCutoffBound : ℝ) Elog P + K) ^ K) ≤ (N z : ℝ)) :
    ∀ z, 0 < N z ∧
      Fintype.card (Option (LayerSamplerVariables G I n B)) *
          allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ trimmedSpatialRootScale τ N q z ∧
      8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * trimmedSpatialRootScale τ N q z := by
  let Q := allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P
  obtain ⟨hQ2, hsourceQ, hPQ⟩ := allocatedCutoffSamplingLog_window_bounds m dim
    hnum.nonneg normalizedSiteCutoffBound.coe_nonneg hElog hP
  have hPsrcQ : Psrc ≤ Q := by
    change 2 * Psrc + 2 ≤ Q at hsourceQ
    linarith [hnum.nonneg]
  have hcount : (Fintype.card (Option (LayerSamplerVariables G I n B)) : ℝ) ≤ Real.exp Psrc := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
    linarith [hnum.variable_count, Real.add_one_le_exp Psrc]
  have hentry := allocatedPhysicalEntryBudget_le_exp B U b S (fun _ => 0)
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) hnum.nonneg le_rfl hnum.root hnum.length
  have hentry0 : 0 ≤ allocatedPhysicalEntryBudget B U b S (fun _ => 0) :=
    zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U b S (fun _ => 0))
  intro z
  have hroot := trimmedSpatialRootScale_ge_exp N q hQ2 hK hτ
    (hτP.trans (Real.exp_le_exp.mpr hPQ)) hq
    (fun t => (hqP t).trans (Real.exp_le_exp.mpr hPQ)) hsize z
  have hN : 0 < N z := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize z))
  have hrows : Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ trimmedSpatialRootScale τ N q z := by
    calc
      _ ≤ Real.exp Psrc * Real.exp (Psrc + 2) :=
        mul_le_mul hcount hentry hentry0 (Real.exp_pos _).le
      _ = Real.exp (2 * Psrc + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp Q := Real.exp_le_exp.mpr hsourceQ
      _ ≤ _ := hroot
  have hprofile : (probabilityProfileLipschitz : ℝ) ≤ trimmedSpatialRootScale τ N q z :=
    hnum.profile.trans ((Real.exp_le_exp.mpr hPsrcQ).trans hroot)
  exact ⟨hN, hrows, by linarith [(Real.exp_pos Q).trans_le hroot]⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedBudgetedCutoffReference
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

universe uX uJ

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
variable (r : ℝ≥0) (hr : 0 < r) (hR₀ : ∀ j, 0 < R₀ j) (hσ1 : ∀ j, σ j ≤ 1)
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

variable (rowSets : Fin m → Finset (Finset (Fin dim)))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "ampN" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖₊

variable (hbudgetRows : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset (Fin dim)) * (C j * (((Fintype.card (I j) : ℝ) + 1) *
    (2 * (r : ℝ) * R₀ j)))) ≤ 1 / 4)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)

local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets r *
  (2 * ((2 : ℝ) ^ dim * (2 * (r : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

variable (Vcov : Fin m → ℝ≥0) {Psrc : ℝ}
variable (hnum : AllocatedSourceNumerics B U b S D Vcov Psrc)
variable (hVcov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vcov j)
variable (hr1 : 1 ≤ r) {Elog P : ℝ}
local notation "Lbudget" => allocatedCutoffFourierLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog
local notation "Qbudget" => allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P

include hR₀ hσ1 hC hchart hbudgetRows hb bW hD hnum hVcov hr1 in
theorem allocatedNormalizedCutoff_budgeted_reference_envelope {K : ℕ}
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim K rowTypes rows)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d] (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (hS : 0 ≤ S₀) (hSP : S₀ ≤ Real.exp P) (hρ : 0 < ρ) (hε : 0 < ε)
    (hρP : 1 / ρ ≤ Real.exp P) (hεP : 1 / ε ≤ Real.exp P)
    (hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (hsize : ∀ x, Real.exp ((Qbudget + K) ^ K) ≤ (N x : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun x => (N x : ℝ)) R (U j) (p j))
    (hR : Real.exp ((Qbudget + K) ^ K) ≤ R)
    {η : ℝ} (hη : 0 < η) (hElog : 0 ≤ Elog) (hηE : η⁻¹ ≤ Real.exp Elog)
    (base : X → ℤ) (cell : ColumnResiduePattern (Option (Fin dim)) X stride) :
    let V := referenceJetEnvelopeWidths (q := dim) stride (trimmedSpatialRootScale ρ N stride)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {cell} V z,
      selectedResidueDensityMass stride {cell} V
        (fun z => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
          (physicalCubeRowSample U d rows p hm (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤
        massCap + 2 * η + ε := by
  have hbud := allocatedNormalizedCutoff_fourier_budget B U b S rowSets D Vcov hnum
    hR₀ hVcov r hr1 hElog hP hηE
  simp only [Fintype.card_fin] at hbud
  obtain ⟨hL, hQ, hPQ, _, hamb, hηL, hLip, hfreq, hcoeff⟩ := hbud
  have hexp := Real.exp_le_exp.mpr hPQ
  exact allocatedNormalizedCutoff_reference_envelope (X := X) (J := J) B U b o S r hr
    hR₀ hσ1 C hC hchart rowSets hbudgetRows hb bW D hD
    ⟨Real.exp Psrc, (Real.exp_pos Psrc).le⟩ (fun j => hnum.radius_inv j)
    hSampling hQ (hn.trans hPQ) (hdim.trans hPQ) μ ν p hp hm d stride hs
    hS (hSP.trans hexp) hρ hε (hρP.trans hexp) (hεP.trans hexp) hstride
    N hsize hrank hR hη hL hamb hηL hLip hfreq hcoeff base cell

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedAmbientBoxTests
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)

local notation "terms" => (X → SpatialSiteLabel (Fin dim) modulus 4 mesh)

noncomputable def allocatedRecenteredSpatialTwist (r : labels)
    (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
    (t : terms) (s : Finset (Fin dim)) (u : X → ℤ) : ℂ :=
  physicalResidueSpatialSiteFactor
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r))
    (allocatedPhysicalCubeDirections B U b S x (wholeReference r)) base
    (boundedColumnResidueRepresentative q a) q 4 mesh (trimmedSpatialRootScale τ N q) t s u

omit [DecidableEq G] [NeZero modulus] in
theorem allocatedRecenteredSpatialTwist_bound (hmesh : 0 < mesh)
    (r : labels) (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
    (t : terms) (s : Finset (Fin dim)) (u : X → ℤ) :
    ‖allocatedRecenteredSpatialTwist (τ := τ) B U b S X modulus q wholeReference x N mesh base r a t s u‖ ≤ 1 := by
  exact physicalResidueSpatialSiteFactor_bound _ _ base _ q 4 hmesh _ t s u

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable {W : ℝ} (hW : 0 ≤ W)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))

local notation "volume" => ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
  (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
local notation "coeff" => allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh
local notation "reconstruct" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
local notation "twist" => allocatedRecenteredSpatialTwist (τ := τ) B U b S X modulus q wholeReference x N mesh base

theorem allocatedRecenteredResidueWeight_expansion (hq : ∀ z, 0 < q z)
    (r : labels) (a : cells) (v : X → (Unit ⊕ Fin dim) → ℤ)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) :
    allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
        N hW mesh base cells (physicalCubeSiteTest test) r a v =
      ∑ t : terms, (coeff (principalResidueLabel modulus (wholeReference r)) t / ((volume : ℝ) : ℂ)) *
        ∏ s, test s (fun z => (physicalCubeVertexValue (reconstruct r a.val v) s z : ℝ)) *
          twist r a.val t s (physicalCubeVertexValue (reconstruct r a.val v) s) := by
  have hexp :
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus (wholeReference r)) v *
        physicalCubeSiteTest test (reconstruct r a.val v) =
      ∑ t : terms, coeff (principalResidueLabel modulus (wholeReference r)) t *
        ∏ s, test s (fun z => (physicalCubeVertexValue (reconstruct r a.val v) s z : ℝ)) *
          twist r a.val t s (physicalCubeVertexValue (reconstruct r a.val v) s) := by
    exact physicalResidue_spatialSiteExpansion _ _ base _ q hq _ _ modulus _ _ 4 mesh v test
  unfold allocatedRecenteredResidueWeight
  rw [div_mul_eq_mul_div, hexp, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem allocatedRecenteredSpatialCoefficient_sum_le
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection)) (r : labels) :
    (∑ t : terms, ‖coeff (principalResidueLabel modulus (wholeReference r)) t / ((volume : ℝ) : ℂ)‖) ≤
      allocatedSpatialCoefficientCap X selection M modulus mesh / volume := by
  have hscales (z : X) : 0 < trimmedSpatialRootScale τ N q z ∧
      0 < trimmedSpatialSlopeScale W τ N q z := trimmedSpatial_scales_pos hW hτ N q z (hN z) (hq z)
  have hA : 0 < volume := Finset.prod_pos (fun z _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales z).1 (hscales z).2 (Nat.cast_pos.mpr S.positive) i))
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (allocatedSpatialExpansionCoefficient_sum_le B U b S x X hM selection hx modulus hW mesh
      hbudget hperiod (principalResidueLabel modulus (wholeReference r))) hA.le

theorem allocatedRecenteredSpatial_sum_expansion (hq : ∀ z, 0 < q z)
    (r : labels) (a : cells) (vset : Finset (X → (Unit ⊕ Fin dim) → ℤ))
    (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (F : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) :
    (∑ v ∈ vset, allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x
        hM selection hx N hW mesh base cells (physicalCubeSiteTest test) r a v * F v) =
      ∑ t : terms, (coeff (principalResidueLabel modulus (wholeReference r)) t / ((volume : ℝ) : ℂ)) *
        ∑ v ∈ vset, (∏ s, test s (fun z => (physicalCubeVertexValue (reconstruct r a.val v) s z : ℝ)) *
          twist r a.val t s (physicalCubeVertexValue (reconstruct r a.val v) s)) * F v := by
  simp_rw [allocatedRecenteredResidueWeight_expansion B U b S X modulus q wholeReference x N mesh base
    hM selection hx hW cells hq, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem allocatedRecenteredSpatial_mixedMass_le [NeZero (residueRefinedPeriod modulus q)]
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (law : FiniteProbabilityWeights labels)
    {T : labels → Type*} [∀ r, Fintype (T r)] (c : ∀ r, T r → ℂ) :
    law.mean (fun r => ∑ t : terms, ∑ k : T r,
      ‖(coeff (principalResidueLabel modulus (wholeReference r)) t / ((volume : ℝ) : ℂ)) * c r k‖) ≤
      (allocatedSpatialCoefficientCap X selection M modulus mesh / volume) *
        law.mean (fun r => ∑ k, ‖c r k‖) := by
  have hpoint (r : labels) : (∑ t : terms, ∑ k : T r,
        ‖(coeff (principalResidueLabel modulus (wholeReference r)) t / ((volume : ℝ) : ℂ)) * c r k‖) ≤
      (allocatedSpatialCoefficientCap X selection M modulus mesh / volume) * ∑ k, ‖c r k‖ := by
    simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (allocatedRecenteredSpatialCoefficient_sum_le B U b S X modulus q wholeReference x N mesh
        hM selection hx hW hq hN hτ hbudget hperiod r) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  exact (law.mean_mono hpoint).trans_eq (law.mean_const_mul _ _)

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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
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

omit [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedRecenteredClippedFullGridCover_expansion
    (hq : ∀ z, 0 < q z) (hmesh : 0 < mesh)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (htest : ∀ s u, ‖test s u‖ ≤ 1)
    (hg : ∀ k s u, ‖g r k s u‖ ≤ 1) :
    let factor := fun (t : terms) (k : ∀ j, ((coverWitness r).expansion j).Term)
        (s : Finset (Fin dim)) (u : X → ℤ) =>
      test s (fun z => (u z : ℝ)) * twist r.val a.val t s u *
        g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) /
          commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))
    (∀ t k s u, ‖factor t k s u‖ ≤ 1) ∧
    ∀ v : X → (Unit ⊕ Fin dim) → ℤ,
      allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
          N hW mesh base cells (physicalCubeSiteTest test) r.val a v *
        allocatedClippedFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
          (point v) r.val =
      ∑ t : terms, ∑ k : ∀ j, ((coverWitness r).expansion j).Term,
        ((coeff (principalResidueLabel modulus (wholeReference r.val)) t / ((volume : ℝ) : ℂ)) *
          coverSiteCoefficient (coverWitness r).expansion k) *
        (allocatedClippedFullGridGlobalPrefactor B U b S rowSets d
            (allocatedIdealCoverSupport (G := G) B rowSets) x hb o bW refined (coverWitness r).representative
            (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
            (physicalCubeRowSample U d rows p hm (point v)) *
          ∏ s, factor t k s (physicalCubeVertexValue (point v) s)) := by
  dsimp only
  constructor
  · intro t k s u
    rw [norm_mul, norm_mul]
    have ht := allocatedRecenteredSpatialTwist_bound (τ := τ) B U b S X modulus q wholeReference x N mesh base
      hmesh r.val a.val t s u
    exact (mul_le_mul (mul_le_mul (htest s _) ht (norm_nonneg _) zero_le_one)
      (hg k s _) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)).trans_eq (by norm_num)
  · intro v
    rw [allocatedRecenteredResidueWeight_expansion B U b S X modulus q wholeReference x N mesh base
      hM selection hx hW cells hq]
    simp only [allocatedClippedFullGridCoverValue, dite_eq_left r.property]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.prod_mul_distrib]
    ring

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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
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

omit [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedRecenteredProductFullGridCover_expansion
    (hq : ∀ z, 0 < q z) (hmesh : 0 < mesh)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (htest : ∀ s u, ‖test s u‖ ≤ 1)
    (hg : ∀ k s u, ‖g r k s u‖ ≤ 1) :
    let factor := fun (t : terms) (k : ∀ j, ((coverWitness r).expansion j).Term)
        (s : Finset (Fin dim)) (u : X → ℤ) =>
      test s (fun z => (u z : ℝ)) * twist r.val a.val t s u *
        g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) /
          commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))
    (∀ t k s u, ‖factor t k s u‖ ≤ 1) ∧
    ∀ v : X → (Unit ⊕ Fin dim) → ℤ,
      allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
          N hW mesh base cells (physicalCubeSiteTest test) r.val a v *
        allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
          (point v) r.val =
      ∑ t : terms, ∑ k : ∀ j, ((coverWitness r).expansion j).Term,
        ((coeff (principalResidueLabel modulus (wholeReference r.val)) t / ((volume : ℝ) : ℂ)) *
          coverSiteCoefficient (coverWitness r).expansion k) *
        (allocatedProductFullGridPrefactor B U b S rowSets d
            (allocatedProductIdealSiteRadius (G := G) B rowSets) (allocatedProductIdealSiteRadius_pos B rowSets) x hb o bW refined (coverWitness r).representative
            (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
            (physicalCubeRowSample U d rows p hm (point v)) *
          ∏ s, factor t k s (physicalCubeVertexValue (point v) s)) := by
  dsimp only
  constructor
  · intro t k s u
    rw [norm_mul, norm_mul]
    have ht := allocatedRecenteredSpatialTwist_bound (τ := τ) B U b S X modulus q wholeReference x N mesh base
      hmesh r.val a.val t s u
    exact (mul_le_mul (mul_le_mul (htest s _) ht (norm_nonneg _) zero_le_one)
      (hg k s _) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)).trans_eq (by norm_num)
  · intro v
    rw [allocatedRecenteredResidueWeight_expansion B U b S X modulus q wholeReference x N mesh base
      hM selection hx hW cells hq]
    simp only [allocatedProductFullGridCoverValue, dite_eq_left r.property]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.prod_mul_distrib]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (X : Type*) [Fintype X] (modulus : ℕ) [NeZero modulus] (q : X → ℕ)

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)

local notation "terms" => (X → SpatialSiteLabel (Fin dim) modulus 4 mesh)

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable {W ξ : ℝ} (hW : 0 ≤ W)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))

local notation "volume" => ∏ z, ∏ i, physicalSpatialOutputScale (Fin dim)
  (trimmedSpatialRootScale τ N q z) (trimmedSpatialSlopeScale W τ N q z) S.value i
local notation "coeff" => allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh
local notation "reconstruct" => allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
local notation "twist" => allocatedRecenteredSpatialTwist (τ := τ) B U b S X modulus q wholeReference x N mesh base
local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4
local notation "V" => narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

theorem allocatedRecentered_exists_twisted_source
    (hq : ∀ z, 0 < q z) (hmesh : 0 < mesh)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hV : ∀ z, 0 < V z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells V z)
    (r : labels) (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (F : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hcoeff : allocatedSpatialCoefficientCap X selection M modulus mesh ≤ C)
    (hsource : δ ≤ ‖∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ window, allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x
        hM selection hx N hW mesh base cells (physicalCubeSiteTest test) r a v * F (reconstruct r a.val v)‖) :
    ∃ (a : cells) (t : terms),
      coeff (principalResidueLabel modulus (wholeReference r)) t ≠ 0 ∧
      (∀ s u, ‖twist r a.val t s u‖ ≤ 1) ∧
      δ / C ≤ ‖(∑ v ∈ window,
        (∏ s, test s (fun z => (physicalCubeVertexValue (reconstruct r a.val v) s z : ℝ)) *
          twist r a.val t s (physicalCubeVertexValue (reconstruct r a.val v) s)) *
            F (reconstruct r a.val v)) / ((volume : ℝ) : ℂ)‖ := by
  let c : cells → ℂ := fun a => (selectedResidueCellWeight q cells V a : ℂ)
  let d : terms → ℂ := coeff (principalResidueLabel modulus (wholeReference r))
  let z : cells → terms → ℂ := fun a t => (∑ v ∈ window,
    (∏ s, test s (fun u => (physicalCubeVertexValue (reconstruct r a.val v) s u : ℝ)) *
      twist r a.val t s (physicalCubeVertexValue (reconstruct r a.val v) s)) *
        F (reconstruct r a.val v)) / ((volume : ℝ) : ℂ)
  have hc : (∑ a, ‖c a‖) ≤ 1 := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (selectedResidueCellWeight_nonneg q cells V _)]
    exact (selectedResidueCellWeight_sum q cells V hV hZ).le
  have hd : (∑ t, ‖d t‖) ≤ C :=
    (allocatedSpatialExpansionCoefficient_sum_le B U b S x X hM selection hx modulus hW mesh
      hbudget hperiod _).trans hcoeff
  have heq (a : cells) :
      (∑ v ∈ window, allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x
        hM selection hx N hW mesh base cells (physicalCubeSiteTest test) r a v * F (reconstruct r a.val v)) =
        ∑ t, d t * z a t := by
    rw [allocatedRecenteredSpatial_sum_expansion B U b S X modulus q wholeReference x N mesh base
      hM selection hx hW cells hq r a window test (fun v => F (reconstruct r a.val v))]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [d, z]
    ring
  simp_rw [heq, Finset.mul_sum, ← mul_assoc] at hsource
  obtain ⟨a, t, _, hdt, ht⟩ := exists_large_weighted_pair_nonzero c (fun _ => d) z hδ zero_lt_one hC hc
    (fun _ => hd) hsource
  refine ⟨a, t, hdt, ?_, ?_⟩
  · exact allocatedRecenteredSpatialTwist_bound B U b S X modulus q wholeReference x N mesh base hmesh r a.val t
  · simpa only [one_mul] using ht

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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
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

omit [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedRecenteredMaskedSpatialAssembly
    (hq : ∀ z, 0 < q z) (hmesh : 0 < mesh)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ k s z, ‖fI k s z‖ ≤ 1)
    (error : ℝ)
    (herr : ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d period radius positiveRadius hb o bW cI fI y‖ ≤ error) :
    let c := fun t : terms × (∀ j, ((coverWitness r).expansion j).Term) =>
      (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2
    let Ψ := fun (t : terms × (∀ j, ((coverWitness r).expansion j).Term)) (label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)))) k s (u : X → ℤ) =>
      twist r.val a.val t.1 s u * (fun k s (u : X → ℤ) => g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) / commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))) t.2 s u * (fun label k s (u : X → ℤ) => allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period (label s) (fI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))) label k s u
    (∀ t label k s u, ‖Ψ t label k s u‖ ≤ 1) ∧
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      ∀ v : X → (Unit ⊕ Fin dim) → ℤ,
        ‖allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r.val a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (point v) r.val -
          ∑ t : terms × (∀ j, ((coverWitness r).expansion j).Term), ∑ label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))), ∑ k,
            (c t * (allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI) label k) * ∏ s,
              test s (fun z => (physicalCubeVertexValue (point v) s z : ℝ)) *
                Ψ t label k s (physicalCubeVertexValue (point v) s)‖ ≤
          (∑ t, ‖c t‖) * error := by
  intro c Ψ
  constructor
  · intro t label k s u
    dsimp only [Ψ]
    rw [norm_mul, norm_mul]
    have ht := allocatedRecenteredSpatialTwist_bound (τ := τ) B U b S X modulus q wholeReference
      x N mesh base hmesh r.val a.val t.1 s u
    have hi := allocatedMaskedSiteChartFactor_norm B U b S o hb bW d radius positiveRadius period
      (label s) (fI k s) (hfI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))
    exact (mul_le_mul (mul_le_mul ht (hg t.2 s _) (norm_nonneg _) zero_le_one)
      hi (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)).trans_eq (by norm_num)
  · intro test htest v
    have hprevious := allocatedRecenteredProductFullGridCover_expansion (τ := τ) B U b hR S X modulus q
      wholeReference coverWitness hb o bW d g δ x hM selection hx N hW mesh base cells p hm r a
      hq hmesh test htest hg
    have hphysical := allocatedProductPrefactor_physical_site_error B U b S x
      (coverWitness r).representative refined d period radius positiveRadius hb o bW cI fI
      p hp hm (point v) hR δ error herr
    have hsub := finiteSitePrefactor_substitution_error c (allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI)
      (fun (t : terms × (∀ j, ((coverWitness r).expansion j).Term)) s u => test s (fun z => (u z : ℝ)) *
        twist r.val a.val t.1 s u * (fun k s (u : X → ℤ) => g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) / commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))) t.2 s u)
      (fun label k s (u : X → ℤ) => allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period (label s) (fI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))) (physicalCubeVertexValue (point v))
      (allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
        refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
          (physicalCubeRowSample U d rows p hm (point v)))
      (fun t s u => hprevious.1 t.1 t.2 s u) hphysical
    rw [hprevious.2 v]
    simpa only [c, Ψ, Fintype.sum_prod_type, mul_assoc] using hsub

omit [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedRecenteredMaskedSpatialAssembly_coefficient_mass :
    (∑ t : terms × (∀ j, ((coverWitness r).expansion j).Term), ∑ label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))), ∑ k,
      ‖((coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2) * (allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI) label k‖) =
      (∑ t : terms, ‖coeff (principalResidueLabel modulus (wholeReference r.val)) t / ((volume : ℝ) : ℂ)‖) *
        (∑ k : (∀ j, ((coverWitness r).expansion j).Term), ‖coverSiteCoefficient (coverWitness r).expansion k‖) *
        ∑ label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))), ∑ k, ‖(allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI) label k‖ := by
  rw [finiteSitePrefactor_coefficient_mass]
  simp only [Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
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

omit [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedRecenteredMaskedSpatialAssembly_pointwise
    (hq : ∀ z, 0 < q z) (hmesh : 0 < mesh)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ k s z, ‖fI k s z‖ ≤ 1)
    (error : EuclideanJetLayers U (fun j : Fin m =>
      {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}) → ℝ)
    (herr : ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d period radius positiveRadius hb o bW cI fI y‖ ≤ error y) :
    let c := fun t : terms × (∀ j, ((coverWitness r).expansion j).Term) =>
      (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2
    let Ψ := fun (t : terms × (∀ j, ((coverWitness r).expansion j).Term)) (label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)))) k s (u : X → ℤ) =>
      twist r.val a.val t.1 s u * (fun k s (u : X → ℤ) => g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) / commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))) t.2 s u * (fun label k s (u : X → ℤ) => allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period (label s) (fI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))) label k s u
    (∀ t label k s u, ‖Ψ t label k s u‖ ≤ 1) ∧
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      ∀ v : X → (Unit ⊕ Fin dim) → ℤ,
        ‖allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r.val a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (point v) r.val -
          ∑ t : terms × (∀ j, ((coverWitness r).expansion j).Term), ∑ label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))), ∑ k,
            (c t * (allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI) label k) * ∏ s,
              test s (fun z => (physicalCubeVertexValue (point v) s z : ℝ)) *
                Ψ t label k s (physicalCubeVertexValue (point v) s)‖ ≤
          (∑ t, ‖c t‖) * error (physicalCubeRowSample U d rows p hm (point v)) := by
  intro c Ψ
  constructor
  · intro t label k s u
    dsimp only [Ψ]
    rw [norm_mul, norm_mul]
    have ht := allocatedRecenteredSpatialTwist_bound (τ := τ) B U b S X modulus q wholeReference
      x N mesh base hmesh r.val a.val t.1 s u
    have hi := allocatedMaskedSiteChartFactor_norm B U b S o hb bW d radius positiveRadius period
      (label s) (fI k s) (hfI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))
    exact (mul_le_mul (mul_le_mul ht (hg t.2 s _) (norm_nonneg _) zero_le_one)
      hi (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)).trans_eq (by norm_num)
  · intro test htest v
    have hprevious := allocatedRecenteredProductFullGridCover_expansion (τ := τ) B U b hR S X modulus q
      wholeReference coverWitness hb o bW d g δ x hM selection hx N hW mesh base cells p hm r a
      hq hmesh test htest hg
    have hphysical := herr (physicalCubeRowSample U d rows p hm (point v))
    rw [allocatedProductChartIdealApproximation_physical B U b S x
      (coverWitness r).representative refined d period radius positiveRadius hb o bW cI fI
      p hp hm (point v)] at hphysical
    have hsub := finiteSitePrefactor_substitution_error c (allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI)
      (fun (t : terms × (∀ j, ((coverWitness r).expansion j).Term)) s u => test s (fun z => (u z : ℝ)) *
        twist r.val a.val t.1 s u * (fun k s (u : X → ℤ) => g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) / commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))) t.2 s u)
      (fun label k s (u : X → ℤ) => allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period (label s) (fI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))) (physicalCubeVertexValue (point v))
      (allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
        refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
          (physicalCubeRowSample U d rows p hm (point v)))
      (fun t s u => hprevious.1 t.1 t.2 s u) hphysical
    rw [hprevious.2 v]
    simpa only [c, Ψ, Fintype.sum_prod_type, mul_assoc] using hsub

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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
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

noncomputable def allocatedRecenteredMaskedSpatialApproximation
    (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (v : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
    let c := fun t : terms × (∀ j, ((coverWitness r).expansion j).Term) =>
      (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2
    let Ψ := fun (t : terms × (∀ j, ((coverWitness r).expansion j).Term)) (label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)))) k s (u : X → ℤ) =>
      twist r.val a.val t.1 s u * (fun k s (u : X → ℤ) => g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) / commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))) t.2 s u * (fun label k s (u : X → ℤ) => allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period (label s) (fI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))) label k s u
          ∑ t : terms × (∀ j, ((coverWitness r).expansion j).Term), ∑ label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))), ∑ k,
            (c t * (allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI) label k) * ∏ s,
              test s (fun z => (physicalCubeVertexValue (point v) s z : ℝ)) *
                Ψ t label k s (physicalCubeVertexValue (point v) s)

local notation "H" => trimmedSpatialRootScale τ N q
local notation "factor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X)
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d radius positiveRadius
local notation "gridMass" => ∑ k, ‖coverSiteCoefficient (AllocatedFullGridResidueWitness.expansion (coverWitness r)) k‖
local notation "spatialCap" => allocatedSpatialCoefficientCap X selection M modulus mesh

omit [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedRecenteredMaskedSpatialApproximation_window_error
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ k s z, ‖fI k s z‖ ≤ 1)
    (hrows : ∀ z, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H z)
    {T A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (href : ∀ cell : ColumnResiduePattern (Option (Fin dim)) X q,
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight q {cell} (referenceJetEnvelopeWidths q H) z,
        selectedResidueDensityMass q {cell} (referenceJetEnvelopeWidths q H)
          (fun z => amp * ‖cutoff (physicalCubeRowSample U d rows p hm
            (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ T)
    (herr : ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d period radius positiveRadius hb o bW cI fI y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      (∑ v ∈ spatialWindow H 4,
        ‖allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r.val a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (point v) r.val -
          allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
            coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI test v‖) ≤
        (spatialCap * gridMass) * (A * ε) * (factor * T) := by
  intro test htest
  let c := fun t : terms × (∀ j, ((coverWitness r).expansion j).Term) =>
    (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
      coverSiteCoefficient (coverWitness r).expansion t.2
  have hpos (z : X) := trimmedSpatial_scales_pos hW hτ N q z (hN z) (hq z)
  have hvolume : 0 < volume := Finset.prod_pos (fun z _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hpos z).1 (hpos z).2 (Nat.cast_pos.mpr S.positive) i))
  have hcap := allocatedRecenteredSpatialCoefficient_sum_le (τ := τ) B U b S X modulus q
    wholeReference x N mesh hM selection hx hW hq hN hτ hbudget hperiod r.val
  have hc : (∑ t, ‖c t‖) ≤ (spatialCap * gridMass) / volume := by
    calc
      _ = (∑ t : terms, ‖coeff (principalResidueLabel modulus (wholeReference r.val)) t /
          ((volume : ℝ) : ℂ)‖) * gridMass := by
        simp only [c, Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (spatialCap / volume) * gridMass :=
        mul_le_mul_of_nonneg_right hcap (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      _ = _ := by ring
  have hmass := allocatedNormalizedCutoff_reconstructed_cell_mass B U b S rowSets o hb bW d
    radius positiveRadius p hm q N hq hN modulus wholeReference x base hW hτ hrows hscale href r.val a.val
  have hpoint := allocatedRecenteredMaskedSpatialAssembly_pointwise (τ := τ) B U b hR S X modulus q
    wholeReference coverWitness hb o bW d g δ x hM selection hx N hW mesh base cells p hm r a
    period cI fI hq hmesh hp hg hfI (fun y => amp * A * (‖cutoff y‖ * ε)) herr
  apply finiteWindow_norm_sum_cancel_volume (spatialWindow H 4)
    (fun v => allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
      N hW mesh base cells (physicalCubeSiteTest test) r.val a v *
      allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
        (point v) r.val -
      allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
        coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI test v)
    (fun v => amp * ‖cutoff (physicalCubeRowSample U d rows p hm (point v))‖)
    hvolume (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hA hε)
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc hmass
  intro v _
  apply (hpoint.2 test htest v).trans_eq
  dsimp only [c]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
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
variable (d : ℕ) [NeZero d] (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ≥0) (base : X → ℤ)
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
variable (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
variable (period : ℕ)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "expansion" => AllocatedFullGridResidueWitness.expansion (coverWitness r)
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r.val)
local notation "directions" => allocatedPhysicalCubeDirections B U b S x (wholeReference r.val)
local notation "residue" => boundedColumnResidueRepresentative q a

variable (spatial : X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
variable (kg : ∀ i, ((coverWitness r).expansion i).Term)
variable (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))
variable (fi : (LayerSamplerAxis I n → ℝ) → ℂ) (s : Finset (Fin dim))

noncomputable def allocatedRecenteredNormalizedSiteFactor
    (gridLabel : ∀ i, ZMod (((coverWitness r).expansion i).period (kg i))) (u : X → ℤ) : ℂ :=
  restrictedComplexChartDensity (mixedCoveredJetChart (O := fun _ => Unit) U o b hb bW d)
    (mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeSmallBox (J j))) 1
    (allocatedNormalizedCommonSiteFactor B U b S expansion ig radius positiveRadius kg s fi d
      root directions base residue q 4 mesh (trimmedSpatialRootScale τ N q) (fun z => (N z : ℝ)) spatial
      (siteTwistCommonModulus_spatial_dvd modulus q expansion kg period)
      (siteTwistCommonModulus_grid_dvd modulus q expansion kg period)
      (siteTwistCommonModulus_ideal_dvd modulus q expansion kg period) label gridLabel u)
    (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))

variable [∀ i, NeZero (((coverWitness r).expansion i).period (kg i))]

omit [DecidableEq G] [NeZero modulus] in
theorem allocatedRecenteredNormalizedSiteFactor_sum
    (g : (((Σ j, J j) → UnitAddCircle) → ℂ))
    (hsite : ∀ (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g (fun v => ((((u₀ v.1).val v.2) / commonSitePeriod expansion kg : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) expansion ig kg s
          (fun i => ((w₀ (ig i).1).2 (ig i).2 : ZMod (((coverWitness r).expansion i).period (kg i))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets C j)
    (hN : ∀ z, 0 < N z) (u : X → ℤ) :
    (allocatedRecenteredSpatialTwist (τ := τ) B U b S X modulus q wholeReference x N mesh base
        r.val a spatial s u *
      g (fun v => (((eval (fun z => (u z : ℝ)) (p v.1) v.2) / commonSitePeriod expansion kg : ℝ) : UnitAddCircle))) *
      allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period label fi
        (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ))) =
      ∑ gridLabel : ∀ i, ZMod (((coverWitness r).expansion i).period (kg i)),
        allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
          hb o bW d x N mesh base p hm r a period spatial kg label fi s gridLabel u := by
  exact allocatedPhysicalSiteTwist_common_global B U b S expansion ig radius positiveRadius kg s fi
    o hb bW d p hm root directions base residue q 4 mesh (trimmedSpatialRootScale τ N q)
    (fun z => (N z : ℝ)) spatial
    (siteTwistCommonModulus_spatial_dvd modulus q expansion kg period)
    (siteTwistCommonModulus_grid_dvd modulus q expansion kg period)
    (siteTwistCommonModulus_ideal_dvd modulus q expansion kg period) label hR C hC hchart
    (allocatedProductGridRadius_source_budget B rowSets C hC (fun j => (hR j).le) hsmall)
    g hsite (fun z => Nat.cast_ne_zero.mpr (hN z).ne') u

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

noncomputable def allocatedRecenteredNormalizedSpatialApproximation
    (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (v : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
    let c := fun t : terms × (∀ j, ((coverWitness r).expansion j).Term) =>
      (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2
    ∑ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
      ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)),
        ∑ k : K,
          ∑ gridLabel : Finset (Fin dim) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)),
            (c t * allocatedProductMaskedIdealCoefficient B U b S rowSets x
              (coverWitness r).representative refined d period cI label k) *
              ∏ s, test s (fun z => (physicalCubeVertexValue (point v) s z : ℝ)) *
                allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
                  hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s
                  (gridLabel s) (physicalCubeVertexValue (point v) s)

local notation "ig" => allocatedGridIntegerAxis B U b S

include hR in
omit [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedRecenteredMaskedSpatialApproximation_normalized
    (hsite : ∀ kg s (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g r kg s (fun v => ((((u₀ v.1).val v.2) / commonSitePeriod (coverWitness r).expansion kg : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) (coverWitness r).expansion ig kg s
          (fun i => ((w₀ (ig i).1).2 (ig i).2 : ZMod (((coverWitness r).expansion i).period (kg i))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ C j * ‖w‖)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets C j)
    (hN : ∀ z, 0 < N z)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI test v =
    allocatedRecenteredNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI test v := by
  unfold allocatedRecenteredMaskedSpatialApproximation allocatedRecenteredNormalizedSpatialApproximation
  dsimp only
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (s : Finset (Fin dim))
    (gl : ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i))) =>
      test s (fun z => (physicalCubeVertexValue (point v) s z : ℝ)) *
        allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
          hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s gl
          (physicalCubeVertexValue (point v) s))]
  apply congrArg (fun z : ℂ =>
    ((coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
      coverSiteCoefficient (coverWitness r).expansion t.2 *
      allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative
        refined d period cI label k) * z)
  apply Finset.prod_congr rfl
  intro s _
  rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ =>
    test s (fun z => (physicalCubeVertexValue (point v) s z : ℝ)) * z)
  exact allocatedRecenteredNormalizedSiteFactor_sum (τ := τ) B U b S X modulus q wholeReference coverWitness
    hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s
    (g r t.2 s) (hsite t.2 s) hR C hC hchart hsmall hN (physicalCubeVertexValue (point v) s)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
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
variable (d : ℕ) [NeZero d] (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ≥0) (base : X → ℤ)
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q))
variable (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)
variable (period : ℕ)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "expansion" => AllocatedFullGridResidueWitness.expansion (coverWitness r)
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r.val)
local notation "directions" => allocatedPhysicalCubeDirections B U b S x (wholeReference r.val)
local notation "residue" => boundedColumnResidueRepresentative q a

variable (spatial : X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
variable (kg : ∀ i, ((coverWitness r).expansion i).Term)
variable (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))
variable (fi : (LayerSamplerAxis I n → ℝ) → ℂ) (s : Finset (Fin dim))

omit [DecidableEq G] [NeZero modulus] in
theorem allocatedRecenteredNormalizedSiteFactor_norm
    (hR : ∀ j, 0 < R j)
    {T Vg Cg Hg : {i // allocatedGridAxis (I := I) U b S.value i} → ℝ} {L LI : ℝ≥0}
    (he : ∀ i, ((coverWitness r).expansion i).Bounds (T i) (Vg i) (Cg i) L (Hg i))
    (Q : ℝ≥0) (hQ : ∀ i, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig i).1 (ig i).2) : ℝ) + 1) ≤ Q)
    (hf : ∀ y, ‖fi y‖ ≤ 1)
    (hI : LipschitzWith LI (bufferedCoordinateProjection
      (allocatedGridAxis (I := I) U b S.value) radius positiveRadius fi))
    (hmesh : 0 < mesh) (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ)
    (gridLabel : ∀ i, ZMod (((coverWitness r).expansion i).period (kg i))) (u : X → ℤ) :
    ‖allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
      hb o bW d x N mesh base p hm r a period spatial kg label fi s gridLabel u‖ ≤ 1 := by
  let Lsp : ℝ≥0 := ⟨8 / τ, div_nonneg (by norm_num) hτ.le⟩
  have hscale (z : X) : |(N z : ℝ) / ((q z : ℝ) * trimmedSpatialRootScale τ N q z)| ≤ Lsp := by
    rw [trimmedSpatialRootScale_normalized_ratio N q hτ hN hq z]
    exact (abs_of_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hτ.le)).le
  unfold allocatedRecenteredNormalizedSiteFactor
  apply restrictedComplexChartDensity_norm_le _ _
    (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Set.Subset.rfl)) _ zero_le_one
  intro w
  exact allocatedNormalizedCommonSiteFactor_norm B U b S expansion ig radius positiveRadius kg s fi d
    root directions base residue q 4 mesh (trimmedSpatialRootScale τ N q) (fun z => (N z : ℝ)) spatial
    (siteTwistCommonModulus_spatial_dvd modulus q expansion kg period)
    (siteTwistCommonModulus_grid_dvd modulus q expansion kg period)
    (siteTwistCommonModulus_ideal_dvd modulus q expansion kg period) label hR he Q hQ hf hI hmesh hscale
    gridLabel u w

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

noncomputable def allocatedAmbientMaskedSpatialApproximation
    (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (u : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
    let c := fun t : terms × (∀ j, ((coverWitness r).expansion j).Term) =>
      (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2
    let Ψ := fun (t : terms × (∀ j, ((coverWitness r).expansion j).Term)) (label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)))) k s (u : X → ℤ) =>
      twist r.val a.val t.1 s u * (fun k s (u : X → ℤ) => g r k s (fun j => (((eval (fun z => (u z : ℝ)) (p j.1) j.2) / commonSitePeriod (coverWitness r).expansion k : ℝ) : UnitAddCircle))) t.2 s u * (fun label k s (u : X → ℤ) => allocatedMaskedSiteChartFactor B U b S o hb bW d radius positiveRadius period (label s) (fI k s) (physicalSingleSiteValue U d p hm (fun z => (u z : ℝ)))) label k s u
          ∑ t : terms × (∀ j, ((coverWitness r).expansion j).Term), ∑ label : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period))), ∑ k,
            (c t * (allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative refined d period cI) label k) * ∏ s,
              test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
                Ψ t label k s (physicalCubeVertexValue u s)

noncomputable def allocatedAmbientNormalizedSpatialApproximation
    (test : Finset (Fin dim) → (X → ℝ) → ℂ)
    (u : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
    let c := fun t : terms × (∀ j, ((coverWitness r).expansion j).Term) =>
      (coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
        coverSiteCoefficient (coverWitness r).expansion t.2
    ∑ t : terms × (∀ i, ((coverWitness r).expansion i).Term),
      ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, Kcov j → ZMod period)),
        ∑ k : K,
          ∑ gridLabel : Finset (Fin dim) → ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i)),
            (c t * allocatedProductMaskedIdealCoefficient B U b S rowSets x
              (coverWitness r).representative refined d period cI label k) *
              ∏ s, test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
                allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
                  hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s
                  (gridLabel s) (physicalCubeVertexValue u s)

omit [∀ (i : {i // allocatedGridAxis (I := I) U b S.value i})
  (ki : ((coverWitness r).expansion i).Term), NeZero (((coverWitness r).expansion i).period ki)] in
theorem allocatedAmbientMaskedSpatialApproximation_reconstruction
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedAmbientMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI test (point v) =
    allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI test v := rfl

theorem allocatedAmbientNormalizedSpatialApproximation_reconstruction
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI test (point v) =
    allocatedRecenteredNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI test v := rfl

local notation "ig" => allocatedGridIntegerAxis B U b S

include hR in
theorem allocatedAmbientMaskedSpatialApproximation_normalized
    (hsite : ∀ kg s (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g r kg s (fun v => ((((u₀ v.1).val v.2) / commonSitePeriod (coverWitness r).expansion kg : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) (coverWitness r).expansion ig kg s
          (fun i => ((w₀ (ig i).1).2 (ig i).2 : ZMod (((coverWitness r).expansion i).period (kg i))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ C j * ‖w‖)
    (hsmall : ∀ j, R j ≤ allocatedProductGridRadius (G := G) B rowSets C j)
    (hN : ∀ z, 0 < N z)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedAmbientMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm r a period cI fI test u =
    allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
      coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI test u := by
  unfold allocatedAmbientMaskedSpatialApproximation allocatedAmbientNormalizedSpatialApproximation
  dsimp only
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (s : Finset (Fin dim))
    (gl : ∀ i, ZMod (((coverWitness r).expansion i).period (t.2 i))) =>
      test s (fun z => (physicalCubeVertexValue u s z : ℝ)) *
        allocatedRecenteredNormalizedSiteFactor (τ := τ) B U b S X modulus q wholeReference coverWitness
          hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s gl
          (physicalCubeVertexValue u s))]
  apply congrArg (fun z : ℂ =>
    ((coeff (principalResidueLabel modulus (wholeReference r.val)) t.1 / ((volume : ℝ) : ℂ)) *
      coverSiteCoefficient (coverWitness r).expansion t.2 *
      allocatedProductMaskedIdealCoefficient B U b S rowSets x (coverWitness r).representative
        refined d period cI label k) * z)
  apply Finset.prod_congr rfl
  intro s _
  rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ =>
    test s (fun z => (physicalCubeVertexValue u s z : ℝ)) * z)
  exact allocatedRecenteredNormalizedSiteFactor_sum (τ := τ) B U b S X modulus q wholeReference coverWitness
    hb o bW d x N mesh base p hm r a.val period t.1 t.2 (label s) (fI k s) s
    (g r t.2 s) (hsite t.2 s) hR C hC hchart hsmall hN (physicalCubeVertexValue u s)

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

local notation "ambient" => allocatedAmbientNormalizedSpatialApproximation (τ := τ) B U b S X modulus q
  wholeReference coverWitness hb o bW d x hM selection hx N hW mesh base cells p hm r a period cI fI

theorem allocatedAmbientNormalizedSpatialApproximation_test_congr
    (test other : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ)
    (heq : ∀ s, test s (fun z => (physicalCubeVertexValue u s z : ℝ)) =
      other s (fun z => (physicalCubeVertexValue u s z : ℝ))) :
    ambient test u = ambient other u := by
  unfold allocatedAmbientNormalizedSpatialApproximation
  dsimp only
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro gridLabel _
  congr 1
  apply Finset.prod_congr rfl
  intro s _
  rw [heq s]

theorem allocatedAmbientNormalizedSpatialApproximation_zero_of_test_zero
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ)
    (s₀ : Finset (Fin dim)) (hzero : test s₀ (fun z => (physicalCubeVertexValue u s₀ z : ℝ)) = 0) :
    ambient test u = 0 := by
  unfold allocatedAmbientNormalizedSpatialApproximation
  dsimp only
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro label _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro gridLabel _
  apply mul_eq_zero.mpr
  right
  apply Finset.prod_eq_zero (Finset.mem_univ s₀)
  rw [hzero, zero_mul]

variable [DecidableEq X]

theorem allocatedAmbientNormalizedSpatialApproximation_testExtension_eq
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ)
    (hu : u ∈ physicalIntegerBoxCubes N dim) :
    ambient (fun s => integerBoxTestExtension N (test s)) u = ambient test u := by
  apply allocatedAmbientNormalizedSpatialApproximation_test_congr
  intro s
  exact integerBoxTestExtension_of_mem N (test s) (physicalCubeVertexValue u s)
    ((mem_physicalIntegerBoxCubes N dim u).mp hu s)

theorem allocatedAmbientNormalizedSpatialApproximation_testExtension_nonzero_mem_box
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (u : X → (Unit ⊕ Fin dim) → ℤ)
    (hu : ambient (fun s => integerBoxTestExtension N (test s)) u ≠ 0) :
    u ∈ physicalIntegerBoxCubes N dim := by
  apply (mem_physicalIntegerBoxCubes N dim u).mpr
  intro s
  by_contra hs
  apply hu
  exact allocatedAmbientNormalizedSpatialApproximation_zero_of_test_zero
    B U b S X modulus q wholeReference coverWitness hb o bW d x hM selection hx N hW mesh
    base cells p hm r a period cI fI (fun s => integerBoxTestExtension N (test s)) u s
    (integerBoxTestExtension_of_not_mem N (test s) (physicalCubeVertexValue u s) hs)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedScaledSpatialMixture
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

variable (period : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → ℕ)
variable [∀ r, NeZero (period r)]
variable {K : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → Type*}
variable [∀ r, Fintype (K r)]
variable (cI : ∀ r, K r → ℂ)
variable (fI : ∀ r, K r → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "refined" => residueRefinedPeriod modulus q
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

theorem allocatedRecenteredMaskedSpatialApproximation_mixed_error
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ r k s z, ‖fI r k s z‖ ≤ 1)
    (hrows : ∀ z, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H z)
    {T A ε ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (href : ∀ cell : ColumnResiduePattern (Option (Fin dim)) X q,
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight q {cell} (referenceJetEnvelopeWidths q H) z,
        selectedResidueDensityMass q {cell} (referenceJetEnvelopeWidths q H)
          (fun z => amp * ‖cutoff (physicalCubeRowSample U d rows p hm
            (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ T)
    (herr : ∀ r, ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d (period r) radius positiveRadius hb o bW (cI r) (fI r) y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (period rr) (cI rr) (fI rr) test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (A * ε) * (factor * T) := by
  intro V test htest source target
  let e : labels → ℝ := fun r =>
    if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
      ∑ k, ‖coverSiteCoefficient (coverWitness ⟨r, hr⟩).expansion k‖ else 0
  let C := spatialCap * (A * ε) * (factor * T)
  have hV : ∀ z, 0 < V z := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
  have hlocal (r : labels) : ‖source r - target r‖ ≤ e r * C := by
    by_cases hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r))
    · let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
      dsimp only [source, target]
      simp only [dite_eq_left hr]
      apply finiteProbability_window_error (fun a : cells => selectedResidueCellWeight q cells V a)
        (fun a => selectedResidueCellWeight_nonneg q cells V a)
        (selectedResidueCellWeight_sum q cells V hV hZ) (spatialWindow H 4)
      intro a
      have h := allocatedRecenteredMaskedSpatialApproximation_window_error (τ := τ) B U b hR S X
        modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx N hW mesh base cells
        p hm rr a (period rr) (cI rr) (fI rr) hq hN hτ hmesh hbudget hperiod hp (hg rr) (hfI rr)
        hrows hscale hA hε href (herr rr) test htest
      apply h.trans_eq
      simp only [e, dite_eq_left hr, C]
      ring
    · simp only [source, target, allocatedProductFullGridCoverValue, dite_eq_right hr,
        mul_zero, Finset.sum_const_zero, sub_self, norm_zero, e, zero_mul, le_refl]
  have h := (residueLaw).norm_complexMean_sub_le source target (fun r => e r * C) (fun r _ => hlocal r)
  apply h.trans_eq
  calc
    _ = (residueLaw).mean (fun r => C * e r) :=
      congrArg (residueLaw).mean (funext (fun r => mul_comm _ _))
    _ = C * (residueLaw).mean e := (residueLaw).mean_const_mul C e
    _ = _ := by change C * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness = _; dsimp only [C]; ring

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

variable (period : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → ℕ)
variable [∀ r, NeZero (period r)]
variable {K : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → Type*}
variable [∀ r, Fintype (K r)]
variable (cI : ∀ r, K r → ℂ)
variable (fI : ∀ r, K r → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "refined" => residueRefinedPeriod modulus q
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
variable (hbudgetRows : ∀ j, (Finset.card (boundedBooleanJetRows (Fin dim) (Fin.val j + 1)) + 1 : ℝ) *
  (Fintype.card (Finset (Fin dim)) * (C j * (((Fintype.card (I j) : ℝ) + 1) *
    (2 * (allocatedProductIdealSiteRadius (G := G) B
      (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1)) : ℝ) * R j)))) ≤ 1 / 4)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
variable (Vcov : Fin m → ℝ≥0) {Psrc Elog P : ℝ}
variable (hnum : AllocatedSourceNumerics B U b S D Vcov Psrc)
variable (hVcov : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vcov j)
local notation "Qbudget" => allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P
local notation "uniformFactor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  ((Psrc + 1) ^ dim) ^ Fintype.card X)

include hσ1 hC hchart hbudgetRows hD hnum hVcov in
theorem allocatedRecenteredMaskedSpatialApproximation_budgeted_error
    {Ksample : ℕ}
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
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ r k s z, ‖fI r k s z‖ ≤ 1)
    (hrows : ∀ z, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H z)
    {A ε ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (herr : ∀ r, ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d (period r) radius positiveRadius hb o bW (cI r) (fI r) y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (period rr) (cI rr) (fI rr) test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (A * ε) * (uniformFactor * (massCap + 2 * η + εs)) := by
  have href (cell : ColumnResiduePattern (Option (Fin dim)) X q) :=
    allocatedNormalizedCutoff_budgeted_reference_envelope (X := X) (J := J)
      B U b o S radius positiveRadius hR hσ1 C hC hchart rowSets hbudgetRows
      hb bW D hD Vcov hnum hVcov (allocatedProductIdealSiteRadius_one_le B rowSets)
      hSampling hP hn hdim μ ν p hp hm d q hq hS hSP hτ hεs hτP hεsP hstride
      N hsize hrank hRrank hη hElog hηE base cell
  intro V test htest source target
  have hmix := allocatedRecenteredMaskedSpatialApproximation_mixed_error (τ := τ)
    B U b hR S X modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx
    N hW mesh base cells p hm period cI fI hq hN hτ hmesh le_rfl hperiod hp hg hfI
    hrows hscale hA hε hξ hZ href herr test htest
  apply hmix.trans
  have hratio : (1 + W) / (S.value : ℝ) ≤ Psrc + 1 := by
    simpa only [(allocatedPrimitiveRootRatio_bounds hnum.nonneg).1] using
      allocatedPhysicalRootBudget_zero_ratio B U b S hnum.nonneg hnum.variable_count
  have hratio0 : 0 ≤ (1 + W) / (S.value : ℝ) :=
    div_nonneg (add_nonneg zero_le_one hW) (Nat.cast_nonneg _)
  have hpow := pow_le_pow_left₀ hratio0 hratio dim
  have hfactor : factor ≤ uniformFactor :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg hratio0 _) hpow (Fintype.card X))
      (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
  have hgrid : 0 ≤ allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness := by
    apply FiniteProbabilityWeights.mean_nonneg
    intro r
    split_ifs
    · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    · exact le_rfl
  have hspatial : 0 ≤ spatialCap := by
    have hcap := anisotropicSpatialDensityCap_nonneg selection
      (one_div_nonneg.mpr (Nat.cast_nonneg M))
    unfold allocatedSpatialCoefficientCap
    positivity
  have hmass : 0 ≤ massCap + 2 * η + εs := by
    have hcap : 0 ≤ allocatedUniformGridVolumeCap B rowSets radius :=
      zero_le_one.trans (allocatedUniformGridVolumeCap_one_le B rowSets radius)
    have hwindow : 0 ≤ (2 * ((2 : ℝ) ^ dim * (2 * (radius : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)) := by positivity
    exact add_nonneg (add_nonneg (mul_nonneg hcap hwindow)
      (mul_nonneg (by norm_num) hη.le)) hεs.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hmass)
    (mul_nonneg (mul_nonneg hspatial hgrid) (mul_nonneg hA hε))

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

variable (period : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → ℕ)
variable [∀ r, NeZero (period r)]
variable {K : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → Type*}
variable [∀ r, Fintype (K r)]
variable (cI : ∀ r, K r → ℂ)
variable (fI : ∀ r, K r → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "refined" => residueRefinedPeriod modulus q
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
variable (hbudgetRows : ∀ j, (Finset.card (boundedBooleanJetRows (Fin dim) (Fin.val j + 1)) + 1 : ℝ) *
  (Fintype.card (Finset (Fin dim)) * (C j * (((Fintype.card (I j) : ℝ) + 1) *
    (2 * (allocatedProductIdealSiteRadius (G := G) B
      (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1)) : ℝ) * R j)))) ≤ 1 / 4)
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

include hσ1 hC hchart hbudgetRows hD hnum hVcov hPearly hvarsEarly in
theorem allocatedRecenteredMaskedSpatialApproximation_early_budgeted_error
    {Ksample : ℕ}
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
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ r k s z, ‖fI r k s z‖ ≤ 1)
    (hrows : ∀ z, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H z)
    {A ε ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (herr : ∀ r, ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d (period r) radius positiveRadius hb o bW (cI r) (fI r) y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (period rr) (cI rr) (fI rr) test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (A * ε) * (earlyFactor * (massCap + 2 * η + εs)) := by
  have href (cell : ColumnResiduePattern (Option (Fin dim)) X q) :=
    allocatedNormalizedCutoff_budgeted_reference_envelope (X := X) (J := J)
      B U b o S radius positiveRadius hR hσ1 C hC hchart rowSets hbudgetRows
      hb bW D hD Vcov hnum hVcov (allocatedProductIdealSiteRadius_one_le B rowSets)
      hSampling hP hn hdim μ ν p hp hm d q hq hS hSP hτ hεs hτP hεsP hstride
      N hsize hrank hRrank hη hElog hηE base cell
  intro V test htest source target
  have hmix := allocatedRecenteredMaskedSpatialApproximation_mixed_error (τ := τ)
    B U b hR S X modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx
    N hW mesh base cells p hm period cI fI hq hN hτ hmesh le_rfl hperiod hp hg hfI
    hrows hscale hA hε hξ hZ href herr test htest
  apply hmix.trans
  have hratio : (1 + W) / (S.value : ℝ) ≤ Pearly + 1 := by
    simpa only [(allocatedPrimitiveRootRatio_bounds hPearly).1] using
      allocatedPhysicalRootBudget_zero_ratio B U b S hPearly hvarsEarly
  have hratio0 : 0 ≤ (1 + W) / (S.value : ℝ) :=
    div_nonneg (add_nonneg zero_le_one hW) (Nat.cast_nonneg _)
  have hpow := pow_le_pow_left₀ hratio0 hratio dim
  have hfactor : factor ≤ earlyFactor :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg hratio0 _) hpow (Fintype.card X))
      (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
  have hgrid : 0 ≤ allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness := by
    apply FiniteProbabilityWeights.mean_nonneg
    intro r
    split_ifs
    · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    · exact le_rfl
  have hspatial : 0 ≤ spatialCap := by
    have hcap := anisotropicSpatialDensityCap_nonneg selection
      (one_div_nonneg.mpr (Nat.cast_nonneg M))
    unfold allocatedSpatialCoefficientCap
    positivity
  have hmass : 0 ≤ massCap + 2 * η + εs := by
    have hcap : 0 ≤ allocatedUniformGridVolumeCap B rowSets radius :=
      zero_le_one.trans (allocatedUniformGridVolumeCap_one_le B rowSets radius)
    have hwindow : 0 ≤ (2 * ((2 : ℝ) ^ dim * (2 * (radius : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)) := by positivity
    exact add_nonneg (add_nonneg (mul_nonneg hcap hwindow)
      (mul_nonneg (by norm_num) hη.le)) hεs.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hmass)
    (mul_nonneg (mul_nonneg hspatial hgrid) (mul_nonneg hA hε))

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

variable (period : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → ℕ)
variable [∀ r, NeZero (period r)]
variable {K : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → Type*}
variable [∀ r, Fintype (K r)]
variable (cI : ∀ r, K r → ℂ)
variable (fI : ∀ r, K r → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "refined" => residueRefinedPeriod modulus q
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
local notation "Qbudget" => allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P
local notation "uniformFactor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  ((Psrc + 1) ^ dim) ^ Fintype.card X)

include hσ1 hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall hD hnum hVcov in
theorem allocatedRecenteredMaskedSpatialApproximation_charted_error
    {Ksample : ℕ}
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
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ r k s z, ‖fI r k s z‖ ≤ 1)
    (hrows : ∀ z, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H z)
    {A ε ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (herr : ∀ r, ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d (period r) radius positiveRadius hb o bW (cI r) (fI r) y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (period rr) (cI rr) (fI rr) test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (A * ε) * (uniformFactor * (massCap + 2 * η + εs)) := by
  have hbudgetRows := allocatedProductChartRadius_recovery_budget B rowSets hgeom hcgeom
    hIgeom hngeom C hC hCgeom (fun j => (hR j).le) hsmall
  exact allocatedRecenteredMaskedSpatialApproximation_budgeted_error
    B U b hR hσ1 S X modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx
    N mesh base cells p hm period cI fI C hC hchart hbudgetRows D hD Vcov hnum hVcov
    hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride hsize hrank hRrank hη hElog hηE
    hq hN hτ hmesh hperiod hp hg hfI hrows hscale hA hε hξ hZ herr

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

variable (period : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → ℕ)
variable [∀ r, NeZero (period r)]
variable {K : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → Type*}
variable [∀ r, Fintype (K r)]
variable (cI : ∀ r, K r → ℂ)
variable (fI : ∀ r, K r → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "refined" => residueRefinedPeriod modulus q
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
local notation "Qbudget" => allocatedCutoffSamplingLog m dim Psrc (normalizedSiteCutoffBound : ℝ) Elog P
local notation "uniformFactor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  ((Psrc + 1) ^ dim) ^ Fintype.card X)

include hσ1 hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall hD hnum hVcov in
theorem allocatedRecenteredMaskedSpatialApproximation_scaled_error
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
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ r k s z, ‖fI r k s z‖ ≤ 1)
    {A ε ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (herr : ∀ r, ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d (period r) radius positiveRadius hb o bW (cI r) (fI r) y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (period rr) (cI rr) (fI rr) test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (A * ε) * (uniformFactor * (massCap + 2 * η + εs)) := by
  have hwindow := allocatedCutoffSampling_physical_window (dim := dim)
    B U b S D Vcov hnum N q hKsample hElog hP hτ hτP hq
    (fun z => (hstride z).trans hSP) hsize
  exact allocatedRecenteredMaskedSpatialApproximation_charted_error
    B U b hR hσ1 S X modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx
    N mesh base cells p hm period cI fI C hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall
    D hD Vcov hnum hVcov hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride
    hsize hrank hRrank hη hElog hηE hq (fun z => (hwindow z).1) hτ hmesh hperiod hp hg hfI
    (fun z => (hwindow z).2.1) (fun z => (hwindow z).2.2) hA hε hξ hZ herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFullGridSeparatedRecentered
noncomputable section
namespace OAI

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
theorem allocated_full_grid_reconstructed_separated_comparison
    {pAccuracy pSampling w v E : ℝ} (hpAccuracy : 0 ≤ pAccuracy)
    (hAccuracySampling : pAccuracy ≤ pSampling) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pAccuracy)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pAccuracy) (hn₁ : ∀ j, (n j : ℝ) ≤ pAccuracy)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pAccuracy)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp pAccuracy)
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
    (modulus : ℕ) (_hdiv : modulus ∣ q)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp pAccuracy) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp pAccuracy)
    {X : Type uX} [Fintype X] [DecidableEq X]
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
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ), 0 ≤ W →
    let H := trimmedSpatialRootScale ρ N stride
    let T := trimmedSpatialSlopeScale W ρ N stride
    let outputVolume := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    ∀ (reference : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
      (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (V₀ : Option (LayerSamplerVariables G I n B) × X → ℝ),
    (∀ z, 0 < V₀ z) → (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (weight : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
        cells → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cweight Z : ℝ),
    0 ≤ Cweight → 0 < Z →
    (∀ r a v, v ∈ spatialWindow H 4 → ‖weight r a v‖ ≤ Cweight / outputVolume) →
    let reconstruct := fun r (a : cells) => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
      (allocatedPhysicalCubeDirections B U b S x (reference r)) base
      (boundedColumnResidueRepresentative stride a.val) stride
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ‖(law.complexMean (fun y => ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ∑ v ∈ spatialWindow H 4, weight (principalResidueLabel q y) a v *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
            hb o bW d y modulus f (point (reconstruct (principalResidueLabel q y) a v)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a v)))) / (Z : ℂ)‖ ≤
      (Cweight * factor * Real.exp (-E)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask modulus hdiv hperiod C V hC hV
    hCexp hVexp X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H T outputVolume point law target
    reference base cells V₀ hV₀ hZ₀ hrows hscale weight Cweight Z hCweight hZ hweight reconstruct factor
  have hδnn : Real.toNNReal δ ≤ 1 := Real.toNNReal_le_one.mpr
    (hδ.trans (allocatedSitePrimitiveTolerance_le_one m hpAccuracy hw hv hE))
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hshare : (physicalIdealErrorShare E 1)⁻¹ ≤ Real.exp pSampling := by
    rw [physicalIdealErrorShare_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hLF, hpP, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedSiteErrorPrimitive_fourier_budget B U b S (rows) hrowdim
      (fun _ => Subtype.val_injective) hb bW M₀ q hqM (Real.toNNReal δ) CM Cf C V
      (hpAccuracy.trans hAccuracySampling) hw hv (hvars.trans hAccuracySampling)
      (fun j => (hI j).trans hAccuracySampling) (fun j => (hn₁ j).trans hAccuracySampling)
      (fun j => (hJ j).trans hAccuracySampling) hδnn
      (hM₀.trans (Real.exp_le_exp.mpr hAccuracySampling)) hS₁
      (fun j => (hCexp j).trans (Real.exp_le_exp.mpr hAccuracySampling))
      (fun j => (hVexp j).trans (Real.exp_le_exp.mpr hAccuracySampling)) hCMexp hCfexp hshare
  have heP := Real.exp_le_exp.mpr hbudget
  have hεP : 1 / physicalIdealErrorShare E 1 ≤ Real.exp P₀ := by
    simpa only [one_div] using hshare.trans (Real.exp_le_exp.mpr (hpP.trans hbudget))
  have hprevious := allocated_full_grid_reconstructed_comparison B U b hR hσ S q δ witnesses
    hWitness (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask modulus hdiv hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ (physicalIdealErrorShare E 1)
    hS hSP hρ (physicalIdealErrorShare_pos E 1) hρP hεP hstride N hsize₁ hrank hR₁
    (physicalIdealErrorShare E 1) (allocatedSiteErrorFourierInput m pSampling w v)
    (physicalIdealErrorShare_pos E 1) hLF hamb hδL hLip (hfreq.trans heP) (hcoeff.trans heP)
    W hW reference base cells V₀ hV₀ hZ₀ hrows hscale weight Cweight Z hCweight hZ hweight
  have hmass := allocatedSiteSpatial_primitive_error_budget B U b (rows) hrowdim
    (fun _ => Subtype.val_injective) hb bW M₀ q hqM CM Cf C hpAccuracy hw hvars hI hn₁ hJ
    hM₀ hCexp hCMexp hCfexp hδ (le_refl (physicalIdealErrorShare E 1))
    (le_refl (physicalIdealErrorShare E 1))
  have hfactor : 0 ≤ factor := mul_nonneg
    (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
    (pow_nonneg (pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg S.value)) _) _)
  exact hbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmass (mul_nonneg hCweight hfactor)) hZ.le)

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
theorem allocated_full_grid_recentered_separated_comparison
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

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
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
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S refined x hb o bW d f witnesses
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
      B U b hR hσ S x (rows) hb o bW d y modulus f z : ℂ)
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
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial test htest Z hZ
    profile reconstruct weight cap factor
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hV₀ : ∀ z, 0 < V₀ z := narrowTrimmedSpatialWidths_pos hW hρ hξ N hN
  have hcap : 0 ≤ cap := pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg modulus) _)
    (anisotropicSpatialDensityCap_nonneg selection (one_div_nonneg.mpr (Nat.cast_nonneg M)))) _
  have hweight := allocatedRecenteredResidueWeight_norm_le B U b S X modulus stride reference x
    hM selection hx N hW mesh base cells test hs hN hρ hroot hmesh hspatial htest
  have hprevious := allocated_full_grid_reconstructed_separated_comparison B U b hR hσ S refined δ witnesses
    hWitness hpAccuracy hAccuracySampling hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask
    modulus ⟨∏ t, stride t, rfl⟩ hperiod C V hC hV hCexp hVexp
    X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW reference base cells V₀ hV₀ hZ₀ hrows hscale
    weight cap Z hcap hZ hweight
  have hsource : law.complexMean
      (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
        B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) =
      law.complexMean (fun y => ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ∑ v ∈ spatialWindow H 4, weight (principalResidueLabel refined y) a v *
          profile y (point (reconstruct (principalResidueLabel refined y) a.val v))) := by
    apply law.complexMean_congr_support
    intro y hy
    exact allocatedRecenteredProfileTerm_residue_weight B U b S X modulus stride reference x
      hM selection hx N hW mesh base cells point test profile y
      (allocatedSupportedWholeReference_label B U b S refined y hy)
  rw [hsource]
  exact hbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedEarlyScaledMixture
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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

variable (period : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → ℕ)
variable [∀ r, NeZero (period r)]
variable {K : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → Type*}
variable [∀ r, Fintype (K r)]
variable (cI : ∀ r, K r → ℂ)
variable (fI : ∀ r, K r → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "refined" => residueRefinedPeriod modulus q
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
theorem allocatedRecenteredMaskedSpatialApproximation_early_charted_error
    {Ksample : ℕ}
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
    (hq : ∀ z, 0 < q z) (hN : ∀ z, 0 < N z) (hτ : 0 < τ) (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ r k s z, ‖fI r k s z‖ ≤ 1)
    (hrows : ∀ z, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H z)
    {A ε ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (herr : ∀ r, ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d (period r) radius positiveRadius hb o bW (cI r) (fI r) y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (period rr) (cI rr) (fI rr) test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (A * ε) * (earlyFactor * (massCap + 2 * η + εs)) := by
  have hbudgetRows := allocatedProductChartRadius_recovery_budget B rowSets hgeom hcgeom
    hIgeom hngeom C hC hCgeom (fun j => (hR j).le) hsmall
  exact allocatedRecenteredMaskedSpatialApproximation_early_budgeted_error
    B U b hR hσ1 S X modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx
    N mesh base cells p hm period cI fI C hC hchart hbudgetRows D hD Vcov hnum hVcov hPearly hvarsEarly
    hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride hsize hrank hRrank hη hElog hηE
    hq hN hτ hmesh hperiod hp hg hfI hrows hscale hA hε hξ hZ herr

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

variable (period : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → ℕ)
variable [∀ r, NeZero (period r)]
variable {K : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q) → Type*}
variable [∀ r, Fintype (K r)]
variable (cI : ∀ r, K r → ℂ)
variable (fI : ∀ r, K r → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)

local notation "refined" => residueRefinedPeriod modulus q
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
theorem allocatedRecenteredMaskedSpatialApproximation_early_scaled_error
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
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1) (hfI : ∀ r k s z, ‖fI r k s z‖ ≤ 1)
    {A ε ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (herr : ∀ r, ∀ y : EuclideanJetLayers U (fun j : Fin m =>
        {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)}),
      ‖allocatedProductFullGridPrefactor B U b S rowSets d radius positiveRadius x hb o bW
          refined (coverWitness r).representative (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x (coverWitness r).representative
          refined d (period r) radius positiveRadius hb o bW (cI r) (fI r) y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s u, ‖test s u‖ ≤ 1) →
      let source := fun r : labels => ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
        ∑ v ∈ spatialWindow H 4,
          allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
            N hW mesh base cells (physicalCubeSiteTest test) r a v *
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
      let target := fun r : labels =>
        if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel refined y = r)) then
          let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
          ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
            ∑ v ∈ spatialWindow H 4,
              allocatedRecenteredMaskedSpatialApproximation (τ := τ) B U b S X modulus q wholeReference
                coverWitness hb o bW d g x hM selection hx N hW mesh base cells p hm rr a
                (period rr) (cI rr) (fI rr) test v
        else 0
      ‖(residueLaw).complexMean source - (residueLaw).complexMean target‖ ≤
        (spatialCap * allocatedClippedFullGridCoverCoefficientMass B U b S refined coverWitness) *
          (A * ε) * (earlyFactor * (massCap + 2 * η + εs)) := by
  have hwindow := allocatedCutoffSampling_physical_window (dim := dim)
    B U b S D Vcov hnum N q hKsample hElog hP hτ hτP hq
    (fun z => (hstride z).trans hSP) hsize
  exact allocatedRecenteredMaskedSpatialApproximation_early_charted_error
    B U b hR hσ1 S X modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx
    N mesh base cells p hm period cI fI C hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall
    D hD Vcov hnum hVcov hPearly hvarsEarly hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride
    hsize hrank hRrank hη hElog hηE hq (fun z => (hwindow z).1) hτ hmesh hperiod hp hg hfI
    (fun z => (hwindow z).2.1) (fun z => (hwindow z).2.2) hA hε hξ hZ herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedEarlyConstructedIdeal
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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1)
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
variable (g : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus q)) →
  (∀ a, ((coverWitness r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
variable (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {τ : ℝ} (mesh : ℝ) (base : X → ℤ)
local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "hW" => allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)

local notation "refined" => residueRefinedPeriod modulus q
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
theorem exists_allocated_early_spatial_ideal_approximation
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
    (hg : ∀ r k s u, ‖g r k s u‖ ≤ 1)
    (hdimSmall : dim ≤ m + 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε ξ eδ eε : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (heδ : 0 ≤ eδ) (heε : 0 ≤ eε)
    (hδexp : (δ : ℝ)⁻¹ ≤ Real.exp eδ) (hεexp : ε⁻¹ ≤ Real.exp eε)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z) :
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
            allocatedProductFullGridCoverValue B U b hR S refined coverWitness hb o bW d g δ x p hm
              (reconstruct r a.val v) r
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
  obtain ⟨t, _, _, hfamily⟩ := exists_good_kernel_finite_ideal_family B U b S hR x hM selection hx
    hb o bW d hgeom hcgeom hIgeom hngeom C hC hchart hCgeom hsmall hdimSmall
    δ hδ hδ1 hε heδ heε hδexp hεexp
  obtain ⟨F, hF⟩ := hfamily refined
  refine ⟨t, kernelPeriodCandidate_le (m + 1) t, F, hF, ?_⟩
  let maskCap : ℝ := (layerKernelIndexBound m M : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
    coefficientDeckPeriodCap
      (fun j : Fin m => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)})
      Kcov (kernelPeriodCandidate (m + 1) t)
  have hA : 0 ≤ maskCap := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (coefficientDeckPeriodCap_nonneg _ _ _)
  have hfI : ∀ r k s z, ‖(F ((coverWitness r).representative)).factor k s z‖ ≤ 1 :=
    fun r => (hF ((coverWitness r).representative)).2.2.2.1
  have herr := fun r => (hF ((coverWitness r).representative)).2.2.2.2.2.2.2.2.2.2
  exact allocatedRecenteredMaskedSpatialApproximation_early_scaled_error
    (K := fun r => (F ((coverWitness r).representative)).Term)
    B U b hR hσ1 S X modulus q wholeReference coverWitness hb o bW d g δ x hM selection hx
    N mesh base cells p hm (fun _ => kernelPeriodCandidate (m + 1) t)
    (fun r => (F ((coverWitness r).representative)).coefficient)
    (fun r => (F ((coverWitness r).representative)).factor)
    C hC hchart hgeom hcgeom hIgeom hngeom hCgeom hsmall D hD Vcov hnum hVcov hPearly hvarsEarly
    hKsample hSampling hP hn hdim μ ν hS hSP hεs hτP hεsP hstride hsize hrank hRrank
    hη hElog hηE hq hτ hmesh hperiod hp hg hfI hA hε.le hξ hZ herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalSpatialAnalyticFactor
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {K X α : Type*} [Fintype K] [Fintype X] [Fintype α]
variable (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
variable (residue : Option K × X → ℤ) (stride N : X → ℕ)
variable {τ : ℝ} (mesh : ℝ≥0) {modulus period : ℕ}
variable (t : X → SpatialSiteLabel α modulus 4 mesh) (site : Finset α)
variable {Y : Type*} (F : Y → ℂ)

local notation "smooth" => physicalResidueSpatialSmooth root D base residue stride 4 mesh
  (trimmedSpatialRootScale τ N stride) (fun x => (N x : ℝ)) t site

noncomputable def physicalSpatialAnalyticContinuous (v : (X → ℝ) × Y) : ℂ :=
  smooth v.1 * F v.2

theorem physicalSpatialAnalytic_normalized [PseudoMetricSpace Y]
    (hN : ∀ x, 0 < N x) (hperiod : ∀ x, stride x * modulus ∣ period)
    (u : X → ℤ) (y : Y) :
    physicalResidueSpatialSiteFactor root D base residue stride 4 mesh
      (trimmedSpatialRootScale τ N stride) t site u * F y =
    physicalResidueSpatialMaskMod root D base residue stride 4 mesh hperiod t site
      (fun x => (u x : ZMod period)) *
    physicalSpatialAnalyticContinuous (τ := τ) root D base residue stride N mesh t site F
      (fun x => (u x : ℝ) / N x, y) := by
  rw [physicalResidueSpatialMaskMod_eval,
    physicalResidueSpatialSiteFactor_normalized root D base residue stride 4 mesh
      (trimmedSpatialRootScale τ N stride) (fun x => (N x : ℝ)) t site
      (fun x => Nat.cast_ne_zero.mpr (hN x).ne')]
  exact mul_assoc _ _ _

theorem physicalSpatialAnalyticContinuous_bounds [PseudoMetricSpace Y]
    (hN : ∀ x, 0 < N x) (hstride : ∀ x, 0 < stride x) (hτ : 0 < τ) (hmesh : 0 < mesh)
    {L : ℝ≥0} (hF : LipschitzWith L F) (hFb : ∀ y, ‖F y‖ ≤ 1)
    {P EX ES Eτ : ℝ} (hP : 0 ≤ P)
    (hbox : (4 : ℝ) ≤ Real.exp P) (hinv : 1 / (mesh : ℝ) ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ Real.exp EX)
    (hα : (Fintype.card (Unit ⊕ α) : ℝ) ≤ Real.exp ES)
    (hτexp : 1 / τ ≤ Real.exp Eτ) :
    (∀ v, ‖physicalSpatialAnalyticContinuous (τ := τ) root D base residue stride N mesh t site F v‖ ≤ 1) ∧
      LipschitzWith (⟨Real.exp (ES + EX + (3 * P + 6) + (Eτ + 8)), Real.exp_nonneg _⟩ + L)
        (physicalSpatialAnalyticContinuous (τ := τ) root D base residue stride N mesh t site F) := by
  let Lscale : ℝ≥0 := ⟨8 / τ, div_nonneg (by norm_num) hτ.le⟩
  have hscale (x : X) : |(N x : ℝ) / ((stride x : ℝ) * trimmedSpatialRootScale τ N stride x)| ≤ Lscale := by
    rw [trimmedSpatialRootScale_normalized_ratio N stride hτ hN hstride x]
    exact (abs_of_nonneg (div_nonneg (by norm_num) hτ.le)).le
  have hscaleExp : (Lscale : ℝ) ≤ Real.exp (Eτ + 8) := by
    calc
      _ = 8 * (1 / τ) := by change 8 / τ = 8 * (1 / τ); ring
      _ ≤ Real.exp 8 * Real.exp Eτ := mul_le_mul
        (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8)
        hτexp (div_nonneg zero_le_one hτ.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hsp := physicalResidueSpatialSmooth_bounds root D base residue stride 4 mesh
    (trimmedSpatialRootScale τ N stride) (fun x => (N x : ℝ)) t site hmesh hscale
  have hspLip := physicalResidueSpatialSmooth_pre_lipschitz root D base residue stride 4 mesh
    (trimmedSpatialRootScale τ N stride) (fun x => (N x : ℝ)) t site hmesh hscale hP
    (by norm_num) hbox hinv hX hα hscaleExp
  exact VectorPolynomial.normalizedSiteTwistProduct_bounds smooth F hspLip hF hsp.1 hFb

end Erdos3.BooleanCubeKernel

end

end OAI
end

