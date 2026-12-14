import Conjectures.Erdos.ProgressionsPort.G0171
import Conjectures.Erdos.ProgressionsPort.G0172

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialSlicedDataComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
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
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}

omit [Fintype Tsp] in

theorem centered_recovery
    (h : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ originalpoly hmem
      (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
      center path.center path.base sampleFn readFn)
    (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
      center path.base path.noise ≠ 0)
    (hsample : sampleFn path.noise = path.sample)
    (hread : readFn path.noise = path.read) :
    canonicalCoefficientSample U b hb o path.sample =
      affineSampleCoefficientTorus U (path.physicalPolynomial originalpoly)
        (path.physicalPolynomial_mem originalpoly hmem)
        (fun k x => (jointIntegerFrame (path.base, path.noise) k x : ℝ)) ∧
    (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (path.sample j) ∧
      mixedArraySupported (allocatedLayerCenters B U b S j)
        (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j)
        (path.sample j)) ∧
    (∀ d, |coefficientSamplerAmbientPoint U b o path.sample d| < 1 / 2) ∧
    (∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
      ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n Eout q → Prop,
        coefficientDeckChartEvent U bW b hb o q event
          (affineCoefficientCoverSample U (path.physicalPolynomial originalpoly)
            (path.physicalPolynomial_mem originalpoly hmem) q
            (fun k x => (jointIntegerFrame (path.base, path.noise) k x : ℝ))) ↔
          event (allocatedReadCoefficientChartResidues (fun i => (path.read i : ZMod q)))) := by
  have hr := h.centeredJointFrame_recovery B U bW b hb o S hR hσ originalpoly hmem
    (allocatedShortAxis (I := I) U b S.value) spatial kernel block C path.noise hz
  rw [h.centeredJointFrame_read B U bW b hb o S hR hσ originalpoly hmem
    (allocatedShortAxis (I := I) U b S.value) spatial kernel block C path.noise,
    hsample, hread] at hr
  exact ⟨hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2⟩

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

local instance slicedDecayModulusNeZero : NeZero slice.path.referenceModulus :=
  ⟨slice.path.referenceModulus_pos.ne'⟩

omit [Fintype Tsp] in

theorem stepInputLaw_sample_characteristic_decay (hm : 0 < m)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S))
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod slice.path.referenceModulus) ℂ) :
    ‖finiteImageCharacteristic slice.stepInputLaw
      (fun t j => (integerLongPolynomialOutput
        (allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
          slice.path.base slice.path.noise (allocatedReadDeck slice.path.read)
          (allocatedOriginalSampleCongruenceProjection B U b S slice.path.sample))
        (fun k => (y k.1 k.2 : ℤ)) slice.path.referenceModulus t j :
          ZMod slice.path.referenceModulus)) χ‖ ≤
      ((slice.path.Rbad * ∏ p : slice.path.primes,
        p.val ^ slice.path.prescribed p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
          modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m
          (modularForecastRankConstant m Dmod : ℝ)) := by
  have h := slice.path.reference_characteristic_decay hm y χ
  rw [slice.referenceInputLaw_eq_step, slice.referencePolynomial_eq_sample] at h
  exact h

end ActualFixedSpatialSlicedForecastPath

namespace ActualFixedSpatialForecastSetup
variable {B U b S Dmod τ δslice}
variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)

omit [DecidableEq X] [Fintype A] in
include s in

theorem modular_decay_dimension :
    ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value))) + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) := by
  exact allocatedCongruenceForecastRankConstant_dimension
    (allocatedShortAxis (I := I) U b S.value) s.hm Dmod s.hDmod

end ActualFixedSpatialForecastSetup
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [decX : DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp))
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ) physicalN τ δslice P Pbad Ppres)

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ δslice)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : slice.path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {t δ ε η : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
variable (hδ : 0 < δ) (hδone : δ ≤ 1)
variable (hdense : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), δ * S.value ≤
    ((integerProgressionSupport (slice.principalStart ⟨a.val,p⟩) (slice.step : ℤ)
      (slice.principalLength ⟨a.val,p⟩)).card : ℝ))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ slice.path.referenceModulus)
variable (hsizeG : ∀ g, q ≤ slice.kernelLength g)
variable (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / slice.kernelLength g) < 1)
variable (hsize : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), q ≤ slice.principalLength ⟨a.val,p⟩)
variable (hsmall : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
    scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / slice.principalLength ⟨a.val,p⟩) < 1)
variable (hε : 0 ≤ ε) (hmesh : (slice.step : ℝ) / S.value ≤ ε)
variable (hη : 0 < η)
variable (htail : |t| * polynomialMassC2Budget
  (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
  slicedPrincipalC2Tolerance
    (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val)))
    (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}) m 1
    (unitProfilePrincipalLowerBound B) (δ / 2) s.L η)

local notation "Active" => {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}
local notation "activeH" => (fun j : (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a))) =>
  slice.principalLength (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))
local notation "activeStart" => (fun j : (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a))) =>
  slice.principalStart (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))
local notation "selected" => allocatedShortIntegerSelection U b S.value
local notation "Original" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S)
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis U b S.value))
local notation "Knative" => Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R)
local instance actualComparisonReferenceNeZero : NeZero slice.path.referenceModulus :=
  ⟨slice.path.referenceModulus_pos.ne'⟩

noncomputable def nativeMean : ℂ :=
  allocatedSlicedNativeEvalMean B U b S W slice.path.base slice.path.noise physicalN
    (slice.path.physicalPolynomial originalpoly) slice.principalLength slice.principalStep
    slice.principalStart slice.principalInside slice.principalLength_pos slice.kernelLength
    slice.kernelLength_two slice.kernelStart slice.step slice.kernelSupport activeH activeStart
    (fun j => slice.activeLength_two s.hδslice j.1 j.2) (fun j => slice.activeSupport j.1 j.2)

noncomputable def decayConstant : ℝ :=
  ((slice.path.Rbad * ∏ p : slice.path.primes, p.val ^ slice.path.prescribed p.val : ℕ) : ℝ) ^
    (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) * modularRankChargeFactor m)

variable (gridVolume : ℝ) (hVpos : 0 < gridVolume)
local notation "κ" => ((forecastGeometricJacobian (X := X) (I := I) U b R S.value gridVolume τ : ℝ) : ℂ)
local notation "referenceTarget" => forecastLawDensityPhysicalTarget B U b S slice.principalLaw
  (slice.density s.hBactive) selected slice.path.sample slice.path.commonTuple
  (fun _ : Original => slice.path.referenceInputLaw)
  (fun y => integerLongPolynomialOutput slice.path.referencePolynomial
    (fun k => (y (Prod.fst k) (Prod.snd k) : ℤ)) slice.path.referenceModulus)
  slice.path.referenceModulus gridVolume slice.path.base physicalN τ o hb bW

variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : slice.path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
variable {Findex : Type} [Fintype Findex] {pf cf : ℝ} {Lf : ℝ≥0}
variable (F : Findex → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
variable (nativeCoeff : Findex → ℂ) (δnative : ℝ)
variable (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hp : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖((forecastGeometricJacobian (X := X) (I := I) U b R S.value gridVolume τ : ℝ) : ℂ) *
    forecastLawDensityPhysicalTarget B U b S slice.principalLaw (slice.density s.hBactive)
      (allocatedShortIntegerSelection U b S.value) slice.path.sample slice.path.commonTuple
      (fun _ : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S) =>
        slice.path.referenceInputLaw)
      (fun y => integerLongPolynomialOutput slice.path.referencePolynomial
        (fun k => (y (Prod.fst k) (Prod.snd k) : ℤ)) slice.path.referenceModulus)
      slice.path.referenceModulus gridVolume slice.path.base physicalN τ o hb bW poly hp u -
    ∑ i, nativeCoeff i * (F i).eval physicalN poly u‖ ≤ δnative)
variable {Pambient Eprec Rrank M : ℝ} (hPambient : 0 ≤ Pambient) (hEprec : 0 ≤ Eprec)
variable (hPP : s.P ≤ Pambient)
variable (hLip : ((Lip * max 1 (Real.toNNReal cf) + Lf * max 1 (Real.toNNReal coverCap) : ℝ≥0) : ℝ) ≤ Real.exp Pambient)
variable (hcoverF : ∀ i, ((W.cover * (F i).cover : ℕ) : ℝ) ≤ Real.exp Pambient)
variable (hmodF : ∀ i, ((W.modulus * (F i).modulus : ℕ) : ℝ) ≤ Real.exp Pambient)
variable (hmass : ∑ i, ‖nativeCoeff i‖ ≤ M)
variable (hlarge : ∀ i, Real.exp ((max Pambient Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max Pambient Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (cutoff : ℕ) (hcutoff : 0 < cutoff)
variable {δgrid : ℝ} (hδgrid : 0 ≤ δgrid) (hδgrid1 : δgrid ≤ 1)
variable (hgridmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) /
  forecastJointGridScale U b R S.value physicalN τ j ≤ δgrid)

noncomputable def comparisonError : ℝ :=
  allocatedSlicedPhysicalComparisonError B U b S ξ slice.kernelLength (t := t) activeH q
    (ε := ε) (η := η) (Kφ := Knative) +
  ((2 * δnative + M * Real.exp (-Eprec)) +
    allocatedSlicedPhysicalAmbientGridError (B := B) (U := U) (basis := b) (S := S) (E := Eout)
      (τ := τ) (ξ := ξ) (box := physicalN) (integerFrame := slice.path.noise)
      (HG := slice.kernelLength) (hHG := slice.kernelLength_two) (cG := slice.kernelStart)
      (stepG := slice.step) (hstepG := slice.step_pos) (e := spatialEquiv)
      (h0 := slice.analyticKernelDetFalse ξ) (h1 := slice.analyticKernelDetTrue ξ)
      (hδ := hδ) (o := o) (Lip := Lip) (cutoff := cutoff) (D := slice.decayConstant) (δgrid := δgrid))

variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center slice.path.center slice.path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center slice.path.base slice.path.noise ≠ 0)
variable (hsampleAt : sampleFn slice.path.noise = slice.path.sample)
variable (hreadAt : readFn slice.path.noise = slice.path.read)

include hR hσ hdegree hξ hbox hframe ht hσbound hδ hδone hdense hperiod hcover hqN
  hsizeG hsmallG hsize hsmall hε hmesh hη htail hVpos ν hlattice hcompact
  hmargin htrimbase happrox hPambient hEprec hPP hLip hcoverF hmodF hmass hlarge
  hRrank hrank hcutoff hδgrid hδgrid1 hgridmesh hglobal hz hsampleAt hreadAt in

theorem native_ambient_comparison :
    ‖slice.nativeMean s W originalpoly -
      (𝔼 u ∈ integerBox physicalN,
        W.eval physicalN (slice.path.physicalPolynomial originalpoly) u *
          (κ * referenceTarget (slice.path.physicalPolynomial originalpoly)
            (slice.path.physicalPolynomial_mem originalpoly hmem) u))‖ ≤
      slice.comparisonError (Lip := Lip) (ξ := ξ) (t := t) (δ := δ) (ε := ε) (η := η) (q := q)
        (hδ := hδ) (o := o) (δnative := δnative) (M := M) (Eprec := Eprec) (cutoff := cutoff) (δgrid := δgrid) := by
  cases Subsingleton.elim decX (Classical.decEq X)
  let := Classical.decEq X
  let := slice.path.primeNeZero
  have hr := slice.path.centered_recovery bW hb o originalpoly hmem C
    hglobal hz hsampleAt hreadAt
  have hframeEq : (fun k x => (jointIntegerFrame (slice.path.base, slice.path.noise) k x : ℝ)) =
      (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B)
        slice.path.base + slice.path.noise) (k,x) : ℝ)) := by
    funext k x
    cases k <;> simp [jointIntegerFrame, integerBaseTranslation, baseArrayJoin]
  rw [hframeEq] at hr
  have hphysicalDegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1)
      (slice.path.physicalPolynomial originalpoly j) :=
    fun j => (hdegree j).subtractConstant _
  have hphysicalRank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (physicalN i : ℝ)) Rrank (U j)
      (slice.path.physicalPolynomial originalpoly j) := by
    intro j
    exact (hasLayerSamplingRank_subtractConstant_iff (Nat.succ_pos j.val)
      _ _ _ _ _).mpr (hrank j)
  have hnonempty : ∀ a : Active, Nonempty (B a.val) := fun a =>
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) (s.hBactive a))
  let bActive : ∀ a : Active, B a.val := fun a => Classical.choice (hnonempty a)
  have hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ Pambient := by
    simpa only [Fintype.card_sigma] using s.hdim.trans (s.hDP.trans hPP)
  have hPdecay := s.modular_decay_dimension
  have hdecay := slice.stepInputLaw_sample_characteristic_decay s.hm
  have happrox' := happrox
  rw [slice.density_eq_allocatedSlicedPhysicalForecastDensity s.hBactive s.hδslice ξ,
    slice.referenceInputLaw_eq_step, slice.referencePolynomial_eq_sample] at happrox'
  dsimp only [nativeMean, comparisonError]
  rw [slice.density_eq_allocatedSlicedPhysicalForecastDensity s.hBactive s.hδslice ξ,
    slice.referenceInputLaw_eq_step, slice.referencePolynomial_eq_sample]
  dsimp only [principalLaw, stepInputLaw] at happrox' hdecay ⊢
  exact allocatedFixedPath_sliced_native_ambient_comparison
    (B := B) (U := U) (basis := b) (hR := hR) (hσ := hσ) (S := S)
    (primes := fun p : slice.path.primes => p.val)
    (exponent := fun p : slice.path.primes => slice.path.exponent p.val)
    (HP := slice.principalLength) (stepP := slice.principalStep)
    (cP := slice.principalStart) (hinsideP := slice.principalInside)
    (hHP := slice.principalLength_pos) (τ := τ) (ξ := ξ) (hτ := s.hτ) (hξ := hξ)
    (box := physicalN) (hbox := hbox) (integerFrame := slice.path.noise) (hframe := hframe)
    (HG := slice.kernelLength) (hHG := slice.kernelLength_two) (cG := slice.kernelStart)
    (stepG := slice.step) (hstepG := slice.step_pos) (hcontainedG := slice.kernelSupport)
    (e := spatialEquiv) (h0 := slice.analyticKernelDetFalse ξ)
    (h1 := slice.analyticKernelDetTrue ξ) (hB := s.hBactive)
    (sample := slice.path.sample) (hs := slice.path.hs) (ht := ht) (hσbound := hσbound)
    (H := fun j => slice.principalLength ⟨j.1.val,j.2⟩)
    (c := fun j => slice.principalStart ⟨j.1.val,j.2⟩)
    (hH := fun j => slice.activeLength_two s.hδslice j.1 j.2)
    (hδ := hδ) (hsubset := fun j => slice.activeSupport j.1 j.2)
    (hdense := fun j => hdense j.1 j.2) (q := q) (hsizeG := hsizeG) (hsmallG := hsmallG)
    (hsize := fun j => hsize j.1 j.2) (hsmall := fun j => hsmall j.1 j.2)
    (hε := hε) (hmesh := fun _ => hmesh) (hδone := hδone)
    (b := bActive) (hη := hη) (A := s.L) (hA := s.hL) (htail := htail)
    (hb := hb) (o := o) (bW := bW) (W := W) (hm := s.hm)
    (hperiod := hperiod) (hcover := hcover) (xref := slice.path.commonTuple)
    (base := slice.path.base) (read := slice.path.read)
    (hp := fun p => slice.path.prime p.val p.property)
    (hcoprime := primePower_crt_coprime (fun p : slice.path.primes => p.val)
      (fun p : slice.path.primes => slice.path.exponent p.val)
      (fun p => slice.path.prime p.val p.property) Subtype.val_injective)
    (hqN := hqN) (hV := hVpos.ne')
    (nativePoly := slice.path.physicalPolynomial originalpoly)
    (hmem := slice.path.physicalPolynomial_mem originalpoly hmem)
    (hdegree := hphysicalDegree) (hbase := hr.1) (hsmallChart := hr.2.2.1)
    (hread := hr.2.2.2 W.cover W.cover_pos)
    (ν := ν) (hσ1 := s.hσ1) (radius := s.radius)
    (hradius0 := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) s.hr3)
    (hradius3 := s.hr3) (hradius := s.hradius)
    (chartCap := s.inverse) (hchartCap := s.hinverse) (hchart := s.hchart)
    (hchartBudget := s.hbudget) (hmargin := hmargin) (htrimbase := htrimbase)
    (hVpos := hVpos) (F := F) (nativeCoeff := nativeCoeff) (δnative := δnative)
    (happrox := happrox') (hPambient := hPambient) (hEprec := hEprec)
    (hX := s.hX.trans hPP) (hdim := hdim) (hLip := hLip) (hcoverF := hcoverF)
    (hmodF := hmodF) (hmass := hmass) (hlarge := hlarge) (hRrank := hRrank)
    (hrank := hphysicalRank) (cutoff := cutoff) (hcutoff := hcutoff)
    (D := slice.decayConstant) (hD := Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (hPdecay := hPdecay) (hdecay := hdecay) (hδgrid := hδgrid)
    (hδgrid1 := hδgrid1) (hgridmesh := hgridmesh)

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [decX : DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp))
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ) physicalN τ δslice P Pbad Ppres)

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ δslice)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : slice.path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {t δ ε η : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
variable (hδ : 0 < δ) (hδone : δ ≤ 1)
variable (hdense : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), δ * S.value ≤
    ((integerProgressionSupport (slice.principalStart ⟨a.val,p⟩) (slice.step : ℤ)
      (slice.principalLength ⟨a.val,p⟩)).card : ℝ))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ slice.path.referenceModulus)
variable (hsizeG : ∀ g, q ≤ slice.kernelLength g)
variable (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / slice.kernelLength g) < 1)
variable (hsize : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), q ≤ slice.principalLength ⟨a.val,p⟩)
variable (hsmall : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
    scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / slice.principalLength ⟨a.val,p⟩) < 1)
variable (hε : 0 ≤ ε) (hmesh : (slice.step : ℝ) / S.value ≤ ε)
variable (hη : 0 < η)
variable (htail : |t| * polynomialMassC2Budget
  (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
  slicedPrincipalC2Tolerance
    (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val)))
    (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}) m 1
    (unitProfilePrincipalLowerBound B) (δ / 2) s.L η)

variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : slice.path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable {Pnative massLog capLog Edata Ptest : ℝ}
variable (data : ActualForecastData physicalN originalpoly Pnative massLog capLog Edata)
variable (hcenter : data.centerConstant = fun j => (slice.path.center j).val)
variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hUniversal : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖slice.targetAt (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb poly hm s.κ u -
    ∑ i, data.coefficient i * (data.twists i).eval physicalN
      (fun j => subtractConstant (data.centerConstant j) (poly j)) u‖ ≤ Real.exp (-Edata))
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Eprec Rrank : ℝ} (hEprec : 0 ≤ Eprec)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (cutoff : ℕ) (hcutoff : 0 < cutoff)
variable {δgrid : ℝ} (hδgrid : 0 ≤ δgrid) (hδgrid1 : δgrid ≤ 1)
variable (hgridmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) /
  forecastJointGridScale U b R S.value physicalN τ j ≤ δgrid)
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center slice.path.center slice.path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center slice.path.base slice.path.noise ≠ 0)
variable (hsampleAt : sampleFn slice.path.noise = slice.path.sample)
variable (hreadAt : readFn slice.path.noise = slice.path.read)

include hR hσ hdegree hξ hbox hframe ht hσbound hδ hδone hdense hperiod hcover hqN
  hsizeG hsmallG hsize hsmall hε hmesh hη htail ν hlattice hcompact hmargin htrimbase
  hcenter hκ hUniversal hPtest hLw hpw hcw hEprec hlarge hRrank hrank hcutoff hδgrid
  hδgrid1 hgridmesh hglobal hz hsampleAt hreadAt in

theorem native_ambient_comparison_actualForecastData :
    ‖slice.nativeMean s W originalpoly -
      (𝔼 u ∈ integerBox physicalN,
        W.eval physicalN (slice.path.physicalPolynomial originalpoly) u *
          slice.rawTarget (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb s.κ
            (slice.path.physicalPolynomial originalpoly)
            (slice.path.physicalPolynomial_mem originalpoly hmem) u)‖ ≤
      slice.comparisonError (Lip := Lip) (ξ := ξ) (t := t) (δ := δ) (ε := ε) (η := η) (q := q)
        (hδ := hδ) (o := o) (δnative := Real.exp (-Edata)) (M := Real.exp massLog)
        (Eprec := Eprec) (cutoff := cutoff) (δgrid := δgrid) := by
  have hV : 0 < (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) := by
    apply Finset.prod_pos
    intro a _
    exact_mod_cast basisAxisScale_pos (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2
  have hPa : 0 ≤ (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) := (by linarith [s.hP] : (0 : ℝ) ≤ s.P).trans (le_max_left _ _)
  have hbds := data.native_product_bounds W hPtest hLw hpw hcw
  have hLip := data.native_product_lipschitz_bound W hPtest hLw hcw
  have hexp : Real.exp (2 * max Ptest (3 * Pnative + 3) + 1) ≤ Real.exp (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) :=
    Real.exp_le_exp.mpr (le_max_right _ _)
  have happ := slice.rawTarget_actualForecastData_approx (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb
    originalpoly data hcenter s.κ hUniversal
  have hcomp := slice.native_ambient_comparison
    (s := s) (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := originalpoly)
    (hmem := hmem) (hdegree := hdegree) (ξ := ξ) (hξ := hξ) (hbox := hbox)
    (hframe := hframe) (ht := ht) (hσbound := hσbound) (hδ := hδ) (hδone := hδone)
    (hdense := hdense) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (hsizeG := hsizeG) (hsmallG := hsmallG) (hsize := hsize) (hsmall := hsmall)
    (hε := hε) (hmesh := hmesh) (hη := hη) (htail := htail)
    (gridVolume := (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ))) (hVpos := hV) (ν := ν) (hmargin := hmargin)
    (htrimbase := htrimbase) (F := data.twists) (nativeCoeff := data.coefficient)
    (δnative := Real.exp (-Edata)) (happrox := by simpa only [rawTarget, hκ] using happ)
    (hPambient := hPa) (hEprec := hEprec) (hPP := le_max_left _ _)
    (hLip := hLip.trans hexp) (hcoverF := fun i => (hbds i).2.1.trans hexp)
    (hmodF := fun i => (hbds i).2.2.trans hexp) (hmass := data.mass)
    (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank) (cutoff := cutoff)
    (hcutoff := hcutoff) (hδgrid := hδgrid) (hδgrid1 := hδgrid1) (hgridmesh := hgridmesh)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt) (hreadAt := hreadAt)
  simpa only [rawTarget, hκ] using hcomp

variable (hfinite : (integerBox physicalN).Nonempty)
variable (htarget : data.target = slice.target (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb originalpoly hmem s.κ)

include hR hσ hdegree hξ hbox hframe ht hσbound hδ hδone hdense hperiod hcover hqN
  hsizeG hsmallG hsize hsmall hε hmesh hη htail ν hlattice hcompact hmargin htrimbase
  hcenter hκ hUniversal hPtest hLw hpw hcw hEprec hlarge hRrank hrank hcutoff hδgrid
  hδgrid1 hgridmesh hglobal hz hsampleAt hreadAt hfinite htarget in

theorem native_ambient_model_comparison :
    ‖slice.nativeMean s W originalpoly -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN
          (fun j => subtractConstant (data.centerConstant j) (originalpoly j)) u.val * data.target u)‖ ≤
      slice.comparisonError (Lip := Lip) (ξ := ξ) (t := t) (δ := δ) (ε := ε) (η := η) (q := q)
        (hδ := hδ) (o := o) (δnative := Real.exp (-Edata)) (M := Real.exp massLog)
        (Eprec := Eprec) (cutoff := cutoff) (δgrid := δgrid) := by
  have hc := slice.native_ambient_comparison_actualForecastData
    (s := s) (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := originalpoly)
    (hmem := hmem) (hdegree := hdegree) (ξ := ξ) (hξ := hξ) (hbox := hbox)
    (hframe := hframe) (ht := ht) (hσbound := hσbound) (hδ := hδ) (hδone := hδone)
    (hdense := hdense) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (hsizeG := hsizeG) (hsmallG := hsmallG) (hsize := hsize) (hsmall := hsmall)
    (hε := hε) (hmesh := hmesh) (hη := hη) (htail := htail)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (data := data) (hcenter := hcenter) (hκ := hκ) (hUniversal := hUniversal)
    (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (cutoff := cutoff) (hcutoff := hcutoff) (hδgrid := hδgrid) (hδgrid1 := hδgrid1)
    (hgridmesh := hgridmesh) (C := C) (hglobal := hglobal) (hz := hz)
    (hsampleAt := hsampleAt) (hreadAt := hreadAt)
  have he := FiniteProbabilityWeights.uniformFinset_complexMean (integerBox physicalN) hfinite
    (fun u => W.eval physicalN (slice.path.physicalPolynomial originalpoly) u *
      slice.rawTarget (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb s.κ
        (slice.path.physicalPolynomial originalpoly)
        (slice.path.physicalPolynomial_mem originalpoly hmem) u)
  rw [← he] at hc
  have hfunctions :
      (fun u : integerBox physicalN => W.eval physicalN
        (fun j => subtractConstant (data.centerConstant j) (originalpoly j)) u.val * data.target u) =
      (fun u : integerBox physicalN => W.eval physicalN
        (slice.path.physicalPolynomial originalpoly) u.val *
        slice.rawTarget (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb s.κ
          (slice.path.physicalPolynomial originalpoly)
          (slice.path.physicalPolynomial_mem originalpoly hmem) u.val) := by
    funext u
    rw [hcenter, htarget]
    rfl
  rw [hfunctions]
  exact hc

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualFixedSpatialSlicedGridErrorIdentification
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [decX : DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp))
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ) physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in
theorem ambientGridError_eq_forecastJointGridError (ξ : ℝ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Lip : ℝ≥0} {δ δgrid : ℝ} (hδ : 0 < δ) (cutoff : ℕ) :
    allocatedSlicedPhysicalAmbientGridError (B := B) (U := U) (basis := b) (S := S) (E := Eout)
      (τ := τ) (ξ := ξ) (box := physicalN) (integerFrame := slice.path.noise)
      (HG := slice.kernelLength) (hHG := slice.kernelLength_two) (cG := slice.kernelStart)
      (stepG := slice.step) (hstepG := slice.step_pos) (e := spatialEquiv)
      (h0 := slice.analyticKernelDetFalse ξ) (h1 := slice.analyticKernelDetTrue ξ)
      (hδ := hδ) (o := o) (Lip := Lip) (cutoff := cutoff) (D := slice.decayConstant) (δgrid := δgrid) =
    forecastJointGridError
      (Fintype.card (Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))))
      (Fintype.card (X ⊕ AllocatedActiveIntegerAxis U b S.value))
      (Fintype.card (Σ j, I j)) cutoff slice.decayConstant
      (fixedSpatialOriginalForecastLip B (slice.slicedBlockEquiv false)
        (slice.slicedBlockEquiv true) (div_pos hδ (by norm_num : (0 : ℝ) < 2)))
      (fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) (div_pos hδ (by norm_num : (0 : ℝ) < 2)))
      (Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R)) δgrid := by
  cases Subsingleton.elim decX (Classical.decEq X)
  let := Classical.decEq X
  unfold allocatedSlicedPhysicalAmbientGridError
  dsimp only
  unfold slicedBlockEquiv
  congr 4

end ActualFixedSpatialSlicedForecastPath

namespace ActualFixedSpatialForecastSetup

variable {B U b S Dmod τ δslice}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ δslice)

include s in
omit decX in
theorem gridDimensions_le :
    Fintype.card (Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))) ≤
        Dmod + Fintype.card (Σ j, I j) ∧
      Fintype.card (X ⊕ AllocatedActiveIntegerAxis U b S.value) ≤
        Dmod + Fintype.card (Σ j, I j) ∧
      Fintype.card (Σ j, I j) ≤ Dmod + Fintype.card (Σ j, I j) := by
  have hout : Fintype.card (Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value))) ≤ Dmod := by
    rw [Fintype.card_sigma]
    exact (allocatedCongruenceRankOutput_sum_card_le s.hm (allocatedShortAxis (I := I) U b S.value)).trans s.hDmod
  have hi : Fintype.card (AllocatedActiveIntegerAxis U b S.value) ≤ ∑ j, n j := by
    calc
      _ ≤ Fintype.card (Σ j : Fin m, Fin (n j)) :=
        Fintype.card_le_of_injective (fun a : AllocatedActiveIntegerAxis U b S.value => a.val)
          (fun _ _ h => Subtype.ext h)
      _ = _ := by simp
  have hjoint : Fintype.card (X ⊕ AllocatedActiveIntegerAxis U b S.value) ≤ Dmod := by
    rw [Fintype.card_sum]
    calc
      _ ≤ Fintype.card X + ∑ j : Fin m, n j := Nat.add_le_add_left hi _
      _ ≤ Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) :=
        Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => Nat.le_add_left _ _)) _
      _ ≤ _ := s.hDmod
  exact ⟨hout.trans (Nat.le_add_right _ _), hjoint.trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩

end ActualFixedSpatialForecastSetup
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedExternalCandidateRetainedSliceLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (points : Finset (C.Variables → ℤ))
    (hpoints : points.Nonempty)
    (hbox : points ⊆ integerBox (fun i : C.Variables => A.sides i.val))

noncomputable def retainedSite (u : points) : A.Site :=
  C.site u.val (hbox u.property)

@[simp] theorem retainedSite_val (u : points) :
    (C.retainedSite points hbox u).val = C.parameter u.val := rfl

@[simp] theorem physical_retainedSite (u : points) :
    A.physical C.path (C.retainedSite points hbox u) = C.physical u.val := rfl

@[simp] theorem retainedParameter_retainedSite (u : points) :
    C.retainedParameter (C.retainedSite points hbox u).val = u.val :=
  C.retainedParameter_parameter u.val

noncomputable def retainedLaw : FiniteProbabilityWeights A.Site :=
  (FiniteProbabilityWeights.uniformFinset points hpoints).finitePushforward
    (C.retainedSite points hbox)

theorem retainedLaw_mean_parameter (f : (LayerSamplerVariables G I n B → ℤ) → ℝ) :
    (C.retainedLaw points hpoints hbox).mean (fun site => f site.val) =
      𝔼 u ∈ points, f (C.parameter u) := by
  rw [retainedLaw, FiniteProbabilityWeights.mean_finitePushforward]
  exact FiniteProbabilityWeights.uniformFinset_mean _ _ (fun u => f (C.parameter u))

theorem retainedLaw_complexMean_parameter
    (f : (LayerSamplerVariables G I n B → ℤ) → ℂ) :
    (C.retainedLaw points hpoints hbox).complexMean (fun site => f site.val) =
      𝔼 u ∈ points, f (C.parameter u) := by
  rw [retainedLaw, FiniteProbabilityWeights.complexMean_finitePushforward]
  exact FiniteProbabilityWeights.uniformFinset_complexMean _ _ (fun u => f (C.parameter u))

theorem retainedLaw_mean_physical (f : (X → ℤ) → ℝ) :
    (C.retainedLaw points hpoints hbox).mean (fun site => f (A.physical C.path site)) =
      𝔼 u ∈ points, f (C.physical u) :=
  C.retainedLaw_mean_parameter points hpoints hbox
    (fun x => f (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)))

theorem retainedLaw_complexMean_physical (f : (X → ℤ) → ℂ) :
    (C.retainedLaw points hpoints hbox).complexMean
        (fun site => f (A.physical C.path site)) =
      𝔼 u ∈ points, f (C.physical u) :=
  C.retainedLaw_complexMean_parameter points hpoints hbox
    (fun x => f (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)))

theorem retainedLaw_support (site : A.Site)
    (hsite : 0 < (C.retainedLaw points hpoints hbox).weight site) :
    ∃ u : C.Variables → ℤ, ∃ hu : u ∈ points,
      site = C.site u (hbox hu) ∧ A.physical C.path site = C.physical u := by
  obtain ⟨u, hu, _⟩ :=
    (FiniteProbabilityWeights.finitePushforward_pos_iff
      (FiniteProbabilityWeights.uniformFinset points hpoints)
      (C.retainedSite points hbox) site).mp hsite
  refine ⟨u.val, u.property, hu.symm, ?_⟩
  rw [← hu]
  rfl

theorem retainedLaw_retainedSite_pos (u : points) :
    0 < (C.retainedLaw points hpoints hbox).weight (C.retainedSite points hbox u) := by
  apply (FiniteProbabilityWeights.finitePushforward_pos_iff
    (FiniteProbabilityWeights.uniformFinset points hpoints)
    (C.retainedSite points hbox) (C.retainedSite points hbox u)).mpr
  refine ⟨u, rfl, ?_⟩
  change 0 < (Fintype.card points : ℝ)⁻¹
  let : Nonempty points := hpoints.to_subtype
  positivity

theorem retainedLaw_original :
    C.retainedLaw C.slice.integerPoints C.dense.nonempty
      C.slice.integerPoints_subset_integerBox = C.localLaw := rfl

end AllocatedExternalLocalChart

namespace AllocatedExternalCandidateProblem

variable {A} {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}

namespace Conclusion

variable (out : P.Conclusion outputCost outputMass outputScore)

noncomputable def siteLaw (z : out.retained) : FiniteProbabilityWeights A.Site :=
  (P.chart ⟨z.val, out.subset z.property⟩).retainedLaw
    (out.slice z).integerPoints (out.dense z).nonempty
    (out.slice z).integerPoints_subset_integerBox

theorem siteLaw_complexMean_physical (z : out.retained) (f : (X → ℤ) → ℂ) :
    (out.siteLaw z).complexMean (fun site => f (A.physical z.val site)) =
      𝔼 u ∈ (out.slice z).integerPoints,
        f ((P.chart ⟨z.val, out.subset z.property⟩).physical u) := by
  have h := (P.chart ⟨z.val, out.subset z.property⟩).retainedLaw_complexMean_physical
    (out.slice z).integerPoints (out.dense z).nonempty
    (out.slice z).integerPoints_subset_integerBox f
  rw [P.chart_path] at h
  exact h

theorem siteLaw_support (z : out.retained) (site : A.Site)
    (hsite : 0 < (out.siteLaw z).weight site) :
    ∃ u : (P.chart ⟨z.val, out.subset z.property⟩).Variables → ℤ,
      u ∈ (out.slice z).integerPoints ∧
      u ∈ (P.chart ⟨z.val, out.subset z.property⟩).slice.integerPoints ∧
      site.val = (P.chart ⟨z.val, out.subset z.property⟩).parameter u ∧
      A.physical z.val site = (P.chart ⟨z.val, out.subset z.property⟩).physical u := by
  obtain ⟨u, hu, hs, hp⟩ :=
    (P.chart ⟨z.val, out.subset z.property⟩).retainedLaw_support
      (out.slice z).integerPoints (out.dense z).nonempty
      (out.slice z).integerPoints_subset_integerBox site hsite
  refine ⟨u, hu, out.inside z hu, ?_, ?_⟩
  · exact congrArg Subtype.val hs
  · rw [P.chart_path] at hp
    exact hp

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

theorem siteLaw_ambientPhysicalValue_score
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : out.retained) :
    ((out.siteLaw z).complexMean (fun site => weight (A.physical z.val site) *
      observable (A.physical z.val site)
        (P.ambientPhysicalValue ambient (A.physical z.val site)))).re =
      P.ambientScore ambient ⟨z.val, out.subset z.property⟩ (out.slice z).integerPoints := by
  rw [P.ambientScore_eq_physical hσ1 H hH hchart hsmall hp ambient
    ⟨z.val, out.subset z.property⟩ _ (out.inside z)]
  exact congrArg Complex.re (out.siteLaw_complexMean_physical z (fun x =>
    weight x * observable x (P.ambientPhysicalValue ambient x)))

theorem siteLaw_score (z : out.retained) :
    outputScore ≤ ((out.siteLaw z).complexMean (fun site => weight (A.physical z.val site) *
      observable (A.physical z.val site)
        (P.ambientPhysicalValue out.ambient (A.physical z.val site)))).re := by
  rw [out.siteLaw_ambientPhysicalValue_score hσ1 H hH hchart hsmall hp]
  exact out.score z

end Conclusion
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialSlicedModelPrecision
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)}
variable {τ δslice : ℝ}

namespace ActualFixedSpatialForecastSetup

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (hR : ∀ j, 0 < R j)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

include s hR

theorem inverse_radius_le_one (j : Fin m) :
    s.inverse j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 := by
  have hnonneg : 0 ≤ s.inverse j * ((Fintype.card (I j) : ℝ) + 1) * R j :=
    mul_nonneg (mul_nonneg (s.hinverse j) (by positivity)) (hR j).le
  have hbudget := s.hbudget j
  have hcompare := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ 2 * (s.radius : ℝ) by linarith [s.hr3]) hnonneg
  nlinarith

theorem nativeAmbientLip_le_one : forecastNativeAmbientLip U b o R ≤ 1 := by
  change ‖(forecastNativeAmbientLinear U b o R).toContinuousLinearMap‖ ≤ (1 : ℝ)
  apply (forecastNativeAmbientLinear U b o R).toContinuousLinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro a
  have hcoord (k : LayerSamplerAxis I n) :
      |R a.1 * v k| ≤ R a.1 * ‖v‖ := by
    rw [abs_mul, abs_of_pos (hR a.1)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v k) (hR a.1).le
  have hrow := mixedRealPoint_norm_le (euclideanSubspace (U a.1)) (b a.1) (o a.1)
    (s.hinverse a.1) (mul_nonneg (hR a.1).le (norm_nonneg v)) (s.hchart a.1)
    (fun i => R a.1 * v ⟨a.1, Sum.inl i⟩)
    (fun i => R a.1 * v ⟨a.1, Sum.inr i⟩)
    (fun i => hcoord ⟨a.1, Sum.inl i⟩) (fun i => hcoord ⟨a.1, Sum.inr i⟩)
  have hpoint := (PiLp.norm_apply_le (mixedRealPoint (euclideanSubspace (U a.1))
    (b a.1) (o a.1) ((fun i => R a.1 * v ⟨a.1, Sum.inl i⟩),
      fun i => R a.1 * v ⟨a.1, Sum.inr i⟩)) a.2).trans hrow
  change ‖mixedRealPoint (euclideanSubspace (U a.1)) (b a.1) (o a.1)
    ((fun i => R a.1 * v ⟨a.1, Sum.inl i⟩),
      fun i => R a.1 * v ⟨a.1, Sum.inr i⟩) a.2‖ ≤ _
  apply hpoint.trans
  calc
    _ = (s.inverse a.1 * ((Fintype.card (I a.1) : ℝ) + 1) * R a.1) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (s.inverse_radius_le_one hR a.1) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

theorem nativePullbackLip_le {Lip : ℝ≥0} (hτ1 : τ ≤ 1) :
    Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R) ≤ Lip := by
  have hτnorm : ‖τ / 8‖₊ ≤ (1 : ℝ≥0) := by
    change ‖τ / 8‖ ≤ (1 : ℝ)
    rw [Real.norm_of_nonneg (div_nonneg s.hτ.le (by norm_num))]
    linarith
  exact (mul_le_mul_of_nonneg_left (max_le hτnorm (s.nativeAmbientLip_le_one hR o))
    (show 0 ≤ Lip from zero_le)).trans_eq
    (mul_one _)

theorem nativePullback_lipschitz {periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (hτ1 : τ ≤ 1)
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
    (residue : X → ZMod W.modulus) (deck : (Σ j, J j) → ZMod W.cover)
    (center : X → ℝ) (frozen : {a : LayerSamplerAxis I n // P a} → ℝ) :
    LipschitzWith Lip (W.forecastPullback U b o R P residue deck center τ frozen) :=
  (W.forecastPullback_lipschitz U b o R P residue deck center τ frozen).weaken
    (s.nativePullbackLip_le hR o hτ1)

end ActualFixedSpatialForecastSetup
end Erdos3.VectorPolynomial

end

section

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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ (Real.exp (-cost) / 2) s.P s.Pbad s.Ppres)

namespace ActualFixedSpatialSlicedForecastPath

omit [Fintype Tsp] in
theorem decayConstant_le_exp :
    slice.decayConstant ≤
      Real.exp ((s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m) :=
  forecastModularCharge_exp_bound m Dmod slice.path.Rbad
    (∏ p : slice.path.primes, p.val ^ slice.path.prescribed p.val)
    slice.path.RbadBound slice.path.presBound

omit [Fintype Tsp] in
theorem kernelWidth_lower_of_length
    (hHG : ∀ g, Real.exp (-cost) * S.value ≤ (slice.kernelLength g : ℝ)) :
    ∀ g, Real.exp (-(cost + 1)) ≤ slice.kernelWidth g := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp : Real.exp (-(cost + 1)) ≤ Real.exp (-cost) / 2 := by
    have he := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg (-(cost + 1)))
    have heq : Real.exp 1 * Real.exp (-(cost + 1)) = Real.exp (-cost) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq] at he
    linarith
  intro g
  apply hexp.trans
  have hwidth := fixedPathSliceWidth_lower S.positive slice.step_pos (slice.kernelLength_two g) (hHG g)
  change Real.exp (-cost) / 2 ≤ (slice.step : ℝ) * ((slice.kernelLength g - 1 : ℕ) : ℝ) / S.value
  rw [Nat.cast_sub (show 1 ≤ slice.kernelLength g by have := slice.kernelLength_two g; omega), Nat.cast_one]
  exact hwidth

noncomputable def comparisonGridLog (Pu : ℝ) : ℝ :=
  max Pu (max (forecastOriginalSmoothBudget m (s.P + (Fintype.card X + 1) * (cost + 1)))
    ((s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m))

noncomputable def comparisonPrecisionFloor (d : ℕ) (Pu V E : ℝ) : ℕ :=
  max (fixedPathSlicedGridMeshFloor s.D 4 V cost (2 * Pu + (E + 4) + 14))
    (forecastJointGridSamplerFloor d (comparisonGridLog s Pu) (E + 4) V s.PK)

theorem comparisonError_le_exp
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Lip : ℝ≥0} {Pu V E Edata Q ξ Mmass : ℝ}
    (hcost : 0 ≤ cost) (hPu : 2 ≤ Pu) (hE : 0 ≤ E)
    (hDsq : s.D * s.D ≤ Pu) (hAL : (s.L : ℝ) ≤ Real.exp Pu)
    (hτ1 : τ ≤ 1) (hLip : (Lip : ℝ) ≤ Real.exp Pu)
    (q : ℕ) [NeZero q] (hq : (q : ℝ) ≤ Real.exp V)
    (hfloor : comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) Pu V E ≤ S.value)
    (hHP : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
        Real.exp (-cost) * S.value ≤ (slice.principalLength ⟨a.val,p⟩ : ℝ))
    (hHG : ∀ g, Real.exp (-cost) * S.value ≤ (slice.kernelLength g : ℝ))
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ Real.exp (-(2 * Pu + (E + 4) + 14)))
    (hM : Mmass ≤ Real.exp Q) (hEdata : E + 8 ≤ Edata) :
    let d := Dmod + Fintype.card (Σ j, I j)
    let F := 2 * Pu + (E + 4) + 14
    let η := Real.exp (-F)
    let t := Real.exp (-fixedPathSlicedPerturbationLog s.D (s.D + Pu + 4) (cost + 1) F m)
    let Pg := comparisonGridLog s Pu
    slice.comparisonError (Lip := Lip) (ξ := ξ) (t := t) (δ := Real.exp (-cost))
      (ε := 2 * Real.exp cost / S.value) (η := η) (q := q) (hδ := Real.exp_pos _)
      (o := o) (δnative := Real.exp (-Edata)) (M := Mmass) (Eprec := Q + E + 8)
      (cutoff := forecastJointGridCutoff Pg (E + 4))
      (δgrid := forecastJointGridMesh d Pg (E + 4)) ≤ Real.exp (-E) := by
  intro d F η t Pg
  obtain ⟨hdout, hdj, hdc⟩ := s.gridDimensions_le
  have hNative : ((Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R) : ℝ≥0) : ℝ) ≤
      Real.exp Pu := (show ((Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R) : ℝ≥0) : ℝ) ≤
        (Lip : ℝ) from s.nativePullbackLip_le hR o hτ1).trans hLip
  have hPu0 : 0 ≤ Pu := by linarith
  have hPg : 0 ≤ Pg := hPu0.trans (le_max_left _ _)
  have hE4 : 0 ≤ E + 4 := by linarith
  have hLift : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) * m ≤ Pu :=
    (mul_le_mul s.hD.tuples s.hD.degree (Nat.cast_nonneg _) s.hD.nonneg).trans hDsq
  have hsourceFloor : fixedPathSlicedGridMeshFloor s.D 4 V cost F ≤ S.value :=
    (le_max_left _ _).trans hfloor
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have htdata := allocatedFixedPathSlicedPerturbation_chosen_tail (G := G) B U b
    s.hD.nonneg hPu0 hcost hF s.hD.tuples s.haxes s.L
    (Real.exp_pos (-F)) hAL (by rw [Real.exp_neg, inv_inv])
  have hL := allocatedOriginalSampleFullSliceLip_le_two_exp_of_allAxis B U b S
    htdata.1.le htdata.2.1 hLift
  let Kφ := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R)
  have hKK : (Kφ : ℝ) * allocatedOriginalSampleFullSliceLip B U b S t ≤
      Real.exp (2 * Pu + 2) := by
    calc
      _ ≤ Real.exp Pu * (2 * Real.exp Pu) :=
        mul_le_mul hNative hL (NNReal.coe_nonneg _) (Real.exp_nonneg _)
      _ = 2 * Real.exp (2 * Pu) := by rw [two_mul Pu, Real.exp_add]; ring
      _ ≤ Real.exp 2 * Real.exp (2 * Pu) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hNative' : (Kφ : ℝ) ≤ Real.exp (2 * Pu + 2) :=
    hNative.trans (Real.exp_le_exp.mpr (by linarith))
  let HP := fun j : PrincipalTupleIndex
    (fun a : {a // ¬allocatedShortAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) => slice.principalLength ⟨j.1.val,j.2⟩
  have hcard : (Fintype.card (PrincipalTupleIndex
      (fun a : {a // ¬allocatedShortAxis (I := I) U b S.value a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)) : ℝ) ≤ s.D :=
    (Nat.cast_le.mpr (allocatedOriginalSampleLiftInput_card_le_allAxis B U b S)).trans s.hD.tuples
  have hprec : F = (2 * Pu + 2) + (E + 4) + 12 := by dsimp only [F]; ring
  have hsrc := fixedPathSlicedSourceErrorBudget_of_floor s.hD.nonneg
    (by linarith : 2 ≤ 2 * Pu + 2) hE4 HP slice.kernelLength hcard s.hD.kernel_variables
    (NeZero.pos q) hq (by simpa only [hprec] using hsourceFloor)
    (fun j => hHP j.1 j.2) hHG (by positivity) Kφ.coe_nonneg hξ0 hKK hNative'
    (by simpa only [← hprec] using hξ)
  have hwidth := slice.kernelWidth_lower_of_length s hHG
  have hdensity := slice.density_uniform_budget s.hBactive s.hP s.hδslice s.hδsliceInv
    s.hX (s.haxes.trans s.hDP) s.hblocks (by linarith : 0 ≤ cost + 1) hwidth
  have hsm : forecastOriginalSmoothBudget m (s.P + (Fintype.card X + 1) * (cost + 1)) ≤ Pg :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hdec : (s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m ≤ Pg :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hC := (show (fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) s.hδslice : ℝ) ≤
      Real.exp (forecastOriginalSmoothBudget m (s.P + (Fintype.card X + 1) * (cost + 1))) by
        linarith [hdensity.1]).trans (Real.exp_le_exp.mpr hsm)
  have hLgrid := hdensity.2.1.trans (Real.exp_le_exp.mpr hsm)
  have hDgrid := (slice.decayConstant_le_exp s).trans (Real.exp_le_exp.mpr hdec)
  have hKgrid : (Kφ : ℝ) ≤ Real.exp Pg :=
    hNative.trans (Real.exp_le_exp.mpr (le_max_left _ _))
  unfold comparisonError
  rw [slice.ambientGridError_eq_forecastJointGridError,
    allocatedSlicedPhysicalComparisonError_eq_sourceError]
  have htotal := fixedPathSlicedAmbientScalarPrecision_error _ _ _ d hdout hdj hdc hPg hE
    hsrc.2.2 hM (Real.rpow_nonneg (Nat.cast_nonneg _) _) (NNReal.coe_nonneg _)
    (NNReal.coe_nonneg _) Kφ.coe_nonneg hDgrid hLgrid hC hKgrid
    (forecastJointGridMesh_bounds d hPg hE4).1.le le_rfl
  have hδnative : Real.exp (-Edata) ≤ Real.exp (-(E + 8)) :=
    Real.exp_le_exp.mpr (neg_le_neg hEdata)
  simp only [η, hprec, Kφ, HP, add_assoc, NNReal.coe_mul, decayConstant] at htotal ⊢
  linarith only [htotal, hδnative]

include hR in
omit [DecidableEq X] in
theorem comparisonPrecision_grid_mesh
    {Pu V E : ℝ} (hPu : 0 ≤ Pu) (hE : 0 ≤ E)
    (d q : ℕ) (hq : (q : ℝ) ≤ Real.exp V)
    (hfloor : comparisonPrecisionFloor s d Pu V E ≤ S.value)
    (hN : ∀ i, Real.exp (forecastJointGridAmbientLog d (comparisonGridLog s Pu)
      (E + 4) V s.Pτ) ≤ (physicalN i : ℝ)) :
    ∀ j, (((q * forecastJointGridCutoff (comparisonGridLog s Pu) (E + 4) : ℕ) : ℝ) /
      forecastJointGridScale U b R S.value physicalN τ j) ≤
      forecastJointGridMesh d (comparisonGridLog s Pu) (E + 4) := by
  apply forecastJointGridScale_mesh_of_floor U b d (hPu.trans (le_max_left _ _))
    (by linarith : 0 ≤ E + 4) hR s.hτ q S.value physicalN hq s.hτinv
    (fun j => (s.hK j).trans s.hKBound) _ hN
  exact (le_max_right _ _).trans hfloor

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ (Real.exp (-cost) / 2) s.P s.Pbad s.Ppres)

namespace ActualFixedSpatialSlicedForecastPath

omit [Fintype Tsp] in

theorem comparisonPrecision_geometry
    {Pu V E : ℝ} (hPu : 2 ≤ Pu) (hE : 0 ≤ E)
    (d q : ℕ) (hq0 : 0 < q) (hq : (q : ℝ) ≤ Real.exp V)
    (hfloor : comparisonPrecisionFloor s d Pu V E ≤ S.value)
    (hHP : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
        Real.exp (-cost) * S.value ≤ (slice.principalLength ⟨a.val,p⟩ : ℝ))
    (hHG : ∀ g, Real.exp (-cost) * S.value ≤ (slice.kernelLength g : ℝ)) :
    (∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
        2 ≤ slice.principalLength ⟨a.val,p⟩ ∧ q ≤ slice.principalLength ⟨a.val,p⟩ ∧
          scalarCubeGridBoundaryConstant Empty *
            ((q : ℝ) / slice.principalLength ⟨a.val,p⟩) < 1) ∧
    (∀ g, 2 ≤ slice.kernelLength g ∧ q ≤ slice.kernelLength g ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / slice.kernelLength g) < 1) ∧
    (∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
        Real.exp (-cost) * S.value ≤
          ((integerProgressionSupport (slice.principalStart ⟨a.val,p⟩) (slice.step : ℤ)
            (slice.principalLength ⟨a.val,p⟩)).card : ℝ)) := by
  let HP := fun j : PrincipalTupleIndex
    (fun a : {a // ¬allocatedShortAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) => slice.principalLength ⟨j.1.val,j.2⟩
  have hcard : (Fintype.card (PrincipalTupleIndex
      (fun a : {a // ¬allocatedShortAxis (I := I) U b S.value a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)) : ℝ) ≤ s.D :=
    (Nat.cast_le.mpr (allocatedOriginalSampleLiftInput_card_le_allAxis B U b S)).trans s.hD.tuples
  have hF : 0 ≤ 2 * Pu + (E + 4) + 14 := by linarith
  have hsource : fixedPathSlicedGridMeshFloor s.D 4 V cost (2 * Pu + (E + 4) + 14) ≤ S.value :=
    (le_max_left _ _).trans hfloor
  have hp := fixedPathSlicedGridMesh_of_floor s.hD.nonneg (by norm_num : (0 : ℝ) ≤ 4)
    hF HP hcard hq0 hq hsource (fun j => hHP j.1 j.2)
    (fun _ => (0 : ℝ)) (fun _ => by positivity)
  have hg := fixedPathSlicedGridMesh_of_floor s.hD.nonneg (by norm_num : (0 : ℝ) ≤ 4)
    hF slice.kernelLength s.hD.kernel_variables hq0 hq hsource hHG
    (fun _ => (0 : ℝ)) (fun _ => by positivity)
  refine ⟨fun a p => hp.2.2.2 ⟨a,p⟩, hg.2.2.2, ?_⟩
  intro a p
  rw [card_integerProgressionSupport _ _ _ slice.step_pos]
  exact hHP a p

omit [DecidableEq X] [Fintype Tsp] in

theorem comparisonPrecision_tail
    {Pu E : ℝ} (hcost : 0 ≤ cost) (hPu : 2 ≤ Pu) (hE : 0 ≤ E)
    (hAL : (s.L : ℝ) ≤ Real.exp Pu) :
    let F := 2 * Pu + (E + 4) + 14
    let η := Real.exp (-F)
    let t := Real.exp (-fixedPathSlicedPerturbationLog s.D (s.D + Pu + 4) (cost + 1) F m)
    0 < t ∧ t ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      |t| * polynomialMassC2Budget
        (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
          B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
      slicedPrincipalC2Tolerance
        (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
          B a.val × Fin (layerSamplerDegree I n a.val)))
        (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}) m 1
        (unitProfilePrincipalLowerBound B) (Real.exp (-cost) / 2) s.L η := by
  intro F η t
  have hF : 0 ≤ F := by dsimp only [F]; linarith
  have hη : 0 < η := Real.exp_pos _
  have ht := allocatedFixedPathSlicedPerturbation_chosen_tail (G := G) B U b
    s.hD.nonneg (by linarith : 0 ≤ Pu) hcost hF s.hD.tuples s.haxes s.L
    hη hAL (by dsimp only [η]; rw [Real.exp_neg, inv_inv])
  exact ⟨ht.1, ht.2.1, hη, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hF), ht.2.2 S⟩

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.ActualFixedSpatialSlicedForecastPath
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))

theorem comparisonPrecisionFloor_pos (d : ℕ) (Pu V E : ℝ) :
    0 < comparisonPrecisionFloor s d Pu V E :=
  (fixedPathSlicedGridMeshFloor_pos _ _ _ _ _).trans_le (le_max_left _ _)

theorem comparisonPrecisionFloor_le_exp (d : ℕ) {Pu V E : ℝ}
    (hPu : 0 ≤ Pu) (hV : 0 ≤ V) (hcost : 0 ≤ cost) (hE : 0 ≤ E) :
    (comparisonPrecisionFloor s d Pu V E : ℝ) ≤
      Real.exp (allocatedFixedPathSlicedAmbientFloorLog d s.D Pu V cost E
        (comparisonGridLog s Pu) s.PK) := by
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    linarith
  have hF : 0 ≤ 2 * Pu + (E + 4) + 14 := by positivity
  have hsrc := fixedPathSlicedGridMeshFloor_le_exp_of_prefactor s.hD.nonneg
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) hfour hV hcost hF
  have hgrid := forecastJointGridSamplerFloor_le_exp d
    (hPu.trans (le_max_left _ _) : 0 ≤ comparisonGridLog s Pu)
    (show 0 ≤ E + 4 by linarith) hV s.hPK
  unfold comparisonPrecisionFloor
  rw [Nat.cast_max]
  apply max_le
  · apply hsrc.trans (Real.exp_le_exp.mpr _)
    apply le_trans _ (le_max_left _ _)
    linarith
  · exact hgrid.trans (Real.exp_le_exp.mpr (le_max_right _ _))

end Erdos3.VectorPolynomial.ActualFixedSpatialSlicedForecastPath

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ (Real.exp (-cost) / 2) s.P s.Pbad s.Ppres)

namespace ActualFixedSpatialSlicedForecastPath

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : slice.path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {Pu V E : ℝ}
variable (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
  s.D (s.D + Pu + 4) (cost + 1) (2 * Pu + (E + 4) + 14) m))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ slice.path.referenceModulus)
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : slice.path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable {Pnative massLog capLog Edata Ptest : ℝ}
variable (data : ActualForecastData physicalN originalpoly Pnative massLog capLog Edata)
variable (hcenter : data.centerConstant = fun j => (slice.path.center j).val)
variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hUniversal : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖slice.targetAt (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb poly hm s.κ u -
    ∑ i, data.coefficient i * (data.twists i).eval physicalN
      (fun j => subtractConstant (data.centerConstant j) (poly j)) u‖ ≤ Real.exp (-Edata))
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Rrank : ℝ} (hEprec : 0 ≤ massLog + E + 8)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) (massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) (massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center slice.path.center slice.path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center slice.path.base slice.path.noise ≠ 0)
variable (hsampleAt : sampleFn slice.path.noise = slice.path.sample)
variable (hreadAt : readFn slice.path.noise = slice.path.read)

variable (hfinite : (integerBox physicalN).Nonempty)
variable (htarget : data.target = slice.target (allocatedShortIntegerSelection U b S.value)
  s.hBactive o bW hb originalpoly hmem s.κ)
variable (hcost : 0 ≤ cost) (hPu : 2 ≤ Pu) (hE : 0 ≤ E)
variable (hDsq : s.D * s.D ≤ Pu) (hAL : (s.L : ℝ) ≤ Real.exp Pu)
variable (hτ1 : τ ≤ 1) (hLip : (Lip : ℝ) ≤ Real.exp Pu)
variable (hq : (q : ℝ) ≤ Real.exp V)
variable (hfloor : comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) Pu V E ≤ S.value)
variable (hHP : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
    Real.exp (-cost) * S.value ≤ (slice.principalLength ⟨a.val,p⟩ : ℝ))
variable (hHG : ∀ g, Real.exp (-cost) * S.value ≤ (slice.kernelLength g : ℝ))
variable (hstep : (slice.step : ℝ) ≤ 2 * Real.exp cost)
variable (hξsmall : ξ ≤ Real.exp (-(2 * Pu + (E + 4) + 14)))
variable (hEdata : E + 8 ≤ Edata)
variable (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
  (Dmod + Fintype.card (Σ j, I j)) (comparisonGridLog s Pu)
  (E + 4) V s.Pτ) ≤ (physicalN i : ℝ))

include hR hσ hdegree hξ hbox hframe hσbound hperiod hcover hqN
  ν hlattice hcompact hmargin htrimbase hcenter hκ hUniversal hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hz hsampleAt hreadAt hfinite htarget
  hcost hPu hE hDsq hAL hτ1 hLip hq hfloor hHP hHG hstep hξsmall hEdata hNgrid in

theorem native_ambient_model_precision :
    ‖slice.nativeMean s W originalpoly -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN
          (fun j => subtractConstant (data.centerConstant j) (originalpoly j)) u.val *
            data.target u)‖ ≤ Real.exp (-E) := by
  have hPu0 : 0 ≤ Pu := by linarith
  have hE4 : 0 ≤ E + 4 := by linarith
  have hPg : 0 ≤ comparisonGridLog s Pu := hPu0.trans (le_max_left _ _)
  have hgeom := slice.comparisonPrecision_geometry s hPu hE
    (Dmod + Fintype.card (Σ j, I j)) q (NeZero.pos q) hq hfloor hHP hHG
  have htail := comparisonPrecision_tail s hcost hPu hE hAL
  have hgrid := comparisonPrecision_grid_mesh s (hR := hR) hPu0 hE
    (Dmod + Fintype.card (Σ j, I j)) q hq hfloor hNgrid
  have hgridbounds := forecastJointGridMesh_bounds
    (Dmod + Fintype.card (Σ j, I j)) hPg hE4
  have hcomp := slice.native_ambient_model_comparison
    (s := s) (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := originalpoly)
    (hmem := hmem) (hdegree := hdegree) (ξ := ξ) (hξ := hξ) (hbox := hbox)
    (hframe := hframe) (ht := htail.1) (hσbound := hσbound)
    (hδ := Real.exp_pos (-cost))
    (hδone := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcost))
    (hdense := hgeom.2.2) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (hsizeG := fun g => (hgeom.2.1 g).2.1)
    (hsmallG := fun g => (hgeom.2.1 g).2.2)
    (hsize := fun a p => (hgeom.1 a p).2.1)
    (hsmall := fun a p => (hgeom.1 a p).2.2)
    (ε := 2 * Real.exp cost / S.value) (hε := by positivity)
    (hmesh := div_le_div_of_nonneg_right hstep (Nat.cast_nonneg S.value))
    (hη := htail.2.2.1) (htail := htail.2.2.2.2)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (data := data) (hcenter := hcenter) (hκ := hκ) (hUniversal := hUniversal)
    (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (cutoff := forecastJointGridCutoff (comparisonGridLog s Pu) (E + 4))
    (hcutoff := forecastJointGridCutoff_pos hPg hE4)
    (hδgrid := hgridbounds.1.le) (hδgrid1 := hgridbounds.2) (hgridmesh := hgrid)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt)
    (hreadAt := hreadAt) (hfinite := hfinite) (htarget := htarget)
  exact hcomp.trans (slice.comparisonError_le_exp s o hcost hPu hE hDsq hAL
    hτ1 hLip q hq hfloor hHP hHG hξ.le hξsmall le_rfl hEdata)

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateBufferedCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m d : ℕ} {X : Type*} {J : Fin m → Type*}

noncomputable def fullTaggedBufferedCoordinates (e : Fin d ≃ Σ j, J j)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : ∀ j, J j → ℝ) (x : X → ℤ) : Fin d → ℝ :=
  fun i => eval (fun a => (x a : ℝ)) (poly (e i).1) (e i).2 - c (e i).1 (e i).2

theorem fullTaggedPhysicalIntegerPoint_eq_nearest
    (e : Fin d ≃ Σ j, J j) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : ∀ j, J j → ℝ) (x : X → ℤ) :
    fullTaggedPhysicalIntegerPoint J poly c x =
      Sum.elim x (fun a => nearestIntegerLift (fullTaggedBufferedCoordinates e poly c x)
        (e.symm a)) := by
  funext v
  rcases v with a | a
  · rfl
  · simp only [fullTaggedPhysicalIntegerPoint, Sum.elim_inr, nearestIntegerLift,
      fullTaggedBufferedCoordinates]
    rw [e.apply_symm_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

theorem fullTaggedBufferedCoordinates_close_on_slice
    {tagCount : ℕ} (e : Fin tagCount ≃ Σ j, J j)
    (u : C.Variables → ℤ) (hu : u ∈ C.slice.integerPoints) (i : Fin tagCount) :
    |fullTaggedBufferedCoordinates e poly (fun j => (C.centerLift j).val) (C.physical u) i -
      (nearestIntegerLift
        (fullTaggedBufferedCoordinates e poly (fun j => (C.centerLift j).val)
          (C.physical u)) i : ℝ)| ≤ 1 / 8 := by
  have hj : (e i).1.val + 1 ≤ m + 1 := by omega
  have hr := C.low_residual_on_slice hσ1 H hH hchart hsmall hp (m + 1) u hu
    (lowTaggedSlot J (m + 1) (e i).1 hj (e i).2)
  rw [lowTaggedPolynomial_eval] at hr
  simp only [integerSampledLowTags] at hr
  rw [lowTaggedIndex_slot] at hr
  change |eval (fun x => (C.physical u x : ℝ)) (poly (e i).1) (e i).2 -
    (C.centerLift (e i).1).val (e i).2 -
    (C.chartValues u (Sum.inr (e i)) : ℝ)| ≤ 1 / 8 at hr
  rw [C.chartValues_tag_eq_round hσ1 H hH hchart hsmall hp u
    (C.slice.integerPoints_subset_integerBox hu) (e i).1 (e i).2] at hr
  exact hr

end AllocatedExternalLocalChart

namespace AllocatedExternalCandidateProblem

variable {A} {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}

namespace Conclusion

variable (out : P.Conclusion outputCost outputMass outputScore)

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

theorem siteLaw_fullTaggedBufferedCoordinates_close
    {tagCount : ℕ} (e : Fin tagCount ≃ Σ j, J j)
    (z : out.retained) (site : A.Site) (hsite : (out.siteLaw z).weight site ≠ 0)
    (i : Fin tagCount) :
    |fullTaggedBufferedCoordinates e poly (fun j => (P.centerLift j).val)
        (A.physical z.val site) i -
      (nearestIntegerLift
        (fullTaggedBufferedCoordinates e poly (fun j => (P.centerLift j).val)
          (A.physical z.val site)) i : ℝ)| ≤ 1 / 8 := by
  have hpos : 0 < (out.siteLaw z).weight site :=
    lt_of_le_of_ne ((out.siteLaw z).nonneg site) (Ne.symm hsite)
  obtain ⟨u, _, hu, _, hphysical⟩ := out.siteLaw_support z site hpos
  rw [hphysical]
  have h := (P.chart ⟨z.val, out.subset z.property⟩).fullTaggedBufferedCoordinates_close_on_slice
    hσ1 H hH hchart hsmall hp e u hu i
  rw [P.chart_centerLift] at h
  exact h

end Conclusion
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedComparisonGridPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def preparedComparisonSourcePolynomial (t : ℝ) : ℝ :=
  2 + t * t + 2 * t

def preparedComparisonGridPolynomial (m : ℕ) (t : ℝ) : ℝ :=
  preparedComparisonSourcePolynomial t +
    (10 * t + 30) * (t + (t + 1) * (t + 1) + 1) ^ 2 +
    (2 * t) * (t + 2) * (modularRankChargeFactor m : ℝ)

theorem preparedComparisonSourcePolynomial_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ preparedComparisonSourcePolynomial t := by
  unfold preparedComparisonSourcePolynomial
  positivity

theorem preparedComparisonGridPolynomial_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ preparedComparisonGridPolynomial m t := by
  unfold preparedComparisonGridPolynomial
  have hsource := preparedComparisonSourcePolynomial_nonneg ht
  positivity

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} {Dmod : ℕ} {selected : A → Σ j, Fin (n j)}
variable {τ δslice : ℝ}

theorem slicedComparisonSourceLog_le_preparedComparisonSourcePolynomial
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod selected τ δslice)
    {t Ptest : ℝ} (ht : 1 ≤ t) (hD : s.D ≤ t) (hpcap : s.pcap ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t) :
    s.slicedComparisonSourceLog Ptest ≤ preparedComparisonSourcePolynomial t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsq : s.D * s.D ≤ t * t := mul_le_mul hD hD s.hD.nonneg ht0
  unfold ActualFixedSpatialForecastSetup.slicedComparisonSourceLog
    preparedComparisonSourcePolynomial
  rw [max_eq_right hPtest0]
  linarith

variable {cost : ℝ}

theorem comparisonGridLog_le_preparedComparisonGridPolynomial
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
    {t Ptest : ℝ} (ht : 1 ≤ t) (hm : (m : ℝ) ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hX : (Fintype.card X : ℝ) ≤ t) (hD : s.D ≤ t) (hP : s.P ≤ t)
    (hpcap : s.pcap ≤ t) (hPbad : s.Pbad ≤ t) (hPpres : s.Ppres ≤ t)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t) :
    ActualFixedSpatialSlicedForecastPath.comparisonGridLog s
      (s.slicedComparisonSourceLog Ptest) ≤ preparedComparisonGridPolynomial m t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsource := slicedComparisonSourceLog_le_preparedComparisonSourcePolynomial
    s ht hD hpcap hPtest0 hPtest
  have hsource0 := preparedComparisonSourcePolynomial_nonneg ht0
  have hmul : ((Fintype.card X : ℝ) + 1) * (cost + 1) ≤ (t + 1) * (t + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hinner0 : 0 ≤ s.P + ((Fintype.card X : ℝ) + 1) * (cost + 1) + 1 := by
    have hP0 : 0 ≤ s.P := zero_le_one.trans s.hP
    positivity
  have hinner : s.P + ((Fintype.card X : ℝ) + 1) * (cost + 1) + 1 ≤
      t + (t + 1) * (t + 1) + 1 := by linarith
  have hsquare := pow_le_pow_left₀ hinner0 hinner 2
  have hcoef : 10 * (m : ℝ) + 30 ≤ 10 * t + 30 := by linarith
  have hsmooth : forecastOriginalSmoothBudget m
      (s.P + (Fintype.card X + 1) * (cost + 1)) ≤
      (10 * t + 30) * (t + (t + 1) * (t + 1) + 1) ^ 2 := by
    unfold forecastOriginalSmoothBudget
    exact mul_le_mul hcoef hsquare (sq_nonneg _) (by positivity)
  have hsmooth0 : 0 ≤ (10 * t + 30) * (t + (t + 1) * (t + 1) + 1) ^ 2 := by
    positivity
  have hprod : (s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) ≤ (2 * t) * (t + 2) := by
    simp only [Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hmodular : (s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) *
      (modularRankChargeFactor m : ℝ) ≤
      (2 * t) * (t + 2) * (modularRankChargeFactor m : ℝ) :=
    mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
  have hmodular0 : 0 ≤ (2 * t) * (t + 2) * (modularRankChargeFactor m : ℝ) := by
    positivity
  unfold ActualFixedSpatialSlicedForecastPath.comparisonGridLog
    preparedComparisonGridPolynomial
  exact max_le (by linarith only [hsource, hsmooth0, hmodular0])
    (max_le (by linarith only [hsmooth, hsource0, hmodular0])
      (by linarith only [hmodular, hsource0, hsmooth0]))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedCenteredDeterminingSlots
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
variable {E : Fin m → Type} [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space))]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)))
variable (hmem : ∀ j α, coefficients (L j).poly α ∈ (L j).space)

noncomputable def sortedDeterminingPolynomial
    (i : Fin (Fintype.card (Σ j, E j))) : MvPolynomial X ℝ :=
  L.determiningPolynomial bW hmem (sortedLayerCoordinateEquiv E i)

noncomputable def sortedDeterminingMatrix {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n)
    (a : Fin (Fintype.card (Σ j, E j))) : ℤ :=
  L.determiningMatrix bW (e i) (sortedLayerCoordinateEquiv E a)

theorem sortedDeterminingPolynomial_support
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (i : Fin (Fintype.card (Σ j, E j))) :
    L.sortedDeterminingPolynomial bW hmem i ∈
      weightedSupportLE (fun _ : X => 1) (sortedLayerCoordinateWeight E i) := by
  apply (mem_weightedSupportLE_iff _ _ _).mpr
  change (L.sortedDeterminingPolynomial bW hmem i).weightedTotalDegree (1 : X → ℕ) ≤ _
  rw [MvPolynomial.weightedTotalDegree_one]
  exact L.determiningPolynomial_degree bW hmem hdegree (sortedLayerCoordinateEquiv E i)

theorem sortedDeterminingMatrix_weight {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n)
    (a : Fin (Fintype.card (Σ j, E j)))
    (hne : L.sortedDeterminingMatrix bW e i a ≠ 0) :
    sortedLayerCoordinateWeight E a ≤ (e i).1.val + 1 :=
  (L.determiningMatrix_weight bW (e i) (sortedLayerCoordinateEquiv E a) hne).le

theorem sortedDeterminingPolynomial_reconstruction {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (x : X → ℝ) (i : Fin n) :
    realIntegerMatrix (L.sortedDeterminingMatrix bW e)
      (fun a => MvPolynomial.aeval x (L.sortedDeterminingPolynomial bW hmem a)) i =
        eval x (L (e i).1).poly (e i).2 := by
  change (∑ a, (L.determiningMatrix bW (e i) (sortedLayerCoordinateEquiv E a) : ℝ) *
      MvPolynomial.eval x (L.determiningPolynomial bW hmem (sortedLayerCoordinateEquiv E a))) = _
  rw [sum_sortedLayerCoordinateEquiv E (fun a =>
    (L.determiningMatrix bW (e i) a : ℝ) *
      MvPolynomial.eval x (L.determiningPolynomial bW hmem a))]
  exact (L.determiningPolynomial_reconstruction bW hmem x (e i)).symm

include bW

theorem integral_determining_card : Fintype.card (Σ j, E j) = ∑ j, (L j).rank := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact (L j).integralCoordinateBasis_card (bW j)

theorem sortedDeterminingRecovered_rank {s d₀ d D returned : ℕ}
    (hprepared : (∑ j, (L j).rank) ≤ m * D)
    (hD : D ≤ d) (hreturned : returned ≤ d₀ + s * (d - D)) (hm : m ≤ s) :
    Fintype.card (Σ j, E j) + returned ≤ d₀ + s * d := by
  apply recursive_patch_step_rank_bound hD hreturned (j := m) _ hm
  rw [L.integral_determining_card bW]
  exact hprepared

noncomputable def determiningPatch {s : ℕ} (hm : m ≤ s)
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (Φ : PatchKernel (Fintype.card (Σ j, E j))) :
    PolynomialPatch X s (Fintype.card (Σ j, E j)) :=
  PolynomialPatch.ofCoordinates (sortedLayerCoordinateWeight E)
    (sortedLayerCoordinateWeight_pos E)
    (fun i => (sortedLayerCoordinateWeight_le E i).trans hm)
    (sortedLayerCoordinateWeight_mono E)
    (L.sortedDeterminingPolynomial bW hmem)
    (L.sortedDeterminingPolynomial_support bW hmem hdegree) Φ

noncomputable def padDeterminingRecovered {s d₀ d D returned : ℕ}
    (hprepared : (∑ j, (L j).rank) ≤ m * D)
    (hs : 1 ≤ s) (hD : D ≤ d) (hreturned : returned ≤ d₀ + s * (d - D)) (hm : m ≤ s)
    (Q : PolynomialPatch X s (Fintype.card (Σ j, E j) + returned)) :
    PolynomialPatch X s (d₀ + s * d) :=
  Q.padRank hs (L.sortedDeterminingRecovered_rank bW hprepared hD hreturned hm)

@[simp] theorem padDeterminingRecovered_value {s d₀ d D returned : ℕ}
    (hprepared : (∑ j, (L j).rank) ≤ m * D)
    (hs : 1 ≤ s) (hD : D ≤ d) (hreturned : returned ≤ d₀ + s * (d - D)) (hm : m ≤ s)
    (Q : PolynomialPatch X s (Fintype.card (Σ j, E j) + returned)) (x : X → ℝ) :
    (L.padDeterminingRecovered bW hprepared hs hD hreturned hm Q).value x = Q.value x :=
  PolynomialPatch.padRank_value _ _ _ _

@[simp] theorem padDeterminingRecovered_lip {s d₀ d D returned : ℕ}
    (hprepared : (∑ j, (L j).rank) ≤ m * D)
    (hs : 1 ≤ s) (hD : D ≤ d) (hreturned : returned ≤ d₀ + s * (d - D)) (hm : m ≤ s)
    (Q : PolynomialPatch X s (Fintype.card (Σ j, E j) + returned)) :
    (L.padDeterminingRecovered bW hprepared hs hD hreturned hm Q).kernel.lip =
      Q.kernel.lip + 4 := PolynomialPatch.padRank_lip _ _ _

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
variable {E : Fin m → Type} [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space))]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)))
variable (c : ∀ j, (L j).space)

noncomputable def determiningCenterCoordinate (a : L.DeterminingIndex E) : ℝ :=
  ((L a.1).integralCoordinateBasis (bW a.1)).repr (c a.1) a.2

theorem determiningCenterCoordinate_reconstruction (r : L.PreparedCoordinate) :
    (c r.1).val r.2 = ∑ a : L.DeterminingIndex E,
      (L.determiningMatrix bW r a : ℝ) * L.determiningCenterCoordinate bW c a := by
  classical
  rw [Fintype.sum_sigma]
  have heq (u : Fin m) :
      (∑ a : E u, (L.determiningMatrix bW r ⟨u, a⟩ : ℝ) *
        L.determiningCenterCoordinate bW c ⟨u, a⟩) =
      if h : u = r.1 then
        ∑ a : E r.1, ((L r.1).integralCoordinateMatrix (bW r.1) r.2 a : ℝ) *
          L.determiningCenterCoordinate bW c ⟨r.1, a⟩
      else 0 := by
    by_cases h : u = r.1
    · subst u
      simp [determiningMatrix]
    · simp [determiningMatrix, h]
  simp_rw [heq]
  rw [Fintype.sum_dite_eq']
  have h := congrArg (fun v : (L r.1).space => v.val r.2)
    (((L r.1).integralCoordinateBasis (bW r.1)).sum_repr (c r.1))
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, determiningCenterCoordinate,
    RankPreparationLayer.integralCoordinateMatrix_cast, mul_comm] using h.symm

noncomputable def sortedDeterminingCenter
    (a : Fin (Fintype.card (Σ j, E j))) : ℝ :=
  L.determiningCenterCoordinate bW c (sortedLayerCoordinateEquiv E a)

theorem sortedDeterminingCenter_reconstruction {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n) :
    realIntegerMatrix (L.sortedDeterminingMatrix bW e)
      (L.sortedDeterminingCenter bW c) i = (c (e i).1).val (e i).2 := by
  change (∑ a, (L.determiningMatrix bW (e i) (sortedLayerCoordinateEquiv E a) : ℝ) *
    L.determiningCenterCoordinate bW c (sortedLayerCoordinateEquiv E a)) = _
  rw [sum_sortedLayerCoordinateEquiv E (fun a =>
    (L.determiningMatrix bW (e i) a : ℝ) * L.determiningCenterCoordinate bW c a)]
  exact (L.determiningCenterCoordinate_reconstruction bW c (e i)).symm

variable (hmem : ∀ j α, coefficients (L j).poly α ∈ (L j).space)

noncomputable def centeredDeterminingPolynomial
    (a : Fin (Fintype.card (Σ j, E j))) : MvPolynomial X ℝ :=
  L.sortedDeterminingPolynomial bW hmem a - MvPolynomial.C (L.sortedDeterminingCenter bW c a)

theorem centeredDeterminingPolynomial_support
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (a : Fin (Fintype.card (Σ j, E j))) :
    L.centeredDeterminingPolynomial bW c hmem a ∈
      weightedSupportLE (fun _ : X => 1) (sortedLayerCoordinateWeight E a) :=
  (weightedSupportLE _ _).sub_mem
    (L.sortedDeterminingPolynomial_support bW hmem hdegree a)
    (weightedSupportLE_C _ _ _)

theorem centeredDeterminingPolynomial_reconstruction {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (x : X → ℝ) (i : Fin n) :
    realIntegerMatrix (L.sortedDeterminingMatrix bW e)
      (fun a => MvPolynomial.aeval x (L.centeredDeterminingPolynomial bW c hmem a)) i =
      eval x (L (e i).1).poly (e i).2 - (c (e i).1).val (e i).2 := by
  calc
    _ = realIntegerMatrix (L.sortedDeterminingMatrix bW e)
        (fun a => MvPolynomial.aeval x (L.sortedDeterminingPolynomial bW hmem a)) i -
        realIntegerMatrix (L.sortedDeterminingMatrix bW e)
          (L.sortedDeterminingCenter bW c) i := by
      simp only [centeredDeterminingPolynomial, realIntegerMatrix, map_sub,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        mul_sub, Finset.sum_sub_distrib]
    _ = _ := by rw [L.sortedDeterminingPolynomial_reconstruction bW hmem,
      L.sortedDeterminingCenter_reconstruction bW c]

theorem fullTaggedBufferedCoordinates_eq_centeredDetermining {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (x : X → ℤ) :
    fullTaggedBufferedCoordinates e (fun j => (L j).poly) (fun j => (c j).val) x =
      realIntegerMatrix (L.sortedDeterminingMatrix bW e)
        (fun a => MvPolynomial.aeval (fun i => (x i : ℝ))
          (L.centeredDeterminingPolynomial bW c hmem a)) := by
  funext i
  exact (L.centeredDeterminingPolynomial_reconstruction bW c hmem e
    (fun i => (x i : ℝ)) i).symm

noncomputable def centeredDeterminingPatch {s : ℕ} (hm : m ≤ s)
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (Φ : PatchKernel (Fintype.card (Σ j, E j))) :
    PolynomialPatch X s (Fintype.card (Σ j, E j)) :=
  PolynomialPatch.ofCoordinates (sortedLayerCoordinateWeight E)
    (sortedLayerCoordinateWeight_pos E)
    (fun i => (sortedLayerCoordinateWeight_le E i).trans hm)
    (sortedLayerCoordinateWeight_mono E)
    (L.centeredDeterminingPolynomial bW c hmem)
    (L.centeredDeterminingPolynomial_support bW c hmem hdegree) Φ

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedConcreteComparisonGridBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

noncomputable def preparedSlicedForecastGridLog (m M nX Jalloc : ℕ)
    (Pdim cost gainLog Qstride Ptest : ℝ) : ℝ :=
  max (preparedSlicedForecastSourceLog m M Jalloc Ptest)
    (max (forecastOriginalSmoothBudget m
      (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost + (nX + 1) * (cost + 1)))
      ((preparedSlicedForecastBadLog m nX Qstride gainLog + (cost + 1)) *
        ((nX + m * M + 2 : ℕ) : ℝ) * modularRankChargeFactor m))

noncomputable def preparedSlicedForecastComparisonFloorLog (m M nX Jalloc d : ℕ)
    (Pdim cost pRadius gainLog Qstride Ptest V E : ℝ) : ℝ :=
  allocatedFixedPathSlicedAmbientFloorLog d
    (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
    (preparedSlicedForecastSourceLog m M Jalloc Ptest) V cost E
    (preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest) pRadius

noncomputable def preparedSlicedForecastPerturbationLog (m M Jalloc : ℕ)
    (cost Ptest E : ℝ) : ℝ :=
  let D := allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)
  let Pu := preparedSlicedForecastSourceLog m M Jalloc Ptest
  fixedPathSlicedPerturbationLog D (D + Pu + 4) (cost + 1) (2 * Pu + (E + 4) + 14) m

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedActualSlicedForecastSetup_comparison_floor {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4)
    (d : ℕ) (Ptest V E : ℝ) (hV : 0 ≤ V) (hE : 0 ≤ E) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    ActualFixedSpatialSlicedForecastPath.comparisonGridLog s
        (s.slicedComparisonSourceLog Ptest) =
      preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest ∧
    (ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s d
        (s.slicedComparisonSourceLog Ptest) V E : ℝ) ≤
      Real.exp (preparedSlicedForecastComparisonFloorLog m M nX Jalloc d
        Pdim cost pRadius gainLog Qstride Ptest V E) ∧
    fixedPathSlicedPerturbationLog s.D (s.D + s.slicedComparisonSourceLog Ptest + 4)
        (cost + 1) (2 * s.slicedComparisonSourceLog Ptest + (E + 4) + 14) m =
      preparedSlicedForecastPerturbationLog m M Jalloc cost Ptest E ∧
    ∀ periodLog childLog : ℝ,
      ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s d
          (s.slicedComparisonSourceLog Ptest) V E ≤
        preparedSlicedForecastCommonFloor periodLog childLog cost
          (preparedSlicedForecastComparisonFloorLog m M nX Jalloc d
            Pdim cost pRadius gainLog Qstride Ptest V E) := by
  intro s
  obtain ⟨hP, hscale, hbad, hpres, hκ, hκeq, hprimitive⟩ :=
    preparedActualSlicedForecastSetup_scalar_values (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio
      hR hRone hRinv hσone forward hforward hforwardBound radius T hT hradius
      inverse hinverse hchart hsourceBudget
  obtain ⟨hτ, hPK, hPF', hD⟩ :=
    preparedActualSlicedForecastSetup_scalar_values_extended (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio
      hR hRone hRinv hσone forward hforward hforwardBound radius T hT hradius
      inverse hinverse hchart hsourceBudget
  obtain ⟨hpcap, hPu⟩ :=
    preparedActualSlicedForecastSetup_comparison_logs (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio
      hR hRone hRinv hσone forward hforward hforwardBound radius T hT hradius
      inverse hinverse hchart hsourceBudget Ptest
  change s.P = _ at hP
  change s.Pbad = _ at hbad
  change s.Ppres = _ at hpres
  change s.PK = _ at hPK
  change s.D = _ at hD
  change s.slicedComparisonSourceLog Ptest = _ at hPu
  have hgrid : ActualFixedSpatialSlicedForecastPath.comparisonGridLog s
      (s.slicedComparisonSourceLog Ptest) =
      preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest := by
    simp only [ActualFixedSpatialSlicedForecastPath.comparisonGridLog,
      preparedSlicedForecastGridLog, hPu, hP, hbad, hpres, Fintype.card_fin]
  have hPu0 : 0 ≤ s.slicedComparisonSourceLog Ptest := by
    rw [hPu]
    unfold preparedSlicedForecastSourceLog
    have := preparedSlicedForecastPrimitiveCap_one_le
    positivity
  have hfloor := ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor_le_exp
    s d hPu0 hV hcost hE
  rw [hgrid] at hfloor
  have hbound : (ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s d
      (s.slicedComparisonSourceLog Ptest) V E : ℝ) ≤
      Real.exp (preparedSlicedForecastComparisonFloorLog m M nX Jalloc d
        Pdim cost pRadius gainLog Qstride Ptest V E) := by
    simpa only [hD, hPu, hPK, preparedSlicedForecastComparisonFloorLog] using hfloor
  refine ⟨hgrid, hbound, ?_, ?_⟩
  · simp only [hD, hPu, preparedSlicedForecastPerturbationLog]
  · intro periodLog childLog
    exact (preparedSlicedForecastCommonFloor_bounds periodLog childLog cost
      (preparedSlicedForecastComparisonFloorLog m M nX Jalloc d
        Pdim cost pRadius gainLog Qstride Ptest V E)).2.2.2.2.2.2 _ hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedSlicedForecastSpatialBudget_nonneg (m M nX Jalloc : ℕ)
    (Pdim cost : ℝ) : 0 ≤ preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost := by
  have hD := (allocatedComparisonDimension_bounds m
    (Nat.cast_nonneg (enlargedPreparedCommonSamplerDimension m M Jalloc))).1
  unfold preparedSlicedForecastSpatialBudget
  apply le_trans _ (le_max_left _ _)
  positivity

theorem preparedSlicedForecastSourceLog_nonneg (m M Jalloc : ℕ) (Ptest : ℝ) :
    0 ≤ preparedSlicedForecastSourceLog m M Jalloc Ptest := by
  have hcap : 0 ≤ preparedSlicedForecastPrimitiveCap :=
    zero_le_one.trans preparedSlicedForecastPrimitiveCap_one_le
  unfold preparedSlicedForecastSourceLog
  positivity

theorem preparedSlicedForecastGridLog_nonneg (m M nX Jalloc : ℕ)
    (Pdim cost gainLog Qstride Ptest : ℝ) :
    0 ≤ preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest :=
  (preparedSlicedForecastSourceLog_nonneg m M Jalloc Ptest).trans (le_max_left _ _)

theorem preparedSlicedForecastSourceLog_le_preparedComparisonSourcePolynomial
    (m M Jalloc : ℕ) {t Ptest : ℝ} (ht : 1 ≤ t)
    (hD : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ t)
    (hpcap : preparedSlicedForecastPrimitiveCap ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t) :
    preparedSlicedForecastSourceLog m M Jalloc Ptest ≤
      preparedComparisonSourcePolynomial t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hD0 := (allocatedComparisonDimension_bounds m
    (Nat.cast_nonneg (enlargedPreparedCommonSamplerDimension m M Jalloc))).1
  have hsq := mul_le_mul hD hD hD0 ht0
  unfold preparedSlicedForecastSourceLog preparedComparisonSourcePolynomial
  rw [max_eq_right hPtest0, pow_two]
  linarith

theorem preparedSlicedForecastGridLog_le_preparedComparisonGridPolynomial
    (m M nX Jalloc : ℕ) {t Pdim cost gainLog Qstride Ptest : ℝ}
    (ht : 1 ≤ t) (hm : (m : ℝ) ≤ t) (hDmod : ((nX + m * M : ℕ) : ℝ) ≤ t)
    (hD : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ t)
    (hP : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ≤ t)
    (hpcap : preparedSlicedForecastPrimitiveCap ≤ t)
    (hPbad : preparedSlicedForecastBadLog m nX Qstride gainLog ≤ t)
    (hcost0 : 0 ≤ cost) (hcostOne : cost + 1 ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t) :
    preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest ≤
      preparedComparisonGridPolynomial m t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hX : (nX : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_add_right nX (m * M))).trans hDmod
  have hsource := preparedSlicedForecastSourceLog_le_preparedComparisonSourcePolynomial
    m M Jalloc ht hD hpcap hPtest0 hPtest
  have hsource0 := preparedComparisonSourcePolynomial_nonneg ht0
  have hmul : ((nX : ℝ) + 1) * (cost + 1) ≤ (t + 1) * (t + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hP0 := preparedSlicedForecastSpatialBudget_nonneg m M nX Jalloc Pdim cost
  have hinner0 : 0 ≤ preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost +
      ((nX : ℝ) + 1) * (cost + 1) + 1 := by positivity
  have hinner : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost +
      ((nX : ℝ) + 1) * (cost + 1) + 1 ≤ t + (t + 1) * (t + 1) + 1 := by linarith
  have hsquare := pow_le_pow_left₀ hinner0 hinner 2
  have hcoef : 10 * (m : ℝ) + 30 ≤ 10 * t + 30 := by linarith
  have hsmooth : forecastOriginalSmoothBudget m
      (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost +
        ((nX : ℝ) + 1) * (cost + 1)) ≤
      (10 * t + 30) * (t + (t + 1) * (t + 1) + 1) ^ 2 := by
    unfold forecastOriginalSmoothBudget
    exact mul_le_mul hcoef hsquare (sq_nonneg _) (by positivity)
  have hsmooth0 : 0 ≤ (10 * t + 30) * (t + (t + 1) * (t + 1) + 1) ^ 2 := by
    positivity
  have hDmodTwo : ((nX + m * M + 2 : ℕ) : ℝ) ≤ t + 2 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using add_le_add hDmod (le_refl (2 : ℝ))
  have hprod : (preparedSlicedForecastBadLog m nX Qstride gainLog + (cost + 1)) *
      ((nX + m * M + 2 : ℕ) : ℝ) ≤ (2 * t) * (t + 2) :=
    mul_le_mul (by linarith) hDmodTwo (Nat.cast_nonneg _) (by positivity)
  have hmodular := mul_le_mul_of_nonneg_right hprod
    (Nat.cast_nonneg (modularRankChargeFactor m))
  have hmodular0 : 0 ≤ (2 * t) * (t + 2) * (modularRankChargeFactor m : ℝ) := by
    positivity
  unfold preparedSlicedForecastGridLog preparedComparisonGridPolynomial
  exact max_le (by linarith only [hsource, hsmooth0, hmodular0])
    (max_le (by linarith only [hsmooth, hsource0, hmodular0])
      (by linarith only [hmodular, hsource0, hsmooth0]))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PreparedDeterminingMatrixBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
variable {E : Fin m → Type} [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space))]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)))

theorem determiningMatrix_row_abs_sum (r : L.PreparedCoordinate) :
    (∑ a : L.DeterminingIndex E, |(L.determiningMatrix bW r a : ℝ)|) =
      ∑ a : E r.1, |((L r.1).integralCoordinateBasis (bW r.1) a).val r.2| := by
  classical
  rw [Fintype.sum_sigma]
  have heq (u : Fin m) :
      (∑ a : E u, |(L.determiningMatrix bW r ⟨u, a⟩ : ℝ)|) =
      if h : u = r.1 then
        ∑ a : E r.1, |((L r.1).integralCoordinateBasis (bW r.1) a).val r.2|
      else 0 := by
    by_cases h : u = r.1
    · subst u
      simp only [determiningMatrix, ↓reduceDIte,
        (L r.1).integralCoordinateMatrix_cast (bW r.1)]
    · simp [determiningMatrix, h]
  simp_rw [heq]
  exact Fintype.sum_dite_eq' _ _

theorem sortedDeterminingMatrix_row_abs_sum {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n) :
    (∑ a, |(L.sortedDeterminingMatrix bW e i a : ℝ)|) =
      ∑ a : E (e i).1, |((L (e i).1).integralCoordinateBasis (bW (e i).1) a).val (e i).2| := by
  change (∑ a, |(L.determiningMatrix bW (e i) (sortedLayerCoordinateEquiv E a) : ℝ)|) = _
  rw [sum_sortedLayerCoordinateEquiv E (fun a => |(L.determiningMatrix bW (e i) a : ℝ)|)]
  exact L.determiningMatrix_row_abs_sum bW (e i)

theorem sortedDeterminingMatrix_row_abs_sum_le {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n) {B : ℝ}
    (hB : ∀ a : E (e i).1,
      |((L (e i).1).integralCoordinateBasis (bW (e i).1) a).val (e i).2| ≤ B) :
    (∑ a, |(L.sortedDeterminingMatrix bW e i a : ℝ)|) ≤ (L (e i).1).rank * B := by
  rw [L.sortedDeterminingMatrix_row_abs_sum bW e i]
  calc
    _ ≤ ∑ _a : E (e i).1, B := Finset.sum_le_sum (fun a _ => hB a)
    _ = (L (e i).1).rank * B := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        (L (e i).1).integralCoordinateBasis_card (bW (e i).1)]

theorem sortedDeterminingMatrix_row_abs_sum_le_of_basis_norm {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n) {B : ℝ}
    (hB : ∀ a : E (e i).1, ‖(bW (e i).1 a).val‖ ≤ B) :
    (∑ a, |(L.sortedDeterminingMatrix bW e i a : ℝ)|) ≤ (L (e i).1).rank * B := by
  apply L.sortedDeterminingMatrix_row_abs_sum_le bW e i
  intro a
  change |(((bW (e i).1).ofZLatticeBasis ℝ _) a).val (e i).2| ≤ B
  rw [Basis.ofZLatticeBasis_apply]
  have hcoord := PiLp.norm_apply_le (bW (e i).1 a).val.val (e i).2
  rw [Real.norm_eq_abs] at hcoord
  exact hcoord.trans (hB a)

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3

open Module Submodule VectorPolynomial BohrLattice.MinkowskiSecondBox
open scoped BigOperators

namespace RankPreparationLayer

variable {X J : Type} (L : RankPreparationLayer X J)

theorem rank_le_coord_card : L.rank ≤ Fintype.card L.Coord := by
  have h := L.rank_add_orthogonal_finrank
  omega

attribute [local irreducible] rank

theorem shortIntegralBasisNormBound_le_exp {H R : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hcoord : (Fintype.card L.Coord : ℝ) ≤ p)
    (hcols : (Fintype.card L.Column : ℝ) ≤ p)
    (hrows : (Fintype.card L.Row : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hR : (R : ℝ) ≤ Real.exp p) :
    L.shortIntegralBasisNormBound H R ≤ Real.exp ((p + 2) ^ 124) := by
  have hrank : (L.rank : ℝ) ≤ p :=
    (Nat.cast_le.mpr L.rank_le_coord_card).trans hcoord
  have hgen := jointSpaceGeneratorHeight_le_exp
    (Fintype.card L.Coord) (Fintype.card L.Column) (Fintype.card L.Row) H R
    hp hcoord hcols hrows hH hR
  have hfront : (L.rank : ℝ) * L.rank.factorial * minkowskiSecondConstant L.rank ≤
      Real.exp (4 * (p + 1) ^ 2) := by
    calc
      _ ≤ projectedAxisNormBudget L.rank := by
        unfold projectedAxisNormBudget
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (show (L.rank : ℝ) ≤ L.rank + 1 by linarith) (Nat.cast_nonneg _))
          (minkowskiSecondConstant_nonneg L.rank)
      _ ≤ Real.exp (4 * ((L.rank : ℝ) + 1) ^ 2) := projectedAxisNormBudget_le_exp L.rank
      _ ≤ _ := Real.exp_le_exp.mpr (by gcongr)
  have hcoordexp : (Fintype.card L.Coord : ℝ) ≤ Real.exp p :=
    hcoord.trans (by linarith only [Real.add_one_le_exp p])
  have hpow :
      (jointSpaceGeneratorHeight (Fintype.card L.Coord) (Fintype.card L.Column)
        (Fintype.card L.Row) H R : ℝ) ^ (Fintype.card L.Coord * Fintype.card L.Coord) ≤
      Real.exp (p ^ 2 * (p + 2) ^ 120) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hgen _).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    simp only [Nat.cast_mul]
    calc
      (Fintype.card L.Coord : ℝ) * Fintype.card L.Coord * (p + 2) ^ 120 ≤
          (p * p) * (p + 2) ^ 120 := by gcongr
      _ = _ := by rw [pow_two]
  have hnorm : L.shortIntegralBasisNormBound H R ≤
      Real.exp (4 * (p + 1) ^ 2 + p + p ^ 2 * (p + 2) ^ 120) := by
    unfold shortIntegralBasisNormBound
    calc
      _ ≤ Real.exp (4 * (p + 1) ^ 2) *
          (Real.exp p * Real.exp (p ^ 2 * (p + 2) ^ 120)) := by
        apply mul_le_mul hfront (mul_le_mul hcoordexp hpow (by positivity)
          (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [Real.exp_add, Real.exp_add, mul_assoc]
  apply hnorm.trans (Real.exp_le_exp.mpr ?_)
  have hbase : 1 ≤ p + 2 := by linarith
  have hsmall : 4 * (p + 1) ^ 2 + p ≤ 5 * (p + 2) ^ 2 := by nlinarith
  have hcube : (5 : ℝ) ≤ (p + 2) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith : (2 : ℝ) ≤ p + 2) 3
    norm_num at h
    linarith
  have hsmall' : 4 * (p + 1) ^ 2 + p ≤ (p + 2) ^ 5 := by
    apply hsmall.trans
    calc
      5 * (p + 2) ^ 2 ≤ (p + 2) ^ 3 * (p + 2) ^ 2 := by gcongr
      _ = _ := by rw [← pow_add]
  have hmain : p ^ 2 * (p + 2) ^ 120 ≤ (p + 2) ^ 122 := by
    calc
      _ ≤ (p + 2) ^ 2 * (p + 2) ^ 120 := by gcongr; linarith
      _ = _ := by rw [← pow_add]
  have hsmall122 := hsmall'.trans (pow_le_pow_right₀ hbase (by decide : 5 ≤ 122))
  calc
    _ ≤ (p + 2) ^ 122 + (p + 2) ^ 122 := add_le_add hsmall122 hmain
    _ = 2 * (p + 2) ^ 122 := (two_mul _).symm
    _ ≤ (p + 2) * (p + 2) ^ 122 := by gcongr; linarith
    _ = (p + 2) ^ 123 := (pow_succ' (p + 2) 122).symm
    _ ≤ (p + 2) ^ 124 := pow_le_pow_right₀ hbase (by decide)

theorem exists_bounded_integral_basis {d H R : ℕ} {p : ℝ}
    (hL : L.Valid d H R) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hp : 0 ≤ p) (hcoord : (Fintype.card L.Coord : ℝ) ≤ p)
    (hcols : (Fintype.card L.Column : ℝ) ≤ p)
    (hrows : (Fintype.card L.Row : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hRp : (R : ℝ) ≤ Real.exp p) :
    ∃ bW : Basis (Fin L.rank) ℤ
      (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space)),
      ∀ a, ‖(bW a).val‖ ≤ Real.exp ((p + 2) ^ 124) := by
  obtain ⟨bW, hbW⟩ := L.exists_short_integral_basis hL hH hR
  exact ⟨bW, fun a => (hbW a).trans
    (L.shortIntegralBasisNormBound_le_exp hp hcoord hcols hrows hHp hRp)⟩

end RankPreparationLayer

def preparedIntegralBasisExponent (m : ℕ) : ℕ :=
  (budgetDepthExponent 38 m + 2) * 124

namespace RankPreparationFamily

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

theorem PreparedHeights.exists_bounded_integral_bases
    {p : ℝ} {R : ℕ} (hL : L.PreparedHeights p R)
    (hp : 0 ≤ p) (hR : 1 ≤ R) (hRp : (R : ℝ) ≤ Real.exp p)
    (hcoord : ∀ j, (Fintype.card (L j).Coord : ℝ) ≤ p)
    (hcols : ∀ j, (Fintype.card (L j).Column : ℝ) ≤ p)
    (hrows : ∀ j, (Fintype.card (L j).Row : ℝ) ≤ p) :
    ∃ bW : ∀ j, Basis (PreparedSamplerContinuous L j) ℤ
      (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)),
      ∀ j a, ‖(bW j a).val‖ ≤ Real.exp ((p + 2) ^ preparedIntegralBasisExponent m) := by
  let q := (p + 2) ^ budgetDepthExponent 38 m
  have hpq : p ≤ q := le_power_budget hp (preparationExponent_pos m)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hheight (j : Fin m) :
      (preparationHeight p (m - 1 - j.val) : ℝ) ≤ Real.exp q :=
    (Nat.cast_le.mpr (preparationHeight_mono hp (by omega : m - 1 - j.val ≤ m))).trans
      (preparationHeight_le_exp p m)
  have hRpq : (R : ℝ) ≤ Real.exp q := hRp.trans (Real.exp_le_exp.mpr hpq)
  have heach (j : Fin m) := (L j).exists_bounded_integral_basis
    (hL j) (preparationHeight_pos hp _) hR hq
    ((hcoord j).trans hpq) ((hcols j).trans hpq) ((hrows j).trans hpq)
    (hheight j) hRpq
  choose bW hbW using heach
  refine ⟨bW, fun j a => (hbW j a).trans (Real.exp_le_exp.mpr ?_)⟩
  exact shifted_power_budget_le hp (budgetDepthExponent 38 m) 124

theorem PreparedHeights.exists_bounded_integral_bases_of_sized
    {p : ℝ} {R D t T : ℕ} (hL : L.PreparedHeights p R)
    (hp : 0 ≤ p) (hR : 1 ≤ R) (hRp : (R : ℝ) ≤ Real.exp p)
    (hsize : L.Sized D t) (ht : t ≤ T)
    (hcap : (preparationCoordinateCap m D T : ℝ) ≤ p) :
    ∃ bW : ∀ j, Basis (PreparedSamplerContinuous L j) ℤ
      (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)),
      ∀ j a, ‖(bW j a).val‖ ≤ Real.exp ((p + 2) ^ preparedIntegralBasisExponent m) := by
  apply hL.exists_bounded_integral_bases L hp hR hRp
  · intro j
    exact (Nat.cast_le.mpr (preparationCoordinateCap_bounds hsize ht j).1).trans hcap
  · intro j
    exact (Nat.cast_le.mpr (preparationCoordinateCap_bounds hsize ht j).2.1).trans hcap
  · intro j
    have h := (preparationCoordinateCap_bounds hsize ht j).2.2
    exact (Nat.cast_le.mpr (Nat.le_trans (Nat.le_succ _) h)).trans hcap

end RankPreparationFamily
end Erdos3

end

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
variable {E : Fin m → Type} [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space))]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)))

theorem sortedDeterminingMatrix_row_abs_sum_le_exp {p : ℝ}
    (hp : 0 ≤ p) (hcoord : ∀ j, (Fintype.card (L j).Coord : ℝ) ≤ p)
    (hbW : ∀ j a, ‖(bW j a).val‖ ≤ Real.exp ((p + 2) ^ preparedIntegralBasisExponent m))
    {n : ℕ} (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n) :
    (∑ a, |(L.sortedDeterminingMatrix bW e i a : ℝ)|) ≤
      Real.exp ((p + 2) ^ (preparedIntegralBasisExponent m + 1)) := by
  have hrank : ((L (e i).1).rank : ℝ) ≤ p :=
    (Nat.cast_le.mpr (L (e i).1).rank_le_coord_card).trans (hcoord (e i).1)
  have hrankexp : ((L (e i).1).rank : ℝ) ≤ Real.exp p :=
    hrank.trans (by linarith only [Real.add_one_le_exp p])
  have hpower : p ≤ (p + 2) ^ preparedIntegralBasisExponent m :=
    le_power_budget hp (by unfold preparedIntegralBasisExponent; omega)
  calc
    _ ≤ (L (e i).1).rank * Real.exp ((p + 2) ^ preparedIntegralBasisExponent m) :=
      L.sortedDeterminingMatrix_row_abs_sum_le_of_basis_norm bW e i (hbW (e i).1)
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ preparedIntegralBasisExponent m) :=
      mul_le_mul_of_nonneg_right hrankexp (Real.exp_nonneg _)
    _ = Real.exp (p + (p + 2) ^ preparedIntegralBasisExponent m) :=
      (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      calc
        _ ≤ 2 * (p + 2) ^ preparedIntegralBasisExponent m := by linarith only [hpower]
        _ ≤ (p + 2) * (p + 2) ^ preparedIntegralBasisExponent m := by gcongr; linarith
        _ = _ := (pow_succ' (p + 2) (preparedIntegralBasisExponent m)).symm)

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedComparisonPrecisionLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem modularRankChargeFactor_le_preparedComparisonPower (m : ℕ) {t : ℝ}
    (ht : 1 ≤ t) (hm : (m : ℝ) ≤ t) :
    (modularRankChargeFactor m : ℝ) ≤ (t + 10) ^ (2 * m + 3) := by
  have hbase : 1 ≤ t + 10 := by linarith
  have hbase0 : 0 ≤ t + 10 := by linarith
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_base : (m : ℝ) ≤ t + 10 := by linarith
  have hfour : (4 : ℝ) ≤ t + 10 := by linarith
  have htwo : (2 : ℝ) ≤ t + 10 := by linarith
  have hfactorial : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  have hfactorial_base : (m.factorial : ℝ) ≤ (t + 10) ^ m :=
    hfactorial.trans (pow_le_pow_left₀ hm0 hm_base m)
  have htwo_pow : (2 : ℝ) ^ m ≤ (t + 10) ^ m :=
    pow_le_pow_left₀ (by norm_num) htwo m
  calc
    (modularRankChargeFactor m : ℝ) =
        4 * (m : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
      simp only [modularRankChargeFactor, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    _ ≤ (t + 10) * (t + 10) * ((t + 10) ^ m * (t + 10) ^ m) := by
      gcongr
    _ = (t + 10) ^ (2 * m + 2) := by
      rw [two_mul, pow_add, pow_add, pow_two]
      ring
    _ ≤ (t + 10) ^ (2 * m + 3) :=
      pow_le_pow_right₀ hbase (by omega)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedComparisonSourcePolynomial_le_square {t : ℝ} (ht : 1 ≤ t) :
    preparedComparisonSourcePolynomial t ≤ (t + 10) ^ 2 := by
  unfold preparedComparisonSourcePolynomial
  nlinarith

private theorem preparedComparisonSmoothPolynomial_le_six {t : ℝ} (ht : 1 ≤ t) :
    (10 * t + 30) * (t + (t + 1) * (t + 1) + 1) ^ 2 ≤ (t + 10) ^ 6 := by
  have hcoef : 10 * t + 30 ≤ (t + 10) ^ 2 := by nlinarith [sq_nonneg t]
  have hinner : t + (t + 1) * (t + 1) + 1 ≤ (t + 10) ^ 2 := by nlinarith
  have hinner0 : 0 ≤ t + (t + 1) * (t + 1) + 1 := by positivity
  calc
    _ ≤ (t + 10) ^ 2 * ((t + 10) ^ 2) ^ 2 :=
      mul_le_mul hcoef (pow_le_pow_left₀ hinner0 hinner 2) (sq_nonneg _) (sq_nonneg _)
    _ = (t + 10) ^ 6 := by ring

theorem preparedComparisonGridPolynomial_le_power (m : ℕ) {t : ℝ}
    (ht : 1 ≤ t) (hm : (m : ℝ) ≤ t) :
    preparedComparisonGridPolynomial m t ≤ (t + 10) ^ (2 * m + 7) := by
  let a := t + 10
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have ha3 : 3 ≤ a := by dsimp [a]; linarith
  have hsource : preparedComparisonSourcePolynomial t ≤ a ^ (2 * m + 6) :=
    (preparedComparisonSourcePolynomial_le_square ht).trans (pow_le_pow_right₀ ha (by omega))
  have hsmooth : (10 * t + 30) * (t + (t + 1) * (t + 1) + 1) ^ 2 ≤
      a ^ (2 * m + 6) :=
    (preparedComparisonSmoothPolynomial_le_six ht).trans (pow_le_pow_right₀ ha (by omega))
  have hprefix : (2 * t) * (t + 2) ≤ a ^ 3 := by
    have hleft : 2 * t ≤ a ^ 2 := by dsimp [a]; nlinarith [sq_nonneg t]
    have hright : t + 2 ≤ a := by dsimp [a]; linarith
    calc
      _ ≤ a ^ 2 * a := mul_le_mul hleft hright (by positivity) (sq_nonneg _)
      _ = a ^ 3 := by ring
  have hfactor : (modularRankChargeFactor m : ℝ) ≤ a ^ (2 * m + 3) :=
    modularRankChargeFactor_le_preparedComparisonPower m ht hm
  have hmodular : (2 * t) * (t + 2) * (modularRankChargeFactor m : ℝ) ≤
      a ^ (2 * m + 6) := by
    calc
      _ ≤ a ^ 3 * a ^ (2 * m + 3) :=
        mul_le_mul hprefix hfactor (Nat.cast_nonneg _) (pow_nonneg ha0 _)
      _ = a ^ (2 * m + 6) := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ 3 * a ^ (2 * m + 6) := by
      unfold preparedComparisonGridPolynomial
      linarith only [hsource, hsmooth, hmodular]
    _ ≤ a * a ^ (2 * m + 6) := mul_le_mul_of_nonneg_right ha3 (pow_nonneg ha0 _)
    _ = a ^ (2 * m + 7) := by rw [← pow_succ']

private theorem forecastComparisonMeshPolynomial_le_power {t grid : ℝ} {e : ℕ}
    (ht : 1 ≤ t) (he : 2 ≤ e) (hgrid0 : 0 ≤ grid)
    (hgrid : grid ≤ (t + 10) ^ e) :
    forecastComparisonMeshPolynomial t grid ≤ (t + 10) ^ (e + 3) := by
  let a := t + 10
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have ha3 : 3 ≤ a := by dsimp [a]; linarith
  have haE : a ≤ a ^ e := by simpa only [pow_one] using pow_le_pow_right₀ ha (by omega : 1 ≤ e)
  have ha2E : a ^ 2 ≤ a ^ e := pow_le_pow_right₀ ha he
  have hcoef : 2 * t + 1 ≤ a ^ 2 := by dsimp [a]; nlinarith [sq_nonneg t]
  have hinside : grid + t + 9 ≤ 2 * a ^ e := by
    have : t + 9 ≤ a := by dsimp [a]; linarith
    linarith only [hgrid, this, haE]
  have hleading : (2 * t + 1) * (grid + t + 9) ≤ 2 * a ^ (e + 2) := by
    calc
      _ ≤ a ^ 2 * (2 * a ^ e) :=
        mul_le_mul hcoef hinside (by linarith) (sq_nonneg _)
      _ = 2 * a ^ (e + 2) := by rw [pow_add]; ring
  have hlow : 13 * t + 12 ≤ a ^ 2 := by dsimp [a]; nlinarith [sq_nonneg t]
  have hrest : 12 * t + 2 * grid + t + 12 ≤ 3 * a ^ e := by
    linarith only [hlow, hgrid, ha2E]
  have hrest' : 12 * t + 2 * grid + t + 12 ≤ a ^ (e + 1) := by
    calc
      _ ≤ 3 * a ^ e := hrest
      _ ≤ a * a ^ e := mul_le_mul_of_nonneg_right ha3 (pow_nonneg ha0 _)
      _ = a ^ (e + 1) := by rw [pow_succ']
  have hpow : a ^ (e + 1) ≤ a ^ (e + 2) := pow_le_pow_right₀ ha (by omega)
  calc
    _ ≤ 3 * a ^ (e + 2) := by
      unfold forecastComparisonMeshPolynomial
      linarith only [hleading, hrest', hpow]
    _ ≤ a * a ^ (e + 2) := mul_le_mul_of_nonneg_right ha3 (pow_nonneg ha0 _)
    _ = a ^ (e + 3) := by rw [← pow_succ']

theorem preparedComparisonFloorPolynomial_le_power (m : ℕ) {t : ℝ}
    (ht : 1 ≤ t) (hm : (m : ℝ) ≤ t) :
    forecastComparisonFloorPolynomial t (preparedComparisonSourcePolynomial t)
      (preparedComparisonGridPolynomial m t) ≤ (t + 10) ^ (2 * m + 20) := by
  let a := t + 10
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have ha5 : 5 ≤ a := by dsimp [a]; linarith
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsource : preparedComparisonSourcePolynomial t ≤ a ^ 2 :=
    preparedComparisonSourcePolynomial_le_square ht
  have hgrid : preparedComparisonGridPolynomial m t ≤ a ^ (2 * m + 7) :=
    preparedComparisonGridPolynomial_le_power m ht hm
  have hmesh : forecastComparisonMeshPolynomial t (preparedComparisonGridPolynomial m t) ≤
      a ^ (2 * m + 10) := by
    have h := forecastComparisonMeshPolynomial_le_power ht (by omega : 2 ≤ 2 * m + 7)
      (preparedComparisonGridPolynomial_nonneg m ht0) hgrid
    exact h
  have hlow : 9 * t + 44 ≤ a ^ 2 := by dsimp [a]; nlinarith [sq_nonneg t]
  have hpow2 : a ^ 2 ≤ a ^ (2 * m + 10) := pow_le_pow_right₀ ha (by omega)
  have hpowgrid : a ^ (2 * m + 7) ≤ a ^ (2 * m + 10) := pow_le_pow_right₀ ha (by omega)
  calc
    _ ≤ 5 * a ^ (2 * m + 10) := by
      unfold forecastComparisonFloorPolynomial
      linarith only [hsource, hgrid, hmesh, hlow, hpow2, hpowgrid]
    _ ≤ a * a ^ (2 * m + 10) := mul_le_mul_of_nonneg_right ha5 (pow_nonneg ha0 _)
    _ = a ^ (2 * m + 11) := by rw [← pow_succ']
    _ ≤ a ^ (2 * m + 20) := pow_le_pow_right₀ ha (by omega)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

def preparedComparisonPrecisionPolynomial (m : ℕ) (t : ℝ) : ℝ :=
  forecastComparisonFloorPolynomial t (preparedComparisonSourcePolynomial t)
    (preparedComparisonGridPolynomial m t)

theorem preparedComparisonPrecisionPolynomial_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ preparedComparisonPrecisionPolynomial m t :=
  forecastComparisonFloorPolynomial_nonneg ht
    (preparedComparisonSourcePolynomial_nonneg ht)
    (preparedComparisonGridPolynomial_nonneg m ht)

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {τ cost : ℝ}

theorem preparedComparisonPrecisionFloor_bounds
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
    {t Ptest Ecompare : ℝ} (ht : 1 ≤ t)
    (hm : (m : ℝ) ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hI : (Fintype.card (Σ j, I j) : ℝ) ≤ t)
    (hD : s.D ≤ t) (hP : s.P ≤ t) (hpcap : s.pcap ≤ t)
    (hPbad : s.Pbad ≤ t) (hPpres : s.Ppres ≤ t)
    (hPτ : s.Pτ ≤ t) (hPK : s.PK ≤ t)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t) :
    (ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest)
      (2 * Ptest) Ecompare : ℝ) ≤ Real.exp (preparedComparisonPrecisionPolynomial m t) ∧
    forecastJointGridAmbientLog (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ ≤ preparedComparisonPrecisionPolynomial m t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hd : ((Dmod + Fintype.card (Σ j, I j) : ℕ) : ℝ) ≤ 2 * t := by
    rw [Nat.cast_add]
    linarith only [hDmod, hI]
  have hsource := slicedComparisonSourceLog_le_preparedComparisonSourcePolynomial
    s ht hD hpcap hPtest0 hPtest
  have hgrid := comparisonGridLog_le_preparedComparisonGridPolynomial
    s ht hm hDmod (s.hX.trans hP) hD hP hpcap hPbad hPpres hcost0 hcost hPtest0 hPtest
  have hsource0 : 0 ≤ s.slicedComparisonSourceLog Ptest :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (s.slicedComparisonSourceLog_bounds Ptest).1
  have hgrid0 : 0 ≤ ActualFixedSpatialSlicedForecastPath.comparisonGridLog s
      (s.slicedComparisonSourceLog Ptest) := hsource0.trans (le_max_left _ _)
  have hsourcePoly := preparedComparisonSourcePolynomial_nonneg ht0
  have hgridPoly := preparedComparisonGridPolynomial_nonneg m ht0
  have hV : 2 * Ptest ≤ 2 * t := by linarith only [hPtest]
  have hfloorLog := allocatedFixedPathSlicedAmbientFloorLog_le_comparisonPolynomial
    (Dmod + Fintype.card (Σ j, I j)) ht0 hd hD hsource hV hcost hE0 hE
      hgrid0 hgrid hPK hsourcePoly hgridPoly
  have hV0 : 0 ≤ 2 * Ptest := mul_nonneg (by norm_num) hPtest0
  have hfloor := ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor_le_exp s
    (Dmod + Fintype.card (Σ j, I j)) hsource0 hV0 hcost0 hE0
  refine ⟨hfloor.trans (Real.exp_le_exp.mpr hfloorLog), ?_⟩
  have hN := forecastJointGridAmbientLog_le_comparisonPolynomial
    (Dmod + Fintype.card (Σ j, I j)) ht0 hd hgrid0 hgrid hE0 hE hV hPτ
  have hfirst : 0 ≤ 5 * t + 2 * preparedComparisonSourcePolynomial t + 32 := by positivity
  exact hN.trans (le_add_of_nonneg_left hfirst)

theorem preparedComparisonPrecisionFloor_of_exp_bounds
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
    {t Ptest Ecompare : ℝ} (ht : 1 ≤ t)
    (hm : (m : ℝ) ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hI : (Fintype.card (Σ j, I j) : ℝ) ≤ t)
    (hD : s.D ≤ t) (hP : s.P ≤ t) (hpcap : s.pcap ≤ t)
    (hPbad : s.Pbad ≤ t) (hPpres : s.Ppres ≤ t)
    (hPτ : s.Pτ ≤ t) (hPK : s.PK ≤ t)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t)
    (hS : ⌈Real.exp (preparedComparisonPrecisionPolynomial m t)⌉₊ ≤ S.value)
    (N : X → ℕ)
    (hN : ∀ i, Real.exp (preparedComparisonPrecisionPolynomial m t) ≤ (N i : ℝ)) :
    ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest)
      (2 * Ptest) Ecompare ≤ S.value ∧
    ∀ i, Real.exp (forecastJointGridAmbientLog (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ) ≤ (N i : ℝ) := by
  obtain ⟨hfloor, hgrid⟩ := preparedComparisonPrecisionFloor_bounds s ht hm hDmod hI
    hD hP hpcap hPbad hPpres hPτ hPK hcost0 hcost hPtest0 hPtest hE0 hE
  constructor
  · exact_mod_cast hfloor.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hS))
  · exact fun i => (Real.exp_le_exp.mpr hgrid).trans (hN i)

theorem preparedComparisonPrecisionFloor_power_bounds
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
    {t Ptest Ecompare : ℝ} (ht : 1 ≤ t)
    (hm : (m : ℝ) ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hI : (Fintype.card (Σ j, I j) : ℝ) ≤ t)
    (hD : s.D ≤ t) (hP : s.P ≤ t) (hpcap : s.pcap ≤ t)
    (hPbad : s.Pbad ≤ t) (hPpres : s.Ppres ≤ t)
    (hPτ : s.Pτ ≤ t) (hPK : s.PK ≤ t)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t) :
    (ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest)
      (2 * Ptest) Ecompare : ℝ) ≤ Real.exp (((t + 10) ^ (2 * m + 20))) ∧
    forecastJointGridAmbientLog (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ ≤ ((t + 10) ^ (2 * m + 20)) := by
  obtain ⟨hfloor, hgrid⟩ := preparedComparisonPrecisionFloor_bounds s ht hm hDmod hI
    hD hP hpcap hPbad hPpres hPτ hPK hcost0 hcost hPtest0 hPtest hE0 hE
  have hpower := preparedComparisonFloorPolynomial_le_power m ht hm
  exact ⟨hfloor.trans (Real.exp_le_exp.mpr hpower), hgrid.trans hpower⟩

theorem preparedComparisonPrecisionFloor_of_power_bounds
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
    {t Ptest Ecompare : ℝ} (ht : 1 ≤ t)
    (hm : (m : ℝ) ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hI : (Fintype.card (Σ j, I j) : ℝ) ≤ t)
    (hD : s.D ≤ t) (hP : s.P ≤ t) (hpcap : s.pcap ≤ t)
    (hPbad : s.Pbad ≤ t) (hPpres : s.Ppres ≤ t)
    (hPτ : s.Pτ ≤ t) (hPK : s.PK ≤ t)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t)
    (hS : ⌈Real.exp (((t + 10) ^ (2 * m + 20)))⌉₊ ≤ S.value)
    (N : X → ℕ)
    (hN : ∀ i, Real.exp (((t + 10) ^ (2 * m + 20))) ≤ (N i : ℝ)) :
    ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest)
      (2 * Ptest) Ecompare ≤ S.value ∧
    ∀ i, Real.exp (forecastJointGridAmbientLog (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ) ≤ (N i : ℝ) := by
  obtain ⟨hfloor, hgrid⟩ := preparedComparisonPrecisionFloor_power_bounds s ht hm hDmod hI
    hD hP hpcap hPbad hPpres hPτ hPK hcost0 hcost hPtest0 hPtest hE0 hE
  constructor
  · exact_mod_cast hfloor.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hS))
  · exact fun i => (Real.exp_le_exp.mpr hgrid).trans (hN i)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedSlicedForecastComparisonFloorLog_le_power
    (m M nX Jalloc d : ℕ)
    {t Pdim cost pRadius gainLog Qstride Ptest Ecompare : ℝ}
    (ht : 1 ≤ t) (hm : (m : ℝ) ≤ t)
    (hDmod : ((nX + m * M : ℕ) : ℝ) ≤ t) (hd : (d : ℝ) ≤ 2 * t)
    (hD : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ t)
    (hP : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ≤ t)
    (hpcap : preparedSlicedForecastPrimitiveCap ≤ t)
    (hPbad : preparedSlicedForecastBadLog m nX Qstride gainLog ≤ t)
    (hcost0 : 0 ≤ cost) (hcostOne : cost + 1 ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t) (hRadius : pRadius ≤ t) :
    preparedSlicedForecastComparisonFloorLog m M nX Jalloc d
      Pdim cost pRadius gainLog Qstride Ptest (2 * Ptest) Ecompare ≤
      (t + 10) ^ (2 * m + 20) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsource := preparedSlicedForecastSourceLog_le_preparedComparisonSourcePolynomial
    m M Jalloc ht hD hpcap hPtest0 hPtest
  have hgrid := preparedSlicedForecastGridLog_le_preparedComparisonGridPolynomial
    m M nX Jalloc ht hm hDmod hD hP hpcap hPbad hcost0 hcostOne hPtest0 hPtest
  have hgrid0 := preparedSlicedForecastGridLog_nonneg m M nX Jalloc
    Pdim cost gainLog Qstride Ptest
  have hV : 2 * Ptest ≤ 2 * t := mul_le_mul_of_nonneg_left hPtest (by norm_num)
  have hcost : cost ≤ t := by linarith only [hcostOne]
  have hfloor := allocatedFixedPathSlicedAmbientFloorLog_le_comparisonPolynomial
    d ht0 hd hD hsource hV hcost hE0 hE hgrid0 hgrid hRadius
    (preparedComparisonSourcePolynomial_nonneg ht0)
    (preparedComparisonGridPolynomial_nonneg m ht0)
  exact hfloor.trans (preparedComparisonFloorPolynomial_le_power m ht hm)

theorem preparedSlicedForecastJointGridAmbientLog_le_power
    (m M nX Jalloc d : ℕ)
    {t Pdim cost gainLog Qstride Ptest Ecompare : ℝ}
    (ht : 1 ≤ t) (hm : (m : ℝ) ≤ t)
    (hDmod : ((nX + m * M : ℕ) : ℝ) ≤ t) (hd : (d : ℝ) ≤ 2 * t)
    (hD : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ t)
    (hP : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ≤ t)
    (hpcap : preparedSlicedForecastPrimitiveCap ≤ t)
    (hPbad : preparedSlicedForecastBadLog m nX Qstride gainLog ≤ t)
    (hcost0 : 0 ≤ cost) (hcostOne : cost + 1 ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t)
    (hTau : gainLog + (nX : ℝ) + 8 ≤ t) :
    forecastJointGridAmbientLog d
      (preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest)
      (Ecompare + 4) (2 * Ptest) (gainLog + (nX : ℝ) + 8) ≤
      (t + 10) ^ (2 * m + 20) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hgrid := preparedSlicedForecastGridLog_le_preparedComparisonGridPolynomial
    m M nX Jalloc ht hm hDmod hD hP hpcap hPbad hcost0 hcostOne hPtest0 hPtest
  have hgrid0 := preparedSlicedForecastGridLog_nonneg m M nX Jalloc
    Pdim cost gainLog Qstride Ptest
  have hV : 2 * Ptest ≤ 2 * t := mul_le_mul_of_nonneg_left hPtest (by norm_num)
  have hN := forecastJointGridAmbientLog_le_comparisonPolynomial d ht0 hd
    hgrid0 hgrid hE0 hE hV hTau
  have hsource0 := preparedComparisonSourcePolynomial_nonneg ht0
  have hfirst : 0 ≤ 5 * t + 2 * preparedComparisonSourcePolynomial t + 32 := by positivity
  exact (hN.trans (le_add_of_nonneg_left hfirst)).trans
    (preparedComparisonFloorPolynomial_le_power m ht hm)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {τ cost : ℝ}

theorem preparedComparisonPrecisionLog_le_polynomial
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
    {t Ptest Ecompare : ℝ} (ht : 1 ≤ t)
    (hm : (m : ℝ) ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hI : (Fintype.card (Σ j, I j) : ℝ) ≤ t)
    (hD : s.D ≤ t) (hP : s.P ≤ t) (hpcap : s.pcap ≤ t)
    (hPbad : s.Pbad ≤ t) (hPpres : s.Ppres ≤ t)
    (hPK : s.PK ≤ t)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t) :
    allocatedFixedPathSlicedAmbientFloorLog (Dmod + Fintype.card (Σ j, I j))
      s.D (s.slicedComparisonSourceLog Ptest) (2 * Ptest) cost Ecompare
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      s.PK ≤ preparedComparisonPrecisionPolynomial m t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hd : ((Dmod + Fintype.card (Σ j, I j) : ℕ) : ℝ) ≤ 2 * t := by
    rw [Nat.cast_add]
    linarith only [hDmod, hI]
  have hsource := slicedComparisonSourceLog_le_preparedComparisonSourcePolynomial
    s ht hD hpcap hPtest0 hPtest
  have hgrid := comparisonGridLog_le_preparedComparisonGridPolynomial
    s ht hm hDmod (s.hX.trans hP) hD hP hpcap hPbad hPpres hcost0 hcost hPtest0 hPtest
  have hsource0 : 0 ≤ s.slicedComparisonSourceLog Ptest :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (s.slicedComparisonSourceLog_bounds Ptest).1
  have hgrid0 : 0 ≤ ActualFixedSpatialSlicedForecastPath.comparisonGridLog s
      (s.slicedComparisonSourceLog Ptest) := hsource0.trans (le_max_left _ _)
  have hsourcePoly := preparedComparisonSourcePolynomial_nonneg ht0
  have hgridPoly := preparedComparisonGridPolynomial_nonneg m ht0
  have hV : 2 * Ptest ≤ 2 * t := by linarith only [hPtest]
  have hfloorLog := allocatedFixedPathSlicedAmbientFloorLog_le_comparisonPolynomial
    (Dmod + Fintype.card (Σ j, I j)) ht0 hd hD hsource hV hcost hE0 hE
      hgrid0 hgrid hPK hsourcePoly hgridPoly
  exact hfloorLog

theorem preparedComparisonPrecisionLog_le_power
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
    {t Ptest Ecompare : ℝ} (ht : 1 ≤ t)
    (hm : (m : ℝ) ≤ t) (hDmod : (Dmod : ℝ) ≤ t)
    (hI : (Fintype.card (Σ j, I j) : ℝ) ≤ t)
    (hD : s.D ≤ t) (hP : s.P ≤ t) (hpcap : s.pcap ≤ t)
    (hPbad : s.Pbad ≤ t) (hPpres : s.Ppres ≤ t)
    (hPK : s.PK ≤ t)
    (hcost0 : 0 ≤ cost) (hcost : cost ≤ t)
    (hPtest0 : 0 ≤ Ptest) (hPtest : Ptest ≤ t)
    (hE0 : 0 ≤ Ecompare) (hE : Ecompare ≤ t) :
    allocatedFixedPathSlicedAmbientFloorLog (Dmod + Fintype.card (Σ j, I j))
      s.D (s.slicedComparisonSourceLog Ptest) (2 * Ptest) cost Ecompare
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      s.PK ≤ (t + 10) ^ (2 * m + 20) := by
  exact (preparedComparisonPrecisionLog_le_polynomial s ht hm hDmod hI
    hD hP hpcap hPbad hPpres hPK hcost0 hcost hPtest0 hPtest hE0 hE).trans
      (preparedComparisonFloorPolynomial_le_power m ht hm)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedRelativeEndpointSourceBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerAxisSideLength_one_of_scale_one {h L : ℕ} (hL : 0 < L) (γ : ℝ) :
    integerAxisSideLength h 1 L γ = 1 := by
  have hpow : 1 ≤ L ^ h := Nat.one_le_pow _ _ hL
  have hden := inactiveDenominator_pos γ
  simp only [integerAxisSideLength, Nat.not_lt.mpr hpow, ↓reduceIte,
    inactiveSideLength]
  have hsmall : ¬2 * inactiveDenominator γ ≤ 1 := by omega
  simp only [hsmall, ↓reduceIte]

namespace VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

@[simp] theorem sides_free (g : G) : A.sides (.inl g) = S.value := rfl

@[simp] theorem sides_continuous (j : Fin m) (i : I j)
    (a : B ⟨j, .inl i⟩) (r : Fin (j.val + 1)) :
    A.sides (.inr ⟨⟨j, .inl i⟩, a, r⟩) = S.value := rfl

theorem sides_integer (j : Fin m) (i : Fin (n j))
    (a : B ⟨j, .inr i⟩) (r : Fin (j.val + 1)) :
    A.sides (.inr ⟨⟨j, .inr i⟩, a, r⟩) =
      integerAxisSideLength (j.val + 1) (basisAxisScale (b j) i) S.value
        (principalProfileSize (R j) (Fintype.card (B ⟨j, .inr i⟩))) := rfl

theorem sides_active (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (b j) i)
    (a : B ⟨j, .inr i⟩) (r : Fin (j.val + 1)) :
    A.sides (.inr ⟨⟨j, .inr i⟩, a, r⟩) = S.value := by
  rw [A.sides_integer]
  simp only [integerAxisSideLength, hactive, ↓reduceIte]

theorem sides_one_of_basisAxisScale_one (j : Fin m) (i : Fin (n j))
    (hscale : basisAxisScale (b j) i = 1)
    (a : B ⟨j, .inr i⟩) (r : Fin (j.val + 1)) :
    A.sides (.inr ⟨⟨j, .inr i⟩, a, r⟩) = 1 := by
  rw [A.sides_integer, hscale]
  exact integerAxisSideLength_one_of_scale_one S.positive _

theorem sides_long_or_bounded_integer_axis {T : ℕ} (hT : 0 < T)
    (hTS : T ≤ S.value) (v : LayerSamplerVariables G I n B) :
    T ≤ A.sides v ∨ ∃ (j : Fin m) (i : Fin (n j))
      (a : B ⟨j, .inr i⟩) (r : Fin (j.val + 1)),
      v = .inr ⟨⟨j, .inr i⟩, a, r⟩ ∧
      basisAxisScale (b j) i ≤ integerAxisShortBound (j.val + 1) T
        (principalProfileSize (R j) (Fintype.card (B ⟨j, .inr i⟩))) := by
  rcases v with g | ⟨⟨j, i⟩, a, r⟩
  · exact Or.inl hTS
  · cases i with
    | inl i => exact Or.inl hTS
    | inr i =>
      rcases integerAxisSideLength_long_or_bounded
        (K := basisAxisScale (b j) i)
        (γ := principalProfileSize (R j) (Fintype.card (B ⟨j, .inr i⟩)))
        (Nat.zero_lt_succ _) hT hTS with hlong | hbounded
      · exact Or.inl hlong
      · exact Or.inr ⟨j, i, a, r, rfl, hbounded⟩

end AllocatedExternalCandidateSampler
end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def preparedNestedScalarAnchorFloor
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ) (x : ℝ) : ℕ :=
  Nat.ceil (Real.exp (candidateNestedForwardSeed A constants innerDepth outerDepth x))

theorem preparedNestedScalarAnchorFloor_bounds
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ preparedNestedScalarAnchorFloor A constants innerDepth outerDepth x ∧
    (preparedNestedScalarAnchorFloor A constants innerDepth outerDepth x : ℝ) ≤
      Real.exp (candidateNestedForwardSeed A constants innerDepth outerDepth x + 1) :=
  ⟨one_le_ceil_exp _, ceil_exp_le_exp_add_one
    (candidateNestedForwardSeed_nonneg A constants innerDepth outerDepth hx)⟩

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
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

theorem free_axis_nested_floor (g : G)
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    {x : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x)
    (hS : preparedNestedScalarAnchorFloor A constants innerDepth outerDepth x ≤ S.value)
    (outer : ℕ) (ho : outer ≤ outerDepth) :
    Real.exp (candidateNestedForwardSeed A constants innerDepth outer x) ≤
      (sampler.sides (.inl g) : ℝ) := by
  rw [sampler.sides_free]
  apply (Real.exp_le_exp.mpr
    (candidateNestedForwardSeed_monotone A constants innerDepth hA hx ho)).trans
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hS)

theorem exists_free_axis_nested_floor [Nonempty G]
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    {x : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x)
    (hS : preparedNestedScalarAnchorFloor A constants innerDepth outerDepth x ≤ S.value) :
    ∃ g : G, ∀ outer ≤ outerDepth,
      Real.exp (candidateNestedForwardSeed A constants innerDepth outer x) ≤
        (sampler.sides (.inl g) : ℝ) :=
  ⟨Classical.choice inferInstance, fun outer ho =>
    sampler.free_axis_nested_floor _ A constants innerDepth outerDepth hA hx hS outer ho⟩

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedRelativeEndpointMinimumScale
    (seed periodLog childLog cost comparisonLog : ℝ) : ℕ :=
  max ⌈Real.exp seed⌉₊
    (preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog)

noncomputable def preparedRelativeEndpointMinimumLog
    (seed periodLog childLog cost comparisonLog : ℝ) : ℝ :=
  max (seed + 1)
    (preparedSlicedForecastCommonFloorExponent periodLog childLog cost comparisonLog + 1)

noncomputable def preparedRelativeEndpointGoodCutoff (Ptest : ℝ) : ℕ :=
  ⌈Real.exp (2 * Ptest)⌉₊

def preparedRelativeEndpointGoodLog (Ptest : ℝ) : ℝ := 2 * Ptest + 1

def preparedRelativeEndpointAmbientLog (modelRequired nativeAmbient gridAmbient : ℝ) : ℝ :=
  max modelRequired (max nativeAmbient gridAmbient)

theorem preparedRelativeEndpointMinimumScale_nested
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    (x periodLog childLog cost comparisonLog : ℝ) :
    preparedRelativeEndpointMinimumScale
      (candidateNestedForwardSeed A constants innerDepth outerDepth x)
      periodLog childLog cost comparisonLog =
      max (preparedNestedScalarAnchorFloor A constants innerDepth outerDepth x)
        (preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog) := rfl

theorem preparedRelativeEndpointMinimumScale_bounds
    {seed : ℝ} (hseed : 0 ≤ seed) (periodLog childLog cost comparisonLog : ℝ) :
    let Lmin := preparedRelativeEndpointMinimumScale seed periodLog childLog cost comparisonLog
    let Pmin := preparedRelativeEndpointMinimumLog seed periodLog childLog cost comparisonLog
    0 ≤ Pmin ∧ 1 ≤ Lmin ∧ (Lmin : ℝ) ≤ Real.exp Pmin ∧
      ⌈Real.exp seed⌉₊ ≤ Lmin ∧
      preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog ≤ Lmin ∧
      preparedSlicedForecastChildSize childLog ≤ Lmin ∧
      2 * Real.exp cost ≤ (Lmin : ℝ) ∧
      (∀ T : ℕ, (T : ℝ) ≤ Real.exp periodLog → T ≤ Lmin) ∧
      (∀ Lcompare : ℕ, (Lcompare : ℝ) ≤ Real.exp comparisonLog → Lcompare ≤ Lmin) := by
  intro Lmin Pmin
  obtain ⟨hF, hL, hLexp, hchild, hcost, hperiod, hcompare⟩ :=
    preparedSlicedForecastCommonFloor_bounds periodLog childLog cost comparisonLog
  have hseedFloor : ⌈Real.exp seed⌉₊ ≤ Lmin := le_max_left _ _
  have hcommon : preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog ≤ Lmin :=
    le_max_right _ _
  have hseedP : seed + 1 ≤ Pmin := le_max_left _ _
  have hcommonP :
      preparedSlicedForecastCommonFloorExponent periodLog childLog cost comparisonLog + 1 ≤ Pmin :=
    le_max_right _ _
  refine ⟨by linarith only [hseed, hseedP],
    (one_le_ceil_exp seed).trans hseedFloor, ?_, hseedFloor, hcommon,
    hchild.trans hcommon, hcost.trans (Nat.cast_le.mpr hcommon),
    fun T hT => (hperiod T hT).trans hcommon,
    fun L hL => (hcompare L hL).trans hcommon⟩
  change ((max ⌈Real.exp seed⌉₊
    (preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  exact max_le ((ceil_exp_le_exp_add_one hseed).trans (Real.exp_le_exp.mpr hseedP))
    (hLexp.trans (Real.exp_le_exp.mpr hcommonP))

theorem preparedRelativeEndpointGoodCutoff_bounds {Ptest : ℝ} (hPtest : 0 ≤ Ptest) :
    0 ≤ preparedRelativeEndpointGoodLog Ptest ∧
    1 ≤ preparedRelativeEndpointGoodCutoff Ptest ∧
    Real.exp (2 * Ptest) ≤ (preparedRelativeEndpointGoodCutoff Ptest : ℝ) ∧
    (preparedRelativeEndpointGoodCutoff Ptest : ℝ) ≤
      Real.exp (preparedRelativeEndpointGoodLog Ptest) := by
  refine ⟨by unfold preparedRelativeEndpointGoodLog; positivity,
    one_le_ceil_exp _, Nat.le_ceil _, ?_⟩
  exact ceil_exp_le_exp_add_one (by positivity)

theorem preparedRelativeEndpointAmbientLog_bounds
    {modelRequired nativeAmbient gridAmbient : ℝ} (hmodel : 0 ≤ modelRequired) :
    0 ≤ preparedRelativeEndpointAmbientLog modelRequired nativeAmbient gridAmbient ∧
    modelRequired ≤ preparedRelativeEndpointAmbientLog modelRequired nativeAmbient gridAmbient ∧
    nativeAmbient ≤ preparedRelativeEndpointAmbientLog modelRequired nativeAmbient gridAmbient ∧
    gridAmbient ≤ preparedRelativeEndpointAmbientLog modelRequired nativeAmbient gridAmbient :=
  ⟨hmodel.trans (le_max_left _ _), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem preparedRelativeEndpointScalarKnobs_power_bounds (C : ℕ)
    {B seed periodLog childLog cost comparisonLog Ptest sigmaLog coarseLog
      modelRequired nativeAmbient gridAmbient : ℝ}
    (hB : 0 ≤ B)
    (hseed : seed ∈ Set.Icc 0 ((B + 2) ^ C))
    (hperiod : periodLog ∈ Set.Icc 0 ((B + 2) ^ C))
    (hchild : childLog ∈ Set.Icc 0 ((B + 2) ^ C))
    (hcost : cost ∈ Set.Icc 0 ((B + 2) ^ C))
    (hcompare : comparisonLog ∈ Set.Icc 0 ((B + 2) ^ C))
    (htest : Ptest ∈ Set.Icc 0 ((B + 2) ^ C))
    (hsigma : sigmaLog ∈ Set.Icc 0 ((B + 2) ^ C))
    (hcoarse : coarseLog ∈ Set.Icc 0 ((B + 2) ^ C))
    (hmodel : modelRequired ∈ Set.Icc 0 ((B + 2) ^ C))
    (hnative : nativeAmbient ∈ Set.Icc 0 ((B + 2) ^ C))
    (hgrid : gridAmbient ∈ Set.Icc 0 ((B + 2) ^ C)) :
    let inputPower := C + 2
    preparedRelativeEndpointMinimumLog seed periodLog childLog cost comparisonLog ∈
      Set.Icc 0 ((B + 2) ^ inputPower) ∧
    preparedRelativeEndpointGoodLog Ptest ∈ Set.Icc 0 ((B + 2) ^ inputPower) ∧
    sigmaLog ∈ Set.Icc 0 ((B + 2) ^ inputPower) ∧
    coarseLog ∈ Set.Icc 0 ((B + 2) ^ inputPower) ∧
    preparedRelativeEndpointAmbientLog modelRequired nativeAmbient gridAmbient ∈
      Set.Icc 0 ((B + 2) ^ inputPower) := by
  intro inputPower
  let q : ℝ := (B + 2) ^ C
  have hq : 1 ≤ q := one_le_pow₀ (by linarith only [hB])
  have hpower : 4 * q ≤ (B + 2) ^ inputPower := by
    dsimp only [inputPower]
    rw [pow_add]
    have hbase : 4 ≤ (B + 2) ^ 2 := by nlinarith only [sq_nonneg B, hB]
    nlinarith only [mul_le_mul_of_nonneg_left hbase (zero_le_one.trans hq)]
  have hqpower : q ≤ (B + 2) ^ inputPower := by linarith only [hq, hpower]
  have hF : preparedSlicedForecastCommonFloorExponent periodLog childLog cost comparisonLog ≤ q + 1 := by
    unfold preparedSlicedForecastCommonFloorExponent
    exact max_le (by linarith only [hq])
      (max_le (by linarith only [hperiod.2])
        (max_le (by linarith only [hchild.2])
          (max_le (by linarith only [hcost.2]) (by linarith only [hcompare.2]))))
  have hPmin : preparedRelativeEndpointMinimumLog seed periodLog childLog cost comparisonLog ≤ q + 2 := by
    unfold preparedRelativeEndpointMinimumLog
    exact max_le (by linarith only [hseed.2]) (by linarith only [hF])
  have hV : preparedRelativeEndpointGoodLog Ptest ≤ 2 * q + 1 := by
    unfold preparedRelativeEndpointGoodLog
    linarith only [htest.2]
  have hendpoint : preparedRelativeEndpointAmbientLog modelRequired nativeAmbient gridAmbient ≤ q :=
    max_le hmodel.2 (max_le hnative.2 hgrid.2)
  exact ⟨⟨(preparedRelativeEndpointMinimumScale_bounds hseed.1 periodLog childLog cost comparisonLog).1,
      by linarith only [hPmin, hq, hpower]⟩,
    ⟨(preparedRelativeEndpointGoodCutoff_bounds htest.1).1,
      by linarith only [hV, hq, hpower]⟩,
    ⟨hsigma.1, hsigma.2.trans hqpower⟩, ⟨hcoarse.1, hcoarse.2.trans hqpower⟩,
    ⟨(preparedRelativeEndpointAmbientLog_bounds hmodel.1).1, hendpoint.trans hqpower⟩⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem preparedRelativeEndpointSigmaLog_eq (m M Jalloc : ℕ)
    (Ptest Ecompare cost : ℝ) :
    preparedRelativeEndpointSigmaLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
      preparedSlicedForecastPrimitiveCap Ptest Ecompare cost m =
    fixedPathSlicedPerturbationLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) +
        preparedSlicedForecastSourceLog m M Jalloc Ptest + 4) (cost + 1)
      (2 * preparedSlicedForecastSourceLog m M Jalloc Ptest + (Ecompare + 4) + 14) m := by
  unfold preparedRelativeEndpointSigmaLog preparedRelativeEndpointCoarseLog
  change fixedPathSlicedPerturbationLog _ _ _
    (2 * preparedSlicedForecastSourceLog m M Jalloc Ptest + Ecompare + 18) _ = _
  congr 1
  ring

theorem preparedComparisonContinuousDimension_le_two
    {X J : Type} {m M nX : ℕ} (prep : RankPreparationFamily X J m)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    {T : ℝ} (hDmod : ((nX + m * M : ℕ) : ℝ) ≤ T) :
    (((nX + m * M) + Fintype.card (Σ j, PreparedSamplerContinuous prep j) : ℕ) : ℝ) ≤ 2 * T := by
  have hI : Fintype.card (Σ j, PreparedSamplerContinuous prep j) ≤ m * M := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : Fin m, M := Finset.sum_le_sum (fun j _ => by
        simpa only [PreparedSamplerContinuous, Fintype.card_fin] using
          ((prep j).rank_le_coord_card.trans (hCoord j)))
      _ = _ := by simp
  have hIdim : Fintype.card (Σ j, PreparedSamplerContinuous prep j) ≤ nX + m * M := by omega
  have hIT : (Fintype.card (Σ j, PreparedSamplerContinuous prep j) : ℝ) ≤ T :=
    (Nat.cast_le.mpr hIdim).trans hDmod
  rw [Nat.cast_add]
  linarith only [hDmod, hIT]

theorem preparedRelativeEndpoint_source_bounds
    {X J : Type} {m : ℕ} (prep : RankPreparationFamily X J m)
    (M nX Jalloc : ℕ) (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (σ : Fin m → ℝ) (ξ : ℝ) (S : ℕ) (N : Fin nX → ℕ)
    {T K seed childLog Pdim cost pRadius gainLog Qstride Ptest Ecompare : ℝ}
    (hK : 0 ≤ K) (hT : 1 ≤ T) (hm : (m : ℝ) ≤ T)
    (hDmod : ((nX + m * M : ℕ) : ℝ) ≤ T)
    (hD : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ T)
    (hP : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ≤ T)
    (hpcap : preparedSlicedForecastPrimitiveCap ≤ T)
    (hPbad : preparedSlicedForecastBadLog m nX Qstride gainLog ≤ T)
    (hcost : 0 ≤ cost) (hcostOne : cost + 1 ≤ T)
    (hTest : Ptest ∈ Set.Icc 0 T) (hCompare : Ecompare ∈ Set.Icc 0 T)
    (hRadius : pRadius ≤ T) (hTau : gainLog + (nX : ℝ) + 8 ≤ T)
    (hSigmaLog : preparedRelativeEndpointSigmaLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
      preparedSlicedForecastPrimitiveCap Ptest Ecompare cost m ≤ K)
    (hCoarseLog : preparedRelativeEndpointCoarseLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
      preparedSlicedForecastPrimitiveCap Ptest Ecompare ≤ K)
    (hFloorLog : (T + 10) ^ (2 * m + 20) ≤ K)
    (hσzero : ∀ j, 0 ≤ σ j) (hσK : ∀ j, σ j ≤ Real.exp (-K))
    (hξK : ξ ≤ Real.exp (-K))
    (hS : preparedRelativeEndpointMinimumScale seed 0 childLog cost
      ((T + 10) ^ (2 * m + 20)) ≤ S)
    (hN : ∀ i, Real.exp K ≤ (N i : ℝ)) :
    (∀ j, σ j ≤ 1) ∧ ξ ≤ 1 ∧
    (∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) +
        preparedSlicedForecastSourceLog m M Jalloc Ptest + 4) (cost + 1)
      (2 * preparedSlicedForecastSourceLog m M Jalloc Ptest + (Ecompare + 4) + 14) m)) ∧
    ξ ≤ Real.exp (-(2 * preparedSlicedForecastSourceLog m M Jalloc Ptest + (Ecompare + 4) + 14)) ∧
    preparedSlicedForecastCommonFloor 0 childLog cost
      (preparedSlicedForecastComparisonFloorLog m M nX Jalloc
        ((nX + m * M) + Fintype.card (Σ j, PreparedSamplerContinuous prep j))
        Pdim cost pRadius gainLog Qstride Ptest (2 * Ptest) Ecompare) ≤ S ∧
    (∀ i, Real.exp (forecastJointGridAmbientLog
      ((nX + m * M) + Fintype.card (Σ j, PreparedSamplerContinuous prep j))
      (preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest)
      (Ecompare + 4) (2 * Ptest) (gainLog + (nX : ℝ) + 8)) ≤ (N i : ℝ)) := by
  have hOne : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK)
  have hd := preparedComparisonContinuousDimension_le_two prep hCoord hDmod
  have hfloor := preparedSlicedForecastComparisonFloorLog_le_power m M nX Jalloc
    ((nX + m * M) + Fintype.card (Σ j, PreparedSamplerContinuous prep j))
    hT hm hDmod hd hD hP hpcap hPbad hcost hcostOne hTest.1 hTest.2
    hCompare.1 hCompare.2 hRadius
  have hgrid := preparedSlicedForecastJointGridAmbientLog_le_power m M nX Jalloc
    ((nX + m * M) + Fintype.card (Σ j, PreparedSamplerContinuous prep j))
    hT hm hDmod hd hD hP hpcap hPbad hcost hcostOne hTest.1 hTest.2
    hCompare.1 hCompare.2 hTau
  refine ⟨fun j => (hσK j).trans hOne, hξK.trans hOne, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [abs_of_nonneg (hσzero j)]
    apply (hσK j).trans
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rwa [← preparedRelativeEndpointSigmaLog_eq]
  · apply hξK.trans
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    change 2 * preparedSlicedForecastSourceLog m M Jalloc Ptest + Ecompare + 18 ≤ K at hCoarseLog
    linarith only [hCoarseLog]
  · exact (preparedSlicedForecastCommonFloor_mono_comparison 0 childLog cost hfloor).trans
      ((le_max_right _ _).trans hS)
  · intro i
    exact (Real.exp_le_exp.mpr (hgrid.trans hFloorLog)).trans (hN i)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteNestedSourceRelativeInitializerBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
universe uG uI uB uα
open scoped Classical BigOperators NNReal

theorem exists_preparedUniformEarlyRadius (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {p g : ℝ}, 0 ≤ p → 0 ≤ g →
      let pRadius := allocatedCommonProductRadiusLog m p g
      let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m p g
      pRadius ∈ Set.Icc 0 ((p + g + A) ^ A) ∧
      (∀ j, 0 < R j ∧ R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      ∀ {G : Type uG} [Fintype G] {I : Fin m → Type uI} [∀ j, Fintype (I j)]
        {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
        {α : Type uα} [Fintype α] (rowSets : Fin m → Finset (Finset α))
        [∀ j, Nonempty (rowSets j)],
        Fintype.card α ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        let T := allocatedIdealCoverSupport (G := G) B rowSets
        let r := allocatedProductIdealSiteRadius (G := G) B rowSets
        1 ≤ r ∧ (∀ j, 0 ≤ T j) ∧
        (∀ j, partitionedIdealRadius α m + 1 ≤ T j) ∧
        (∀ j, (Fintype.card (BoundedCoefficientExponent
          (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
          ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j) ∧
        (∀ j, (rowSets j).card * T j ≤ (r : ℝ)) ∧
        ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) → (∀ j, C j ≤ Real.exp g) →
          (∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4) ∧
          (∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) ∧
          (∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
            (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4) := by
  obtain ⟨A, hA, hbound⟩ := exists_allocatedCommonProductRadiusLog_bound m
  refine ⟨A, hA, ?_⟩
  intro p g hp hg pRadius R
  obtain ⟨hlog, hpos, hone, hinv, _⟩ := allocatedCommonProductRadius_bounds m hp hg
  refine ⟨⟨hlog, hbound hp hg⟩, fun _ => ⟨hpos, hone, hinv.le⟩, ?_⟩
  intro G _ I _ n B _ α _ rowSets _ hdim hvars hI hn
  dsimp only
  have hgeo := allocatedCanonicalSlice_source_geometry B rowSets hp hg hdim hvars hI hn
    (fun _ => 0) (fun _ => le_refl 0) (fun _ => Real.exp_nonneg g)
    (fun _ => hpos.le) (fun _ => le_refl (allocatedCommonProductRadius m p g))
  refine ⟨hgeo.1, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2.1, hgeo.2.2.2.2.1, ?_⟩
  intro C hC hCg
  have hgeometry := allocatedCanonicalSlice_source_geometry B rowSets hp hg hdim hvars hI hn
    C hC hCg (fun _ => hpos.le) (fun _ => le_refl (allocatedCommonProductRadius m p g))
  refine ⟨?_, hgeometry.2.2.2.2.2.1, hgeometry.2.2.2.2.2.2⟩
  intro j
  have hT : 1 ≤ allocatedIdealCoverSupport (G := G) B rowSets j := by
    linarith [hgeometry.2.2.1 j, partitionedIdealRadius_nonneg α m]
  calc
    _ = C j * (((Fintype.card (I j) : ℝ) + 1) * (1 * R j)) := by ring
    _ ≤ C j * (((Fintype.card (I j) : ℝ) + 1) *
        (allocatedIdealCoverSupport (G := G) B rowSets j * R j)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hpos.le) (by positivity)) (hC j)
    _ ≤ _ := hgeometry.2.2.2.2.2.1 j

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem twice_chartCoefficient_le_exp {C Pchart Bstruct : ℝ}
    (hC : C ≤ Real.exp Pchart) (hallow : Pchart + 1 ≤ Bstruct) :
    2 * C ≤ Real.exp Bstruct := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  calc
    2 * C ≤ 2 * Real.exp Pchart := mul_le_mul_of_nonneg_left hC (by norm_num)
    _ ≤ Real.exp 1 * Real.exp Pchart :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
    _ = Real.exp (Pchart + 1) := by rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp Bstruct := Real.exp_le_exp.mpr hallow

namespace VectorPolynomial

theorem preparedEarlyRadius_eighth_of_universal
    {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)]
    {R : Fin m → ℝ} {Pchart Bstruct : ℝ}
    (hbudget : ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) →
      (∀ j, C j ≤ Real.exp Bstruct) →
      ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j, C j ≤ Real.exp Pchart)
    (hallow : Pchart + 1 ≤ Bstruct) :
    ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 8 := by
  have hdoubled := hbudget (fun j => 2 * C j)
    (fun j => mul_nonneg (by norm_num) (hC j))
    (fun j => twice_chartCoefficient_le_exp (hchart j) hallow)
  intro j
  nlinarith only [hdoubled j]

theorem preparedUniformEarlyRadius_eighth
    {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
    [∀ j, Nonempty (rowSets j)] {p g Pchart : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hdim : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j, C j ≤ Real.exp Pchart) (hallow : Pchart + 1 ≤ g) :
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m p g
    let T := allocatedIdealCoverSupport (G := G) B rowSets
    let r := allocatedProductIdealSiteRadius (G := G) B rowSets
    (∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 8) ∧
      (∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 8) ∧
      (∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 8) := by
  intro R T r
  obtain ⟨_, _, hfamilies⟩ :=
    (Classical.choose_spec (exists_preparedUniformEarlyRadius m)).2 hp hg
  have hgeometry := hfamilies (G := G) B rowSets hdim hvars hI hn
  have hsmall := hgeometry.2.2.2.2.2
  have hdoubled := hsmall (fun j => 2 * C j)
    (fun j => mul_nonneg (by norm_num) (hC j))
    (fun j => twice_chartCoefficient_le_exp (hchart j) hallow)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    nlinarith only [hdoubled.1 j]
  · intro j
    nlinarith only [hdoubled.2.1 j]
  · intro j
    nlinarith only [hdoubled.2.2 j]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators Classical

theorem preparedBadProduct_dimension_le_initial_allocation (m d : ℕ) :
    d ≤ modularInitialBlockCount m d := by
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  unfold modularInitialBlockCount
  nlinarith [Nat.zero_le (modularInitialRankStrength m d)]

theorem preparedBadProduct_witness_count_le_dimension_sq (m nX M : ℕ) :
    modularInitialBlockCount m (nX + m * M) * (nX + m * M) ≤
      enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M)) ^ 2 := by
  have halloc := enlargedPreparedCommonSamplerDimension_allocation m M
    (modularInitialBlockCount m (nX + m * M))
  have hdim := (preparedBadProduct_dimension_le_initial_allocation m (nX + m * M)).trans halloc
  simpa only [pow_two] using Nat.mul_le_mul halloc hdim

theorem preparedBadProductWitnessGap_bounds (m nX M : ℕ) {P0 Elog Vlog : ℝ}
    (hpnum : (enlargedPreparedCommonSamplerDimension m M
      (modularInitialBlockCount m (nX + m * M)) : ℝ) ≤ P0)
    (hElog : 0 ≤ Elog) (hVlog : 0 ≤ Vlog) (Q : ℕ) (hQ : 1 ≤ Q)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog) :
    let W := physicalBadProductGap (modularInitialBlockCount m (nX + m * M) * (nX + m * M))
      Elog Vlog Q
    1 ≤ W ∧ W ≤ Real.exp (2 * P0 + 2 * Vlog + 5 * Elog + 24) := by
  intro W
  have hP0 : 0 ≤ P0 := (Nat.cast_nonneg _).trans hpnum
  have hN : ((modularInitialBlockCount m (nX + m * M) * (nX + m * M) : ℕ) : ℝ) ≤
      Real.exp (2 * P0) := by
    have hnum : (enlargedPreparedCommonSamplerDimension m M
        (modularInitialBlockCount m (nX + m * M)) : ℝ) ≤ Real.exp P0 :=
      hpnum.trans (by linarith [Real.add_one_le_exp P0])
    calc
      _ ≤ (enlargedPreparedCommonSamplerDimension m M
          (modularInitialBlockCount m (nX + m * M)) : ℝ) ^ 2 := by
        exact_mod_cast preparedBadProduct_witness_count_le_dimension_sq m nX M
      _ ≤ (Real.exp P0) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnum 2
      _ = Real.exp (2 * P0) := by rw [two_mul, Real.exp_add, pow_two]
  exact ⟨(physicalBadProductGap_budget _ hElog hVlog Q hQ hQexp).1,
    physicalBadProductGap_exp_bound _ hElog hVlog (by positivity) Q hQexp hN⟩

section Source
variable {X₀ J₀ : Type} {m : ℕ} (prep : RankPreparationFamily X₀ J₀ m) (nX M : ℕ)
local notation "Jalloc" => modularInitialBlockCount m (nX + m * M)
local notation "Kernel" => EnlargedPreparedCommonKernel m Jalloc
local notation "Cont" => PreparedSamplerContinuous prep
local notation "Trans" => preparedSamplerTransverse prep
local notation "Blocks" => EnlargedPreparedCommonSamplerBlock prep Jalloc

theorem exists_preparedBadProductWitnessScale
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (Trans j)) ℝ (euclideanSubspace (U j))ᗮ)
    (R σ : Fin m → ℝ)
    (S0 : LayerSamplerScale (G := Kernel) (I := Cont) (n := Trans) (J := J) Blocks U basis R σ)
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    {D P0 Elog Vlog : ℝ}
    (hdim : AllocatedComparisonDimensions (G := Kernel) (I := Cont) (n := Trans) Blocks α O D)
    (hDP : D ≤ P0) (hpnum : (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ P0)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P0) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P0)
    (hS0 : (S0.value : ℝ) ≤ Real.exp P0)
    (hElog : 0 ≤ Elog) (hVlog : 0 ≤ Vlog) (Q : ℕ) (hQ : 1 ≤ Q)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog) :
    let W := physicalBadProductGap (Jalloc * (nX + m * M)) Elog Vlog Q
    1 ≤ W ∧ W ≤ Real.exp (2 * P0 + 2 * Vlog + 5 * Elog + 24) ∧
    ∃ S : LayerSamplerScale (G := Kernel) (I := Cont) (n := Trans) (J := J) Blocks U basis R σ,
      S0.value ≤ S.value ∧
      (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog P0 (2 * P0 + 2 * Vlog + 5 * Elog + 24)) ∧
      ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth (G := Kernel) (I := Cont) (n := Trans) Blocks R ⟨j, i⟩ / 2) *
            ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)) := by
  intro W
  have hP0 : 0 ≤ P0 := hdim.nonneg.trans hDP
  obtain ⟨hW, hWexp⟩ := preparedBadProductWitnessGap_bounds m nX M hpnum hElog hVlog Q hQ hQexp
  refine ⟨hW, hWexp, ?_⟩
  exact exists_allocatedWitnessScale_of_bounded_source (G := Kernel) (I := Cont) (n := Trans)
    Blocks U basis R σ S0 hdim hDP hR hσ hRi hσi hS0 hW (by positivity) hWexp

end Source
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel
open scoped BigOperators Classical

theorem preparedFiniteCanonicalSource_counts
    {m : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    (nX M : ℕ) {Bstruct : ℝ}
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hnum : (enlargedPreparedCommonSamplerDimension m M
      (modularInitialBlockCount m (nX + m * M)) : ℝ) ≤ Bstruct) :
    (Fintype.card (EnlargedPreparedCommonKernel m
      (modularInitialBlockCount m (nX + m * M))) : ℝ) ≤ Bstruct ∧
    (Fintype.card (Fin nX ⊕ (Σ j, (prep j).Coord)) : ℝ) ≤ Bstruct ∧
    (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ)
        ≤ Bstruct ∧ (m : ℝ) ≤ Bstruct := by
  let Jalloc := modularInitialBlockCount m (nX + m * M)
  have hcounts := preparedBadProduct_input_counts prep Jalloc nX hCoord
  have htags : Fintype.card (Fin nX ⊕ (Σ j, (prep j).Coord)) ≤ nX + m * M := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    apply Nat.add_le_add_left
    calc
      ∑ j : Fin m, Fintype.card (prep j).Coord ≤ ∑ _j : Fin m, M :=
        Finset.sum_le_sum (fun j _ => hCoord j)
      _ = m * M := by simp
  have htagsDimension := htags.trans
    ((preparedBadProduct_dimension_le_initial_allocation m (nX + m * M)).trans
      (enlargedPreparedCommonSamplerDimension_allocation m M Jalloc))
  exact ⟨(Nat.cast_le.mpr hcounts.2.2.2.1).trans hnum,
    (Nat.cast_le.mpr htagsDimension).trans hnum,
    (Nat.cast_le.mpr hcounts.2.2.2.2.1).trans hnum,
    (Nat.cast_le.mpr hcounts.1).trans hnum⟩

theorem preparedFiniteNestedSource_counts
    {m : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    (nX M cutoff : ℕ) {Bstruct : ℝ}
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hnum : (enlargedPreparedCommonSamplerDimension (max m cutoff) M
      (modularInitialBlockCount (max m cutoff) (nX + max m cutoff * M)) : ℝ) ≤ Bstruct) :
    (Fintype.card (EnlargedPreparedCommonKernel (max m cutoff)
      (modularInitialBlockCount (max m cutoff) (nX + max m cutoff * M))) : ℝ) ≤ Bstruct ∧
    (Fintype.card (Fin nX ⊕ (Σ j, (prep.pad (max m cutoff) j).Coord)) : ℝ) ≤ Bstruct ∧
    (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel (max m cutoff)
        (modularInitialBlockCount (max m cutoff) (nX + max m cutoff * M)))
      (PreparedSamplerContinuous (prep.pad (max m cutoff)))
      (preparedSamplerTransverse (prep.pad (max m cutoff)))
      (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff))
        (modularInitialBlockCount (max m cutoff) (nX + max m cutoff * M)))) : ℝ)
        ≤ Bstruct ∧ ((max m cutoff : ℕ) : ℝ) ≤ Bstruct :=
  preparedFiniteCanonicalSource_counts (prep.pad (max m cutoff)) nX M
    (prep.pad_coordinate_card_le hCoord) hnum

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators

theorem preparedFiniteNestedSource_relative_radius
    {m : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    (nX M cutoff : ℕ) {Bstruct Pearly : ℝ}
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct)
    (hnum : (enlargedPreparedCommonSamplerDimension (max m cutoff) M
      (modularInitialBlockCount (max m cutoff) (nX + max m cutoff * M)) : ℝ) ≤ Bstruct)
    (hEarly : Pearly ≤ Bstruct) :
    ∀ C : Fin (max m cutoff) → ℝ, (∀ j, 0 ≤ C j) →
      (∀ j, C j ≤ Real.exp Pearly) → ∀ j,
      C j * ((Fintype.card (PreparedSamplerContinuous (prep.pad (max m cutoff)) j) : ℝ) + 1) *
        allocatedCommonProductRadius (max m cutoff) Bstruct Bstruct ≤ 1 / 4 := by
  let q := max m cutoff
  let Jalloc := modularInitialBlockCount q (nX + q * M)
  let rows : Fin q → Finset (Finset (Fin 0)) := fun _ => {∅}
  let _ : ∀ j, Nonempty (rows j) := fun _ => ⟨⟨∅, by simp [rows]⟩⟩
  obtain ⟨_, _, hvariables, _⟩ := preparedFiniteNestedSource_counts prep nX M cutoff hCoord hnum
  obtain ⟨_, hI, hn⟩ := enlargedPreparedCommonSampler_dimensions
    (prep.pad q) Jalloc (prep.pad_coordinate_card_le hCoord)
  obtain ⟨_, _, hfam⟩ := (Classical.choose_spec (exists_preparedUniformEarlyRadius q)).2 hB hB
  have hgeo := hfam (G := EnlargedPreparedCommonKernel q Jalloc)
    (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc) rows
    (by simp) hvariables
    (fun j => (Nat.cast_le.mpr (hI j)).trans hnum)
    (fun j => (Nat.cast_le.mpr (hn j)).trans hnum)
  intro C hC hCB
  exact (hgeo.2.2.2.2.2 C hC
    (fun j => (hCB j).trans (Real.exp_le_exp.mpr hEarly))).1

noncomputable def preparedNestedRelativeCommonFloor
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    (x relativeCutoff : ℝ) : ℕ :=
  max (preparedNestedScalarAnchorFloor A constants innerDepth outerDepth x)
    (Nat.ceil (Real.exp (max 0 relativeCutoff)))

noncomputable def preparedNestedRelativeCommonFloorLog
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    (x relativeCutoff : ℝ) : ℝ :=
  max (candidateNestedForwardSeed A constants innerDepth outerDepth x + 1)
    (max 0 relativeCutoff + 1)

theorem preparedNestedRelativeCommonFloor_bounds
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (relativeCutoff : ℝ) :
    0 ≤ preparedNestedRelativeCommonFloorLog A constants innerDepth outerDepth x relativeCutoff ∧
    (preparedNestedRelativeCommonFloor A constants innerDepth outerDepth x relativeCutoff : ℝ) ≤
      Real.exp (preparedNestedRelativeCommonFloorLog A constants innerDepth outerDepth x relativeCutoff) ∧
    preparedNestedScalarAnchorFloor A constants innerDepth outerDepth x ≤
      preparedNestedRelativeCommonFloor A constants innerDepth outerDepth x relativeCutoff ∧
    Nat.ceil (Real.exp (max 0 relativeCutoff)) ≤
      preparedNestedRelativeCommonFloor A constants innerDepth outerDepth x relativeCutoff ∧
    Real.exp relativeCutoff ≤ (Nat.ceil (Real.exp (max 0 relativeCutoff)) : ℝ) ∧
    (Nat.ceil (Real.exp (max 0 relativeCutoff)) : ℝ) ≤ Real.exp (max 0 relativeCutoff + 1) := by
  have ha := (preparedNestedScalarAnchorFloor_bounds A constants innerDepth outerDepth hx).2
  have hr := ceil_exp_le_exp_add_one (le_max_left (0 : ℝ) relativeCutoff)
  refine ⟨?_, ?_, le_max_left _ _, le_max_right _ _, ?_, hr⟩
  · exact (by positivity : (0 : ℝ) ≤ max 0 relativeCutoff + 1).trans (le_max_right _ _)
  · rw [preparedNestedRelativeCommonFloor, Nat.cast_max]
    exact max_le
      (ha.trans (Real.exp_le_exp.mpr (le_max_left _ _)))
      (hr.trans (Real.exp_le_exp.mpr (le_max_right _ _)))
  · exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (Nat.le_ceil _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedNestedRelativeCommonFloorLog_power_budget
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth inputPower : ℕ)
    (hA : 2 ≤ A) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x relativeCutoff : ℝ}, 0 ≤ x →
      relativeCutoff ≤ (x + 2) ^ inputPower →
      preparedNestedRelativeCommonFloorLog A constants innerDepth outerDepth x relativeCutoff ≤
        (x + 2) ^ C := by
  obtain ⟨D, _, hseedBound⟩ := exists_candidateNestedForwardSeed_polynomial_budget
    A constants innerDepth outerDepth (Polynomial.X + 1)
  let P : Polynomial ℕ := (Polynomial.X + 2) ^ D +
    (Polynomial.X + 2) ^ inputPower + 1
  obtain ⟨C, hC, hP⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨C, hC, ?_⟩
  intro x relativeCutoff hx hcutoff
  have hseed : candidateNestedForwardSeed A constants innerDepth outerDepth x + 1 ≤
      (x + 2) ^ D := by
    simpa using hseedBound hx outerDepth le_rfl
  have hseedNonneg : 0 ≤ candidateNestedForwardSeed A constants innerDepth outerDepth x + 1 := by
    have h := hx.trans (le_candidateNestedForwardSeed A constants innerDepth outerDepth hA hx)
    linarith only [h]
  have hinputNonneg : 0 ≤ (x + 2) ^ inputPower := by positivity
  have hcutoff' : max 0 relativeCutoff ≤ (x + 2) ^ inputPower :=
    max_le hinputNonneg hcutoff
  calc
    preparedNestedRelativeCommonFloorLog A constants innerDepth outerDepth x relativeCutoff ≤
        (candidateNestedForwardSeed A constants innerDepth outerDepth x + 1) +
          (max 0 relativeCutoff + 1) := by
      unfold preparedNestedRelativeCommonFloorLog
      exact max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left hseedNonneg)
    _ ≤ (x + 2) ^ D + (x + 2) ^ inputPower + 1 := by
      linarith only [hseed, hcutoff']
    _ ≤ (x + 2) ^ C := by
      simpa [P, Polynomial.eval₂_pow] using hP x hx

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

theorem preparedFiniteNestedSource_relative_initializer_bounds
    {m : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    (nX M cutoff A innerDepth outerDepth : ℕ) (constants : ℕ → ℕ)
    {Slot : Type*} [Fintype Slot]
    {Bstruct gainLog pRelative relativeCutoff anchorRequired conditionalRequired : ℝ}
    (detectorRequired : Slot → ℝ) (N : Fin nX → ℕ) (Svalue : ℕ)
    (hA : 2 ≤ A) (hcutoff : 1 ≤ cutoff)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hg : 0 ≤ gainLog) (hgB : gainLog ≤ Bstruct)
    (hnX : (nX : ℝ) ≤ Bstruct)
    (hnum : (enlargedPreparedCommonSamplerDimension (max m cutoff) M
      (modularInitialBlockCount (max m cutoff) (nX + max m cutoff * M)) : ℝ) ≤ Bstruct)
    (hrelative : 6 * pRelative + 35 ≤ Bstruct)
    (hN : ∀ i, Real.exp (preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      Bstruct anchorRequired conditionalRequired detectorRequired) ≤ (N i : ℝ))
    (hS : preparedNestedRelativeCommonFloor A constants innerDepth outerDepth
      Bstruct relativeCutoff ≤ Svalue) :
    let τ := Real.exp (-(gainLog + nX + 8))
    let H := Nat.ceil (Real.exp (max 0 relativeCutoff))
    τ ≤ 1 / 2 ∧ (∀ i, 4 ≤ τ * (N i : ℝ)) ∧ H ≤ Svalue ∧
      Real.exp relativeCutoff ≤ (H : ℝ) ∧
      ∀ C : Fin (max m cutoff) → ℝ, (∀ j, 0 ≤ C j) →
        (∀ j, C j ≤ Real.exp (6 * pRelative + 35)) → ∀ j,
        C j * ((Fintype.card (PreparedSamplerContinuous (prep.pad (max m cutoff)) j) : ℝ) + 1) *
          allocatedCommonProductRadius (max m cutoff) Bstruct Bstruct ≤ 1 / 4 := by
  intro τ H
  have htrim := preparedFiniteNestedSourceRequired_trim_bounds A constants innerDepth outerDepth
    cutoff Bstruct anchorRequired conditionalRequired detectorRequired nX N
    hA hcutoff hB hgB hnX hg hN
  have hfloor := preparedNestedRelativeCommonFloor_bounds A constants innerDepth outerDepth
    hB relativeCutoff
  exact ⟨htrim.2.1, htrim.2.2.2, hfloor.2.2.2.1.trans hS, hfloor.2.2.2.2.1,
    preparedFiniteNestedSource_relative_radius prep nX M cutoff hCoord hB hnum hrelative⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteScheduleGeometryBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_preparedFiniteSchedulePowerBudget (m nStages : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {K : Type*} [Fintype K] {P D pRadius Qσ Pmin Qw : ℝ}
      {pDetect Ptail Prho Pk target Tmod : K → ℝ},
      Fintype.card K ≤ nStages → 0 ≤ P → D ∈ Set.Icc 0 P → pRadius ∈ Set.Icc 0 P →
      Qσ ∈ Set.Icc 0 P → Pmin ∈ Set.Icc 0 P → Qw ∈ Set.Icc 0 P →
      (∀ s, pDetect s ∈ Set.Icc 0 P) →
      (∀ s, Ptail s ∈ Set.Icc 0 P) → (∀ s, Prho s ∈ Set.Icc 0 P) →
      (∀ s, Pk s ∈ Set.Icc 0 P) → (∀ s, target s ∈ Set.Icc 0 P) →
      (∀ s, Tmod s ∈ Set.Icc 0 P) →
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let lengthLogs := fun s => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
        (target s) (pDetect s + 2) (Tmod s)
      let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
      Pscale ∈ Set.Icc 0 ((P + C) ^ C) ∧
        (∑ s, lengthLogs s) ∈ Set.Icc 0 ((P + C) ^ C) ∧
        Pseed ∈ Set.Icc 0 ((P + C) ^ C) ∧
        allocatedWitnessScaleLog Pseed Qw ∈ Set.Icc 0 ((P + C) ^ C) := by
  obtain ⟨A, _, hA⟩ := exists_allocatedAffineScaleLog_bound m
  let X : Polynomial ℕ := Polynomial.X
  let pScale := Polynomial.C (nStages + 3) * X
  let pLength := (Polynomial.C (nStages + 9) * X + 2 + Polynomial.C A) ^ A
  let pInput := pScale + Polynomial.C nStages * pLength + X + 1
  let pSeed := (1 + pInput ^ 2) * (5 * pInput + 49)
  let pWitness := (1 + pSeed ^ 2) * (5 * pSeed + 49) + pSeed ^ 2 * X
  let poly := pScale + pSeed + pWitness
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro K _ P D pRadius Qσ Pmin Qw pDetect Ptail Prho Pk target Tmod
    hCard hP hD hRadius hQσ hPmin hQw hDetect hTail hRho hPk hTarget hMod
    Pscale lengthLogs Pseed
  let scaleBound := ((nStages + 3 : ℕ) : ℝ) * P
  let lengthBound := (((nStages + 9 : ℕ) : ℝ) * P + 2 + A) ^ A
  let inputBound := scaleBound + (nStages : ℝ) * lengthBound + P + 1
  let seedBound := allocatedScaleLog inputBound
  let witnessBound := allocatedWitnessScaleLog seedBound P
  have hTailSum : (∑ s, Ptail s) ≤ (nStages : ℝ) * P := by
    calc
      _ ≤ ∑ _s : K, P := Finset.sum_le_sum (fun s _ => (hTail s).2)
      _ = (Fintype.card K : ℝ) * P := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hP
  have hTailSum0 : 0 ≤ ∑ s, Ptail s := Finset.sum_nonneg (fun s _ => (hTail s).1)
  have hScale0 : 0 ≤ Pscale := add_nonneg (add_nonneg (add_nonneg hD.1 hRadius.1) hTailSum0) hQσ.1
  have hScale : Pscale ≤ scaleBound := by
    calc
      _ ≤ P + P + (nStages : ℝ) * P + P :=
        add_le_add (add_le_add (add_le_add hD.2 hRadius.2) hTailSum) hQσ.2
      _ = _ := by dsimp only [scaleBound]; push_cast; ring
  have hF (s : K) : 0 ≤ pDetect s + 2 := by linarith only [(hDetect s).1]
  have hLogs0 (s) : 0 ≤ lengthLogs s :=
    (allocatedAffineLengthLog_bounds m hD.1 hScale0 (hRho s).1 (hPk s).1
      (hTarget s).1 (hF s) (hMod s).1).2.2.1
  have hLengths (s) : lengthLogs s ≤ lengthBound := by
    have hInput0 : 0 ≤ D + Pscale + lengthLogs s + 1 := by
      linarith only [hD.1, hScale0, hLogs0 s]
    have hLengthInput : lengthLogs s ≤ D + Pscale + lengthLogs s + 1 := by
      linarith only [hD.1, hScale0]
    apply (hLengthInput.trans (le_allocatedScaleLog hInput0)).trans
    apply (hA D Pscale (Prho s) (Pk s) (target s) (pDetect s + 2) (Tmod s)
      hD.1 hScale0 (hRho s).1 (hPk s).1 (hTarget s).1 (hF s) (hMod s).1).trans
    apply pow_le_pow_left₀ (by
      have hA0 : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
      linarith only [hD.1, hScale0, (hRho s).1, (hPk s).1, (hTarget s).1,
        hF s, (hMod s).1, hA0])
    calc
      _ ≤ P + scaleBound + P + P + P + (P + 2) + P + A := by
        linarith only [hD.2, hScale, (hRho s).2, (hPk s).2,
          (hTarget s).2, (hDetect s).2, (hMod s).2]
      _ = _ := by dsimp only [scaleBound]; push_cast; ring
  have hLengthSum0 : 0 ≤ ∑ s, lengthLogs s := Finset.sum_nonneg (fun s _ => hLogs0 s)
  have hLengthBound0 : 0 ≤ lengthBound := by dsimp only [lengthBound]; positivity
  have hLengthSum : (∑ s, lengthLogs s) ≤ (nStages : ℝ) * lengthBound := by
    calc
      _ ≤ ∑ _s : K, lengthBound := Finset.sum_le_sum (fun s _ => hLengths s)
      _ = (Fintype.card K : ℝ) * lengthBound := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hLengthBound0
  have hInput0 : 0 ≤ Pscale + ∑ s, lengthLogs s + Pmin + 1 := by
    linarith only [hScale0, hLengthSum0, hPmin.1]
  have hInput : Pscale + ∑ s, lengthLogs s + Pmin + 1 ≤ inputBound := by
    dsimp only [inputBound]
    linarith only [hScale, hLengthSum, hPmin.2]
  have hSeed0 : 0 ≤ Pseed := allocatedScaleLog_nonneg hInput0
  have hSeed : Pseed ≤ seedBound := by
    dsimp only [Pseed, seedBound, allocatedScaleLog]
    gcongr
  have hWitness0 : 0 ≤ allocatedWitnessScaleLog Pseed Qw :=
    add_nonneg (allocatedScaleLog_nonneg hSeed0) (mul_nonneg (sq_nonneg _) hQw.1)
  have hWitness : allocatedWitnessScaleLog Pseed Qw ≤ witnessBound := by
    have hs : allocatedScaleLog Pseed ≤ allocatedScaleLog seedBound := by
      unfold allocatedScaleLog
      gcongr
    exact add_le_add hs (mul_le_mul (pow_le_pow_left₀ hSeed0 hSeed 2)
      hQw.2 hQw.1 (sq_nonneg _))
  have hScaleBound0 : 0 ≤ scaleBound := mul_nonneg (Nat.cast_nonneg _) hP
  have hInputBound0 : 0 ≤ inputBound := by dsimp only [inputBound]; positivity
  have hSeedBound0 : 0 ≤ seedBound := allocatedScaleLog_nonneg hInputBound0
  have hWitnessBound0 : 0 ≤ witnessBound :=
    add_nonneg (allocatedScaleLog_nonneg hSeedBound0) (mul_nonneg (sq_nonneg _) hP)
  have hEnvelope : scaleBound + seedBound + witnessBound ≤ (P + C) ^ C := by
    simpa [poly, pScale, pLength, pInput, pSeed, pWitness, X, scaleBound, lengthBound,
      inputBound, seedBound, witnessBound, allocatedScaleLog, allocatedWitnessScaleLog,
      Polynomial.eval₂_pow] using hpoly P hP
  have hSumSeed : (∑ s, lengthLogs s) ≤ seedBound := by
    apply le_trans (b := inputBound) _ (le_allocatedScaleLog hInputBound0)
    dsimp only [inputBound]
    linarith only [hLengthSum, hScaleBound0, hP]
  exact ⟨⟨hScale0, by linarith only [hScale, hEnvelope, hSeedBound0, hWitnessBound0]⟩,
    ⟨hLengthSum0, by linarith only [hSumSeed, hEnvelope, hScaleBound0, hWitnessBound0]⟩,
    ⟨hSeed0, by linarith only [hSeed, hEnvelope, hScaleBound0, hWitnessBound0]⟩,
    ⟨hWitness0, by linarith only [hWitness, hEnvelope, hScaleBound0, hSeedBound0]⟩⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

private theorem canonical_minorVariable_mono {D D' : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ D') :
    affineMinorVariableEnvelope D ≤ affineMinorVariableEnvelope D' := by
  have hD'0 := hD0.trans hD
  dsimp only [affineMinorVariableEnvelope]
  gcongr

private theorem canonical_minorDegree_mono {D D' : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ D') :
    affineMinorDegreeEnvelope D ≤ affineMinorDegreeEnvelope D' := by
  have hD'0 := hD0.trans hD
  dsimp only [affineMinorDegreeEnvelope]
  gcongr

private theorem canonical_minorConstant_mono {D D' : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ D') :
    affineMinorConstantEnvelope D ≤ affineMinorConstantEnvelope D' := by
  have hD'0 := hD0.trans hD
  have hv := canonical_minorVariable_mono hD0 hD
  have hd := canonical_minorDegree_mono hD0 hD
  have hd0 := affineMinorDegreeEnvelope_nonneg hD0
  have hd'0 := affineMinorDegreeEnvelope_nonneg hD'0
  dsimp only [affineMinorConstantEnvelope]
  gcongr

private theorem canonical_minorLog_mono {D D' P P' E E' F F' : ℝ}
    (hD0 : 0 ≤ D) (hP0 : 0 ≤ P) (hE0 : 0 ≤ E) (hF0 : 0 ≤ F)
    (hD : D ≤ D') (hP : P ≤ P') (hE : E ≤ E') (hF : F ≤ F') :
    affineMinorLogEnvelope D P E F ≤ affineMinorLogEnvelope D' P' E' F' := by
  have hD'0 := hD0.trans hD
  have hv := canonical_minorVariable_mono hD0 hD
  have hd := canonical_minorDegree_mono hD0 hD
  have hc := canonical_minorConstant_mono hD0 hD
  have hv0 := affineMinorVariableEnvelope_nonneg hD0
  have hv'0 := affineMinorVariableEnvelope_nonneg hD'0
  have hd0 := affineMinorDegreeEnvelope_nonneg hD0
  have hd'0 := affineMinorDegreeEnvelope_nonneg hD'0
  have hc0 := affineMinorConstantEnvelope_nonneg hD0
  dsimp only [affineMinorLogEnvelope]
  gcongr

private theorem canonical_inverseAxis_mono {D D' P P' E E' F F' : ℝ}
    (hD0 : 0 ≤ D) (hP0 : 0 ≤ P) (hE0 : 0 ≤ E) (hF0 : 0 ≤ F)
    (hD : D ≤ D') (hP : P ≤ P') (hE : E ≤ E') (hF : F ≤ F') :
    affineInverseAxisEnvelope D P E F ≤ affineInverseAxisEnvelope D' P' E' F' := by
  have hD'0 := hD0.trans hD
  have hm := canonical_minorLog_mono hD0 hP0 hE0 hF0 hD hP hE hF
  dsimp only [affineInverseAxisEnvelope]
  gcongr

private theorem canonical_derivativeAxis_mono {D D' P P' : ℝ}
    (hD0 : 0 ≤ D) (hD : D ≤ D') (hP : P ≤ P') :
    affineDerivativeAxisEnvelope D P ≤ affineDerivativeAxisEnvelope D' P' := by
  have hD'0 := hD0.trans hD
  have hv := canonical_minorVariable_mono hD0 hD
  dsimp only [affineDerivativeAxisEnvelope]
  gcongr

private theorem canonical_weightAxis_mono {D D' P P' E E' F F' : ℝ}
    (hD0 : 0 ≤ D) (hP0 : 0 ≤ P) (hE0 : 0 ≤ E) (hF0 : 0 ≤ F)
    (hD : D ≤ D') (hP : P ≤ P') (hE : E ≤ E') (hF : F ≤ F') :
    affineWeightAxisEnvelope D P E F ≤ affineWeightAxisEnvelope D' P' E' F' := by
  have hD'0 := hD0.trans hD
  have hv := canonical_minorVariable_mono hD0 hD
  have hm := canonical_minorLog_mono hD0 hP0 hE0 hF0 hD hP hE hF
  dsimp only [affineWeightAxisEnvelope]
  gcongr

private theorem canonical_jointSource_mono {D D' P P' E E' F F' : ℝ}
    (hD0 : 0 ≤ D) (hP0 : 0 ≤ P) (hE0 : 0 ≤ E) (hF0 : 0 ≤ F)
    (hD : D ≤ D') (hP : P ≤ P') (hE : E ≤ E') (hF : F ≤ F') :
    jointAffineSourceEnvelope D P E F ≤ jointAffineSourceEnvelope D' P' E' F' := by
  have hD'0 := hD0.trans hD
  have hv := canonical_minorVariable_mono hD0 hD
  have hi := canonical_inverseAxis_mono hD0 hP0 hE0 hF0 hD hP hE hF
  have hd := canonical_derivativeAxis_mono hD0 hD hP
  have hw := canonical_weightAxis_mono hD0 hP0 hE0 hF0 hD hP hE hF
  have hv0 := affineMinorVariableEnvelope_nonneg hD0
  have hi0 := affineInverseAxisEnvelope_nonneg hD0 hP0 hE0 hF0
  have hd0 := affineDerivativeAxisEnvelope_nonneg hD0 hP0
  have hw0 := affineWeightAxisEnvelope_nonneg hD0 hP0 hE0 hF0
  dsimp only [jointAffineSourceEnvelope, jointAffineInverseEnvelope,
    jointAffineDerivativeEnvelope, jointAffineWeightEnvelope]
  gcongr

private theorem canonical_profileInput_mono {D D' A A' T T' E E' F F' : ℝ}
    (hD0 : 0 ≤ D) (hA0 : 0 ≤ A) (hT0 : 0 ≤ T) (hE0 : 0 ≤ E) (hF0 : 0 ≤ F)
    (hD : D ≤ D') (hA : A ≤ A') (hT : T ≤ T') (hE : E ≤ E') (hF : F ≤ F') :
    affineProfileInputEnvelope D A T E F ≤ affineProfileInputEnvelope D' A' T' E' F' := by
  have hD'0 := hD0.trans hD
  apply canonical_jointSource_mono hD0
    (by dsimp only [affineProfileCoefficientEnvelope]; positivity) (by positivity) hF0 hD
  · dsimp only [affineProfileCoefficientEnvelope]; gcongr
  · gcongr
  · exact hF

theorem exists_canonicalSliceEarlyScale_budget (m s Cdetect : ℕ) (A T : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type*} [Fintype G] {count nX : ℕ}
      {P D p q a target Qstride pRadius : ℝ},
      0 ≤ P → D ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P → q ∈ Set.Icc 0 P →
      a ∈ Set.Icc 0 P → target ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P →
      pRadius ∈ Set.Icc 0 P → (count : ℝ) ≤ P → (nX : ℝ) ≤ P →
      (Fintype.card G : ℝ) ≤ P →
      let gainLog := slicedDetectionGainLog s Cdetect count p q a
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + p + 4)
      let F := p + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let Prho := 2 * affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (A : ℝ) (T : ℝ) E F
      let Pscale := pRadius + Ptail
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
      let budget := (P + C) ^ C
      P ≤ budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧
      Tmod ∈ Set.Icc 0 budget ∧ Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget := by
  obtain ⟨Adet, _, hdet⟩ := exists_slicedDetection_uniform_budget s Cdetect
  let Ac : ℕ := ⌈(A : ℝ)⌉₊
  let Tc : ℕ := ⌈(T : ℝ)⌉₊
  let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
  let X : Polynomial ℕ := Polynomial.X
  let detPoly := (4 * X + Polynomial.C Adet) ^ Adet
  let errorPoly := X + X * (Polynomial.C (m * 2 ^ (m + 1)) * detPoly) + 5
  let inputPoly := affineProfileInputEnvelope X (Polynomial.C Ac) (Polynomial.C Tc) errorPoly (X + 2)
  let rhoPoly := 2 * inputPoly + 2
  let tailPoly := affineProfileToleranceEnvelope m X (X * (X + 1) + X * X + X + 1)
    (Polynomial.C Ac) (Polynomial.C Tc) errorPoly (X + 2)
  let modPoly := Polynomial.C (m + 1) * detPoly + X * X
  let scalePoly := (X + (X + tailPoly) + rhoPoly + detPoly + X + (X + 2) + modPoly + Polynomial.C K) ^ K
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget
    (X + detPoly + rhoPoly + tailPoly + modPoly + (X + tailPoly) + scalePoly)
  refine ⟨C, hC, ?_⟩
  intro G _ count nX P D p q a target Qstride pRadius hP hD hp hq ha ht hQs hRadius hc hnX hG
    gainLog Pk F Tmod E Prho Ptail Pscale K' scaleLog budget
  let detBound := (4 * P + Adet) ^ Adet
  let errorBound := P + P * ((m * 2 ^ (m + 1) : ℕ) * detBound) + 5
  let inputBound := affineProfileInputEnvelope P (Ac : ℝ) (Tc : ℝ) errorBound (P + 2)
  let rhoBound := 2 * inputBound + 2
  let tailBound := affineProfileToleranceEnvelope m P (P * (P + 1) + P * P + P + 1)
    (Ac : ℝ) (Tc : ℝ) errorBound (P + 2)
  let modBound := ((m + 1 : ℕ) : ℝ) * detBound + P * P
  let scaleBound := (P + (P + tailBound) + rhoBound + detBound + P + (P + 2) + modBound + K) ^ K
  have hD0 := hD.1
  have hp0 := hp.1
  have hq0 := hq.1
  have ha0 := ha.1
  have ht0 := ht.1
  have hQs0 := hQs.1
  have hRadius0 := hRadius.1
  have hgain0 : 0 ≤ gainLog := slicedDetectionGainLog_nonneg s Cdetect count hp0 hq0 ha0
  have hk0 : 0 ≤ Pk := by dsimp only [Pk]; rw [scalarKernelLogarithmicBudget_eq]; positivity
  have hF0 : 0 ≤ F := by dsimp only [F]; positivity
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have hinput0 : 0 ≤ affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F :=
    jointAffineSourceEnvelope_nonneg hD0
      (by dsimp [affineProfileCoefficientEnvelope]; positivity) (by positivity) hF0
  have hrho0 : 0 ≤ Prho := by dsimp only [Prho]; positivity
  have htail0 : 0 ≤ Ptail := by dsimp only [Ptail, affineProfileToleranceEnvelope, affineProfileCoefficientEnvelope]; positivity
  have hmod0 : 0 ≤ Tmod := by dsimp only [Tmod]; positivity
  have hscaleP0 : 0 ≤ Pscale := add_nonneg hRadius0 htail0
  have hscale0 : 0 ≤ scaleLog := by dsimp only [scaleLog]; positivity
  have hdet := hdet (G := G) hP hp0 hq0 ha0 hc hG
  have hdetPow : (P + p + q + a + Adet) ^ Adet ≤ detBound := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hp.2, hq.2, ha.2]
  have hgain : gainLog ≤ detBound := hdet.1.trans hdetPow
  have hk : Pk ≤ detBound := hdet.2.trans hdetPow
  have hAc : (A : ℝ) ≤ Ac := Nat.le_ceil _
  have hTc : (T : ℝ) ≤ Tc := Nat.le_ceil _
  have hdet0 : 0 ≤ detBound := by dsimp only [detBound]; positivity
  have herror0 : 0 ≤ errorBound := by dsimp only [errorBound]; positivity
  have hinputBound0 : 0 ≤ inputBound := jointAffineSourceEnvelope_nonneg hP
    (by dsimp [affineProfileCoefficientEnvelope]; positivity) (by positivity) (by positivity)
  have hrhoBound0 : 0 ≤ rhoBound := by dsimp only [rhoBound]; positivity
  have htailBound0 : 0 ≤ tailBound := by dsimp only [tailBound, affineProfileToleranceEnvelope, affineProfileCoefficientEnvelope]; positivity
  have hmodBound0 : 0 ≤ modBound := by dsimp only [modBound]; positivity
  have hscaleBound0 : 0 ≤ scaleBound := by dsimp only [scaleBound]; positivity
  have hE : E ≤ errorBound := by dsimp only [E, errorBound]; gcongr; exact ht.2; exact hD.2
  have hF : F ≤ P + 2 := by dsimp only [F]; linarith only [hp.2]
  have hinput : affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F ≤ inputBound :=
    canonical_profileInput_mono hD0 A.coe_nonneg T.coe_nonneg hE0 hF0 hD.2 hAc hTc hE hF
  have hrho : Prho ≤ rhoBound := by dsimp only [Prho, rhoBound]; gcongr
  have htail : Ptail ≤ tailBound := by
    dsimp only [Ptail, tailBound, affineProfileToleranceEnvelope, affineProfileCoefficientEnvelope]
    gcongr
    all_goals first | exact hinput | exact hD.2
  have hmod : Tmod ≤ modBound := by dsimp only [Tmod, modBound]; gcongr; exact hQs.2
  have hscaleP : Pscale ≤ P + tailBound := add_le_add hRadius.2 htail
  have hscale : scaleLog ≤ scaleBound := by
    dsimp only [scaleLog, scaleBound]
    apply pow_le_pow_left₀ (by positivity)
    gcongr
    all_goals first | exact hD.2 | exact ht.2
  have hsum : P + detBound + rhoBound + tailBound + modBound + (P + tailBound) + scaleBound ≤ budget := by
    simpa [X, detPoly, errorPoly, inputPoly, rhoPoly, tailPoly, modPoly, scalePoly,
      detBound, errorBound, inputBound, rhoBound, tailBound, modBound, scaleBound,
      affineProfileInputEnvelope, affineProfileCoefficientEnvelope, affineProfileToleranceEnvelope,
      jointAffineSourceEnvelope, jointAffineInverseEnvelope, jointAffineDerivativeEnvelope,
      jointAffineWeightEnvelope, affineInverseAxisEnvelope, affineDerivativeAxisEnvelope,
      affineWeightAxisEnvelope, affineMinorLogEnvelope, affineMinorVariableEnvelope,
      affineMinorDegreeEnvelope, affineMinorConstantEnvelope, Polynomial.eval₂_pow] using hbound P hP
  refine ⟨?_, ⟨hgain0, ?_⟩, ⟨hk0, ?_⟩, ⟨hrho0, ?_⟩, ⟨htail0, ?_⟩,
    ⟨hmod0, ?_⟩, ⟨hscaleP0, ?_⟩, ⟨hscale0, ?_⟩⟩ <;>
    linarith only [hsum, hP, hgain, hk, hrho, htail, hmod, hscaleP, hscale,
      hdet0, hrhoBound0, htailBound0, hmodBound0, hscaleBound0]

theorem exists_primitiveCanonicalSliceEarlyScale_budget (m s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type*} [Fintype G] {count nX : ℕ}
      {P pnum p q a target Qstride pRadius : ℝ},
      0 ≤ P → pnum ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P → q ∈ Set.Icc 0 P →
      a ∈ Set.Icc 0 P → target ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P →
      pRadius ∈ Set.Icc 0 P → (count : ℝ) ≤ P → (nX : ℝ) ≤ P →
      (Fintype.card G : ℝ) ≤ P →
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect count p q a
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + p + 4)
      let F := p + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F
      let Pscale := pRadius + Ptail
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
      let budget := (P + C) ^ C
      P ≤ budget ∧ D ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧
      Tmod ∈ Set.Icc 0 budget ∧ Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget := by
  obtain ⟨Aearly, _, hearly⟩ := exists_canonicalSliceEarlyScale_budget m s Cdetect
    canonicalSublevelCutoffLip canonicalTransitionLip
  let X : Polynomial ℕ := Polynomial.X
  let poly := (allocatedComparisonDimension m X + Polynomial.C Aearly) ^ Aearly
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro G _ count nX P pnum p q a target Qstride pRadius hP hnum hp hq ha ht hQs hRadius hc hnX hG
    D gainLog Pk F Tmod E Prho Ptail Pscale K scaleLog budget
  let R := allocatedComparisonDimension m P
  have hR0 : 0 ≤ R := (allocatedComparisonDimension_bounds m hP).1
  have hPR : P ≤ R := (allocatedComparisonDimension_bounds m hP).2.2.1
  have hnum0 := hnum.1
  have hD0 : 0 ≤ D := (allocatedComparisonDimension_bounds m hnum0).1
  have hDR : D ≤ R := by
    dsimp only [D, R, allocatedComparisonDimension]
    gcongr <;> exact hnum.2
  have hlift {x : ℝ} (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 R :=
    ⟨hx.1, hx.2.trans hPR⟩
  have hbudget : (R + Aearly) ^ Aearly ≤ budget := by
    simpa [poly, X, R, allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound P hP
  obtain ⟨hbase, hgain, hk, hrho, htail, hmod, hscaleP, hscale⟩ :=
    hearly (G := G) hR0 ⟨hD0, hDR⟩ (hlift hp) (hlift hq) (hlift ha) (hlift ht)
      (hlift hQs) (hlift hRadius) (hc.trans hPR) (hnX.trans hPR) (hG.trans hPR)
  have hbudgetLift {x : ℝ} (hx : x ∈ Set.Icc 0 ((R + Aearly) ^ Aearly)) :
      x ∈ Set.Icc 0 budget := ⟨hx.1, hx.2.trans hbudget⟩
  exact ⟨hPR.trans (hbase.trans hbudget), ⟨hD0, hDR.trans (hbase.trans hbudget)⟩,
    hbudgetLift hgain, hbudgetLift hk, hbudgetLift hrho, hbudgetLift htail,
    hbudgetLift hmod, hbudgetLift hscaleP, hbudgetLift hscale⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedFiniteScheduleEarlyBudget
    (m nStages Cmax : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {K : Type} [Fintype K] (degree Cdetect : K → ℕ)
      {G : Type} [Fintype G] {count nX : ℕ}
      {P Bstruct pnum Qstride : ℝ}
      (pDetect aDetect target : K → ℝ),
      Fintype.card K ≤ nStages → (∀ k, degree k ≤ m) → (∀ k, Cdetect k ≤ Cmax) →
      0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      (∀ k, pDetect k ∈ Set.Icc 0 P) → (∀ k, aDetect k ∈ Set.Icc 0 P) →
      Qstride ∈ Set.Icc 0 P → (∀ s, target s ∈ Set.Icc 0 P) →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let gainLog := fun s : K =>
        slicedDetectionGainLog (degree s) (Cdetect s) count (pDetect s) (pDetect s) (aDetect s)
      let Pk := fun s : K =>
        scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) G (gainLog s + pDetect s + 4)
      let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
      let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
      let Prho := fun s : K => 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
      let Ptail := fun s : K => affineProfileToleranceEnvelope m D
        (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
      let budget := (P + C) ^ C
      P ≤ budget ∧ pRadius ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧
        ∀ s, gainLog s ∈ Set.Icc 0 budget ∧ Pk s ∈ Set.Icc 0 budget ∧
          Prho s ∈ Set.Icc 0 budget ∧ Ptail s ∈ Set.Icc 0 budget ∧
          Tmod s ∈ Set.Icc 0 budget := by
  let Index := Fin (m + 1) × Fin (Cmax + 1)
  let Cs := fun i : Index => Classical.choose
    (exists_primitiveCanonicalSliceEarlyScale_budget m i.1.val i.2.val)
  obtain ⟨A, _, hRadius⟩ := exists_allocatedCommonProductRadiusLog_bound m
  let X : Polynomial ℕ := Polynomial.X
  let poly := X + (2 * X + Polynomial.C A) ^ A +
    ∑ s : Index, (X + Polynomial.C (Cs s)) ^ (Cs s)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro K _ degree Cdetect G _ count nX P Bstruct pnum Qstride pDetect aDetect target
    _hStages hdegree hCdetect hP hB hnum hp ha hQ htarget hcount hnX hG
    pRadius D gainLog Pk Tmod E Prho Ptail budget
  let piece := fun s : Index => (P + Cs s) ^ Cs s
  have hpiece (s) : 0 ≤ piece s := by dsimp only [piece]; positivity
  have hradiusBound : 0 ≤ (2 * P + A) ^ A := by positivity
  have hsum0 : 0 ≤ ∑ s, piece s := Finset.sum_nonneg (fun s _ => hpiece s)
  have htotal : P + (2 * P + A) ^ A + ∑ s, piece s ≤ budget := by
    simpa [poly, X, piece, Polynomial.eval₂_pow, Polynomial.eval₂_finsetSum] using hbound P hP
  have hbase : P ≤ budget := by linarith only [htotal, hradiusBound, hsum0]
  have hradiusCap : (2 * P + A) ^ A ≤ budget := by linarith only [htotal, hP, hsum0]
  have hpieceCap (s) : piece s ≤ budget := by
    have hi : piece s ≤ ∑ i, piece i :=
      Finset.single_le_sum (fun i _ => hpiece i) (Finset.mem_univ s)
    linarith only [htotal, hi, hP, hradiusBound]
  have hradius : pRadius ∈ Set.Icc 0 budget := by
    refine ⟨(allocatedCommonProductRadius_bounds m hB.1 hB.1).1, ?_⟩
    apply (hRadius hB.1 hB.1).trans
    apply le_trans _ hradiusCap
    exact pow_le_pow_left₀ (by linarith only [hB.1, (show (0 : ℝ) ≤ A from Nat.cast_nonneg A)]) (by linarith only [hB.2]) A
  let index : K → Index := fun s =>
    (⟨degree s, Nat.lt_succ_of_le (hdegree s)⟩,
      ⟨Cdetect s, Nat.lt_succ_of_le (hCdetect s)⟩)
  have hdata (s : K) :
      D ∈ Set.Icc 0 budget ∧ gainLog s ∈ Set.Icc 0 budget ∧
      Pk s ∈ Set.Icc 0 budget ∧ Prho s ∈ Set.Icc 0 budget ∧
      Ptail s ∈ Set.Icc 0 budget ∧ Tmod s ∈ Set.Icc 0 budget := by
    obtain ⟨_, hD, hg, hk, hρ, ht, hmod, _, _⟩ :=
      (Classical.choose_spec (exists_primitiveCanonicalSliceEarlyScale_budget
        m (degree s) (Cdetect s))).2
        (G := G) hP hnum (hp s) (hp s) (ha s) (htarget s) hQ
        (show (0 : ℝ) ∈ Set.Icc 0 P from ⟨le_rfl, hP⟩) hcount hnX hG
    have lift {x : ℝ} (hx : x ∈ Set.Icc 0 (piece (index s))) : x ∈ Set.Icc 0 budget :=
      ⟨hx.1, hx.2.trans (hpieceCap (index s))⟩
    exact ⟨lift hD, lift hg, lift hk, lift hρ, lift ht, lift hmod⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 P := ⟨le_rfl, hP⟩
  obtain ⟨_, hD, _⟩ :=
    (Classical.choose_spec (exists_primitiveCanonicalSliceEarlyScale_budget m 0 0)).2
      (G := G) hP hnum hzero hzero hzero hzero hQ hzero hcount hnX hG
  have hDCap : D ∈ Set.Icc 0 budget :=
    ⟨hD.1, hD.2.trans (hpieceCap (⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos Cmax⟩))⟩
  exact ⟨hbase, hradius, hDCap, fun s => (hdata s).2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedFiniteScheduleEarlyBudgetWithCutoff
    (m d nStages Cmax : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {K : Type} [Fintype K] (degree Cdetect : K → ℕ)
      {G : Type} [Fintype G] {count nX : ℕ}
      {P Bstruct pnum Qstride : ℝ}
      (pDetect aDetect target : K → ℝ),
      Fintype.card K ≤ nStages → (∀ k, degree k ≤ d) → (∀ k, Cdetect k ≤ Cmax) →
      0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      (∀ k, pDetect k ∈ Set.Icc 0 P) → (∀ k, aDetect k ∈ Set.Icc 0 P) →
      Qstride ∈ Set.Icc 0 P → (∀ s, target s ∈ Set.Icc 0 P) →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let gainLog := fun s : K =>
        slicedDetectionGainLog (degree s) (Cdetect s) count (pDetect s) (pDetect s) (aDetect s)
      let Pk := fun s : K =>
        scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) G (gainLog s + pDetect s + 4)
      let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
      let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
      let Prho := fun s : K => 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
      let Ptail := fun s : K => affineProfileToleranceEnvelope m D
        (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
      let budget := (P + C) ^ C
      P ≤ budget ∧ pRadius ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧
        ∀ s, gainLog s ∈ Set.Icc 0 budget ∧ Pk s ∈ Set.Icc 0 budget ∧
          Prho s ∈ Set.Icc 0 budget ∧ Ptail s ∈ Set.Icc 0 budget ∧
          Tmod s ∈ Set.Icc 0 budget := by
  let Index := Fin (d + 1) × Fin (Cmax + 1)
  let Cs := fun i : Index => Classical.choose
    (exists_primitiveCanonicalSliceEarlyScale_budget m i.1.val i.2.val)
  obtain ⟨A, _, hRadius⟩ := exists_allocatedCommonProductRadiusLog_bound m
  let X : Polynomial ℕ := Polynomial.X
  let poly := X + (2 * X + Polynomial.C A) ^ A +
    ∑ s : Index, (X + Polynomial.C (Cs s)) ^ (Cs s)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro K _ degree Cdetect G _ count nX P Bstruct pnum Qstride pDetect aDetect target
    _hStages hdegree hCdetect hP hB hnum hp ha hQ htarget hcount hnX hG
    pRadius D gainLog Pk Tmod E Prho Ptail budget
  let piece := fun s : Index => (P + Cs s) ^ Cs s
  have hpiece (s) : 0 ≤ piece s := by dsimp only [piece]; positivity
  have hradiusBound : 0 ≤ (2 * P + A) ^ A := by positivity
  have hsum0 : 0 ≤ ∑ s, piece s := Finset.sum_nonneg (fun s _ => hpiece s)
  have htotal : P + (2 * P + A) ^ A + ∑ s, piece s ≤ budget := by
    simpa [poly, X, piece, Polynomial.eval₂_pow, Polynomial.eval₂_finsetSum] using hbound P hP
  have hbase : P ≤ budget := by linarith only [htotal, hradiusBound, hsum0]
  have hradiusCap : (2 * P + A) ^ A ≤ budget := by linarith only [htotal, hP, hsum0]
  have hpieceCap (s) : piece s ≤ budget := by
    have hi : piece s ≤ ∑ i, piece i :=
      Finset.single_le_sum (fun i _ => hpiece i) (Finset.mem_univ s)
    linarith only [htotal, hi, hP, hradiusBound]
  have hradius : pRadius ∈ Set.Icc 0 budget := by
    refine ⟨(allocatedCommonProductRadius_bounds m hB.1 hB.1).1, ?_⟩
    apply (hRadius hB.1 hB.1).trans
    apply le_trans _ hradiusCap
    exact pow_le_pow_left₀ (by linarith only [hB.1, (show (0 : ℝ) ≤ A from Nat.cast_nonneg A)]) (by linarith only [hB.2]) A
  let index : K → Index := fun s =>
    (⟨degree s, Nat.lt_succ_of_le (hdegree s)⟩,
      ⟨Cdetect s, Nat.lt_succ_of_le (hCdetect s)⟩)
  have hdata (s : K) :
      D ∈ Set.Icc 0 budget ∧ gainLog s ∈ Set.Icc 0 budget ∧
      Pk s ∈ Set.Icc 0 budget ∧ Prho s ∈ Set.Icc 0 budget ∧
      Ptail s ∈ Set.Icc 0 budget ∧ Tmod s ∈ Set.Icc 0 budget := by
    obtain ⟨_, hD, hg, hk, hρ, ht, hmod, _, _⟩ :=
      (Classical.choose_spec (exists_primitiveCanonicalSliceEarlyScale_budget
        m (degree s) (Cdetect s))).2
        (G := G) hP hnum (hp s) (hp s) (ha s) (htarget s) hQ
        (show (0 : ℝ) ∈ Set.Icc 0 P from ⟨le_rfl, hP⟩) hcount hnX hG
    have lift {x : ℝ} (hx : x ∈ Set.Icc 0 (piece (index s))) : x ∈ Set.Icc 0 budget :=
      ⟨hx.1, hx.2.trans (hpieceCap (index s))⟩
    exact ⟨lift hD, lift hg, lift hk, lift hρ, lift ht, lift hmod⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 P := ⟨le_rfl, hP⟩
  obtain ⟨_, hD, _⟩ :=
    (Classical.choose_spec (exists_primitiveCanonicalSliceEarlyScale_budget m 0 0)).2
      (G := G) hP hnum hzero hzero hzero hzero hQ hzero hcount hnX hG
  have hDCap : D ∈ Set.Icc 0 budget :=
    ⟨hD.1, hD.2.trans (hpieceCap (⟨0, Nat.succ_pos d⟩, ⟨0, Nat.succ_pos Cmax⟩))⟩
  exact ⟨hbase, hradius, hDCap, fun s => (hdata s).2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedFiniteScheduleGeometryBudget
    (m nStages Cmax : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {K : Type} [Fintype K] (degree Cdetect : K → ℕ)
      {G : Type} [Fintype G] {count nX : ℕ}
      {P Bstruct pnum Qstride Qσ Pmin Qw : ℝ}
      (pDetect aDetect target : K → ℝ),
      Fintype.card K ≤ nStages → (∀ k, degree k ≤ m) → (∀ k, Cdetect k ≤ Cmax) →
      0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      (∀ k, pDetect k ∈ Set.Icc 0 P) → (∀ k, aDetect k ∈ Set.Icc 0 P) →
      Qstride ∈ Set.Icc 0 P → (∀ s, target s ∈ Set.Icc 0 P) →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      Qσ ∈ Set.Icc 0 P → Pmin ∈ Set.Icc 0 P → Qw ∈ Set.Icc 0 P →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let gainLog := fun s : K =>
        slicedDetectionGainLog (degree s) (Cdetect s) count (pDetect s) (pDetect s) (aDetect s)
      let Pk := fun s : K =>
        scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) G (gainLog s + pDetect s + 4)
      let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
      let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
      let Prho := fun s : K => 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
      let Ptail := fun s : K => affineProfileToleranceEnvelope m D
        (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let lengthLogs := fun s => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
        (target s) (pDetect s + 2) (Tmod s)
      let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
      let budget := (P + C) ^ C
      P ≤ budget ∧ pRadius ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧
        (∀ s, gainLog s ∈ Set.Icc 0 budget ∧ Pk s ∈ Set.Icc 0 budget ∧
          Prho s ∈ Set.Icc 0 budget ∧ Ptail s ∈ Set.Icc 0 budget ∧
          Tmod s ∈ Set.Icc 0 budget) ∧
        Pscale ∈ Set.Icc 0 budget ∧ (∑ s, lengthLogs s) ∈ Set.Icc 0 budget ∧
        Pseed ∈ Set.Icc 0 budget ∧ allocatedWitnessScaleLog Pseed Qw ∈ Set.Icc 0 budget := by
  obtain ⟨A, _, hEarly⟩ := exists_preparedFiniteScheduleEarlyBudget m nStages Cmax
  obtain ⟨L, _, hLate⟩ := exists_preparedFiniteSchedulePowerBudget m nStages
  let X : Polynomial ℕ := Polynomial.X
  let earlyPoly := (X + Polynomial.C A) ^ A
  let latePoly := (earlyPoly + Polynomial.C L) ^ L
  obtain ⟨C, hC, hBound⟩ := exists_natPolynomial_eval_budget (earlyPoly + latePoly)
  refine ⟨C, hC, ?_⟩
  intro K _ degree Cdetect G _ count nX P Bstruct pnum Qstride Qσ Pmin Qw pDetect aDetect target
    hStages hdegree hCdetect hP hB hnum hp ha hQ htarget hcount hnX hG hQσ hPmin hQw
    pRadius D gainLog Pk Tmod E Prho Ptail Pscale lengthLogs Pseed budget
  let early := (P + A) ^ A
  let late := (early + L) ^ L
  have hEarly0 : 0 ≤ early := by dsimp only [early]; positivity
  have hLate0 : 0 ≤ late := by dsimp only [late]; positivity
  have hSum : early + late ≤ budget := by
    simpa [X, earlyPoly, latePoly, early, late, Polynomial.eval₂_pow] using hBound P hP
  have hEarlyCap : early ≤ budget := by linarith only [hSum, hLate0]
  have hLateCap : late ≤ budget := by linarith only [hSum, hEarly0]
  obtain ⟨hPEarly, hRadius, hD, hDegrees⟩ :=
    hEarly degree Cdetect (G := G) pDetect aDetect target
      hStages hdegree hCdetect hP hB hnum hp ha hQ htarget hcount hnX hG
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 early :=
    ⟨hx.1, hx.2.trans hPEarly⟩
  obtain ⟨hScale, hLengths, hSeed, hWitness⟩ :=
    hLate hStages hEarly0 hD hRadius (lift hQσ) (lift hPmin) (lift hQw) (fun s => lift (hp s))
      (fun s => (hDegrees s).2.2.2.1) (fun s => (hDegrees s).2.2.1)
      (fun s => (hDegrees s).2.1) (fun s => lift (htarget s))
      (fun s => (hDegrees s).2.2.2.2)
  have earlyLift {x : ℝ} (hx : x ∈ Set.Icc 0 early) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hEarlyCap⟩
  have lateLift {x : ℝ} (hx : x ∈ Set.Icc 0 late) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hLateCap⟩
  refine ⟨hPEarly.trans hEarlyCap, earlyLift hRadius, earlyLift hD, ?_,
    lateLift hScale, lateLift hLengths, lateLift hSeed, lateLift hWitness⟩
  intro s
  exact ⟨earlyLift (hDegrees s).1, earlyLift (hDegrees s).2.1,
    earlyLift (hDegrees s).2.2.1, earlyLift (hDegrees s).2.2.2.1,
    earlyLift (hDegrees s).2.2.2.2⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedDetectedCanonicalGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
universe uJ uQ uG uI uB
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

theorem exists_uniform_early_canonical_slice_scales (m s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)]
      {P target pnum p q a Qstride : ℝ} {nX : ℕ},
      0 < m → s ≤ m → 0 ≤ P → pnum ∈ Set.Icc 0 P →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum →
      (∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) →
      (∀ j, (n j : ℝ) ≤ pnum) →
      (∀ b : LayerSamplerAxis I n,
        (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b)) →
      target ∈ Set.Icc 0 P → p ∈ Set.Icc 0 P → q ∈ Set.Icc 0 P → a ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect (Fintype.card (LayerSamplerVariables G I n B)) p q a
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + p + 4)
      let F := p + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let δ := Real.exp (-(p + 1))
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let η := Real.exp (-E)
      let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ)
        (canonicalTransitionLip : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let budget := (P + C) ^ C
      P ≤ budget ∧ D ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧ Tmod ∈ Set.Icc 0 budget ∧
      ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
        (∀ partition, 0 < ρ partition ∧ ρ partition ≤ 1 ∧
          (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho ∧ (ρ partition : ℝ)⁻¹ ≤ Real.exp budget) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
        t⁻¹ ≤ Real.exp Ptail ∧ t⁻¹ ≤ Real.exp budget ∧
        AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B
          (fun j : Fin m => (Subtype.val :
            boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
          δ η ρ t htone ∧
        ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
          (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
          (R : Fin m → ℝ), (∀ j, 0 < R j) →
          ∀ {pRadius : ℝ}, pRadius ∈ Set.Icc 0 P → (∀ j, (R j)⁻¹ ≤ Real.exp pRadius) →
          let Pscale := pRadius + Ptail
          let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
          Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget ∧
          ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => t),
            (∀ j, (R j)⁻¹ ≤ Real.exp Pscale) ∧
            (∀ j : Fin m, ((fun _ => t) j)⁻¹ ≤ Real.exp Pscale) ∧
            Real.exp (allocatedAffineLengthLog m D Pscale Prho Pk target F Tmod) ≤ S.value ∧
            (S.value : ℝ) ≤ Real.exp budget ∧
            ∀ α : ℝ, Real.exp (-a) ≤ α →
              scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊
                (((Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
                  Real.exp (-((q + Cdetect) ^ Cdetect)) ^ (2 ^ (s + 1))) / 2) ≤ S.value := by
  obtain ⟨C, hC, hbudget⟩ := exists_primitiveCanonicalSliceEarlyScale_budget.{uG} m s Cdetect
  refine ⟨C, hC, ?_⟩
  intro G _ _ I _ n B _ _ P target pnum p q a Qstride nX hm hs hP hnum hK hI hn hblocks
    htarget hp hq ha hQstride hnX D gainLog Pk F Tmod δ E η Prho Ptail K budget
  have hKP : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P := hK.trans hnum.2
  have hGP : (Fintype.card G : ℝ) ≤ P :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hKP
  have hb := hbudget (G := G) hP hnum hp hq ha htarget hQstride (show (0 : ℝ) ∈ Set.Icc 0 P from ⟨le_rfl, hP⟩)
    hKP hnX hGP
  obtain ⟨hPb, hDb, hgainb, hkb, hrhob, htailb, hmodb, _, _⟩ := hb
  obtain ⟨_, _, ρ, hρ, t, ht, htone, htlog, hcomparison, hscales⟩ :=
    exists_primitive_early_canonical_slice_scales.{uJ,uQ} B hm hs hnum.1 hK hI hn hblocks
      htarget.1 hp.1 hq.1 ha.1 hQstride.1 Cdetect nX
  refine ⟨hPb, hDb, hgainb, hkb, hrhob, htailb, hmodb, ρ, ?_, t, ht, htone,
    htlog, htlog.trans (Real.exp_le_exp.mpr htailb.2), hcomparison, ?_⟩
  · intro partition
    exact ⟨(hρ partition).1, (hρ partition).2.1, (hρ partition).2.2,
      (hρ partition).2.2.trans (Real.exp_le_exp.mpr hrhob.2)⟩
  · intro J _ U basis R hR pRadius hRadius hRi Pscale scaleLog
    have hlate := hbudget (G := G) hP hnum hp hq ha htarget hQstride hRadius hKP hnX hGP
    obtain ⟨_, _, _, _, _, _, _, hscalePb, hscaleb⟩ := hlate
    obtain ⟨S, hRiP, htP, hlength, hupper, hkernel⟩ := hscales U basis R hR hRadius.1 hRi
    exact ⟨hscalePb, hscaleb, S, hRiP, htP, hlength,
      hupper.trans (Real.exp_le_exp.mpr hscaleb.2), hkernel⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ uG uI uB
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

theorem exists_detected_uniform_early_canonical_slice_scales (m s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)]
      {P pnum pSlice u Qstride : ℝ} {nX : ℕ},
      0 < m → s ≤ m → 0 ≤ P → pnum ∈ Set.Icc 0 P →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum →
      (∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) →
      (∀ j, (n j : ℝ) ≤ pnum) →
      (∀ b : LayerSamplerAxis I n,
        (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b)) →
      pSlice ∈ Set.Icc 0 P → u ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      let pModel := allocatedEarlyModelLog P pSlice (Fintype.card (LayerSamplerVariables G I n B))
      let pDetect := allocatedModelTestLog u pModel
      let aDetect := 2 * u + 4 * pModel + 7
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
      let target := gainLog + 32
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
      let F := pDetect + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let δ := Real.exp (-(pDetect + 1))
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let η := Real.exp (-E)
      let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ)
        (canonicalTransitionLip : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let budget := (P + C) ^ C
      P ≤ budget ∧ pModel ∈ Set.Icc 0 budget ∧ pDetect ∈ Set.Icc 0 budget ∧
      aDetect ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧ Tmod ∈ Set.Icc 0 budget ∧
      ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
        (∀ partition, 0 < ρ partition ∧ ρ partition ≤ 1 ∧
          (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho ∧ (ρ partition : ℝ)⁻¹ ≤ Real.exp budget) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
        t⁻¹ ≤ Real.exp Ptail ∧ t⁻¹ ≤ Real.exp budget ∧
        AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B
          (fun j : Fin m => (Subtype.val :
            boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
          δ η ρ t htone ∧
        ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
          (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
          (R : Fin m → ℝ), (∀ j, 0 < R j) →
          ∀ {pRadius : ℝ}, pRadius ∈ Set.Icc 0 P → (∀ j, (R j)⁻¹ ≤ Real.exp pRadius) →
          let Pscale := pRadius + Ptail
          let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
          Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget ∧
          ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => t),
            (∀ j, (R j)⁻¹ ≤ Real.exp Pscale) ∧
            (∀ j : Fin m, ((fun _ => t) j)⁻¹ ≤ Real.exp Pscale) ∧
            Real.exp (allocatedAffineLengthLog m D Pscale Prho Pk target F Tmod) ≤ S.value ∧
            (S.value : ℝ) ≤ Real.exp budget ∧
            ∀ α : ℝ, Real.exp (-aDetect) ≤ α →
              scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (pDetect + 1)⌉₊
                (((Real.exp (-((5 * pDetect + 20) * Fintype.card (LayerSamplerVariables G I n B) + pDetect + 2)) * (α / 2)) *
                  Real.exp (-((pDetect + Cdetect) ^ Cdetect)) ^ (2 ^ (s + 1))) / 2) ≤ S.value := by
  obtain ⟨Ci, _, hinput⟩ := exists_canonicalDetectedScaleInput_budget s Cdetect
  obtain ⟨Cs, _, hscales⟩ := exists_uniform_early_canonical_slice_scales.{uJ,uQ,uG,uI,uB} m s Cdetect
  let X : Polynomial ℕ := Polynomial.X
  let inputPoly := (X + Polynomial.C Ci) ^ Ci
  let scalePoly := (inputPoly + Polynomial.C Cs) ^ Cs
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (inputPoly + scalePoly)
  refine ⟨C, hC, ?_⟩
  intro G _ _ I _ n B _ _ P pnum pSlice u Qstride nX hm hs hP hnum hK hI hn hblocks
    hpSlice hu hQstride hnX pModel pDetect aDetect D gainLog target Pk F Tmod δ E η Prho Ptail K budget
  let Q := (P + Ci) ^ Ci
  let scaleBudget := (Q + Cs) ^ Cs
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; positivity
  have hscale0 : 0 ≤ scaleBudget := by dsimp only [scaleBudget]; positivity
  have hsum : Q + scaleBudget ≤ budget := by
    simpa [X, inputPoly, scalePoly, Q, scaleBudget, Polynomial.eval₂_pow] using hbound P hP
  have hQbudget : Q ≤ budget := by linarith only [hsum, hscale0]
  have hscaleBudget : scaleBudget ≤ budget := by linarith only [hsum, hQ0]
  have hKP : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P := hK.trans hnum.2
  obtain ⟨hPQ, hmodelQ, hdetectQ, haQ, hgainQ, htQ⟩ := hinput hP hpSlice hu hKP
  have hlift {x : ℝ} (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 Q := ⟨hx.1, hx.2.trans hPQ⟩
  have hinputLift {x : ℝ} (hx : x ∈ Set.Icc 0 Q) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hQbudget⟩
  have hscaleLift {x : ℝ} (hx : x ∈ Set.Icc 0 scaleBudget) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hscaleBudget⟩
  obtain ⟨_, hDb, hgainb, hkb, hrhob, htailb, hmodb, ρ, hρ,
      t, ht, htone, htlog, htbudget, hcomparison, hsamplers⟩ :=
    hscales (G := G) B hm hs hQ0 (hlift hnum) hK hI hn hblocks
      htQ hdetectQ hdetectQ haQ (hlift hQstride) (hnX.trans hPQ)
  refine ⟨hPQ.trans hQbudget, hinputLift hmodelQ, hinputLift hdetectQ, hinputLift haQ,
    hinputLift htQ, hscaleLift hDb, hscaleLift hgainb, hscaleLift hkb,
    hscaleLift hrhob, hscaleLift htailb, hscaleLift hmodb, ρ, ?_, t, ht, htone,
    htlog, htbudget.trans (Real.exp_le_exp.mpr hscaleBudget), hcomparison, ?_⟩
  · intro partition
    exact ⟨(hρ partition).1, (hρ partition).2.1, (hρ partition).2.2.1,
      (hρ partition).2.2.2.trans (Real.exp_le_exp.mpr hscaleBudget)⟩
  · intro J _ U basis R hR pRadius hRadius hRi Pscale scaleLog
    obtain ⟨hPscale, hscaleLog, S, hRiP, htP, hlength, hupper, hkernel⟩ :=
      hsamplers U basis R hR (hlift hRadius) hRi
    exact ⟨hscaleLift hPscale, hscaleLift hscaleLog, S, hRiP, htP, hlength,
      hupper.trans (Real.exp_le_exp.mpr hscaleBudget), hkernel⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_allocatedCanonicalSlice_early_radius (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧
    ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
      {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
      {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
      [∀ j, Nonempty (rowSets j)] {p g : ℝ},
      0 ≤ p → 0 ≤ g → Fintype.card α ≤ m + 1 →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
      (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
      ∃ (pRadius : ℝ) (R : Fin m → ℝ),
        pRadius ∈ Set.Icc 0 ((p + g + A) ^ A) ∧
        (∀ j, 0 < R j ∧ R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
        let T := allocatedIdealCoverSupport (G := G) B rowSets
        let r := allocatedProductIdealSiteRadius (G := G) B rowSets
        1 ≤ r ∧ (∀ j, 0 ≤ T j) ∧
        (∀ j, partitionedIdealRadius α m + 1 ≤ T j) ∧
        (∀ j, (Fintype.card (BoundedCoefficientExponent
          (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
          ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j) ∧
        (∀ j, (rowSets j).card * T j ≤ (r : ℝ)) ∧
        ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) → (∀ j, C j ≤ Real.exp g) →
          (∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4) ∧
          (∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) ∧
          (∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
            (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4) := by
  obtain ⟨A, hA, hbound⟩ := exists_allocatedCommonProductRadiusLog_bound m
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ α _ rowSets _ p g hp hg hdim hvars hI hn
  let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m p g
  obtain ⟨hlog, hpos, hone, hinv, _⟩ := allocatedCommonProductRadius_bounds m hp hg
  refine ⟨allocatedCommonProductRadiusLog m p g, R, ⟨hlog, hbound hp hg⟩,
    fun _ => ⟨hpos, hone, hinv.le⟩, ?_⟩
  dsimp only
  have hgeo := allocatedCanonicalSlice_source_geometry B rowSets hp hg hdim hvars hI hn
    (fun _ => 0) (fun _ => le_refl 0) (fun _ => Real.exp_nonneg g)
    (fun _ => hpos.le) (fun _ => le_refl (allocatedCommonProductRadius m p g))
  refine ⟨hgeo.1, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2.1, hgeo.2.2.2.2.1, ?_⟩
  intro C hC hCg
  have hgeometry := allocatedCanonicalSlice_source_geometry B rowSets hp hg hdim hvars hI hn
    C hC hCg (fun _ => hpos.le) (fun _ => le_refl (allocatedCommonProductRadius m p g))
  refine ⟨?_, hgeometry.2.2.2.2.2.1, hgeometry.2.2.2.2.2.2⟩
  intro j
  have hT : 1 ≤ allocatedIdealCoverSupport (G := G) B rowSets j := by
    linarith [hgeometry.2.2.1 j, partitionedIdealRadius_nonneg α m]
  calc
    _ = C j * (((Fintype.card (I j) : ℝ) + 1) * (1 * R j)) := by ring
    _ ≤ C j * (((Fintype.card (I j) : ℝ) + 1) *
        (allocatedIdealCoverSupport (G := G) B rowSets j * R j)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hpos.le) (by positivity)) (hC j)
    _ ≤ _ := hgeometry.2.2.2.2.2.1 j

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

theorem preparedCommonCanonicalKernel_capacity (m s : ℕ) (hs : s ≤ m) :
    (s + 1) * ((s + 1) + 2) ≤ Fintype.card (PreparedCommonKernel m) :=
  preparedCommonKernel_card m ⟨s, Nat.lt_succ_of_le hs⟩

def preparedCommonCanonicalSelection (m s : ℕ) (hs : s ≤ m) :
    Fin (s + 1) ↪ PreparedCommonKernel m where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt (by
    have hcap := preparedCommonCanonicalKernel_capacity m s hs
    have hsmall : s + 1 ≤ (s + 1) * ((s + 1) + 2) := by nlinarith
    simpa only [PreparedCommonKernel, Fintype.card_fin] using hsmall.trans hcap)⟩
  inj' := by intro i j h; exact Fin.ext (congrArg (fun z : PreparedCommonKernel m => z.val) h)

@[simp] theorem preparedCommonCanonicalSelection_val (m s : ℕ) (hs : s ≤ m) (i : Fin (s + 1)) :
    (preparedCommonCanonicalSelection m s hs i).val = i.val := rfl

theorem exists_prepared_detected_canonical_slice_scales (m s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {X J₀ : Type} (L : RankPreparationFamily X J₀ m) {M : ℕ},
      (∀ j, Fintype.card (L j).Coord ≤ M) →
      let pnum : ℝ := preparedCommonSamplerDimension m M
      ∀ {P pSlice u Qstride : ℝ} {nX : ℕ},
      0 < m → ∀ hs : s ≤ m, 0 ≤ P → pnum ≤ P →
      pSlice ∈ Set.Icc 0 P → u ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      let G := PreparedCommonKernel m
      let I := PreparedSamplerContinuous L
      let n := preparedSamplerTransverse L
      let B := PreparedCommonSamplerBlock L
      let selection := preparedCommonCanonicalSelection m s hs
      let pModel := allocatedEarlyModelLog P pSlice (Fintype.card (LayerSamplerVariables G I n B))
      let pDetect := allocatedModelTestLog u pModel
      let aDetect := 2 * u + 4 * pModel + 7
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
      let target := gainLog + 32
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
      let F := pDetect + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let δ := Real.exp (-(pDetect + 1))
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let η := Real.exp (-E)
      let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ)
        (canonicalTransitionLip : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let budget := (P + C) ^ C
      ((s + 1) * ((s + 1) + 2) ≤ Fintype.card G) ∧
      (∀ i, (selection i).val = i.val) ∧
      P ≤ budget ∧ pModel ∈ Set.Icc 0 budget ∧ pDetect ∈ Set.Icc 0 budget ∧
      aDetect ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧ Tmod ∈ Set.Icc 0 budget ∧
      ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
        (∀ partition, 0 < ρ partition ∧ ρ partition ≤ 1 ∧
          (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho ∧ (ρ partition : ℝ)⁻¹ ≤ Real.exp budget) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
        t⁻¹ ≤ Real.exp Ptail ∧ t⁻¹ ≤ Real.exp budget ∧
        AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B
          (fun j : Fin m => (Subtype.val :
            boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
          δ η ρ t htone ∧
        ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
          (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
          (R : Fin m → ℝ), (∀ j, 0 < R j) →
          ∀ {pRadius : ℝ}, pRadius ∈ Set.Icc 0 P → (∀ j, (R j)⁻¹ ≤ Real.exp pRadius) →
          let Pscale := pRadius + Ptail
          let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
          Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget ∧
          ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => t),
            (∀ j, (R j)⁻¹ ≤ Real.exp Pscale) ∧
            (∀ j : Fin m, ((fun _ => t) j)⁻¹ ≤ Real.exp Pscale) ∧
            Real.exp (allocatedAffineLengthLog m D Pscale Prho Pk target F Tmod) ≤ S.value ∧
            (S.value : ℝ) ≤ Real.exp budget ∧
            ∀ α : ℝ, Real.exp (-aDetect) ≤ α →
              scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (pDetect + 1)⌉₊
                (((Real.exp (-((5 * pDetect + 20) * Fintype.card (LayerSamplerVariables G I n B) + pDetect + 2)) * (α / 2)) *
                  Real.exp (-((pDetect + Cdetect) ^ Cdetect)) ^ (2 ^ (s + 1))) / 2) ≤ S.value := by
  obtain ⟨C, hC, hscales⟩ := exists_detected_uniform_early_canonical_slice_scales.{uJ,uQ,0,0,0} m s Cdetect
  refine ⟨C, hC, ?_⟩
  intro X J₀ L M hM pnum P pSlice u Qstride nX hm hs hP hnum
    hpSlice hu hQstride hnX G I n B selection
  obtain ⟨hvars, hI, hn⟩ := preparedCommonSampler_dimensions L hM
  have hblocks : ∀ b : LayerSamplerAxis I n,
      (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b) := by
    intro b
    have hjets := preparedCommonBlockCount_jets m b.1 ⟨s, Nat.lt_succ_of_le hs⟩
    have heq : (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card =
        Fintype.card (BoundedBooleanJet (Fin (s + 1)) (b.1.val + 1)) := by
      exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (boundedBooleanJetRowsEquiv _ _))
    rw [heq]
    simpa only [B, PreparedCommonSamplerBlock, Fintype.card_fin] using hjets
  have hactual := hscales (G := G) (I := I) (n := n) B hm hs hP
    ⟨Nat.cast_nonneg _, hnum⟩ (Nat.cast_le.mpr hvars)
    (fun j => Nat.cast_le.mpr (hI j)) (fun j => Nat.cast_le.mpr (hn j)) hblocks
    hpSlice hu hQstride hnX
  intro pModel pDetect aDetect D gainLog target Pk F Tmod δ E η Prho Ptail K budget
  exact ⟨preparedCommonCanonicalKernel_capacity m s hs, fun _ => rfl, hactual⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uJ uQ
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

private theorem chart_budget_le_exp {a v r p : ℝ}
    (ha : 1 ≤ a) (hv : 0 ≤ v) (hr : 0 < r) (hinv : r⁻¹ ≤ Real.exp p)
    (hbudget : a * (v * r) ≤ 1 / 4) : v ≤ Real.exp p := by
  have hmul : v * r ≤ a * (v * r) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (mul_nonneg hv hr.le)
  have hunit : v * r ≤ 1 := hmul.trans (hbudget.trans (by norm_num))
  exact ((le_div_iff₀ hr).mpr hunit).trans (by simpa only [one_div] using hinv)

private theorem coefficient_count_add_one_le_support {K : Type*} [Fintype K]
    (s h : ℕ) {T : ℝ}
    (hsource : (Fintype.card (BoundedCoefficientExponent K h) : ℝ) *
      ((2 : ℝ) ^ Fintype.card (Fin (s + 1)) *
        ((Fintype.card (Fin (s + 1)) : ℝ) + 1) ^ h) ≤ T) :
    (Fintype.card (BoundedCoefficientExponent K h) : ℝ) + 1 ≤ T := by
  have hc : (1 : ℝ) ≤ Fintype.card (BoundedCoefficientExponent K h) := by
    have hpos : 0 < Fintype.card (BoundedCoefficientExponent K h) :=
      Fintype.card_pos_iff.mpr ⟨⟨0, by simp⟩⟩
    exact_mod_cast hpos
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ Fintype.card (Fin (s + 1)) := by
    rw [Fintype.card_fin, pow_succ]
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    linarith
  have hone : (1 : ℝ) ≤ (((Fintype.card (Fin (s + 1)) : ℝ) + 1) ^ h) :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hfactor : (2 : ℝ) ≤ (2 : ℝ) ^ Fintype.card (Fin (s + 1)) *
      (((Fintype.card (Fin (s + 1)) : ℝ) + 1) ^ h) := by
    simpa only [mul_one] using mul_le_mul htwo hone (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card (Fin (s + 1)))
  have hmult := mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg
    (Fintype.card (BoundedCoefficientExponent K h)))
  linarith

theorem exists_prepared_detected_canonical_geometry (m s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {X J₀ : Type} (L : RankPreparationFamily X J₀ m) {M : ℕ},
      (∀ j, Fintype.card (L j).Coord ≤ M) →
      let pnum : ℝ := preparedCommonSamplerDimension m M
      ∀ {P pSlice u Qstride : ℝ} {nX : ℕ},
      0 < m → ∀ hs : s ≤ m, 0 ≤ P → pnum ≤ P →
      pSlice ∈ Set.Icc 0 P → u ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      let G := PreparedCommonKernel m
      let I := PreparedSamplerContinuous L
      let n := preparedSamplerTransverse L
      let B := PreparedCommonSamplerBlock L
      let selection := preparedCommonCanonicalSelection m s hs
      let A := Classical.choose (exists_allocatedCanonicalSlice_early_radius.{0,0,0,0} m)
      let Pearly := P + (2 * P + A) ^ A + 2
      let rowSets := fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)
      let T := allocatedIdealCoverSupport (G := G) B rowSets
      let siteRadius := allocatedProductIdealSiteRadius (G := G) B rowSets
      let pModel := allocatedEarlyModelLog Pearly pSlice (Fintype.card (LayerSamplerVariables G I n B))
      let pDetect := allocatedModelTestLog u pModel
      let aDetect := 2 * u + 4 * pModel + 7
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
      let target := gainLog + 32
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
      let F := pDetect + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let δ := Real.exp (-(pDetect + 1))
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let η := Real.exp (-E)
      let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ)
        (canonicalTransitionLip : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let budget := (P + C) ^ C
      ∃ (pRadius : ℝ) (R : Fin m → ℝ),
      pRadius ∈ Set.Icc 0 Pearly ∧ pRadius ≤ budget ∧
      (∀ j, 0 < R j ∧ R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      1 ≤ siteRadius ∧ (∀ j, 0 ≤ T j) ∧
      (∀ j, partitionedIdealRadius (Fin (s + 1)) m + 1 ≤ T j) ∧
      (∀ j, (Fintype.card (BoundedCoefficientExponent
        (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
          ((2 : ℝ) ^ Fintype.card (Fin (s + 1)) *
            ((Fintype.card (Fin (s + 1)) : ℝ) + 1) ^ (j.val + 1)) ≤ T j) ∧
      (∀ j, (rowSets j).card * T j ≤ (siteRadius : ℝ)) ∧
      (∀ j, T j ≤ Real.exp pRadius) ∧ 2 * (siteRadius : ℝ) ≤ Real.exp pRadius ∧
      (∀ j, T j ≤ Real.exp budget) ∧ 2 * (siteRadius : ℝ) ≤ Real.exp budget ∧
      (∀ Cchart : Fin m → ℝ, (∀ j, 0 ≤ Cchart j) → (∀ j, Cchart j ≤ Real.exp P) →
        (∀ j, Cchart j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4) ∧
        (∀ j, Cchart j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4) ∧
        (∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin (s + 1))) *
          (Cchart j * (((Fintype.card (I j) : ℝ) + 1) *
            (2 * (siteRadius : ℝ) * R j)))) ≤ 1 / 4)) ∧
      AllocatedComparisonDimensions (G := G) B (Fin (s + 1)) (fun j => (rowSets j : Type)) D ∧
      ((s + 1) * ((s + 1) + 2) ≤ Fintype.card G) ∧
      (∀ i, (selection i).val = i.val) ∧
      P ≤ Pearly ∧ Pearly ≤ budget ∧ pModel ∈ Set.Icc 0 budget ∧ pDetect ∈ Set.Icc 0 budget ∧
      aDetect ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧ Tmod ∈ Set.Icc 0 budget ∧
      ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
        (∀ partition, 0 < ρ partition ∧ ρ partition ≤ 1 ∧
          (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho ∧ (ρ partition : ℝ)⁻¹ ≤ Real.exp budget) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
        t⁻¹ ≤ Real.exp Ptail ∧ t⁻¹ ≤ Real.exp budget ∧
        AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B
          (fun j : Fin m => (Subtype.val :
            boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
          δ η ρ t htone ∧
        ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
          (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ),
          let Pscale := pRadius + Ptail
          let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
          Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget ∧
          ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => t),
            (∀ j, (R j)⁻¹ ≤ Real.exp Pscale) ∧
            (∀ j : Fin m, ((fun _ => t) j)⁻¹ ≤ Real.exp Pscale) ∧
            (∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
              (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp Pscale) ∧
            Real.exp (allocatedAffineLengthLog m D Pscale Prho Pk target F Tmod) ≤ S.value ∧
            (S.value : ℝ) ≤ Real.exp budget ∧
            ∀ α : ℝ, Real.exp (-aDetect) ≤ α →
              scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (pDetect + 1)⌉₊
                (((Real.exp (-((5 * pDetect + 20) * Fintype.card (LayerSamplerVariables G I n B) + pDetect + 2)) * (α / 2)) *
                  Real.exp (-((pDetect + Cdetect) ^ Cdetect)) ^ (2 ^ (s + 1))) / 2) ≤ S.value := by
  let A := Classical.choose (exists_allocatedCanonicalSlice_early_radius.{0,0,0,0} m)
  obtain ⟨Cscale, hCscale, hscales⟩ := exists_prepared_detected_canonical_slice_scales.{uJ,uQ} m s Cdetect
  obtain ⟨C, hC, hcompose⟩ := exists_preparedCanonicalGeometry_budget A Cscale
  refine ⟨C, hC, ?_⟩
  intro X J₀ L M hM pnum P pSlice u Qstride nX hm hs hP hnum hpSlice hu hQstride hnX
    G I n B selection A' Pearly rowSets T siteRadius pModel pDetect aDetect D gainLog target Pk F Tmod
    δ E η Prho Ptail K budget
  have hcompose' := hcompose hP
  change 0 ≤ Pearly ∧ P ≤ Pearly ∧ (P + P + A') ^ A' ≤ Pearly ∧
    (Pearly + Cscale) ^ Cscale ≤ budget at hcompose'
  obtain ⟨hPearly, hPEarly, hRadiusEarly, hScaleBudget⟩ := hcompose'
  obtain ⟨hvars, hI, hn⟩ := preparedCommonSampler_dimensions L hM
  have hdim : Fintype.card (Fin (s + 1)) ≤ m + 1 := by simpa using Nat.succ_le_succ hs
  have hdimensions : AllocatedComparisonDimensions (G := G) B (Fin (s + 1))
      (fun j => (rowSets j : Type)) D :=
    allocatedComparisonDimensions_of_primitive (G := G) B
      (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1)))) hdim
      (fun _ => Subtype.val_injective) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hvars) (fun j => Nat.cast_le.mpr (hI j)) (fun j => Nat.cast_le.mpr (hn j))
  let : ∀ j : Fin m, Nonempty (rowSets j) := fun j =>
    ⟨⟨∅, (mem_boundedBooleanJetRows (j.val + 1) ∅).mpr (by simp)⟩⟩
  obtain ⟨pRadius, R, hpRadius, hR, hrone, hT0, hTideal, hTsource, hTradius, hsmall⟩ :=
    (Classical.choose_spec (exists_allocatedCanonicalSlice_early_radius.{0,0,0,0} m)).2
      (G := G) B rowSets hP hP hdim
      ((Nat.cast_le.mpr hvars).trans hnum)
      (fun j => (Nat.cast_le.mpr (hI j)).trans hnum)
      (fun j => (Nat.cast_le.mpr (hn j)).trans hnum)
  have hpRadiusEarly : pRadius ∈ Set.Icc 0 Pearly := ⟨hpRadius.1, hpRadius.2.trans hRadiusEarly⟩
  have hactual := hscales L hM (P := Pearly) hm hs hPearly (hnum.trans hPEarly)
    ⟨hpSlice.1, hpSlice.2.trans hPEarly⟩ ⟨hu.1, hu.2.trans hPEarly⟩
    ⟨hQstride.1, hQstride.2.trans hPEarly⟩ (hnX.trans hPEarly)
  obtain ⟨hcapacity, hselection, hPbudget, hpModel, hpDetect, haDetect, htarget, hD,
    hgain, hPk, hPrho, hPtail, hTmod, ρ, hρ, t, ht, htone, htinv, htbudget, hcomparison, hsampler⟩ := hactual
  have hPearlyBudget : Pearly ≤ budget := hPbudget.trans hScaleBudget
  have hRadBudget : pRadius ≤ budget := hpRadiusEarly.2.trans hPearlyBudget
  have hexp : Real.exp ((Pearly + Cscale) ^ Cscale) ≤ Real.exp budget :=
    Real.exp_le_exp.mpr hScaleBudget
  have hOne := hsmall (fun _ => 1) (fun _ => by norm_num) (fun _ => Real.one_le_exp hP)
  have hTbound (j) : T j ≤ Real.exp pRadius := by
    have ha : 1 ≤ (Fintype.card (I j) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    apply chart_budget_le_exp ha (hT0 j) (hR j).1
      (hR j).2.2
    simpa only [one_mul] using hOne.2.1 j
  have hrbound : 2 * (siteRadius : ℝ) ≤ Real.exp pRadius := by
    let j : Fin m := ⟨0, hm⟩
    have ha : 1 ≤ (Fintype.card (I j) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hb : 1 ≤ ((rowSets j).card : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hc : (1 : ℝ) ≤ Fintype.card (Finset (Fin (s + 1))) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Finset (Fin (s + 1)))))
    have hfactor : 1 ≤ (((rowSets j).card : ℝ) + 1) *
        ((Fintype.card (Finset (Fin (s + 1))) : ℝ) * ((Fintype.card (I j) : ℝ) + 1)) :=
      one_le_mul_of_one_le_of_one_le hb (one_le_mul_of_one_le_of_one_le hc ha)
    apply chart_budget_le_exp hfactor (mul_nonneg (by norm_num) siteRadius.coe_nonneg) (hR j).1
      (hR j).2.2
    simpa only [mul_assoc, one_mul] using hOne.2.2 j
  refine ⟨pRadius, R, hpRadiusEarly, hRadBudget, hR, hrone, hT0, hTideal, hTsource,
    hTradius, hTbound, hrbound,
    fun j => (hTbound j).trans (Real.exp_le_exp.mpr hRadBudget),
    hrbound.trans (Real.exp_le_exp.mpr hRadBudget), hsmall, hdimensions, hcapacity, hselection, hPEarly, hPearlyBudget,
    ⟨hpModel.1, hpModel.2.trans hScaleBudget⟩,
    ⟨hpDetect.1, hpDetect.2.trans hScaleBudget⟩,
    ⟨haDetect.1, haDetect.2.trans hScaleBudget⟩,
    ⟨htarget.1, htarget.2.trans hScaleBudget⟩,
    ⟨hD.1, hD.2.trans hScaleBudget⟩,
    ⟨hgain.1, hgain.2.trans hScaleBudget⟩,
    ⟨hPk.1, hPk.2.trans hScaleBudget⟩,
    ⟨hPrho.1, hPrho.2.trans hScaleBudget⟩,
    ⟨hPtail.1, hPtail.2.trans hScaleBudget⟩,
    ⟨hTmod.1, hTmod.2.trans hScaleBudget⟩, ρ,
    fun partition => ⟨(hρ partition).1, (hρ partition).2.1, (hρ partition).2.2.1,
      (hρ partition).2.2.2.trans hexp⟩,
    t, ht, htone, htinv, htbudget.trans hexp, hcomparison, ?_⟩
  intro J _ U basis Pscale scaleLog
  obtain ⟨hPscale, hScaleLog, S, hRinv, htinv', hlength, hS, hcutoff⟩ :=
    hsampler U basis R (fun j => (hR j).1) hpRadiusEarly (fun j => (hR j).2.2)
  exact ⟨⟨hPscale.1, hPscale.2.trans hScaleBudget⟩,
    ⟨hScaleLog.1, hScaleLog.2.trans hScaleBudget⟩, S, hRinv, htinv',
    fun j => ((coefficient_count_add_one_le_support s (j.val + 1) (hTsource j)).trans
      (hTbound j)).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hPtail.1)),
    hlength, hS.trans hexp, hcutoff⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedSameScaleBadProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem exists_preparedModularCanonicalDetectorAllocationBudget (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {P : ℝ} {M nX : ℕ},
      0 ≤ P → (M : ℝ) ≤ P → (nX : ℝ) ≤ P →
      let Jalloc := modularInitialBlockCount m (nX + m * M)
      let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M Jalloc
      let budget := (P + A) ^ A
      P ≤ budget ∧ (Jalloc : ℝ) ∈ Set.Icc 0 budget ∧ pnum ∈ Set.Icc 0 budget ∧
        pnum + Jalloc + nX + M + 1 ≤ budget := by
  let c := 2 ^ m * (2 ^ (2 * m) * m.factorial + 1) + 1
  let blocks := ∑ j : Fin m, preparedCommonBlockCount m j
  let X : Polynomial ℕ := Polynomial.X
  let allocation : Polynomial ℕ := Polynomial.C c * (Polynomial.C (m + 1) * X + 11)
  let base : Polynomial ℕ := Polynomial.C ((m + 1) * (m + 3)) +
    X * Polynomial.C m * Polynomial.C blocks + X + Polynomial.C m + 2
  let dimension := base + (Polynomial.C (m + 2) + X * Polynomial.C m * Polynomial.C m) * allocation
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget (dimension + allocation + 3 * X + 1)
  refine ⟨A, hA, ?_⟩
  intro P M nX hP hM hnX Jalloc pnum budget
  let allocBound : ℝ := c * (((m : ℝ) + 1) * P + 11)
  let baseBound : ℝ := ((m : ℝ) + 1) * (m + 3) + P * m * blocks + P + m + 2
  let dimBound : ℝ := baseBound + ((m : ℝ) + 2 + P * m * m) * allocBound
  have halloc0 : 0 ≤ allocBound := by dsimp only [allocBound]; positivity
  have hbase0 : 0 ≤ baseBound := by dsimp only [baseBound]; positivity
  have hdim0 : 0 ≤ dimBound := by dsimp only [dimBound]; positivity
  have halloc : (Jalloc : ℝ) ≤ allocBound := by
    have hlinear := Nat.cast_le (α := ℝ).mpr (modularInitialBlockCount_linear_bound m (nX + m * M))
    change (Jalloc : ℝ) ≤ (c * (nX + m * M + 11) : ℕ) at hlinear
    push_cast at hlinear
    apply hlinear.trans
    dsimp only [allocBound]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
    have hmM := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg m)
    nlinarith
  have hbase : (preparedCommonSamplerDimension m M : ℝ) ≤ baseBound := by
    simp only [preparedCommonSamplerDimension, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    dsimp only [baseBound, blocks]
    gcongr
  have hdim : pnum ≤ dimBound := by
    dsimp only [pnum]
    rw [enlargedPreparedCommonSamplerDimension_polynomial]
    push_cast
    dsimp only [dimBound]
    apply add_le_add hbase
    exact mul_le_mul (by gcongr) halloc (Nat.cast_nonneg _) (by positivity)
  have hsum : dimBound + allocBound + 3 * P + 1 ≤ budget := by
    simpa [dimension, allocation, base, X, dimBound, allocBound, baseBound,
      Nat.cast_add, Nat.cast_mul] using hbound P hP
  have hallocNonneg : (0 : ℝ) ≤ Jalloc := Nat.cast_nonneg _
  have hnumNonneg : 0 ≤ pnum := Nat.cast_nonneg _
  refine ⟨?_, ⟨hallocNonneg, ?_⟩, ⟨hnumNonneg, ?_⟩, ?_⟩
  all_goals linarith

theorem exists_shiftedPower_triple_composition_budget (A C B : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {P : ℝ}, 0 ≤ P →
      (((P + A) ^ A + C) ^ C + B) ^ B ≤ (P + D) ^ D := by
  let poly : Polynomial ℕ :=
    (((Polynomial.X + Polynomial.C A) ^ A + Polynomial.C C) ^ C + Polynomial.C B) ^ B
  obtain ⟨D, hD, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨D, hD, ?_⟩
  intro P hP
  simpa [poly, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem exists_preparedBadProductSourceBudget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B P0 E V : ℝ} {M nX : ℕ},
      0 ≤ B → (M : ℝ) ≤ B → (nX : ℝ) ≤ B →
      P0 ∈ Set.Icc 0 B → E ∈ Set.Icc 0 B → V ∈ Set.Icc 0 B →
      let Jalloc := modularInitialBlockCount m (nX + m * M)
      let pnum := enlargedPreparedCommonSamplerDimension m M Jalloc
      let ncoeff := (m + 1) * (pnum + 1) ^ m
      let P := (B + C) ^ C
      B ≤ P ∧ P0 ≤ P ∧ (ncoeff : ℝ) + pnum ≤ P ∧
        allocatedWitnessScaleLog P0 (2 * P0 + 2 * V + 5 * E + 24) ≤ P ∧
        V + 3 * E + 16 ≤ P ∧ ((pnum + 1) * nX : ℕ) ≤ P := by
  obtain ⟨A, _, halloc⟩ := exists_preparedModularCanonicalDetectorAllocationBudget m
  let X : Polynomial ℕ := Polynomial.X
  let dim : Polynomial ℕ := (X + Polynomial.C A) ^ A
  let coeff : Polynomial ℕ := Polynomial.C (m + 1) * (dim + 1) ^ m
  let scale : Polynomial ℕ := (1 + X ^ 2) * (5 * X + 49) + X ^ 2 * (9 * X + 24)
  let total := X + coeff + dim + scale + (4 * X + 16) + (dim + 1) * X
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget total
  refine ⟨C, hC, ?_⟩
  intro B P0 E V M nX hB hM hnX hP0 hE hV Jalloc pnum ncoeff P
  have hP0lo := hP0.1
  have hP0hi := hP0.2
  have hElo := hE.1
  have hEhi := hE.2
  have hVlo := hV.1
  have hVhi := hV.2
  let dimBound : ℝ := (B + A) ^ A
  let coeffBound : ℝ := (m + 1 : ℕ) * (dimBound + 1) ^ m
  let scaleBound : ℝ := (1 + B ^ 2) * (5 * B + 49) + B ^ 2 * (9 * B + 24)
  have hdim0 : 0 ≤ dimBound := by dsimp only [dimBound]; positivity
  have hcoeff0 : 0 ≤ coeffBound := by dsimp only [coeffBound]; positivity
  have hscale0 : 0 ≤ scaleBound := by dsimp only [scaleBound]; positivity
  have hframe0 : 0 ≤ (dimBound + 1) * B := by positivity
  obtain ⟨_, _, hnum, _⟩ := halloc hB hM hnX
  have hnumBound : (pnum : ℝ) ≤ dimBound := hnum.2
  have hcoeff : (ncoeff : ℝ) ≤ coeffBound := by
    dsimp only [ncoeff, coeffBound]
    push_cast
    gcongr
  have hframe : (((pnum + 1) * nX : ℕ) : ℝ) ≤ (dimBound + 1) * B := by
    push_cast
    gcongr
  have hscale : allocatedWitnessScaleLog P0 (2 * P0 + 2 * V + 5 * E + 24) ≤ scaleBound := by
    unfold allocatedWitnessScaleLog allocatedScaleLog
    dsimp only [scaleBound]
    gcongr; linarith
  have htotal : B + coeffBound + dimBound + scaleBound + (4 * B + 16) +
      (dimBound + 1) * B ≤ P := by
    simpa [total, X, coeff, dim, scale, coeffBound, dimBound, scaleBound, P,
      Nat.cast_add, Polynomial.eval₂_pow] using hbound B hB
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_preparedBadProductFinalBudget (m : ℕ) :
    ∃ C1 C2 : ℕ, 2 ≤ C1 ∧ 2 ≤ C2 ∧ ∀ {B P0 E V : ℝ} {M nX : ℕ},
      1 ≤ B → (M : ℝ) ≤ B → (nX : ℝ) ≤ B →
      P0 ∈ Set.Icc 0 B → E ∈ Set.Icc 0 B → V ∈ Set.Icc 0 B →
      let Jalloc := modularInitialBlockCount m (nX + m * M)
      let pnum := enlargedPreparedCommonSamplerDimension m M Jalloc
      let ncoeff := (m + 1) * (pnum + 1) ^ m
      let P := (B + C1) ^ C1
      let Ps := (B + C2) ^ C2
      let Qf := allocatedFourierLogBudget m P
      1 ≤ P ∧ 1 ≤ Ps ∧ B ≤ P ∧ P0 ≤ P ∧
        (ncoeff : ℝ) + pnum ≤ P ∧
        allocatedWitnessScaleLog P0 (2 * P0 + 2 * V + 5 * E + 24) ≤ P ∧
        V + 3 * E + 16 ≤ P ∧ ((pnum + 1) * nX : ℕ) ≤ Ps ∧
        P ≤ Ps ∧ 2 * P + 2 * V + 5 * E + 24 ≤ Ps ∧
        (4 * Qf + 2) ^ 4 ≤ Ps ∧ 4 * Qf * (4 * Qf + 2) ^ 4 + Qf ≤ Ps := by
  obtain ⟨C1, hC1, hsource⟩ := exists_preparedBadProductSourceBudget m
  obtain ⟨C2, hC2, hspatial⟩ := exists_preparedBadProductSpatialBudget m C1
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro B P0 E V M nX hB hM hnX hP0 hE hV Jalloc pnum ncoeff P Ps Qf
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨hBP, hP0P, hprimitive, hscale, haccuracy, hframe⟩ := hsource hB0 hM hnX hP0 hE hV
  obtain ⟨hPPS, hwidth, _, hfreq, hmass⟩ := hspatial B hB0
  refine ⟨hB.trans hBP, hB.trans (hBP.trans hPPS), hBP, hP0P, hprimitive, hscale,
    haccuracy, hframe.trans hPPS, hPPS, ?_, hfreq, hmass⟩
  have hEhi := hE.2
  have hVhi := hV.2
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem allocatedWitnessScaleLog_mono {P P' Q Q' : ℝ}
    (hP : 0 ≤ P) (hPP' : P ≤ P') (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') :
    allocatedWitnessScaleLog P Q ≤ allocatedWitnessScaleLog P' Q' := by
  unfold allocatedWitnessScaleLog allocatedScaleLog
  gcongr

theorem allocatedWitnessScaleLog_le_prepared_envelope {B P0 Qw E V : ℝ}
    (hB : 0 ≤ B) (hP0 : P0 ∈ Set.Icc 0 B) (hQw : Qw ∈ Set.Icc 0 B)
    (hE : 0 ≤ E) (hV : 0 ≤ V) :
    allocatedWitnessScaleLog P0 Qw ≤
      allocatedWitnessScaleLog B (2 * B + 2 * V + 5 * E + 24) := by
  apply allocatedWitnessScaleLog_mono hP0.1 hP0.2 hQw.1
  exact hQw.2.trans (by linarith)

theorem exists_preparedSameScaleBadProductBudget (m : ℕ) :
    ∃ C1 C2 : ℕ, 2 ≤ C1 ∧ 2 ≤ C2 ∧ ∀ {B P0 Qw E V : ℝ} {M nX : ℕ},
      1 ≤ B → (M : ℝ) ≤ B → (nX : ℝ) ≤ B →
      P0 ∈ Set.Icc 0 B → Qw ∈ Set.Icc 0 B → E ∈ Set.Icc 0 B → V ∈ Set.Icc 0 B →
      let Jalloc := modularInitialBlockCount m (nX + m * M)
      let pnum := enlargedPreparedCommonSamplerDimension m M Jalloc
      let ncoeff := (m + 1) * (pnum + 1) ^ m
      let P := (B + C1) ^ C1
      let Ps := (B + C2) ^ C2
      let Qf := allocatedFourierLogBudget m P
      1 ≤ P ∧ 1 ≤ Ps ∧ B ≤ P ∧ P0 ≤ P ∧ Qw ≤ P ∧
        (ncoeff : ℝ) + pnum ≤ P ∧ allocatedWitnessScaleLog P0 Qw ≤ P ∧
        V + 3 * E + 16 ≤ P ∧ ((pnum + 1) * nX : ℕ) ≤ Ps ∧
        P ≤ Ps ∧ 2 * P + 2 * V + 5 * E + 24 ≤ Ps ∧
        (4 * Qf + 2) ^ 4 ≤ Ps ∧ 4 * Qf * (4 * Qf + 2) ^ 4 + Qf ≤ Ps := by
  obtain ⟨C1, C2, hC1, hC2, hbudget⟩ := exists_preparedBadProductFinalBudget m
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro B P0 Qw E V M nX hB hM hnX hP0 hQw hE hV Jalloc pnum ncoeff P Ps Qf
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨hP1, hPs1, hBP, _, hprimitive, hscale, haccuracy, hframe, hPPS, hwidth, hfreq, hmass⟩ :=
    hbudget hB hM hnX (show B ∈ Set.Icc 0 B from ⟨hB0, le_rfl⟩) hE hV
  have hscale' : allocatedWitnessScaleLog P0 Qw ≤ P :=
    (allocatedWitnessScaleLog_le_prepared_envelope hB0 hP0 hQw hE.1 hV.1).trans hscale
  exact ⟨hP1, hPs1, hBP, hP0.2.trans hBP, hQw.2.trans hBP, hprimitive, hscale',
    haccuracy, hframe, hPPS, hwidth, hfreq, hmass⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedDetectedCanonicalNativeSourceScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
universe uJ uQ uG uI uB
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

theorem exists_detected_uniform_early_canonical_native_source_scales (m s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)]
      {P pnum pSlice u Qstride Eextra : ℝ} {nX : ℕ},
      0 < m → s ≤ m → 0 ≤ P → 0 ≤ Eextra → pnum ∈ Set.Icc 0 P →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum →
      (∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) →
      (∀ j, (n j : ℝ) ≤ pnum) →
      (∀ b : LayerSamplerAxis I n,
        (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b)) →
      pSlice ∈ Set.Icc 0 P → u ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      let pModel := allocatedEarlyModelLog P pSlice (Fintype.card (LayerSamplerVariables G I n B))
      let pDetect := allocatedModelTestLog u pModel
      let aDetect := 2 * u + 4 * pModel + 7
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
      let target := gainLog + 32 + Eextra
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
      let F := pDetect + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let δ := Real.exp (-(pDetect + 1))
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let η := Real.exp (-E)
      let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ)
        (canonicalTransitionLip : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let budget := (P + Eextra + C) ^ C
      P ≤ budget ∧ pModel ∈ Set.Icc 0 budget ∧ pDetect ∈ Set.Icc 0 budget ∧
      aDetect ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧ Tmod ∈ Set.Icc 0 budget ∧
      ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
        (∀ partition, 0 < ρ partition ∧ ρ partition ≤ 1 ∧
          (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho ∧ (ρ partition : ℝ)⁻¹ ≤ Real.exp budget) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
        t⁻¹ ≤ Real.exp Ptail ∧ t⁻¹ ≤ Real.exp budget ∧
        AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B
          (fun j : Fin m => (Subtype.val :
            boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
          δ η ρ t htone ∧
        ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
          (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
          (R : Fin m → ℝ), (∀ j, 0 < R j) →
          ∀ {pRadius : ℝ}, pRadius ∈ Set.Icc 0 P → (∀ j, (R j)⁻¹ ≤ Real.exp pRadius) →
          let Pscale := pRadius + Ptail
          let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
          Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget ∧
          ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => t),
            (∀ j, (R j)⁻¹ ≤ Real.exp Pscale) ∧
            (∀ j : Fin m, ((fun _ => t) j)⁻¹ ≤ Real.exp Pscale) ∧
            Real.exp (allocatedAffineLengthLog m D Pscale Prho Pk target F Tmod) ≤ S.value ∧
            (S.value : ℝ) ≤ Real.exp budget ∧
            ∀ α : ℝ, Real.exp (-aDetect) ≤ α →
              scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (pDetect + 1)⌉₊
                (((Real.exp (-((5 * pDetect + 20) * Fintype.card (LayerSamplerVariables G I n B) + pDetect + 2)) * (α / 2)) *
                  Real.exp (-((pDetect + Cdetect) ^ Cdetect)) ^ (2 ^ (s + 1))) / 2) ≤ S.value := by
  obtain ⟨Ci, _, hinput⟩ := exists_canonicalDetectedScaleInput_budget s Cdetect
  obtain ⟨Cs, _, hscales⟩ := exists_uniform_early_canonical_slice_scales.{uJ,uQ,uG,uI,uB} m s Cdetect
  let X : Polynomial ℕ := Polynomial.X
  let inputPoly := (X + Polynomial.C Ci) ^ Ci + X
  let scalePoly := (inputPoly + Polynomial.C Cs) ^ Cs
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (inputPoly + scalePoly)
  refine ⟨C, hC, ?_⟩
  intro G _ _ I _ n B _ _ P pnum pSlice u Qstride Eextra nX hm hs hP hExtra hnum hK hI hn hblocks
    hpSlice hu hQstride hnX pModel pDetect aDetect D gainLog target Pk F Tmod δ E η Prho Ptail K budget
  let Qold := (P + Ci) ^ Ci
  let Q := Qold + Eextra
  let scaleBudget := (Q + Cs) ^ Cs
  let outerInput := (P + Eextra + Ci) ^ Ci + (P + Eextra)
  have hQold0 : 0 ≤ Qold := by dsimp only [Qold]; positivity
  have hQ0 : 0 ≤ Q := add_nonneg hQold0 hExtra
  have hscale0 : 0 ≤ scaleBudget := by dsimp only [scaleBudget]; positivity
  have houter0 : 0 ≤ outerInput := by dsimp only [outerInput]; positivity
  have hQouter : Q ≤ outerInput := by
    apply add_le_add
    · exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · linarith
  have hsum : Q + scaleBudget ≤ budget := by
    calc
      Q + scaleBudget ≤ outerInput + (outerInput + Cs) ^ Cs :=
        add_le_add hQouter (pow_le_pow_left₀ (add_nonneg hQ0 (Nat.cast_nonneg Cs))
          (add_le_add hQouter (le_refl (Cs : ℝ))) Cs)
      _ ≤ budget := by
        simpa [X, inputPoly, scalePoly, outerInput, Polynomial.eval₂_pow] using
          hbound (P + Eextra) (add_nonneg hP hExtra)
  have hQbudget : Q ≤ budget := by linarith only [hsum, hscale0]
  have hscaleBudget : scaleBudget ≤ budget := by linarith only [hsum, hQ0]
  have hKP : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P := hK.trans hnum.2
  obtain ⟨hPQold, hmodelOld, hdetectOld, haOld, hgainOld, htOld⟩ := hinput hP hpSlice hu hKP
  have hOldQ : Qold ≤ Q := le_add_of_nonneg_right hExtra
  have hPQ : P ≤ Q := hPQold.trans hOldQ
  have hextend {x : ℝ} (hx : x ∈ Set.Icc 0 Qold) : x ∈ Set.Icc 0 Q :=
    ⟨hx.1, hx.2.trans hOldQ⟩
  have hmodelQ := hextend hmodelOld
  have hdetectQ := hextend hdetectOld
  have haQ := hextend haOld
  have htQ : target ∈ Set.Icc 0 Q :=
    ⟨add_nonneg htOld.1 hExtra, add_le_add htOld.2 (le_refl Eextra)⟩
  have hlift {x : ℝ} (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 Q := ⟨hx.1, hx.2.trans hPQ⟩
  have hinputLift {x : ℝ} (hx : x ∈ Set.Icc 0 Q) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hQbudget⟩
  have hscaleLift {x : ℝ} (hx : x ∈ Set.Icc 0 scaleBudget) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hscaleBudget⟩
  obtain ⟨_, hDb, hgainb, hkb, hrhob, htailb, hmodb, ρ, hρ,
      t, ht, htone, htlog, htbudget, hcomparison, hsamplers⟩ :=
    hscales (G := G) B hm hs hQ0 (hlift hnum) hK hI hn hblocks
      htQ hdetectQ hdetectQ haQ (hlift hQstride) (hnX.trans hPQ)
  refine ⟨hPQ.trans hQbudget, hinputLift hmodelQ, hinputLift hdetectQ, hinputLift haQ,
    hinputLift htQ, hscaleLift hDb, hscaleLift hgainb, hscaleLift hkb,
    hscaleLift hrhob, hscaleLift htailb, hscaleLift hmodb, ρ, ?_, t, ht, htone,
    htlog, htbudget.trans (Real.exp_le_exp.mpr hscaleBudget), hcomparison, ?_⟩
  · intro partition
    exact ⟨(hρ partition).1, (hρ partition).2.1, (hρ partition).2.2.1,
      (hρ partition).2.2.2.trans (Real.exp_le_exp.mpr hscaleBudget)⟩
  · intro J _ U basis R hR pRadius hRadius hRi Pscale scaleLog
    obtain ⟨hPscale, hscaleLog, S, hRiP, htP, hlength, hupper, hkernel⟩ :=
      hsamplers U basis R hR (hlift hRadius) hRi
    exact ⟨hscaleLift hPscale, hscaleLift hscaleLog, S, hRiP, htP, hlength,
      hupper.trans (Real.exp_le_exp.mpr hscaleBudget), hkernel⟩

theorem exists_prepared_detected_canonical_native_source_scales (m s Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {X J₀ : Type} (L : RankPreparationFamily X J₀ m) {M : ℕ},
      (∀ j, Fintype.card (L j).Coord ≤ M) →
      let pnum : ℝ := preparedCommonSamplerDimension m M
      ∀ {P pSlice u Qstride Eextra : ℝ} {nX : ℕ},
      0 < m → ∀ hs : s ≤ m, 0 ≤ P → 0 ≤ Eextra → pnum ≤ P →
      pSlice ∈ Set.Icc 0 P → u ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P → (nX : ℝ) ≤ P →
      let G := PreparedCommonKernel m
      let I := PreparedSamplerContinuous L
      let n := preparedSamplerTransverse L
      let B := PreparedCommonSamplerBlock L
      let selection := preparedCommonCanonicalSelection m s hs
      let pModel := allocatedEarlyModelLog P pSlice (Fintype.card (LayerSamplerVariables G I n B))
      let pDetect := allocatedModelTestLog u pModel
      let aDetect := 2 * u + 4 * pModel + 7
      let D := allocatedComparisonDimension m pnum
      let gainLog := slicedDetectionGainLog s Cdetect (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
      let target := gainLog + 32 + Eextra
      let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
      let F := pDetect + 2
      let Tmod := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let δ := Real.exp (-(pDetect + 1))
      let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let η := Real.exp (-E)
      let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ)
        (canonicalTransitionLip : ℝ) E F + 2
      let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E F
      let K := Classical.choose (exists_allocatedAffineScaleLog_bound m)
      let budget := (P + Eextra + C) ^ C
      ((s + 1) * ((s + 1) + 2) ≤ Fintype.card G) ∧
      (∀ i, (selection i).val = i.val) ∧
      P ≤ budget ∧ pModel ∈ Set.Icc 0 budget ∧ pDetect ∈ Set.Icc 0 budget ∧
      aDetect ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
      Prho ∈ Set.Icc 0 budget ∧ Ptail ∈ Set.Icc 0 budget ∧ Tmod ∈ Set.Icc 0 budget ∧
      ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
        (∀ partition, 0 < ρ partition ∧ ρ partition ≤ 1 ∧
          (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho ∧ (ρ partition : ℝ)⁻¹ ≤ Real.exp budget) ∧
      ∃ t : ℝ, 0 < t ∧ ∃ htone : t ≤ 1,
        t⁻¹ ≤ Real.exp Ptail ∧ t⁻¹ ≤ Real.exp budget ∧
        AllocatedAffineCoveredComparison.{uJ,uQ,_,_,_,_,_} (G := G) B
          (fun j : Fin m => (Subtype.val :
            boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
          δ η ρ t htone ∧
        ∀ {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
          (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
          (R : Fin m → ℝ), (∀ j, 0 < R j) →
          ∀ {pRadius : ℝ}, pRadius ∈ Set.Icc 0 P → (∀ j, (R j)⁻¹ ≤ Real.exp pRadius) →
          let Pscale := pRadius + Ptail
          let scaleLog := (D + Pscale + Prho + Pk + target + F + Tmod + K) ^ K
          Pscale ∈ Set.Icc 0 budget ∧ scaleLog ∈ Set.Icc 0 budget ∧
          ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => t),
            (∀ j, (R j)⁻¹ ≤ Real.exp Pscale) ∧
            (∀ j : Fin m, ((fun _ => t) j)⁻¹ ≤ Real.exp Pscale) ∧
            Real.exp (allocatedAffineLengthLog m D Pscale Prho Pk target F Tmod) ≤ S.value ∧
            (S.value : ℝ) ≤ Real.exp budget ∧
            ∀ α : ℝ, Real.exp (-aDetect) ≤ α →
              scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (pDetect + 1)⌉₊
                (((Real.exp (-((5 * pDetect + 20) * Fintype.card (LayerSamplerVariables G I n B) + pDetect + 2)) * (α / 2)) *
                  Real.exp (-((pDetect + Cdetect) ^ Cdetect)) ^ (2 ^ (s + 1))) / 2) ≤ S.value := by
  obtain ⟨C, hC, hscales⟩ := exists_detected_uniform_early_canonical_native_source_scales.{uJ,uQ,0,0,0} m s Cdetect
  refine ⟨C, hC, ?_⟩
  intro X J₀ L M hM pnum P pSlice u Qstride Eextra nX hm hs hP hExtra hnum
    hpSlice hu hQstride hnX G I n B selection
  obtain ⟨hvars, hI, hn⟩ := preparedCommonSampler_dimensions L hM
  have hblocks : ∀ b : LayerSamplerAxis I n,
      (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b) := by
    intro b
    have hjets := preparedCommonBlockCount_jets m b.1 ⟨s, Nat.lt_succ_of_le hs⟩
    have heq : (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card =
        Fintype.card (BoundedBooleanJet (Fin (s + 1)) (b.1.val + 1)) := by
      exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (boundedBooleanJetRowsEquiv _ _))
    rw [heq]
    simpa only [B, PreparedCommonSamplerBlock, Fintype.card_fin] using hjets
  have hactual := hscales (G := G) (I := I) (n := n) B hm hs hP hExtra
    ⟨Nat.cast_nonneg _, hnum⟩ (Nat.cast_le.mpr hvars)
    (fun j => Nat.cast_le.mpr (hI j)) (fun j => Nat.cast_le.mpr (hn j)) hblocks
    hpSlice hu hQstride hnX
  intro pModel pDetect aDetect D gainLog target Pk F Tmod δ E η Prho Ptail K budget
  exact ⟨preparedCommonCanonicalKernel_capacity m s hs, fun _ => rfl, hactual⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialDenseSliceCenter
noncomputable section
namespace OAI

section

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
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}

variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (q : ActualFixedSpatialSlicedForecastNumerics s)

structure ActualFixedSpatialDenseSliceInput where
  keep : G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n) → Prop
  [keepDecidable : DecidablePred keep]
  keep_iff : ∀ k, keep k ↔ q.Hchild ≤
    Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k
  step : ℕ
  step_pos : 0 < step
  box : ResidueBoxSlice
    (fun k : {k // keep k} => Sum.elim (fun _ : G => S.value)
      (allocatedPrincipalSides B U b S) k.val) step
  fixed : {k // ¬keep k} → ℤ
  fixed_inside : ∀ k, 0 ≤ fixed k ∧ fixed k <
    ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k.val : ℕ) : ℤ)
  commonTuple : G → IntegerScalarCubeBox Empty S.value
  cost : ℝ
  dense : ∀ k, Real.exp (-cost) *
    ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k.val : ℕ) : ℝ) ≤ box.length k
  kernel_nonempty : Nonempty G
  cutoff_le : q.Hchild ≤ S.value
  late_floor : 2 ≤ Real.exp (-cost) * (S.value : ℝ)
  density_le : q.δ ≤ Real.exp (-cost)
  active_width : δslice ≤ Real.exp (-cost) / 2
  kernel_log : cost + 1 ≤ q.v
  prescribed_log : cost + 1 ≤ s.Ppres
  stride_cap : 2 * Real.exp cost ≤ q.Ptail

attribute [instance] ActualFixedSpatialDenseSliceInput.keepDecidable

namespace ActualFixedSpatialDenseSliceInput
variable {s q} (input : ActualFixedSpatialDenseSliceInput s q)

theorem side_pos (k : G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n)) :
    0 < Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k := by
  cases k with
  | inl g => exact S.positive
  | inr j => exact allocatedPrincipalSides_pos B U b S j

omit [DecidableEq X] in
theorem length_pos (k : {k // input.keep k}) : 0 < input.box.length k := by
  have hp : (0 : ℝ) < ((Sum.elim (fun _ : G => S.value)
      (allocatedPrincipalSides B U b S) k.val : ℕ) : ℝ) := Nat.cast_pos.mpr (side_pos (S := S) k.val)
  exact Nat.cast_pos.mp ((mul_pos (Real.exp_pos _) hp).trans_le (input.dense k))

omit [DecidableEq X] in
theorem kernel_kept (g : G) : input.keep (Sum.inl g) :=
  (input.keep_iff _).mpr input.cutoff_le

omit [DecidableEq X] in
theorem active_kept (a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a})
    (p : B a.val × Fin (layerSamplerDegree I n a.val)) : input.keep (Sum.inr ⟨a.val,p⟩) := by
  apply (input.keep_iff _).mpr
  change q.Hchild ≤ allocatedPrincipalSides B U b S ⟨a.val,p⟩
  rw [allocatedPrincipalSides_not_short B U b S a p]
  exact input.cutoff_le

noncomputable def principalLower
    (a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a})
    (p : B a.val × Fin (layerSamplerDegree I n a.val)) : ℝ :=
  (input.box.fiberParameterStart input.fixed (Sum.inr ⟨a.val,p⟩) : ℝ) /
    allocatedPrincipalSides B U b S ⟨a.val,p⟩

noncomputable def principalWidth
    (a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a})
    (p : B a.val × Fin (layerSamplerDegree I n a.val)) : ℝ :=
  (ResidueBoxSlice.fiberParameterStride (keep := input.keep) (q := input.step)
    (Sum.inr ⟨a.val,p⟩) : ℝ) *
    (input.box.fiberParameterLength (Sum.inr ⟨a.val,p⟩) - 1 : ℕ) /
      allocatedPrincipalSides B U b S ⟨a.val,p⟩

omit [DecidableEq X] in
theorem kernel_geometry (g : G) :
    2 ≤ input.box.length ⟨Sum.inl g,input.kernel_kept g⟩ ∧
    0 ≤ (input.box.start ⟨Sum.inl g,input.kernel_kept g⟩ : ℝ) / S.value ∧
    Real.exp (-input.cost) / 2 ≤
      (input.step : ℝ) * (input.box.length ⟨Sum.inl g,input.kernel_kept g⟩ - 1 : ℕ) / S.value ∧
    (input.box.start ⟨Sum.inl g,input.kernel_kept g⟩ : ℝ) / S.value +
      (input.step : ℝ) * (input.box.length ⟨Sum.inl g,input.kernel_kept g⟩ - 1 : ℕ) / S.value < 1 ∧
    (input.step : ℝ) * (input.box.length ⟨Sum.inl g,input.kernel_kept g⟩ - 1 : ℕ) / S.value ≤ 1 ∧
    (input.step : ℝ) ≤ 2 * Real.exp input.cost :=
  input.box.denseCoordinate_geometry ⟨Sum.inl g,input.kernel_kept g⟩ input.step_pos
    S.positive (input.dense _) input.late_floor

omit [DecidableEq X] in
theorem principal_geometry
    (a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a})
    (p : B a.val × Fin (layerSamplerDegree I n a.val)) :
    0 ≤ input.principalLower a p ∧
      Real.exp (-input.cost) / 2 ≤ input.principalWidth a p ∧
      |input.principalLower a p| + |input.principalWidth a p| ≤ 1 := by
  have heq := allocatedPrincipalSides_not_short B U b S a p
  have hf : 2 ≤ Real.exp (-input.cost) *
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) (Sum.inr ⟨a.val,p⟩) : ℕ) : ℝ) := by
    simpa only [Sum.elim_inr, heq] using input.late_floor
  have hg := input.box.fiberParameter_dense_geometry input.fixed
    (Sum.inr ⟨a.val,p⟩) (input.active_kept a p) input.step_pos
    (side_pos (S := S) _) (input.dense ⟨Sum.inr ⟨a.val,p⟩,input.active_kept a p⟩) hf
  exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.2⟩

omit [DecidableEq X] in
theorem step_le : (input.step : ℝ) ≤ 2 * Real.exp input.cost := by
  obtain ⟨g⟩ := input.kernel_nonempty
  exact (input.kernel_geometry g).2.2.2.2.2

omit [DecidableEq X] in
theorem kernel_exp_width : Real.exp (-q.v) ≤ Real.exp (-input.cost) / 2 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    Real.exp (-q.v) ≤ Real.exp (-input.cost - 1) := Real.exp_le_exp.mpr (by linarith [input.kernel_log])
    _ = Real.exp (-input.cost) / Real.exp 1 := Real.exp_sub _ _
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) htwo

end ActualFixedSpatialDenseSliceInput

namespace ActualFixedSpatialForecastPath

variable {s q} {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δbase s.P s.Pbad PpresBase)

noncomputable def toDenseSliceMember (input : ActualFixedSpatialDenseSliceInput s q) :
    ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s q := by
  classical
  let origin : ∀ p : path.primes, LayerSamplerLongVariables
      (allocatedShortAxis (I := I) U b S.value) G B → ZMod (p.val ^ path.exponent p.val) :=
    fun p v => ((Sum.elim
      (fun g => (input.box.start ⟨Sum.inl g,input.kernel_kept g⟩ : ℤ))
      (fun a => input.box.fiberParameterStart input.fixed (Sum.inr ⟨a.1.val,a.2⟩)) v : ℤ) :
        ZMod (p.val ^ path.exponent p.val))
  have hpres : ((∏ p : path.primes, p.val ^ padicValNat p.val input.step : ℕ) : ℝ) ≤
      Real.exp s.Ppres :=
    (arbitraryStep_prescribed_product_exp_le path.primes path.prime input.step_pos input.step_le).trans
      (Real.exp_le_exp.mpr input.prescribed_log)
  let newpath := path.reparameterize δslice s.Ppres input.commonTuple
    (fun p => padicValNat p input.step) origin hpres
    input.principalLower input.principalWidth
    (fun a p => input.active_width.trans (input.principal_geometry a p).2.1)
    (fun a p => (input.principal_geometry a p).1)
    (fun a p => (input.principal_geometry a p).2.2)
  let slice := newpath.withResidueBoxSlice input.box input.length_pos input.fixed input.fixed_inside
    input.kernel_kept input.active_kept input.step_pos (fun g => (input.kernel_geometry g).1)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨slice, ?_, ?_, ?_⟩
  · intro a
    have hdense (k : {k // input.keep k}) : q.δ *
        ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k.val : ℕ) : ℝ) ≤ input.box.length k :=
      (mul_le_mul_of_nonneg_right input.density_le (Nat.cast_nonneg _)).trans (input.dense k)
    have hregular := input.box.fiberParameter_regular_of_threshold hdense input.step_pos
      (fun k hk => (input.keep_iff k).mpr hk)
      (fun p : B ⟨(selected a).1,Sum.inr (selected a).2⟩ × Fin ((selected a).1.val + 1) =>
        Sum.inr (⟨⟨(selected a).1,Sum.inr (selected a).2⟩,p⟩ : PrincipalTupleIndex B (layerSamplerDegree I n)))
    rcases hregular with ⟨⟨i,v⟩,hsmall⟩ | ⟨hd,hs⟩
    · exact Or.inl ⟨i,v,hsmall⟩
    · exact Or.inr ⟨fun i v => hd (i,v), fun i v => hs (i,v)⟩
  · intro a i v
    exact (Nat.cast_le.mpr (ResidueBoxSlice.fiberParameterStride_le (keep := input.keep)
      (q := input.step) (Sum.inr ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩))).trans
        (input.step_le.trans input.stride_cap)
  · intro g
    exact input.kernel_exp_width.trans (input.kernel_geometry g).2.2.1

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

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
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}

variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (q : ActualFixedSpatialSlicedForecastNumerics s)

namespace ActualFixedSpatialForecastPath

variable {s q} {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δbase s.P s.Pbad PpresBase)

omit [Fintype Tsp] in

@[simp] theorem toDenseSliceMember_center (input : ActualFixedSpatialDenseSliceInput s q) :
    (path.toDenseSliceMember input).slice.path.center = path.center := rfl

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualFixedSpatialSlicedNumericalGridCap
noncomputable section
namespace OAI

section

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
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}
variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (qnum : ActualFixedSpatialSlicedForecastNumerics s)

namespace ActualFixedSpatialSlicedAdmissiblePath

variable (member : ActualFixedSpatialSlicedAdmissiblePath
  (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
  (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qnum)

omit [Fintype Tsp] in

theorem inactive_grid_mass_le (z : A → ℤ) :
    (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ)) *
      member.slice.principalLaw.fiberMean
        (forecastInactiveFixedOutput B U b S selected
          (allocatedOriginalSampleInactiveCoefficients B selected member.slice.path.sample)
          member.slice.path.commonTuple)
        (fun a _ => z a) (fun _ => 1) ≤ qnum.Ctail ^ Fintype.card A := by
  exact member.slice.inactive_grid_mass_le s qnum.δ qnum.Hchild qnum.hδ member.regular
    qnum.Ptail qnum.Ctail qnum.hPtail qnum.hprimitive member.stride qnum.hCtail qnum.htailactual z

end ActualFixedSpatialSlicedAdmissiblePath

namespace ActualFixedSpatialForecastPath

variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δbase s.P s.Pbad PpresBase)

omit [Fintype Tsp] in

theorem denseSlice_inactive_grid_mass_le (input : ActualFixedSpatialDenseSliceInput s qnum)
    (z : A → ℤ) :
    let slice := (path.toDenseSliceMember input).slice
    (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ)) *
      slice.principalLaw.fiberMean
        (forecastInactiveFixedOutput B U b S selected
          (allocatedOriginalSampleInactiveCoefficients B selected slice.path.sample)
          slice.path.commonTuple)
        (fun a _ => z a) (fun _ => 1) ≤ qnum.Ctail ^ Fintype.card A := by
  exact (path.toDenseSliceMember input).inactive_grid_mass_le s qnum z

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

