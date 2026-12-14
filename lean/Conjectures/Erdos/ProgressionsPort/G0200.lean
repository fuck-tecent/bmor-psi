import Conjectures.Erdos.ProgressionsPort.G0198
import Conjectures.Erdos.ProgressionsPort.G0199

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteNestedSourcePowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteNestedSource_power_budget
    (m cutoff A Cdirect outerDepth innerDepth inputPower : ℕ)
    (constants : ℕ → ℕ) (hA : 2 ≤ A) (hcutoff : cutoff ≤ m)
    (hworkDepth : cutoff ≤ innerDepth) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (G : Type) [Fintype G] (M count nX : ℕ)
      {Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint : ℝ},
      2 ≤ Bstruct → pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (M : ℝ) ≤ Bstruct → (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct →
      (Fintype.card G : ℝ) ≤ Bstruct →
      Vlog ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Qσ ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Pmin ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      requestedCoarse ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      endpoint ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
      let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
      let Pdetect := preparedFiniteForwardDetectorPolynomial cutoff
      let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
      let kModel : K := preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff
      let sourceU := fun k : K => preparedFiniteForwardPairedSourcePrecision A Cdirect constants
        (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k) gainLog stageLog
      let modelLog := fun k : K => preparedFiniteForwardWork A constants
        (preparedFiniteNestedForwardAllDegreeStage k).val
        (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k)
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
      let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
      let detectionGain := fun k : K => slicedDetectionGainLog (degree k) (Cdetect k) count
        (pDetect k) (pDetect k) (aDetect k)
      let Pk := fun k : K => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
        (detectionGain k + pDetect k + 4)
      let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
      let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
      let Eprofile := fun k : K => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
      let Prho := fun k : K => 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (Eprofile k) (pDetect k + 2) + 2
      let Ptail := fun k : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (Eprofile k) (pDetect k + 2)
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let Tmod := fun k : K => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
      let lengthLogs := fun k : K => allocatedAffineLengthLog m D Pscale (Prho k) (Pk k)
        (target k) (pDetect k + 2) (Tmod k)
      let Pseed := allocatedScaleLog (Pscale + ∑ k, lengthLogs k + Pmin + 1)
      let Qw := 2 * Bstruct + 2 * Vlog + 5 * (gainLog + 8) + 24
      let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
        (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
      let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
      let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
        (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
      let Econditional := preparedFiniteNestedSourceProjectionPrecision
        (outerDepth := outerDepth) (innerDepth := innerDepth) (cutoff := cutoff)
        m G count nX A Cdirect constants Bstruct pnum Qstride gainLog stageLog Plate endpoint
      let baseB0 := preparedUniformDegreeProductiveCertificateBudget
        M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
      let Pwidth := 4 * (Plate + 8) ^ 2
      let Bcert := preparedForecastGoodCertificateBudget baseB0 Bstruct Pwidth gainLog Vlog
      let Pgood := preparedForecastGoodAnalyticBudget (preparedCenteredShortForecastSpatialExponent m)
        baseB0 Bstruct Pwidth gainLog Vlog
      let anchorRequired := preparedFiniteScheduleAnchorGoodRequired
        m (Pmaster kModel) Plate Econditional Bcert Pgood Pwidth
      let conditionalRequired := preparedConditionalExcessRequired m Plate Econditional
      let detectorRequired := fun k : K => (preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants m (degree k)) (degree k + 1) (Pmaster k) Plate).required
      let Rreq := preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff Bstruct
        anchorRequired conditionalRequired detectorRequired
      let bound := (Bstruct + 2) ^ C
      pRadius ∈ Set.Icc 0 bound ∧ Pscale ∈ Set.Icc 0 bound ∧ Pseed ∈ Set.Icc 0 bound ∧
      Plate ∈ Set.Icc 0 bound ∧ Econditional ∈ Set.Icc 0 bound ∧ endpoint ≤ Econditional ∧
      baseB0 ∈ Set.Icc 0 bound ∧ Pwidth ∈ Set.Icc 0 bound ∧ Bcert ∈ Set.Icc 0 bound ∧
      Pgood ∈ Set.Icc 0 bound ∧ anchorRequired ≤ bound ∧ conditionalRequired ≤ bound ∧
      (∀ k, detectorRequired k ≤ bound) ∧ Rreq ≤ bound := by
  let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
  obtain ⟨Cgeom, hCgeom, hgeom⟩ := exists_preparedFiniteNestedSourceLate_power_budget
    m cutoff A Cdirect outerDepth innerDepth inputPower constants hA hcutoff
  let projectionInput := max Cgeom inputPower
  obtain ⟨Cproj, Cconditional, _, _, hprojection⟩ := exists_preparedFiniteNestedSourceProjection_budget
    m cutoff A Cdirect outerDepth innerDepth projectionInput constants hA hcutoff
  let primitivePoly : Polynomial ℕ := 8 * Polynomial.X + 3 * (Polynomial.X + 2) ^ inputPower + 64
  obtain ⟨Cprimitive, _, hprimitive⟩ := exists_natPolynomial_fixed_power_budget primitivePoly
  let anchorInput := max Cgeom (max Cproj Cprimitive)
  obtain ⟨Canchor, hCanchor, hanchor⟩ := exists_preparedFiniteNestedAnchorScalars_power_budget m anchorInput
  let componentPower := max Canchor (max Cconditional Cgeom)
  obtain ⟨Creq, _, hrequired⟩ := exists_preparedFiniteNestedSourceRequired_power_budget
    A constants innerDepth outerDepth componentPower (Fintype.card K) hA
  let C := max Creq (max Canchor (max Cgeom Cproj))
  refine ⟨C, hCanchor.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro G _ M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint
    hB hnum hstride hg hs hM hcount hnX hG hV hQσ hPmin hcoarse hend
    K' degree Pdetect Cdetect kModel sourceU modelLog pRadius D pDetect aDetect detectionGain Pk
    Pphysical target Eprofile Prho Ptail Pscale Tmod lengthLogs Pseed Qw Pmaster coarseTarget Plate
    Econditional baseB0 Pwidth Bcert Pgood anchorRequired conditionalRequired detectorRequired Rreq bound
  have hB0 : 0 ≤ Bstruct := (by norm_num : (0 : ℝ) ≤ 2).trans hB
  have hbase : 1 ≤ Bstruct + 2 := by linarith only [hB]
  have raise {a b : ℕ} (h : a ≤ b) : (Bstruct + 2) ^ a ≤ (Bstruct + 2) ^ b :=
    pow_le_pow_right₀ hbase h
  have lift {a b : ℕ} {x : ℝ} (h : a ≤ b) (hx : x ∈ Set.Icc 0 ((Bstruct + 2) ^ a)) :
      x ∈ Set.Icc 0 ((Bstruct + 2) ^ b) := ⟨hx.1, hx.2.trans (raise h)⟩
  have hgeometry := hgeom G count nX hB0 hnum hstride hg hs hcount hnX hG hV hQσ hPmin hcoarse
  obtain ⟨hSeed, _hWitness, hSchedule⟩ := hgeometry
  change Pseed ∈ Set.Icc 0 ((Bstruct + 2) ^ Cgeom) at hSeed
  obtain ⟨hRadius, _hD, hScale, _hCoarse, hPlate, hSlots⟩ := hSchedule
  have hMaster (k : K') : Pmaster k ∈ Set.Icc 0 ((Bstruct + 2) ^ Cgeom) :=
    (hSlots k).2.2.2.2.2.2.2.1
  have hDetector (k : K') : detectorRequired k ≤ (Bstruct + 2) ^ Cgeom :=
    (hSlots k).2.2.2.2.2.2.2.2.required.2
  have hMasterLate (k : K') : Pmaster k ≤ Plate := by
    apply (le_max_left _ _).trans
    exact Finset.single_le_sum
      (f := fun k => preparedUniformDegreeDirectLate (Pmaster k) Pscale (Pphysical k)
        coarseTarget (allocatedWitnessScaleLog Pseed Qw))
      (fun k _ => (hMaster k).1.trans (le_max_left _ _)) (Finset.mem_univ k)
  obtain ⟨hProjection, hEndpoint, hConditional⟩ := hprojection G count nX hB hnum hstride hg hs
    hcount hnX hG (lift (le_max_right _ _) hend) (lift (le_max_left _ _) hPlate)
  have hPrimitiveBound : 8 * Bstruct + 3 * (Bstruct + 2) ^ inputPower + 64 ≤
      (Bstruct + 2) ^ Cprimitive := by
    simpa [primitivePoly, Polynomial.eval₂_pow] using hprimitive Bstruct hB0
  have hInput0 : 0 ≤ (Bstruct + 2) ^ inputPower := by positivity
  have hBprimitive : Bstruct ≤ (Bstruct + 2) ^ Cprimitive := by
    linarith only [hPrimitiveBound, hB0, hInput0]
  have hVprimitive : Vlog ∈ Set.Icc 0 ((Bstruct + 2) ^ Cprimitive) := by
    exact ⟨hV.1, hV.2.trans (by linarith only [hPrimitiveBound, hB0, hInput0])⟩
  have hQwprimitive : Qw ∈ Set.Icc 0 ((Bstruct + 2) ^ Cprimitive) := by
    constructor
    · dsimp only [Qw]; have := hV.1; have := hg.1; positivity
    · dsimp only [Qw]
      linarith only [hPrimitiveBound, hg.2, hV.2, hB0, hInput0]
  have hPrimitiveAnchor : Cprimitive ≤ anchorInput := (le_max_right _ _).trans (le_max_right _ _)
  have hBanchor : Bstruct ≤ (Bstruct + 2) ^ anchorInput := hBprimitive.trans (raise hPrimitiveAnchor)
  obtain ⟨hBase, hWidth, hCertificate, hGood, hAnchor⟩ := hanchor hB M nX
    (hM.trans hBanchor) (hnX.trans hBanchor)
    (lift (le_max_left _ _) hRadius) (lift (le_max_left _ _) hScale)
    (lift (le_max_left _ _) hSeed) (lift hPrimitiveAnchor hQwprimitive)
    ⟨hg.1, hg.2.trans hBanchor⟩ (lift hPrimitiveAnchor hVprimitive)
    (lift ((le_max_left _ _).trans (le_max_right _ _)) hProjection)
    (hMaster kModel).1 (hMasterLate kModel) (hPlate.2.trans (raise (le_max_left _ _)))
  have hRreq : Rreq ≤ (Bstruct + 2) ^ Creq := hrequired K' cutoff hworkDepth le_rfl hB0
    (hAnchor.trans (raise (le_max_left _ _)))
    (hConditional.trans (raise ((le_max_left _ _).trans (le_max_right _ _))))
    detectorRequired (fun k => (hDetector k).trans
      (raise ((le_max_right _ _).trans (le_max_right _ _))))
  have hGeomFinal : Cgeom ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hProjFinal : Cproj ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAnchorFinal : Canchor ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨lift hGeomFinal hRadius, lift hGeomFinal hScale, lift hGeomFinal hSeed,
    lift hGeomFinal hPlate, lift hProjFinal hProjection, hEndpoint,
    lift hAnchorFinal hBase, lift hAnchorFinal hWidth, lift hAnchorFinal hCertificate,
    lift hAnchorFinal hGood, hAnchor.trans (raise hAnchorFinal), ?_,
    fun k => (hDetector k).trans (raise hGeomFinal), hRreq.trans (raise (le_max_left _ _))⟩
  exact (conditionalRequired_le_preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
    Bstruct anchorRequired conditionalRequired detectorRequired).trans
      (hRreq.trans (raise (le_max_left _ _)))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateSpatialNativePhysicalConclusion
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
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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

variable {Deck : Fin m → Type} {Pivot : Type} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG (s + 1) d₀}
    {dMark : ℕ} {Mmark : RationalFilteredNilmanifold LM (s + 1) dMark} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Mmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Mmark.filtration φ marked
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

variable (js : List Pivot) {dQ : ℕ}
    (Q : RationalFilteredNilmanifold
      (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) (s + 1) dQ)
    (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
    (hker : ∀ z ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ z = 0)

local notation "LQuot" => LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js

variable
    {pGeometry adaptedBudget markInput markBudget : ℝ}
    (geometry : (optionProduct D (fun j => (F.native j).model)).AdaptedMapGeometryData
      (optionProduct Q (fun j => (F.native j).model))
      (optionMarkedLieMap (L := fun j => (F.native j).L)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))) ((pGeometry + 3) ^ 2) adaptedBudget)
    (markGeometry : (optionProduct Q (fun j => (F.native j).model)).FixedSourceAdaptedMarkGeometryData
      (optionProduct Mmark (fun j => (F.native j).model)) geometry.target
      (optionMarkedLieMap (L := fun j => (F.native j).L)
        (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker))
      markInput markBudget)

variable {scheduleExponent Cprimitive : ℕ} {x qVertical qCommon pProj : ℝ}

local notation "fullBudget" => nativePhysicalTerminalFullBudget
  (s + 1) m Cprimitive scheduleExponent x
local notation "affineBudget" => nativePhysicalTerminalAffineBudget (s + 1) scheduleExponent x
local notation "ordinaryBudget" => candidatePhysicalOrdinaryBudget fullBudget
local notation "backendBudget" => allocatedAffineCanonicalBudget s ordinaryBudget fullBudget
local notation "separation" => Real.exp (candidatePrimitiveFreezingCutoff s 1 backendBudget)
local notation "recursiveBudget" => finiteFreezingRecursiveParameter
  (candidatePrimitivePhysicalBudgetExponent s 1) backendBudget
local notation "factorMass" => Real.exp (-(verticalDecompositionBudget qVertical *
  Fintype.card Pivot + ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H

set_option maxHeartbeats 950000 in
theorem conclusion_of_actualAdaptedPivotQuotientLongPhysicalTerminal
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ Mmark.filtration.layer k)
    (hsurj : ∀ k, ∀ y ∈ Mmark.filtration.layer k,
      ∃ z ∈ D.filtration.layer k, φ z = y)
    (hx : 0 ≤ x)
    (hgeometry : adaptedBudget ≤ fullBudget) (hmark : markBudget ≤ fullBudget)
    (hjoint : (pGeometry + 3) ^ 2 ≤ fullBudget)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ fullBudget)
    (hprojection : (pProj + 2) ^ 4 ≤ fullBudget)
    (hfactor : (pProj + 2) ^ 3 + qCommon ≤ fullBudget)
    (hcost : cost ≤ fullBudget)
    (hshort : ∀ i, ¬keepLong i → (A.sides i : ℝ) ≤ Real.exp fullBudget)
    (hweight : ∀ y, ‖weight y‖ ≤ Real.exp fullBudget)
    (hscoreBound : Real.exp (-fullBudget) ≤ scoreThreshold)
    (hmassBound : Real.exp (-fullBudget) ≤ factorMass)
    {e : ℕ}
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := Deck) weight s
      (refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2) recursiveBudget outputCost)
    (houtput : recursiveBudget ≤ outputCost) :
    ∀ [TopologicalSpace (ℝ ⊗[ℚ] LQuot)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LQuot)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LQuot)] [T2Space (ℝ ⊗[ℚ] LQuot)]
    [TopologicalSpace (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQuot (fun j => (F.native j).L) i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQuot (fun j => (F.native j).L) i))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQuot (fun j => (F.native j).L) i))] [T2Space (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQuot (fun j => (F.native j).L) i))]
    (descendedTests : (X → ℤ) → Q.Niltest (fullTaggedVariableWeight (X := X) J))
    (hrecovery : ∀ x (g : D.RealGroup),
      (descendedTests x).observable (QuotientGroup.mk
        (realificationMap (L := LG) (M := LQuot) (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
        (observable : (X → ℤ) → D.Space → ℂ) x (QuotientGroup.mk g))
    (hpGeometry : 0 ≤ pGeometry) (hQgeometry : Q.GeometryComplexityLE pGeometry)
    (hunit : ∀ y, (descendedTests y).UnitIntervalValued)
    (hcomplexity : ∀ y, (descendedTests y).ComplexityLE pGeometry)
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((fullBudget + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ y ∈ integerBox N, ∃ i, ∀ z,
          ‖(fun x => (descendedTests x).observable) y z - (fun x => (descendedTests x).observable) (centers i).val z‖ ≤ accuracy),
    let hmarkΦ := D.nativeOptionFixedSourceQuotientMark_mem_layer Mmark
      (D.filtration.pivotAnnihilatorIdeal φ F.η js)
      (by rw [D.filtration.terminal]; exact bot_le) Q hQ
      (fun j => (F.native j).model) φ hker hφ geometry.target
    F.ActualAdaptedPivotQuotientLongPhysicalTerminal keepLong H sourceCenter hpath hcenter hfrozen
      observable weight scoreThreshold hscore geometry.source.basis geometry.source.weight
      geometry.source.layers js Q hQ hker (fun x => (descendedTests x).observable) hrecovery geometry.target
      markGeometry.target.basis markGeometry.target.weight
      (Mmark.optionAdaptedModel_layers (fun j => (F.native j).model) markGeometry.target) hmarkΦ
      scheduleExponent Cprimitive x separation qVertical qCommon pProj →
    ∃ (retained : Finset A.Path) (hsub : retained ⊆ H)
      (hmass : factorMass ≤ A.law.mass retained),
      0 < A.law.mass retained ∧
      let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
        scoreThreshold hscore retained hsub hmass
      let target := (source.withKeep keep (fun _ => rfl)).adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker (fun x => (descendedTests x).observable) hrecovery geometry.target
      Nonempty (target.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  intro _ _ _ _ _ _ _ _ descendedTests hrecovery hpGeometry hQgeometry hunit hcomplexity hnet
    hmarkΦ hterminal
  obtain ⟨ha, hw, hpFull⟩ :=
    nativePhysicalTerminalBudgets_nonneg (s + 1) m Cprimitive scheduleExponent hx
  have hcenterBudget : certifiedAffineCenterBudget affineBudget ≤ fullBudget :=
    (allocatedCandidateTerminalFullInput_bounds (s + 1) m Cprimitive hx hw ha).2.2.2.2.2.2.1
  have hordinary := candidatePhysicalOrdinaryBudget_bounds hpFull
  have hscalar := hordinary.2.1
  obtain ⟨retained, hsub, hmass, hpos, packet⟩ :=
    F.ordinaryData_of_actualAdaptedPivotQuotientLongPhysicalTerminal keepLong H sourceCenter
      hpath hcenter hfrozen observable weight scoreThreshold hscore js Q hQ hker (fun x => (descendedTests x).observable)
      hrecovery geometry markGeometry hφ hsurj hordinary.1
      (hgeometry.trans hscalar) (hmark.trans hscalar) (hjoint.trans hscalar)
      (hvariables.trans hscalar) (hprojection.trans hscalar) (hfactor.trans hscalar)
      (hcost.trans hscalar)
      (fun i hi => (hshort i hi).trans (Real.exp_le_exp.mpr hscalar)) hterminal
  obtain ⟨packet⟩ := packet
  obtain ⟨hpositive, _hnorm, hLip, hnetTransfer⟩ :=
    geometry.optionTarget_observable_regularity Q (fun j => (F.native j).model)
      descendedTests hpGeometry hQgeometry hunit hcomplexity
  have hnet' := hnetTransfer (integerBox N)
    (fun accuracy => Real.exp ((fullBudget + Real.log (1 / accuracy) + e) ^ e)) hnet
  refine ⟨retained, hsub, hmass, hpos, ?_⟩
  apply packet.conclusion_of_bounds rfl F.hσ1 F.Cgeo F.hCgeo F.hchart F.hsmall F.hpoly
    (fun y => (hweight y).trans (Real.exp_le_exp.mpr hscalar))
    ((Real.exp_le_exp.mpr (neg_le_neg hscalar)).trans hscoreBound)
    (candidatePhysicalOrdinaryBudget_mass hpFull ha hcenterBudget hmassBound)
    F.hξ ⟨Real.exp (nativeOptionTargetObservableBudget pGeometry), Real.exp_nonneg _⟩
    (Real.exp_le_exp.mpr (candidatePhysicalOrdinaryBudget_observable hpFull hjoint))
    hLip hpositive ?_ outputCost lowerIH houtput
  intro accuracy haccuracy haccuracy1
  obtain ⟨count, hcount, centers, hcenters⟩ := hnet' accuracy haccuracy haccuracy1
  refine ⟨count, hcount.trans ?_, centers, hcenters⟩
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log (1 / accuracy) :=
    Real.log_nonneg ((one_le_div haccuracy).mpr haccuracy1)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hscalar]) e

end AllocatedExternalCandidateSpatialNativeFamily
end
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedScalarFiniteScheduleCandidateDetection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {Stage : Type} (degree : Stage → ℕ)
variable (selection : ∀ k, Fin (degree k + 1) ↪ G)
variable (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable (sourceU modelLog sliceLog α : Stage → ℝ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem preparedFiniteScheduleLocalCandidateDetection
    (Pchart Qstride : ℝ) (Pmaster : Stage → ℝ) (Plate : ℝ)
    (Pphysical : Stage → ℝ) (coarseTarget : ℝ) (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDirectSourceAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget)
    (hαLower : ∀ k, Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2)
    (hαHalfOne : ∀ k, α k / 2 ≤ 1)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart)
    (hτ : 0 < τ) (hτInv : ∀ k, τ⁻¹ ≤ Real.exp (Pphysical k))
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ∀ k, ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
      (allocatedDetectedKernelCutoff (degree k) G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (sourceU k) (modelLog k))
        (allocatedModelTestLog (sourceU k) (modelLog k)) (α k / 2))
      (Pphysical k) coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ k i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : ∀ k, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ Rrank)
    (hCells : cells.Nonempty)
    (hdimension : ∀ k, (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
    (A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hmem τ ξ stride cells) :
    ∀ k center, (A center).NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k) := by
  intro k
  have hDirect := hAvailable k (α k / 2) (hαLower k) (hαHalfOne k)
  have hconditional := preparedModularGeneralConditionalDetectionFreeTrimSharedWidth_of_direct
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection k) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
    (Vtail := Vtail) (α := α k) (τ := τ) (hb := hb) (o := o)
    Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget hDirect
  have hα : 0 < α k := by
    have hhalf := (Real.exp_pos _).trans_le (hαLower k)
    linarith only [hhalf]
  obtain ⟨Ak, _hcenter, hdetect⟩ :=
    exists_allocatedExternalCandidateSamplerFamily_nativeDetection
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := Vtail) (α := α k) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget hconditional
      hstride hstrideBound C hC hCbound hchart Cforward hforward hForward hVtail hVactual
      hprofile hcutoff hτ (hτInv k) hτHalf hτDim hξ (hξSmall k) hξLate
      cells poly hp hmem (hsize k) hrank (hRank k) hCells hα (hdimension k)
  have hsame : Ak = A := Subsingleton.elim _ _
  rw [hsame] at hdetect
  exact hdetect

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem preparedEmptyLayerFiniteScheduleCandidateDetection
    {m nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (J j)]
    {n : Fin m → ℕ} [∀ j, IsEmpty (Fin (n j))]
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ)
    {K : Type} (degree : K → ℕ) (selection : ∀ k, Fin (degree k + 1) ↪ G)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (sourceU modelLog sliceLog α : K → ℝ) (τ ξ : ℝ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (Pchart Qstride : ℝ) (Pmaster : K → ℝ) (Plate : ℝ)
    (Pphysical : K → ℝ) (coarseTarget : ℝ) (pGain : K → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDirectSourceAvailability
      (B := B) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N) (Pdetect := Pdetect)
      (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := fun _ => 1) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget)
    (hαLower : ∀ k, Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2)
    (hαHalfOne : ∀ k, α k / 2 ≤ 1)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart)
    (hτInv : ∀ k, τ⁻¹ ≤ Real.exp (Pphysical k))
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    (hξSmall : ∀ k, ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
      (allocatedDetectedKernelCutoff (degree k) G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (sourceU k) (modelLog k))
        (allocatedModelTestLog (sourceU k) (modelLog k)) (α k / 2))
      (Pphysical k) coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (hsize : ∀ k i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ (N i : ℝ))
    (hdimension : ∀ k, (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
      N poly hmem τ ξ stride cells center) :
    ∀ k, A.NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k) := by
  let : MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) := borel _
  let : BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) := ⟨rfl⟩
  have hCells : cells.Nonempty := by
    by_contra h
    have hz : cells = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hmass := A.smooth_mass_pos
    simp only [hz, selectedResidueSmoothWeight, Finset.notMem_empty, ↓reduceIte,
      tsum_zero, lt_self_iff_false] at hmass
  have hone : (1 : ℝ) ≤ Real.exp Pchart :=
    (show (1 : ℝ) ≤ normalizedSiteCutoffBound by
      exact_mod_cast normalizedSiteCutoffBound_one_le).trans hcutoff
  have hp (j) : DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j) := by
    intro e he
    exact Subsingleton.elim _ _
  have hrank (j) (rank : ℝ) :
      HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) rank (U j) (poly j) := by
    intro a ha hw
    obtain ⟨w, hw⟩ := hw
    exact (hw (Finset.sum_eq_zero (fun i _ => isEmptyElim i))).elim
  have hchart (j) (v) :
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤
        (0 : ℝ) * ‖v‖ := by
    have hz : (normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v = 0 :=
      Subsingleton.elim _ _
    simp only [hz, norm_zero, zero_mul, le_refl]
  have hforward (j) (v) :
      ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤
        ((0 : ℝ≥0) : ℝ) * ‖v‖ := by
    have hz : v = 0 := Subsingleton.elim _ _
    simp only [hz, map_zero, norm_zero, mul_zero, le_refl]
  have hratio (j) :
      0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
        mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ (1 : ℝ≥0) := by
    rw [mixedDensityCovolumeRatio_eq_one_of_isEmpty]
    norm_num
  intro k
  have hDirect := hAvailable k (α k / 2) (hαLower k) (hαHalfOne k)
  have hconditional := preparedModularGeneralConditionalDetectionFreeTrimSharedWidth_of_direct
    (B := B) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection k) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
    (Vtail := fun _ => 1) (α := α k) (τ := τ) (hb := hb) (o := o)
    Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget hDirect
  have hα : 0 < α k := by
    have hhalf := (Real.exp_pos _).trans_le (hαLower k)
    linarith only [hhalf]
  obtain ⟨Ak, _, hdetect⟩ :=
    exists_allocatedExternalCandidateSamplerFamily_nativeDetection
      (B := B) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := fun _ => 1) (α := α k) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget hconditional
      A.stride_pos hstrideBound (fun _ => 0) (fun _ => le_refl 0)
      (fun _ => (Real.exp_pos _).le) hchart (fun _ => 0) hforward
      (fun _ => (Real.exp_pos _).le) (fun _ => hone) hratio
      hprofile hcutoff A.trim_pos (hτInv k) hτHalf hτDim A.narrow_pos (hξSmall k) hξLate
      cells poly hp hmem (hsize k) (fun j => hrank j _) (le_refl _) hCells hα (hdimension k)
  have hsame : Ak center = A := Subsingleton.elim _ _
  have hd : (Ak center).NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k) := hdetect center
  rw [hsame] at hd
  exact @hd

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {Stage : Type} (degree : Stage → ℕ)
variable (selection : ∀ k, Fin (degree k + 1) ↪ G)
variable (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable (sourceU modelLog sliceLog α : Stage → ℝ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem exists_preparedFiniteScheduleLocalCandidateFamily
    (kAnchor : Stage)
    (Pchart Qstride : ℝ) (Pmaster : Stage → ℝ) (Plate : ℝ)
    (Pphysical : Stage → ℝ) (coarseTarget : ℝ) (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDirectSourceAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget)
    (hαLower : ∀ k, Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2)
    (hαHalfOne : ∀ k, α k / 2 ≤ 1)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart)
    (hτ : 0 < τ) (hτInv : ∀ k, τ⁻¹ ≤ Real.exp (Pphysical k))
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ∀ k, ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
      (allocatedDetectedKernelCutoff (degree k) G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (sourceU k) (modelLog k))
        (allocatedModelTestLog (sourceU k) (modelLog k)) (α k / 2))
      (Pphysical k) coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ k i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : ∀ k, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ Rrank)
    (hCells : cells.Nonempty)
    (hdimension : ∀ k, (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
    : ∃ A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hmem τ ξ stride cells,
    ∀ k center, (A center).NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k) := by
  have hDirect := hAvailable kAnchor (α kAnchor / 2) (hαLower kAnchor) (hαHalfOne kAnchor)
  have hconditional := preparedModularGeneralConditionalDetectionFreeTrimSharedWidth_of_direct
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection kAnchor) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := sourceU kAnchor) (pModel := modelLog kAnchor) (pSlice := sliceLog kAnchor)
    (Vtail := Vtail) (α := α kAnchor) (τ := τ) (hb := hb) (o := o)
    Pchart Qstride (Pmaster kAnchor) Plate (pGain kAnchor) (Pphysical kAnchor) coarseTarget hDirect
  have hα : 0 < α kAnchor := by
    have hhalf := (Real.exp_pos _).trans_le (hαLower kAnchor)
    linarith only [hhalf]
  obtain ⟨A, _hcenter, _hdetect⟩ :=
    exists_allocatedExternalCandidateSamplerFamily_nativeDetection
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection kAnchor) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := sourceU kAnchor) (pModel := modelLog kAnchor) (pSlice := sliceLog kAnchor)
      (Vtail := Vtail) (α := α kAnchor) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster kAnchor) Plate (pGain kAnchor) (Pphysical kAnchor) coarseTarget hconditional
      hstride hstrideBound C hC hCbound hchart Cforward hforward hForward hVtail hVactual
      hprofile hcutoff hτ (hτInv kAnchor) hτHalf hτDim hξ (hξSmall kAnchor) hξLate
      cells poly hp hmem (hsize kAnchor) hrank (hRank kAnchor) hCells hα (hdimension kAnchor)
  refine ⟨A, ?_⟩
  exact preparedFiniteScheduleLocalCandidateDetection B U basis hR hσ S degree selection stride N
    Pdetect sourceU modelLog sliceLog α Vtail τ hb o
    Pchart Qstride Pmaster Plate Pphysical coarseTarget pGain hAvailable hαLower hαHalfOne
    hstride hstrideBound C hC hCbound hchart Cforward hforward hForward hVtail hVactual
    hprofile hcutoff hτ hτInv hτHalf hτDim hξ hξSmall hξLate
    cells poly hp hmem hsize hrank hRank hCells hdimension A

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX : ℕ}
noncomputable local instance fixedSourceFinDecidableEq : DecidableEq (Fin nX) := Classical.decEq _
variable {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {Stage : Type} (degree : Stage → ℕ)
variable (selection : ∀ k, Fin (degree k + 1) ↪ G)
variable (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable (sourceU modelLog sliceLog α : Stage → ℝ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

set_option maxHeartbeats 950000 in
theorem exists_preparedFiniteScheduleFixedCenterSource
    (kAnchor : Stage)
    (Pchart Qstride : ℝ) (Pmaster : Stage → ℝ) (Plate : ℝ)
    (Pphysical : Stage → ℝ) (coarseTarget : ℝ) (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDirectSourceAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {Pscale D target Pk Prho pRadius E : ℝ}
    (scalar : PreparedUniformDegreeDirectScalarBounds m (degree kAnchor) nX
      (Fintype.card (LayerSamplerVariables G I n B))
      (sampledSupportedSlicedDetectionConstant (degree kAnchor) Pdetect)
      Pchart Pscale D target Pk Prho Qstride (Pmaster kAnchor) Plate (pGain kAnchor)
      (Pphysical kAnchor) coarseTarget pRadius (sourceU kAnchor) (modelLog kAnchor) (sliceLog kAnchor))
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S (degree kAnchor)
      (sampledSupportedSlicedDetectionConstant (degree kAnchor) Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog (sourceU kAnchor) (modelLog kAnchor))
      pRadius (2 * sourceU kAnchor + 4 * modelLog kAnchor + 7) (pGain kAnchor))
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hαLower : ∀ k, Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2)
    (hαHalfOne : ∀ k, α k / 2 ≤ 1)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart)
    (hτ : 0 < τ) (hτInv : ∀ k, τ⁻¹ ≤ Real.exp (Pphysical k))
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ∀ k, ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
      (allocatedDetectedKernelCutoff (degree k) G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (sourceU k) (modelLog k))
        (allocatedModelTestLog (sourceU k) (modelLog k)) (α k / 2))
      (Pphysical k) coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ k i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : ∀ k, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ Rrank)
    (hsizeConditional : ∀ i, Real.exp (preparedConditionalExcessRequired m Plate E) ≤ (N i : ℝ))
    (hRankConditional : Real.exp (preparedConditionalExcessRequired m Plate E) ≤ Rrank)
    (hCells : cells.Nonempty)
    (hdimension : ∀ k, (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
    : ∃ hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i,
    ∃ A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hmem τ ξ stride cells,
    (∀ k center, (A center).NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
    ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      letI : Nonempty (A center).Site := (A center).site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) (A center).integerBox_nonempty).excessMass
        ((A center).law.siteLaw ((A center).physicalBox
          ((hξSmall kAnchor).trans (min_le_left _ _)) hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j)) ≤
          6 * positiveProjectionAccuracy E := by
  have hDirect := hAvailable kAnchor (α kAnchor / 2) (hαLower kAnchor) (hαHalfOne kAnchor)
  have hconditional := preparedModularGeneralConditionalDetectionFreeTrimSharedWidth_of_direct
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection kAnchor) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := sourceU kAnchor) (pModel := modelLog kAnchor) (pSlice := sliceLog kAnchor)
    (Vtail := Vtail) (α := α kAnchor) (τ := τ) (hb := hb) (o := o)
    Pchart Qstride (Pmaster kAnchor) Plate (pGain kAnchor) (Pphysical kAnchor) coarseTarget hDirect
  obtain ⟨_hN, _hbases, _hbox, _hmass, _hnormalizer, hmargin, _hcenter, _hweight, _hdetect⟩ :=
    hconditional hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff hτ (hτInv kAnchor) hτHalf hτDim hξ (hξSmall kAnchor) hξLate
      cells poly hp hmem (hsize kAnchor) hrank (hRank kAnchor) hCells
  have hα : 0 < α kAnchor := by
    have hhalf := (Real.exp_pos _).trans_le (hαLower kAnchor)
    linarith only [hhalf]
  obtain ⟨A, _hcenter, _hdetect⟩ :=
    exists_allocatedExternalCandidateSamplerFamily_nativeDetection
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection kAnchor) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := sourceU kAnchor) (pModel := modelLog kAnchor) (pSlice := sliceLog kAnchor)
      (Vtail := Vtail) (α := α kAnchor) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster kAnchor) Plate (pGain kAnchor) (Pphysical kAnchor) coarseTarget hconditional
      hstride hstrideBound C hC hCbound hchart Cforward hforward hForward hVtail hVactual
      hprofile hcutoff hτ (hτInv kAnchor) hτHalf hτDim hξ (hξSmall kAnchor) hξLate
      cells poly hp hmem (hsize kAnchor) hrank (hRank kAnchor) hCells hα (hdimension kAnchor)
  refine ⟨hmargin, A, ?_, ?_⟩
  · have hdec : instDecidableEqFin nX = Classical.decEq (Fin nX) := Subsingleton.elim _ _
    have hdet := preparedFiniteScheduleLocalCandidateDetection B U basis hR hσ S degree selection stride N
      Pdetect sourceU modelLog sliceLog α Vtail τ hb o
      Pchart Qstride Pmaster Plate Pphysical coarseTarget pGain hAvailable hαLower hαHalfOne
      hstride hstrideBound C hC hCbound hchart Cforward hforward hForward hVtail hVactual
      hprofile hcutoff hτ hτInv hτHalf hτDim hξ hξSmall hξLate
      cells poly hp hmem hsize hrank hRank hCells hdimension A
    rw [hdec] at hdet
    exact hdet
  · exact A.prepared_conditional_excess μ ν scalar geometryAt hSLate
      Cforward Vtail hforward hForward hVactual hVtail C hC hCbound hchart hp
      hstrideBound (hτInv kAnchor) hτHalf hτDim
      ((hξSmall kAnchor).trans (min_le_left _ _)) hξLate
      hsizeConditional hrank hRankConditional hCells (A 0).integerBox_nonempty hmargin

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

namespace AllocatedExternalCandidateSampler
variable {s nX : ℕ}
    {I₀ J₀ : Fin 0 → Type} [∀ j, Fintype (I₀ j)] [∀ j, Fintype (J₀ j)]
    {n₀ : Fin 0 → ℕ} {B₀ : LayerSamplerAxis I₀ n₀ → Type} [∀ a, Fintype (B₀ a)]
    {U₀ : ∀ j, Submodule ℝ (J₀ j → ℝ)}
    {b₀ : ∀ j, Basis (Fin (n₀ j)) ℝ (euclideanSubspace (U₀ j))ᗮ}
    {R₀ σ₀ : Fin 0 → ℝ}
    {S₀ : LayerSamplerScale (G := Fin (scalarNativeDimension s)) B₀ U₀ b₀ R₀ σ₀}
    {hb₀ : ∀ j, span ℤ (Set.range (b₀ j)) = projectedIntegerLattice (euclideanSubspace (U₀ j))}
    {o₀ : ∀ j, OrthonormalBasis (I₀ j) ℝ (euclideanSubspace (U₀ j))}
    {hR₀ : ∀ j, 0 < R₀ j} {hσ₀ : ∀ j, 0 < σ₀ j}
    {N : Fin nX → ℕ} {poly₀ : ∀ j, VectorPolynomial (Fin nX) ℝ (J₀ j → ℝ)}
    {hmem₀ : ∀ j e, coefficients (poly₀ j) e ∈ U₀ j}
    {τ ξ₀ : ℝ}
    {center₀ : CoefficientTorus (K := LayerSamplerVariables (Fin (scalarNativeDimension s)) I₀ n₀ B₀) U₀}
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J₀ j)) (euclideanSubspace (U₀ j)))]

set_option maxHeartbeats 950000 in
theorem nativeDetection_of_preparedScalarFiniteSchedule
    (A₀ : AllocatedExternalCandidateSampler B₀ U₀ b₀ S₀ hb₀ o₀ hR₀ hσ₀
      N poly₀ hmem₀ τ ξ₀ (fun _ : Fin nX => 1) {0} center₀)
    {K : Type} [Fintype K] (degree : K → ℕ) (hdegree : ∀ k, degree k ≤ s)
    (Pdetect : Polynomial ℕ) (Bstruct extraLate : ℝ)
    (sourceU modelLog sliceLog α : K → ℝ)
    (hB : 0 ≤ Bstruct) (hnum : (scalarNativeDimension s : ℝ) ≤ Bstruct)
    (hsourceU : ∀ k, 0 ≤ sourceU k) (hmodelLog : ∀ k, 0 ≤ modelLog k)
    (hsliceModel : ∀ k, sliceLog k ≤ modelLog k)
    (hcountModel : ∀ k, (scalarNativeDimension s : ℝ) ≤ Real.exp (modelLog k))
    (hαLower : ∀ k, Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2)
    (hαHalfOne : ∀ k, α k / 2 ≤ 1)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (hdimension : ∀ k, (scalarNativeDimension s : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k))) :
    let q := max s 1
    let count := scalarNativeDimension s
    let Cdetect := fun k => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let pRadius := allocatedCommonProductRadiusLog q Bstruct Bstruct
    let D := allocatedComparisonDimension q (count : ℝ)
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun k => slicedDetectionGainLog (degree k) (Cdetect k)
      count (pDetect k) (pDetect k) (aDetect k)
    let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1))
      (Fin (scalarNativeDimension s)) (detectionGain k + pDetect k + 4)
    let Pphysical := fun k => preparedFiniteScheduleLocalPhysical q nX count 0 (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun k => target k + D * ((q * 2 ^ (q + 1) : ℕ) * Pk k) + 5
    let Prho := fun k => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2) + 2
    let Ptail := fun k => affineProfileToleranceEnvelope q D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail 0
    let Tmod := fun k => ((q + 1 : ℕ) : ℝ) * Pk k + nX * 0
    let lengthLogs := fun k => allocatedAffineLengthLog q D Pscale (Prho k) (Pk k)
      (target k) (pDetect k + 2) (Tmod k)
    let Pmaster := fun k => preparedFiniteScheduleLocalMaster Bstruct D pRadius 0
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain 0
    let localLate := fun k => preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget extraLate
    let Plate := ∑ k, localLate k
    (∀ k, Real.exp (lengthLogs k) ≤ S₀.value) →
    Real.exp (((probabilityProfileLipschitz : ℝ) + 8) + (D + 4) + pRadius + Pscale) ≤ S₀.value →
    (S₀.value : ℝ) ≤ Real.exp extraLate →
    (∀ k i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ (N i : ℝ)) →
    (∀ k, τ⁻¹ ≤ Real.exp (Pphysical k)) →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    ∀ k, A₀.NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k) := by
  intro q count Cdetect pRadius D pDetect aDetect detectionGain Pk Pphysical target E
    Prho Ptail Pscale Tmod lengthLogs Pmaster coarseTarget localLate Plate
    hlength hwidth hSupper hsize hτInv hτHalf hτDim
  let BE := CanonicalEmptyLayerGeometry.B q
  let UE := CanonicalEmptyLayerGeometry.U q
  let bE := CanonicalEmptyLayerGeometry.b q
  let hbE := CanonicalEmptyLayerGeometry.hb q
  let oE := CanonicalEmptyLayerGeometry.o q
  let bWE := CanonicalEmptyLayerGeometry.bW q
  let selection := fun k => scalarNativeSelection (hdegree k)
  have hq : 0 < q := by dsimp only [q]; omega
  have hsq : s ≤ q := le_max_left _ _
  have hsource := exists_preparedEmptyLayerFiniteScheduleLocalDirectSource
    (G := Fin (scalarNativeDimension s)) BE UE bE (fun _ : Fin nX => 1) N Pdetect
    (fun _ => 1) τ (CanonicalEmptyLayerGeometry.Q q) hbE oE bWE
    degree selection hq hsq hdegree
    (by rw [Fintype.card_fin]; exact scalarNativeDimension_capacity (Nat.le_refl s))
    Bstruct 0 0 0 extraLate sourceU modelLog sliceLog hB
    (by simpa only [Fintype.card_fin] using hnum)
    hsourceU hmodelLog hsliceModel
    (fun k => by simpa only [Fintype.card_fin] using hcountModel k)
    (le_refl 0) (le_refl 0)
  simp only [emptyLayerVariables_card, Fintype.card_fin] at hsource
  obtain ⟨hR, σ, hσ, hpRadius, hRadius, hσone, hσexp, hσinv, hscales⟩ := hsource
  have hprofile8 : 8 * (probabilityProfileLipschitz : ℝ) ≤
      Real.exp ((probabilityProfileLipschitz : ℝ) + 8) := by
    have h1 : (probabilityProfileLipschitz : ℝ) ≤ Real.exp (probabilityProfileLipschitz : ℝ) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h8 : (8 : ℝ) ≤ Real.exp (8 : ℝ) :=
      le_trans (by norm_num) (Real.add_one_le_exp _)
    rw [Real.exp_add]
    calc
      _ = (probabilityProfileLipschitz : ℝ) * 8 := by ring
      _ ≤ _ := mul_le_mul h1 h8 (by norm_num) (Real.exp_pos _).le
  have hcount4 : ∀ j : Fin q, 4 * ((Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables (Fin (scalarNativeDimension s)) (CanonicalEmptyLayerGeometry.I q)
        (CanonicalEmptyLayerGeometry.n q) BE) (j.val + 1)) : ℝ) + 1) ≤ Real.exp (D + 4) := by
    intro j
    simpa only [Fintype.card_fin] using emptyLayerCoefficientCount_le_exp (G := Fin (scalarNativeDimension s)) BE j
  let S := emptyLayerSamplerScaleOfExp BE UE bE hR (fun _ => hσ)
    hprofile8 hcount4 (fun j => (hRadius j).2) (fun _ => hσinv)
    S₀.value S₀.positive hwidth
  have hvalue : S.value = S₀.value := rfl
  obtain ⟨scalarAll, geometryAll, availableAll⟩ :=
    hscales S (fun k => hlength k) hSupper
  let poly := CanonicalEmptyLayerGeometry.poly q (Fin nX)
  let hmem := CanonicalEmptyLayerGeometry.poly_mem q (Fin nX)
  let ξ := Real.exp (-Plate)
  let center : CoefficientTorus (K := LayerSamplerVariables (Fin (scalarNativeDimension s))
      (CanonicalEmptyLayerGeometry.I q) (CanonicalEmptyLayerGeometry.n q) BE) UE := 0
  let A : AllocatedExternalCandidateSampler BE UE bE S hbE oE hR (fun _ => hσ)
      N poly hmem τ ξ (fun _ : Fin nX => 1) {0} center :=
    allocatedExternalCandidateSampler_of_scalarReference_empty_layers τ ξ center
      A₀.size_pos A₀.trim_pos (Real.exp_pos _) A₀.bases_nonempty
      A₀.scalarAxesMass_pos_zero_layers
  have hξSmall (k) : ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex BE (layerSamplerDegree (CanonicalEmptyLayerGeometry.I q)
        (CanonicalEmptyLayerGeometry.n q))) (selection k)
      (allocatedDetectedKernelCutoff (degree k) (Fin (scalarNativeDimension s)) count
        Pdetect (pDetect k) (pDetect k) (α k / 2)) (Pphysical k) coarseTarget := by
    have scalarK : PreparedUniformDegreeDirectScalarBounds q (degree k) nX
        (Fintype.card (LayerSamplerVariables (Fin (scalarNativeDimension s))
          (CanonicalEmptyLayerGeometry.I q) (CanonicalEmptyLayerGeometry.n q) BE))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) 0 (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius
        (sourceU k) (modelLog k) (sliceLog k) := by
      simpa only [emptyLayerVariables_card, Fintype.card_fin] using scalarAll k
    have h := preparedFiniteScheduleDirectWidth BE UE bE S (selection k) Pdetect
      (Cdetect k) rfl Bstruct Pscale D (target k) (Pk k) (Prho k) 0 (Pmaster k) Plate
      (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k)
      (sliceLog k) (α k / 2) scalarK (geometryAll k) (hαLower k)
    simpa only [emptyLayerVariables_card, Fintype.card_fin] using h
  have hξLate : ξ⁻¹ ≤ Real.exp Plate := by
    change (Real.exp (-Plate))⁻¹ ≤ Real.exp Plate
    rw [← Real.exp_neg, neg_neg]
  have hdetect := preparedEmptyLayerFiniteScheduleCandidateDetection
    BE UE bE hR (fun _ => hσ) S degree selection (fun _ : Fin nX => 1) N Pdetect
    sourceU modelLog sliceLog α τ ξ hbE oE Bstruct 0 Pmaster Plate Pphysical coarseTarget
    detectionGain availableAll hαLower hαHalfOne
    (fun _ => by simp only [Nat.cast_one, Real.exp_zero, le_refl])
    hprofile hcutoff hτInv hτHalf hτDim
    (fun k => by simpa only [emptyLayerVariables_card, Fintype.card_fin] using hξSmall k)
    hξLate {0} poly hmem hsize
    (fun k => by simpa only [emptyLayerVariables_card, Fintype.card_fin] using hdimension k)
    center A
  have hdec : instDecidableEqFin nX = Classical.decEq (Fin nX) := Subsingleton.elim _ _
  rw [hdec] at hdetect
  intro k
  rw [hdec]
  exact A₀.nativeDetection_of_emptyLayer_sampler A hvalue (degree k) (sliceLog k)
    (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
    (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q (degree k))
      (degree k + 1) (Pmaster k) Plate).nativeBudget (α k) (@hdetect k)

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedCanonicalRelativeEndpointBounds
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m q : ℕ} (L : RankPreparationFamily X J m)

theorem pad_rank_sum (hmq : m ≤ q) :
    (∑ j, (L.pad q j).rank) = ∑ j, (L j).rank :=
  L.pad_sum hmq RankPreparationLayer.rank RankPreparationLayer.empty_rank

theorem PreparedHeights.padded_preparation_data
    {pPrep : ℝ} {R D t T : ℕ} (hL : L.PreparedHeights pPrep R)
    (hmq : m ≤ q) (hpPrep : 0 ≤ pPrep) (hsize : L.Sized D t) (ht : t ≤ T) :
    (L.pad q).PreparedHeights pPrep R ∧
    (L.pad q).Sized D t ∧
    (∀ j, Fintype.card (L.pad q j).Coord ≤ preparationCoordinateCap q D T ∧
      Fintype.card (L.pad q j).Column ≤ preparationCoordinateCap q D T ∧
      Fintype.card (L.pad q j).Row + 1 ≤ preparationCoordinateCap q D T) ∧
    (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L.pad q j).poly) ∧
    (∀ j α, coefficients (L.pad q j).poly α ∈ (L.pad q j).space) ∧
    (∑ j, (L.pad q j).rank) = ∑ j, (L j).rank := by
  have hpad := hL.pad hmq hpPrep
  have hsized := hsize.pad hmq
  exact ⟨hpad, hsized, preparationCoordinateCap_bounds hsized ht,
    fun j => (hpad j).1, fun j => (hpad j).2.1, L.pad_rank_sum hmq⟩

theorem PreparedHeights.exists_padded_early_late_sampler_geometry
    {pPrep pLate : ℝ} {R D t T : ℕ} (hL : L.PreparedHeights pPrep R)
    (hmq : m ≤ q) (hpPrep : 0 ≤ pPrep) (hR : 1 ≤ R) (hPrepLate : pPrep ≤ pLate)
    (hRLate : (R : ℝ) ≤ Real.exp pLate)
    (hsize : L.Sized D t) (ht : t ≤ T)
    (hcapLate : (preparationCoordinateCap q D T : ℝ) ≤ pLate) :
    let M := preparationCoordinateCap q D T
    ∃ (b : ∀ j, Basis (Fin (preparedSamplerTransverse (L.pad q) j)) ℝ
        (euclideanSubspace (L.pad q j).space)ᗮ)
      (_o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous (L.pad q) j) ℝ
        (euclideanSubspace (L.pad q j).space))
      (bW : ∀ j, Basis (PreparedSamplerContinuous (L.pad q) j) ℤ
        (latticeSection (standardEuclideanLattice (L.pad q j).Coord)
          (euclideanSubspace (L.pad q j).space))),
      (∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (L.pad q j).space)) ∧
      (∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (L.pad q j).space) (b j) z‖ ≤
        Real.exp (allocatedUniformChartLog (M : ℝ)) * ‖z‖) ∧
      (∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (L.pad q j).space) (b j)).symm z‖ ≤
        Real.exp (allocatedUniformChartLog (M : ℝ)) * ‖z‖) ∧
      (∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (L.pad q j).space) (b j) ∧
        mixedDensityCovolumeRatio (euclideanSubspace (L.pad q j).space) (b j) ≤
          Real.exp (allocatedUniformChartLog (M : ℝ))) ∧
      (∀ j a, ‖(bW j a).val‖ ≤
        Real.exp ((pLate + 2) ^ preparedIntegralBasisExponent q)) ∧
      (∀ j i, (basisAxisScale (b j) i : ℝ) ≤
        Real.exp ((pLate + 2) ^ preparedIntegralBasisExponent q)) := by
  exact (hL.pad hmq hpPrep).exists_early_late_sampler_geometry (L.pad q)
    hpPrep hR hPrepLate hRLate (hsize.pad hmq) ht hcapLate

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3
open VectorPolynomial
open scoped BigOperators

noncomputable def preparedRelativeLateHeight
    (Bstruct p : ℝ) (preparationPower requiredPower : ℕ) : ℝ :=
  max Bstruct (max ((p + 2) ^ preparationPower) ((p + 2) ^ requiredPower + 1))

theorem preparedRelative_padded_input
    {X J : Type} {m q D : ℕ} (L : RankPreparationFamily X J m)
    (hmq : m ≤ q) {p Bstruct Rreq : ℝ}
    (preparationPower requiredPower passagePower : ℕ)
    (hp : 0 ≤ p) (hB : 0 ≤ Bstruct)
    (hcap : (preparationCoordinateCap q D (q * D) : ℝ) ≤ Bstruct)
    (hheight : L.PreparedHeights ((p + 2) ^ preparationPower)
      (preparedRoundedRank p requiredPower))
    (hsize : L.Sized D (m * D)) (hrankSum : (∑ j, (L j).rank) ≤ m * D)
    (N : X → ℕ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
      (preparedRoundedRank p requiredPower) (L j).space (L j).poly)
    (hRreq : Rreq ≤ (p + 2) ^ requiredPower)
    (hpower : requiredPower ≤ passagePower)
    (hN : ∀ i, Real.exp ((p + 2) ^ passagePower) ≤ (N i : ℝ)) :
    let pLate := preparedRelativeLateHeight Bstruct p preparationPower requiredPower
    let R := preparedRoundedRank p requiredPower
    0 ≤ pLate ∧
      (L.pad q).PreparedHeights pLate R ∧
      (L.pad q).Sized D (m * D) ∧
      (∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ pLate) ∧
      (∑ j, (L.pad q j).rank) ≤ m * D ∧
      1 ≤ R ∧ (R : ℝ) ≤ Real.exp pLate ∧ Real.exp Rreq ≤ (R : ℝ) ∧
      (∀ i, Real.exp Rreq ≤ (N i : ℝ)) ∧
      (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
        (R : ℝ) (L.pad q j).space (L.pad q j).poly) ∧
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L.pad q j).poly) ∧
      (∀ j ex, coefficients (L.pad q j).poly ex ∈ (L.pad q j).space) := by
  intro pLate R
  have hbase : 0 ≤ p + 2 := by linarith only [hp]
  have hprep0 : 0 ≤ (p + 2) ^ preparationPower := pow_nonneg hbase _
  have hreq0 : 0 ≤ (p + 2) ^ requiredPower := pow_nonneg hbase _
  have hBlate : Bstruct ≤ pLate := le_max_left _ _
  have hpreplate : (p + 2) ^ preparationPower ≤ pLate :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hreqlate : (p + 2) ^ requiredPower + 1 ≤ pLate :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hpad := hheight.pad hmq hprep0
  have hlate := hpad.mono_parameter (L.pad q) hprep0 hpreplate
  have hsized := hsize.pad hmq
  have hcoordinate := preparationCoordinateCap_bounds hsized
    (Nat.mul_le_mul_right D hmq)
  have hRupper : (R : ℝ) ≤ Real.exp pLate :=
    (ceil_exp_le_exp_add_one hreq0).trans (Real.exp_le_exp.mpr hreqlate)
  refine ⟨hB.trans hBlate, hlate, hsized,
    fun j => (Nat.cast_le.mpr (hcoordinate j).1).trans (hcap.trans hBlate),
    ?_, preparedRoundedRank_one_le p requiredPower, hRupper,
    preparedRoundedRank_exp_requirement hRreq, ?_, L.pad_samplingRank _ _ hrank,
    fun j => (hlate j).1, fun j => (hlate j).2.1⟩
  · rwa [L.pad_rank_sum hmq]
  · intro i
    exact (Real.exp_le_exp.mpr (hRreq.trans
      (pow_le_pow_right₀ (by linarith only [hp]) hpower))).trans (hN i)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

noncomputable def preparedFiniteNestedSourceRequiredLog
    (m cutoff A Cdirect outerDepth innerDepth : ℕ) (constants : ℕ → ℕ)
    (G : Type) [Fintype G] (M count nX : ℕ)
    (Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint : ℝ) : ℝ :=
  let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
  let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
  let Pdetect := preparedFiniteForwardDetectorPolynomial cutoff
  let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
  let kModel : K := preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff
  let sourceU := fun k : K => preparedFiniteForwardPairedSourcePrecision A Cdirect constants
    (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
    (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k) gainLog stageLog
  let modelLog := fun k : K => preparedFiniteForwardWork A constants
    (preparedFiniteNestedForwardAllDegreeStage k).val
    (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k)
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
  let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
  let detectionGain := fun k : K => slicedDetectionGainLog (degree k) (Cdetect k) count
    (pDetect k) (pDetect k) (aDetect k)
  let Pk := fun k : K => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
    (detectionGain k + pDetect k + 4)
  let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
  let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
  let Eprofile := fun k : K => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
  let Prho := fun k : K => 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (Eprofile k) (pDetect k + 2) + 2
  let Ptail := fun k : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (Eprofile k) (pDetect k + 2)
  let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
  let Tmod := fun k : K => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
  let lengthLogs := fun k : K => allocatedAffineLengthLog m D Pscale (Prho k) (Pk k)
    (target k) (pDetect k + 2) (Tmod k)
  let Pseed := allocatedScaleLog (Pscale + ∑ k, lengthLogs k + Pmin + 1)
  let Qw := 2 * Bstruct + 2 * Vlog + 5 * (gainLog + 8) + 24
  let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
    (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
  let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
  let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
    (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
  let Econditional := preparedFiniteNestedSourceProjectionPrecision
    (outerDepth := outerDepth) (innerDepth := innerDepth) (cutoff := cutoff)
    m G count nX A Cdirect constants Bstruct pnum Qstride gainLog stageLog Plate endpoint
  let baseB0 := preparedUniformDegreeProductiveCertificateBudget
    M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
  let Pwidth := 4 * (Plate + 8) ^ 2
  let Bcert := preparedForecastGoodCertificateBudget baseB0 Bstruct Pwidth gainLog Vlog
  let Pgood := preparedForecastGoodAnalyticBudget (preparedCenteredShortForecastSpatialExponent m)
    baseB0 Bstruct Pwidth gainLog Vlog
  let anchorRequired := preparedFiniteScheduleAnchorGoodRequired
    m (Pmaster kModel) Plate Econditional Bcert Pgood Pwidth
  let conditionalRequired := preparedConditionalExcessRequired m Plate Econditional
  let detectorRequired := fun k : K => (preparedModularGeneralDetectorResources
    (preparedModularGeneralDetectorConstants m (degree k)) (degree k + 1) (Pmaster k) Plate).required
  let Rreq := preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff Bstruct
    anchorRequired conditionalRequired detectorRequired
  Rreq

theorem exists_preparedFiniteNestedSourceRequiredLog_power_budget
    (m cutoff A Cdirect outerDepth innerDepth inputPower : ℕ)
    (constants : ℕ → ℕ) (hA : 2 ≤ A) (hcutoff : cutoff ≤ m)
    (hworkDepth : cutoff ≤ innerDepth) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (G : Type) [Fintype G] (M count nX : ℕ)
      {Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint : ℝ},
      2 ≤ Bstruct → pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (M : ℝ) ≤ Bstruct → (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct →
      (Fintype.card G : ℝ) ≤ Bstruct →
      Vlog ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Qσ ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Pmin ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      requestedCoarse ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      endpoint ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      preparedFiniteNestedSourceRequiredLog m cutoff A Cdirect outerDepth innerDepth constants
        G M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint ≤
          (Bstruct + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedFiniteNestedSource_power_budget
    m cutoff A Cdirect outerDepth innerDepth inputPower constants hA hcutoff hworkDepth
  refine ⟨C, hC, ?_⟩
  intro G _ M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint
    hB hnum hstride hg hs hM hcount hnX hG hV hQσ hPmin hcoarse hend
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrequired⟩ :=
    hbound G M count nX hB hnum hstride hg hs hM hcount hnX hG hV hQσ hPmin hcoarse hend
  exact hrequired

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

noncomputable def preparedCanonicalRelativeSourceRequired
    {nX D m : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (s outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    (Bstruct p knob : ℝ) : ℝ :=
  let q := max m s
  let M := preparationCoordinateCap q D (s * D)
  let Jalloc := modularInitialBlockCount q (nX + q * M)
  let G := EnlargedPreparedCommonKernel q Jalloc
  let count := Fintype.card (LayerSamplerVariables G
    (PreparedSamplerContinuous (prep.pad q)) (preparedSamplerTransverse (prep.pad q))
    (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc))
  preparedFiniteNestedSourceRequiredLog q s
    (preparedFiniteNestedSourceExponent q s e Cprimitive Cdirect extra) Cdirect outerDepth innerDepth
    AllocatedExternalCandidateSampler.degreeSourceCountConstants G M count nX Bstruct
    (enlargedPreparedCommonSamplerDimension q M Jalloc) 0 p 0 knob knob knob knob knob

structure PreparedCanonicalRelativeScalarInputs
    {nX m D : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (s : ℕ) (p pRelative Bstruct : ℝ) : Prop where
  hcoord : ∀ j, Fintype.card (prep j).Coord ≤ preparationCoordinateCap m D (m * D)
  hCoord : ∀ j, Fintype.card (prep j).Coord ≤ preparationCoordinateCap (max m s) D (s * D)
  hpRelative : 0 ≤ pRelative
  hpB : pRelative ≤ Bstruct
  hB : 0 ≤ Bstruct
  hp0 : 0 ≤ p
  hpInput : p ≤ pRelative
  hpSource : p ≤ Bstruct
  hnum :
    (enlargedPreparedCommonSamplerDimension (max m s)
      (preparationCoordinateCap (max m s) D (s * D))
      (modularInitialBlockCount (max m s)
        (nX + max m s * preparationCoordinateCap (max m s) D (s * D))) : ℝ) ≤ Bstruct
  hchartBudget : allocatedUniformChartLog
    (preparationCoordinateCap (max m s) D (s * D) : ℝ) + 1 ≤ Bstruct
  hChartExp : Real.exp (allocatedUniformChartLog
    (preparationCoordinateCap (max m s) D (s * D) : ℝ)) ≤ Real.exp Bstruct
  hEarlyRadius : ∀ j,
    Real.exp (6 * pRelative + 35) *
      ((Fintype.card (PreparedSamplerContinuous (prep.pad (max m s)) j) : ℝ) + 1) *
      allocatedCommonProductRadius (max m s) Bstruct Bstruct ≤ 1 / 4

theorem preparedCanonicalRelative_scalarInputs
    {nX m s D : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    {p pRelative Bstruct : ℝ}
    (hsize : prep.Sized D (m * D)) (hms : m ≤ s) (hp : 2 ≤ p)
    (hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (hBrelative : 6 * pRelative + 35 ≤ Bstruct) :
    PreparedCanonicalRelativeScalarInputs prep s p pRelative Bstruct := by
  let q := max m s
  let M := preparationCoordinateCap q D (s * D)
  let Jalloc := modularInitialBlockCount q (nX + q * M)
  have hq : q = s := max_eq_right hms
  have hcoord : ∀ j, Fintype.card (prep j).Coord ≤ preparationCoordinateCap m D (m * D) :=
    fun j => (preparationCoordinateCap_bounds hsize le_rfl j).1
  have hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M := by
    intro j
    exact (hcoord j).trans (preparationCoordinateCap_mono (Nat.le_max_left m s)
      (Nat.mul_le_mul_right D hms))
  have hp0 : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 2).trans hp
  have hpInput : p ≤ pRelative := hstructure.1
  have hpRelative : 0 ≤ pRelative := hp0.trans hpInput
  have hpB : pRelative ≤ Bstruct := by linarith only [hpRelative, hBrelative]
  have hB : 0 ≤ Bstruct := hpRelative.trans hpB
  have hnum : (enlargedPreparedCommonSamplerDimension q M Jalloc : ℝ) ≤ Bstruct := by
    have h := hstructure.2.2.2.2.1
    simpa only [M, Jalloc, hq] using h.trans hpB
  have hchartBudget : allocatedUniformChartLog (M : ℝ) + 1 ≤ Bstruct := by
    have h := hstructure.2.2.2.2.2
    simpa only [M, hq] using h.trans hpB
  have hChartExp : Real.exp (allocatedUniformChartLog (M : ℝ)) ≤ Real.exp Bstruct :=
    Real.exp_le_exp.mpr (by linarith only [hchartBudget])
  exact {
    hcoord := hcoord
    hCoord := hCoord
    hpRelative := hpRelative
    hpB := hpB
    hB := hB
    hp0 := hp0
    hpInput := hpInput
    hpSource := hpInput.trans hpB
    hnum := hnum
    hchartBudget := hchartBudget
    hChartExp := hChartExp
    hEarlyRadius := preparedFiniteNestedSource_relative_radius prep nX M s hCoord hB hnum hBrelative
      (fun _ => Real.exp (6 * pRelative + 35)) (fun _ => (Real.exp_pos _).le) (fun _ => le_rfl) }

theorem preparedCanonicalRelativeSourceRequired_physicalSize
    {nX D m : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (s outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {Bstruct p knob : ℝ} (N : Fin nX → ℕ)
    (hs : 1 ≤ s) (hB : 0 ≤ Bstruct) (hp0 : 0 ≤ p)
    (hpSource : p ≤ Bstruct) (hnXp : (nX : ℝ) ≤ p)
    (hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ)) :
    ∀ i, 4 ≤ Real.exp (-(p + nX + 8)) * (N i : ℝ) := by
  have hA := (preparedFiniteNestedSourceExponent_bounds (max m s) s e Cprimitive Cdirect extra
    (preparedFiniteNestedSourceExponent (max m s) s e Cprimitive Cdirect extra) le_rfl).1
  exact (preparedFiniteNestedSourceRequired_trim_bounds
    (preparedFiniteNestedSourceExponent (max m s) s e Cprimitive Cdirect extra)
    AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth outerDepth s
    Bstruct _ _ _ nX N hA hs hB hpSource (hnXp.trans hpSource) hp0 hN).2.2.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

theorem exists_preparedFiniteNestedCanonicalRequired_power_budget
    (s outerDepth innerDepth cutoff e Cprimitive Cdirect extra earlybasePower : ℕ)
    (constants : ℕ → ℕ) (hworkDepth : cutoff ≤ innerDepth) (hbasePower : 1 ≤ earlybasePower) :
    ∃ requiredPower : ℕ, 2 ≤ requiredPower ∧ ∀ {p : ℝ}, 2 ≤ p →
      ∀ m ≤ s, ∀ (G : Type) [Fintype G] (M count nX : ℕ)
      {pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint : ℝ},
      let q := max m cutoff
      let A := preparedFiniteNestedSourceExponent q cutoff e Cprimitive Cdirect extra
      let Bstruct := (p + 2) ^ earlybasePower
      pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (M : ℝ) ≤ Bstruct → (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct →
      (Fintype.card G : ℝ) ≤ Bstruct → Vlog ∈ Set.Icc 0 Bstruct →
      Qσ ∈ Set.Icc 0 Bstruct → Pmin ∈ Set.Icc 0 Bstruct →
      requestedCoarse ∈ Set.Icc 0 Bstruct → endpoint ∈ Set.Icc 0 Bstruct →
      preparedFiniteNestedSourceRequiredLog q cutoff A Cdirect outerDepth innerDepth constants
        G M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint ≤
          (p + 2) ^ requiredPower := by
  let q := fun i : Fin (s + 1) => max i.val cutoff
  let A := fun i : Fin (s + 1) =>
    preparedFiniteNestedSourceExponent (q i) cutoff e Cprimitive Cdirect extra
  have hA (i : Fin (s + 1)) : 2 ≤ A i :=
    (preparedFiniteNestedSourceExponent_bounds (q i) cutoff e Cprimitive Cdirect extra (A i) le_rfl).1
  let exponent := fun i : Fin (s + 1) => Classical.choose
    (exists_preparedFiniteNestedSourceRequiredLog_power_budget (q i) cutoff (A i) Cdirect
      outerDepth innerDepth 1 constants (hA i) (Nat.le_max_right _ _) hworkDepth)
  let boundPoly : Polynomial ℕ := ∑ i : Fin (s + 1),
    ((Polynomial.X + 2) ^ earlybasePower + 2) ^ exponent i
  obtain ⟨requiredPower, hrequiredPower, hbound⟩ := exists_natPolynomial_fixed_power_budget boundPoly
  refine ⟨requiredPower, hrequiredPower, ?_⟩
  intro p hp m hm G _ M count nX pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint
    q' A' Bstruct hnum hstride hg hs hM hcount hnX hG hV hQσ hPmin hcoarse hend
  let i : Fin (s + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hp0 : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 2).trans hp
  have hB : 2 ≤ Bstruct := by
    have hpower : p + 2 ≤ (p + 2) ^ earlybasePower := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith only [hp] : 1 ≤ p + 2) hbasePower
    exact (by linarith only [hp] : (2 : ℝ) ≤ p + 2).trans hpower
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 Bstruct) :
      x ∈ Set.Icc 0 ((Bstruct + 2) ^ 1) := by
    refine ⟨hx.1, ?_⟩
    simpa only [pow_one] using hx.2.trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  have hlocal := (Classical.choose_spec
    (exists_preparedFiniteNestedSourceRequiredLog_power_budget (q i) cutoff (A i) Cdirect
      outerDepth innerDepth 1 constants (hA i) (Nat.le_max_right _ _) hworkDepth)).2
    G M count nX hB hnum hstride hg hs hM hcount hnX hG
    (lift hV) (lift hQσ) (lift hPmin) (lift hcoarse) (lift hend)
  have hentry : (Bstruct + 2) ^ exponent i ≤ (p + 2) ^ requiredPower := by
    apply le_trans _ (hbound p hp0)
    rw [Polynomial.eval₂_finsetSum]
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin (s + 1) =>
        (((Polynomial.X + 2) ^ earlybasePower + 2) ^ exponent j).eval₂ (Nat.castRingHom ℝ) p)
      (fun j _ => natPolynomial_eval_nonneg _ hp0) (Finset.mem_univ i)
    simpa [Bstruct, Polynomial.eval₂_pow] using hsingle
  exact hlocal.trans hentry

theorem exists_preparedFiniteNestedCanonicalRequired_power_budget_of_inputPower
    (s outerDepth innerDepth cutoff e Cprimitive Cdirect extra earlybasePower inputPower : ℕ)
    (constants : ℕ → ℕ) (hworkDepth : cutoff ≤ innerDepth) (hbasePower : 1 ≤ earlybasePower) :
    ∃ requiredPower : ℕ, 2 ≤ requiredPower ∧ ∀ {p : ℝ}, 2 ≤ p →
      ∀ m ≤ s, ∀ (G : Type) [Fintype G] (M count nX : ℕ)
      {pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint : ℝ},
      let q := max m cutoff
      let A := preparedFiniteNestedSourceExponent q cutoff e Cprimitive Cdirect extra
      let Bstruct := (p + 2) ^ earlybasePower
      pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (M : ℝ) ≤ Bstruct → (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct →
      (Fintype.card G : ℝ) ≤ Bstruct →
      Vlog ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Qσ ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Pmin ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      requestedCoarse ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      endpoint ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      preparedFiniteNestedSourceRequiredLog q cutoff A Cdirect outerDepth innerDepth constants
        G M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint ≤
          (p + 2) ^ requiredPower := by
  let q := fun i : Fin (s + 1) => max i.val cutoff
  let A := fun i : Fin (s + 1) =>
    preparedFiniteNestedSourceExponent (q i) cutoff e Cprimitive Cdirect extra
  have hA (i : Fin (s + 1)) : 2 ≤ A i :=
    (preparedFiniteNestedSourceExponent_bounds (q i) cutoff e Cprimitive Cdirect extra (A i) le_rfl).1
  let exponent := fun i : Fin (s + 1) => Classical.choose
    (exists_preparedFiniteNestedSourceRequiredLog_power_budget (q i) cutoff (A i) Cdirect
      outerDepth innerDepth inputPower constants (hA i) (Nat.le_max_right _ _) hworkDepth)
  let boundPoly : Polynomial ℕ := ∑ i : Fin (s + 1),
    ((Polynomial.X + 2) ^ earlybasePower + 2) ^ exponent i
  obtain ⟨requiredPower, hrequiredPower, hbound⟩ := exists_natPolynomial_fixed_power_budget boundPoly
  refine ⟨requiredPower, hrequiredPower, ?_⟩
  intro p hp m hm G _ M count nX pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint
    q' A' Bstruct hnum hstride hg hs hM hcount hnX hG hV hQσ hPmin hcoarse hend
  let i : Fin (s + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hp0 : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 2).trans hp
  have hB : 2 ≤ Bstruct := by
    have hpower : p + 2 ≤ (p + 2) ^ earlybasePower := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith only [hp] : 1 ≤ p + 2) hbasePower
    exact (by linarith only [hp] : (2 : ℝ) ≤ p + 2).trans hpower
  have hlocal := (Classical.choose_spec
    (exists_preparedFiniteNestedSourceRequiredLog_power_budget (q i) cutoff (A i) Cdirect
      outerDepth innerDepth inputPower constants (hA i) (Nat.le_max_right _ _) hworkDepth)).2
    G M count nX hB hnum hstride hg hs hM hcount hnX hG
    hV hQσ hPmin hcoarse hend
  have hentry : (Bstruct + 2) ^ exponent i ≤ (p + 2) ^ requiredPower := by
    apply le_trans _ (hbound p hp0)
    rw [Polynomial.eval₂_finsetSum]
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin (s + 1) =>
        (((Polynomial.X + 2) ^ earlybasePower + 2) ^ exponent j).eval₂ (Nat.castRingHom ℝ) p)
      (fun j _ => natPolynomial_eval_nonneg _ hp0) (Finset.mem_univ i)
    simpa [Bstruct, Polynomial.eval₂_pow] using hsingle
  exact hlocal.trans hentry

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

 theorem preparedFiniteNestedSourceProjectionPrecision_endpoint_le
    (m cutoff A Cdirect outerDepth innerDepth : ℕ)
    (constants : ℕ → ℕ) (G : Type) [Fintype G] (count nX : ℕ)
    {Bstruct gainLog stageLog : ℝ} (pnum Qstride Plate endpoint : ℝ)
    (hA : 2 ≤ A) (hB : 0 ≤ Bstruct)
    (hg : gainLog ∈ Set.Icc 0 Bstruct) (hs : stageLog ∈ Set.Icc 0 Bstruct) :
    endpoint ≤ preparedFiniteNestedSourceProjectionPrecision
      (outerDepth := outerDepth) (innerDepth := innerDepth) (cutoff := cutoff)
      m G count nX A Cdirect constants Bstruct pnum Qstride gainLog stageLog Plate endpoint := by
  exact preparedNestedFrontProjectionEnvelope_endpoint_le A constants innerDepth
    _ _ _ endpoint hA hB hg hs

 theorem preparedFiniteNestedSourceRequiredLog_endpoint_le
    (m cutoff A Cdirect outerDepth innerDepth : ℕ)
    (constants : ℕ → ℕ) (G : Type) [Fintype G] (M count nX : ℕ)
    {Bstruct gainLog stageLog : ℝ} (pnum Qstride Vlog Qσ Pmin requestedCoarse endpoint : ℝ)
    (hA : 2 ≤ A) (hB : 0 ≤ Bstruct)
    (hg : gainLog ∈ Set.Icc 0 Bstruct) (hs : stageLog ∈ Set.Icc 0 Bstruct) :
    endpoint ≤ preparedFiniteNestedSourceRequiredLog m cutoff A Cdirect outerDepth innerDepth
      constants G M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint := by
  unfold preparedFiniteNestedSourceRequiredLog
  apply preparedFiniteNestedSourceRequired_endpoint_le m A constants innerDepth outerDepth cutoff Bstruct
  exact preparedFiniteNestedSourceProjectionPrecision_endpoint_le m cutoff A Cdirect
    outerDepth innerDepth constants G count nX pnum Qstride _ endpoint hA hB hg hs

theorem preparedCanonicalRelativeSourceRequired_endpoint_le
    {nX D m : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (s outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {Bstruct p : ℝ} (knob : ℝ) (hB : 0 ≤ Bstruct) (hp : p ∈ Set.Icc 0 Bstruct) :
    knob ≤ preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob := by
  unfold preparedCanonicalRelativeSourceRequired
  apply preparedFiniteNestedSourceRequiredLog_endpoint_le
  · exact (preparedFiniteNestedSourceExponent_bounds (max m s) s e Cprimitive Cdirect extra
      (preparedFiniteNestedSourceExponent (max m s) s e Cprimitive Cdirect extra) le_rfl).1
  · exact hB
  · exact hp
  · exact ⟨le_rfl, hB⟩

theorem preparedCanonicalRelativeProjection_endpoint_le
    {Slot : Type*} [Fintype Slot]
    (m cutoff e Cprimitive Cdirect extra innerDepth : ℕ) (constants : ℕ → ℕ)
    (outer inner : Slot → ℕ) (native : Slot → ℝ)
    {Bstruct p : ℝ} (knob : ℝ) (hB : 0 ≤ Bstruct) (hp : p ∈ Set.Icc 0 Bstruct) :
    knob ≤ preparedNestedFrontProjectionEnvelope
      (preparedFiniteNestedSourceExponent m cutoff e Cprimitive Cdirect extra)
      constants innerDepth outer inner native Bstruct p 0 knob := by
  exact preparedNestedFrontProjectionEnvelope_endpoint_le _ constants innerDepth
    outer inner native knob
    (preparedFiniteNestedSourceExponent_bounds m cutoff e Cprimitive Cdirect extra
      (preparedFiniteNestedSourceExponent m cutoff e Cprimitive Cdirect extra) le_rfl).1
    hB hp ⟨le_rfl, hB⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidatePreparedPhysicalConclusion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace CommonKeepPositiveKernelPreparation

variable {P} {p : ℝ} {e : ℕ} (front : P.CommonKeepPositiveKernelPreparation p e)
    {Pivot : Type} [Fintype Pivot]
    {pFamily pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A E A.Path Pivot D Fmark φ marked
      front.keep cost pFamily pLocal pNative r periodCap coverCap Lip)
    (H : Finset A.Path) (hH : H ⊆ front.prep.selected.retained)
    (hsourceChart : F.sourceChart = front.problem.precenterChart front.prep.positive_mass)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬front.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (hscore : ∀ a ∈ H, Real.exp (-positiveKernelPreparationParameter (2 * p)) ≤
      (F.sourceCandidate a).score (fun x => (front.prep.selected.tests x).observable) weight)
    (retained : Finset A.Path) (hsub : retained ⊆ H)
    {selectedMass : ℝ} (hmass : selectedMass ≤ A.law.mass retained)

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

include hH hsourceChart in

theorem conclusion_of_actualNativeQuotient
    (ideal : LieIdeal ℚ L) (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    {dQ : ℕ} (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup), descended x (QuotientGroup.mk
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
      (front.prep.selected.tests x).observable (QuotientGroup.mk g))
    (adapted : (RationalFilteredNilmanifold.optionProduct Q
      (fun j => (F.native j).model)).AdaptedModelData)
    {outputCost : ℝ} (hout : 0 ≤ outputCost)
    (result : (((F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen
      (fun x => (front.prep.selected.tests x).observable) weight
      (Real.exp (-positiveKernelPreparationParameter (2 * p))) hscore
      retained hsub hmass).withKeep front.keep (fun _ => rfl)).adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        ideal hI Q hQ hker descended hrecovery adapted).Conclusion
          outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost)))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp outputCost)
    (hσone : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤
      Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) :
    Nonempty (P.Conclusion (3 * outputCost + 2)
      (Real.exp (-(3 * outputCost + 2))) (Real.exp (-(3 * outputCost + 2)))) := by
  have hcharts (a : A.Path) (ha : a ∈ H) :
      F.sourceChart a = front.prep.selected.problem.chart ⟨a, hH ha⟩ := by
    rw [hsourceChart]
    exact front.problem.precenterChart_mem front.prep.positive_mass a
      (front.prep.selected.subset (hH ha))
  obtain ⟨selected⟩ := F.conclusion_of_actualSourceAdaptedOptionQuotient H
    sourceCenter hpath hcenter hfrozen (fun x => (front.prep.selected.tests x).observable)
    weight (Real.exp (-positiveKernelPreparationParameter (2 * p))) hscore
    front.prep.selected.problem hH hcharts retained hsub hmass
    ideal hI Q hQ hker descended hrecovery adapted result
  exact front.conclusion_of_selected hout selected hweight hσone Cgeo hCgeo
    hchart hsmall hpoly

end CommonKeepPositiveKernelPreparation
end AllocatedExternalCandidateProblem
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
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

section PrimitiveResult
variable {s : ℕ}
variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M s f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    {p : ℝ} {e : ℕ} (source : A.DegreeSourceProfile s p e)
    (data : P₀.PrimitiveFrontQuotientData FmarkNative source)

def PrimitiveFrontQuotientPhysicalTerminalAt (Cgeometry C Cbasis K T : ℕ)
    (hp : 0 ≤ p)
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ FmarkNative.filtration.layer k) : Prop :=
      let F := data.factorFamily hp
      let pFactor := source.front.factorBudget
      let pGeometry := source.front.geometryBudget
      let qVertical := 3 * source.front.familyParameter + 1
      let pGeo := (pGeometry + 2) ^ 2
      let jointGeo := (pGeometry + 3) ^ 2
      let adaptedBudget := (jointGeo + 2) ^ Cgeometry
      let bnd := adaptedBudget + (pGeo + 3) ^ 5 + pGeo + jointGeo + pGeometry + pFactor + 2
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo pFactor
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let stageInput := jointCost + (jointCost + K) ^ K
      let initialShortLog := max ((pFactor + 2 + C) ^ C + 7 * pFactor + 22)
        ((stageInput + 2) ^ T)
      let keepLong := fun i => data.front.keep i ∧ Real.exp initialShortLog ≤ (A.sides i : ℝ)
    ∀ [Nonempty {i // keepLong i}],
      let qCommon := (stageInput + 2) ^ T + (((stageInput + 2) ^ 2 + 2) ^ 63 + 1) + stageInput + 1
      let pProj := max qCommon 0 + adaptedBudget + 1
      let markInput := nativeOptionFixedSourceQuotientMarkInput pGeometry
      let markBudget := (markInput + 2) ^ nativeOptionFixedSourceMarkExponent.{0, 0}
      let pTerminal := (pProj + 2) ^ 4 + markInput + markBudget + jointGeo +
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2
    ∀ (hFastInput : allocatedCandidateCommonFastBudget s pTerminal ≤ source.inner.x)
      (hblocks : (s : ℝ) * (markInput * m) ≤ source.inner.x)
      (hShortInput : max cost initialShortLog ≤
        (source.inner.x + source.inner.Cprimitive) ^ source.inner.Cprimitive)
      (hNativeInput : (pProj + 2) ^ 3 + qCommon ≤
        (source.inner.x + source.inner.Cprimitive) ^ source.inner.Cprimitive)
      (hMassInput : verticalDecompositionBudget qVertical *
        (Fintype.card (KernelProjectionPresentPivot data.front.prep.selected.code) : ℝ) +
        ((qCommon + 2) ^ 5 + qCommon) + source.front.familyParameter ≤ source.inner.gainLog)
      (separation : ℝ)
      (hseparation : certifiedAffineLongSideBound
        (preparedFiniteForwardCumulative source.inner.scheduleExponent
          AllocatedExternalCandidateSampler.degreeSourceCountConstants s source.inner.x) ≤ separation)
      [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
      [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
      [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
      [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)],
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      letI := realification_moduleTopology_t2 data.quotient.basis
      ∃ desc : data.DescendedFamily,
      ∃ geometry : (optionProduct D (fun j => (F.native j).model)).AdaptedMapGeometryData
          (optionProduct data.quotient (fun j => (F.native j).model))
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (lieQuotientMap data.front.prep.nativeQuotientIdeal)) jointGeo adaptedBudget,
      ∃ markGeometry : (optionProduct data.quotient (fun j => (F.native j).model)).FixedSourceAdaptedMarkGeometryData
          (optionProduct FmarkNative (fun j => (F.native j).model)) geometry.target
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (quotientInducedMark data.front.prep.nativeQuotientIdeal φ data.ideal_killed))
          markInput markBudget,
      let hmarkΦ := D.nativeOptionFixedSourceQuotientMark_mem_layer FmarkNative
        data.front.prep.nativeQuotientIdeal data.front.prep.nativeQuotientIdeal_terminal
        data.quotient data.quotient_filtration (fun j => (F.native j).model)
        φ data.ideal_killed hφ geometry.target
      let hMark : ∀ k, (NilpotentLieFiltration.pi (optionFiltrations FmarkNative.filtration
          (fun j => (F.native j).model.filtration))).layer k =
          Submodule.span ℚ (markGeometry.target.basis '' {i | k ≤ markGeometry.target.weight i}) := by
        intro k
        exact FmarkNative.optionAdaptedModel_layers (fun j => (F.native j).model) markGeometry.target k
      F.ActualAdaptedPivotQuotientLongPhysicalTerminal keepLong data.retained P₀.centerLift
        (data.factorFamily_path_eq hp) (fun a _ => data.factorFamily_center_eq hp a)
        (fun a _ i => data.frozen_side a i)
        (fun x => (data.front.prep.selected.tests x).observable) weight
        (Real.exp (-AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)))
        (data.factorFamily_score hp) geometry.source.basis geometry.source.weight
        geometry.source.layers
        (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList
        data.quotient (data.factorFamily_quotient_filtration hp) data.ideal_killed
        (fun x => (desc.tests x).observable) desc.recovery geometry.target
        markGeometry.target.basis markGeometry.target.weight hMark hmarkΦ
        source.inner.scheduleExponent source.inner.Cprimitive source.inner.x separation qVertical qCommon pProj

end PrimitiveResult

theorem exists_primitiveFrontQuotient_actual_physical_terminal
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ Cgeometry C Cbasis K T : ℕ, 2 ≤ Cgeometry ∧ 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M s f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    {p : ℝ} {e : ℕ} (source : A.DegreeSourceProfile s p e)
    (data : P₀.PrimitiveFrontQuotientData FmarkNative source)
    (hp : 0 ≤ p)
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ FmarkNative.filtration.layer k),
      PrimitiveFrontQuotientPhysicalTerminalAt FmarkNative P₀ source data
        Cgeometry C Cbasis K T hp hφ := by
  obtain ⟨Cgeometry, C, Cbasis, K, T, hCgeometry, hC, hCbasis, hK, hT, hterminal⟩ :=
    exists_allocatedExternalCandidateSpatialNativeFamily_actual_physical_terminal s hs
  refine ⟨Cgeometry, C, Cbasis, K, T, hCgeometry, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ _ I E J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A L M _ _ _ _ d D f FmarkNative φ marked _ _ _ _ observable weight
    cost massThreshold scoreThreshold P₀ p e source data hp hφ
  dsimp only [PrimitiveFrontQuotientPhysicalTerminalAt]
  intro _ hFastInput hblocks hShortInput hNativeInput hMassInput separation hseparation _ _ _ _
  let F := data.factorFamily hp
  let pGeometry := source.front.geometryBudget
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 data.quotient.basis
  obtain ⟨desc⟩ := data.exists_descendedFamily
  have bounds := source.front.factorGeometryBudget hp
  refine ⟨desc, ?_⟩
  exact hterminal F bounds.native_vertical bounds.local_vertical bounds.vertical_factor bounds.correlation_factor
      data.retained data.mass_pos (data.factorFamily_correlation_bound hp)
      pGeometry bounds.geometry_two (data.source_geometry_bound hp) (data.mark_geometry_bound hp)
      hφ (data.mark_height_bound hp) (data.native_geometry_bound hp) (data.pivot_card_bound hp)
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList
      data.quotient (data.factorFamily_quotient_filtration hp) data.ideal_killed
      (data.quotient_geometry_bound hp) (data.quotient_projection_bound hp)
      source.inner hFastInput hblocks hShortInput hNativeInput source.front.familyParameter
      data.mass hMassInput separation hseparation
      P₀.centerLift (data.factorFamily_path_eq hp) (fun a _ => data.factorFamily_center_eq hp a)
      (fun a _ i => data.frozen_side a i)
      (fun x => (data.front.prep.selected.tests x).observable) weight
      (Real.exp (-AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)))
      (data.factorFamily_score hp) (fun x => (desc.tests x).observable) desc.recovery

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
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

section PrimitiveResult
variable {s : ℕ}
variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M (s + 1) f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    {p : ℝ} {e : ℕ} (source : A.DegreeSourceProfile (s + 1) p e)
    (data : P₀.PrimitiveFrontQuotientData FmarkNative source)

def PrimitiveFrontQuotientCanonicalPhysicalTerminalAt (Cgeometry C Cbasis K T : ℕ)
    (hp : 0 ≤ p)
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ FmarkNative.filtration.layer k) : Prop :=
      let F := data.factorFamily hp
      let pFactor := source.front.factorBudget
      let pGeometry := source.front.geometryBudget
      let qVertical := 3 * source.front.familyParameter + 1
      let pGeo := (pGeometry + 2) ^ 2
      let jointGeo := (pGeometry + 3) ^ 2
      let adaptedBudget := (jointGeo + 2) ^ Cgeometry
      let bnd := adaptedBudget + (pGeo + 3) ^ 5 + pGeo + jointGeo + pGeometry + pFactor + 2
      let localCost := allocatedFrozenTaggedPairBudget (s + 1) C Cbasis pGeo pFactor
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let stageInput := jointCost + (jointCost + K) ^ K
      let initialShortLog := max ((pFactor + 2 + C) ^ C + 7 * pFactor + 22)
        ((stageInput + 2) ^ T)
      let keepLong := fun i => data.front.keep i ∧ Real.exp initialShortLog ≤ (A.sides i : ℝ)
      let qCommon := (stageInput + 2) ^ T + (((stageInput + 2) ^ 2 + 2) ^ 63 + 1) + stageInput + 1
      let pProj := max qCommon 0 + adaptedBudget + 1
      let markInput := nativeOptionFixedSourceQuotientMarkInput pGeometry
      let markBudget := (markInput + 2) ^ nativeOptionFixedSourceMarkExponent.{0, 0}
      adaptedBudget ≤ source.inner.physicalBudget ∧
      markBudget ≤ source.inner.physicalBudget ∧
      jointGeo ≤ source.inner.physicalBudget ∧
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ source.inner.physicalBudget ∧
      (pProj + 2) ^ 4 ≤ source.inner.physicalBudget ∧
      (pProj + 2) ^ 3 + qCommon ≤ source.inner.physicalBudget ∧
      cost ≤ source.inner.physicalBudget ∧
      (∀ i, ¬keepLong i → (A.sides i : ℝ) ≤ Real.exp source.inner.physicalBudget) ∧
      Real.exp (-source.inner.physicalBudget) ≤
        Real.exp (-AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)) ∧
      Real.exp (-source.inner.physicalBudget) ≤
        Real.exp (-(verticalDecompositionBudget qVertical *
          (Fintype.card (KernelProjectionPresentPivot data.front.prep.selected.code) : ℝ) +
          ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass data.retained ∧
      pGeometry ≤ source.inner.physicalBudget ∧
      source.front.familyParameter ≤ source.inner.physicalBudget ∧
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      letI := realification_moduleTopology_t2 data.quotient.basis
      ∃ desc : data.DescendedFamily,
      ∃ geometry : (optionProduct D (fun j => (F.native j).model)).AdaptedMapGeometryData
          (optionProduct data.quotient (fun j => (F.native j).model))
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (lieQuotientMap data.front.prep.nativeQuotientIdeal)) jointGeo adaptedBudget,
      ∃ markGeometry : (optionProduct data.quotient (fun j => (F.native j).model)).FixedSourceAdaptedMarkGeometryData
          (optionProduct FmarkNative (fun j => (F.native j).model)) geometry.target
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (quotientInducedMark data.front.prep.nativeQuotientIdeal φ data.ideal_killed))
          markInput markBudget,
      let hmarkΦ := D.nativeOptionFixedSourceQuotientMark_mem_layer FmarkNative
        data.front.prep.nativeQuotientIdeal data.front.prep.nativeQuotientIdeal_terminal
        data.quotient data.quotient_filtration (fun j => (F.native j).model)
        φ data.ideal_killed hφ geometry.target
      let hMark : ∀ k, (NilpotentLieFiltration.pi (optionFiltrations FmarkNative.filtration
          (fun j => (F.native j).model.filtration))).layer k =
          Submodule.span ℚ (markGeometry.target.basis '' {i | k ≤ markGeometry.target.weight i}) := by
        intro k
        exact FmarkNative.optionAdaptedModel_layers (fun j => (F.native j).model) markGeometry.target k
      F.ActualAdaptedPivotQuotientLongPhysicalTerminal keepLong data.retained P₀.centerLift
        (data.factorFamily_path_eq hp) (fun a _ => data.factorFamily_center_eq hp a)
        (fun a _ i => data.frozen_side a i)
        (fun x => (data.front.prep.selected.tests x).observable) weight
        (Real.exp (-AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)))
        (data.factorFamily_score hp) geometry.source.basis geometry.source.weight
        geometry.source.layers
        (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList
        data.quotient (data.factorFamily_quotient_filtration hp) data.ideal_killed
        (fun x => (desc.tests x).observable) desc.recovery geometry.target
        markGeometry.target.basis markGeometry.target.weight hMark hmarkΦ
        source.inner.scheduleExponent source.inner.Cprimitive source.inner.x source.inner.separation qVertical qCommon pProj

omit [DecidableEq X] in

theorem PrimitiveFrontQuotientPhysicalTerminalAt.toCanonical
    (Cgeometry C Cbasis K T : ℕ) (hp : 0 ≤ p)
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ FmarkNative.filtration.layer k)
    (hproduce : PrimitiveFrontQuotientPhysicalTerminalAt FmarkNative P₀ source data
      Cgeometry C Cbasis K T hp hφ)
    [Nonempty G] (hcostlt : cost < source.inner.x)
    (hgain : source.inner.x ≤ source.inner.gainLog)
    (hscale : Real.exp source.inner.x ≤ (S.value : ℝ)) :
      let pFactor := source.front.factorBudget
      let pGeometry := source.front.geometryBudget
      let qVertical := 3 * source.front.familyParameter + 1
      let pGeo := (pGeometry + 2) ^ 2
      let jointGeo := (pGeometry + 3) ^ 2
      let adaptedBudget := (jointGeo + 2) ^ Cgeometry
      let bnd := adaptedBudget + (pGeo + 3) ^ 5 + pGeo + jointGeo + pGeometry + pFactor + 2
      let localCost := allocatedFrozenTaggedPairBudget (s + 1) C Cbasis pGeo pFactor
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let stageInput := jointCost + (jointCost + K) ^ K
      let initialShortLog := max ((pFactor + 2 + C) ^ C + 7 * pFactor + 22)
        ((stageInput + 2) ^ T)
      let qCommon := (stageInput + 2) ^ T + (((stageInput + 2) ^ 2 + 2) ^ 63 + 1) + stageInput + 1
      let pProj := max qCommon 0 + adaptedBudget + 1
      let markInput := nativeOptionFixedSourceQuotientMarkInput pGeometry
      let markBudget := (markInput + 2) ^ nativeOptionFixedSourceMarkExponent.{0, 0}
      let pTerminal := (pProj + 2) ^ 4 + markInput + markBudget + jointGeo +
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2
      allocatedCandidateCommonFastBudget (s + 1) pTerminal ≤ source.inner.x →
      ((s + 1 : ℕ) : ℝ) * (markInput * m) ≤ source.inner.x →
      max cost initialShortLog ≤ source.inner.x →
      (pProj + 2) ^ 3 + qCommon ≤ source.inner.x →
      verticalDecompositionBudget qVertical *
        (Fintype.card (KernelProjectionPresentPivot data.front.prep.selected.code) : ℝ) +
        ((qCommon + 2) ^ 5 + qCommon) + source.front.familyParameter ≤ source.inner.x →
      adaptedBudget ≤ source.inner.x → markBudget ≤ source.inner.x →
      jointGeo ≤ source.inner.x → (pProj + 2) ^ 4 ≤ source.inner.x →
      pGeometry ≤ source.inner.x → source.front.familyParameter ≤ source.inner.x →
      PrimitiveFrontQuotientCanonicalPhysicalTerminalAt FmarkNative P₀ source data
        Cgeometry C Cbasis K T hp hφ := by
  intro pFactor pGeometry qVertical pGeo jointGeo adaptedBudget bnd localCost jointCost
    stageInput initialShortLog qCommon pProj markInput markBudget pTerminal
    hfast hblocks hshort hnative hmass hadapted hmark hjoint hprojection hgeometry hfamily
  let keepLong := fun i => data.front.keep i ∧ Real.exp initialShortLog ≤ (A.sides i : ℝ)
  have hfull := source.inner.input_le_physicalBudget
  have hprimitive : source.inner.x ≤
      (source.inner.x + source.inner.Cprimitive) ^ source.inner.Cprimitive := by
    have hC : (1 : ℝ) ≤ source.inner.Cprimitive := Nat.one_le_cast.mpr source.inner.primitive_pos
    have hbase : 1 ≤ source.inner.x + source.inner.Cprimitive := by
      linarith only [source.inner.x_nonneg, hC]
    calc
      _ ≤ source.inner.x + source.inner.Cprimitive := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = (source.inner.x + source.inner.Cprimitive) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hbase source.inner.primitive_pos
  have hlong : initialShortLog ≤ source.inner.x := (le_max_right _ _).trans hshort
  let : Nonempty {i // keepLong i} := data.initialLong_nonempty hcostlt hlong hscale
  change adaptedBudget ≤ source.inner.physicalBudget ∧
    markBudget ≤ source.inner.physicalBudget ∧ jointGeo ≤ source.inner.physicalBudget ∧
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ source.inner.physicalBudget ∧
    (pProj + 2) ^ 4 ≤ source.inner.physicalBudget ∧
    (pProj + 2) ^ 3 + qCommon ≤ source.inner.physicalBudget ∧
    cost ≤ source.inner.physicalBudget ∧
    (∀ i, ¬keepLong i → (A.sides i : ℝ) ≤ Real.exp source.inner.physicalBudget) ∧
    Real.exp (-source.inner.physicalBudget) ≤
      Real.exp (-AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)) ∧
    Real.exp (-source.inner.physicalBudget) ≤
      Real.exp (-(verticalDecompositionBudget qVertical *
        (Fintype.card (KernelProjectionPresentPivot data.front.prep.selected.code) : ℝ) +
        ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass data.retained ∧
    pGeometry ≤ source.inner.physicalBudget ∧
    source.front.familyParameter ≤ source.inner.physicalBudget ∧ _
  refine ⟨hadapted.trans hfull, hmark.trans hfull, hjoint.trans hfull,
    source.inner.variables_input.trans hfull, hprojection.trans hfull, hnative.trans hfull,
    hcostlt.le.trans hfull, ?_, ?_, ?_, hgeometry.trans hfull, hfamily.trans hfull, ?_⟩
  · intro i hi
    exact (data.initialLong_excluded_bound initialShortLog i hi).trans
      (Real.exp_le_exp.mpr (hshort.trans hfull))
  · exact Real.exp_le_exp.mpr (neg_le_neg
      ((source.front.familyBudget hp).projection.trans (hfamily.trans hfull)))
  · calc
      _ ≤ Real.exp (-(verticalDecompositionBudget qVertical *
          (Fintype.card (KernelProjectionPresentPivot data.front.prep.selected.code) : ℝ) +
          ((qCommon + 2) ^ 5 + qCommon))) * Real.exp (-source.front.familyParameter) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        simpa only [neg_add] using neg_le_neg (hmass.trans hfull)
      _ ≤ _ := mul_le_mul_of_nonneg_left data.mass (Real.exp_nonneg _)
  · apply OrdinaryPolynomialPhase.withCanonicalTopology
    intro _ _ _ _
    exact hproduce hfast hblocks (hshort.trans hprimitive) (hnative.trans hprimitive)
      (hmass.trans hgain) source.inner.separation source.inner.affine_floor

end PrimitiveResult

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
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

set_option maxHeartbeats 950000 in
theorem exists_primitiveFrontQuotient_canonical_physical_terminal
    (s : ℕ) :
    ∃ Cgeometry C Cbasis K T Cfit : ℕ,
      2 ≤ Cgeometry ∧ 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧ 2 ≤ Cfit ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Nonempty G] [Fintype X] [DecidableEq X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M (s + 1) f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    {p : ℝ} {e : ℕ} (source : A.DegreeSourceProfile (s + 1) p e)
    (data : P₀.PrimitiveFrontQuotientData FmarkNative source)
    (hp : 0 ≤ p)
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ FmarkNative.filtration.layer k)
    (_hcost : cost ≤ p)
    (_hfit : (source.front.familyParameter + 2) ^ Cfit ≤ source.inner.x)
    (_hgain : source.inner.x ≤ source.inner.gainLog)
    (_hscale : Real.exp source.inner.x ≤ (S.value : ℝ)),
      PrimitiveFrontQuotientCanonicalPhysicalTerminalAt FmarkNative P₀ source data
        Cgeometry C Cbasis K T hp hφ := by
  obtain ⟨Cgeometry, C, Cbasis, K, T, hCgeometry, hC, hCbasis, hK, hT, hterminal⟩ :=
    exists_primitiveFrontQuotient_actual_physical_terminal (s + 1) (by omega)
  obtain ⟨Cfit, hCfit, hbudget⟩ := exists_candidateFrontActual_power_budget (s + 1)
    (positiveKernelNativeDescentExponent (s + 1)) Cgeometry C Cbasis K T
    nativeOptionFixedSourceMarkExponent.{0, 0}
  refine ⟨Cgeometry, C, Cbasis, K, T, Cfit, hCgeometry, hC, hCbasis, hK, hT, hCfit, ?_⟩
  intro m G X _ _ _ _ I E J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A L M _ _ _ _ d D f FmarkNative φ marked _ _ _ _ observable weight
    cost massThreshold scoreThreshold P₀ p e source data hp hφ hcost hfit hgain hscale
  have family := source.front.familyBudget hp
  have hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      source.front.familyParameter := by
    simpa only [Fintype.card_subtype_true] using family.keepCard (fun _ => True)
  obtain ⟨hcap, _, _, _, _, hnative, hmcap, hvCap, _⟩ := source.front.familyCap_bounds hp
  have hcapFamily := (candidateFrontFamilyBounds source.front.familyCap source.front.nativeBudget m
    (Fintype.card (LayerSamplerVariables G I n B)) hcap hnative hmcap hvCap).2.1
  have hlayers : (m : ℝ) ≤ source.front.familyParameter := hmcap.trans hcapFamily
  have hscl := hbudget m source.front.familyParameter family.hpFamily hlayers
    cost (Fintype.card (LayerSamplerVariables G I n B))
    (Fintype.card (KernelProjectionPresentPivot data.front.prep.selected.code))
    source.front.familyParameter (hcost.trans family.cost)
    ⟨Nat.cast_nonneg _, hvariables⟩ ⟨Nat.cast_nonneg _, data.pivot_card⟩ le_rfl
  obtain ⟨_, hfast, hshort, hnativeInput, _, _, hmass, hblocks, hfamily,
    hgeometry, hadapted, hmark, hjoint, hprojection, _⟩ := hscl
  have hcostlt : cost < source.inner.x := by
    have hbase : 1 ≤ source.front.familyParameter + 2 :=
      (by norm_num : (1 : ℝ) ≤ 2).trans (le_add_of_nonneg_left family.hpFamily)
    have hpower : source.front.familyParameter + 2 ≤
        (source.front.familyParameter + 2) ^ Cfit := by
      calc
        _ = (source.front.familyParameter + 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
    exact (lt_of_le_of_lt (hcost.trans family.cost)
      (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 2))).trans_le
      (hpower.trans hfit)
  exact PrimitiveFrontQuotientPhysicalTerminalAt.toCanonical FmarkNative P₀ source data
    Cgeometry C Cbasis K T hp hφ (hterminal FmarkNative P₀ source data hp hφ)
    hcostlt hgain hscale
    (hfast.trans hfit) (hblocks.trans hfit) (hshort.trans hfit) (hnativeInput.trans hfit)
    (hmass.trans hfit) (hadapted.trans hfit) (hmark.trans hfit) (hjoint.trans hfit)
    (hprojection.trans hfit) (hgeometry.trans hfit) (hfamily.trans hfit)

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
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

section PrimitiveResult
variable {s : ℕ}
variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M (s + 1) f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    {p : ℝ} {e : ℕ} (source : A.DegreeSourceProfile (s + 1) p e)
    (data : P₀.PrimitiveFrontQuotientData FmarkNative source)

set_option maxHeartbeats 950000 in
theorem AllocatedExternalCandidateProblem.PrimitiveFrontQuotientData.conclusion_of_canonicalPhysicalTerminal
    {Cgeometry C Cbasis K T : ℕ}
    (hp : 0 ≤ p)
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ FmarkNative.filtration.layer k)
    (hsurj : ∀ k, ∀ y ∈ FmarkNative.filtration.layer k,
      ∃ z ∈ D.filtration.layer k, φ z = y)
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ y ∈ integerBox N, ∃ i, ∀ z,
          ‖observable y z - observable (centers i).val z‖ ≤ accuracy)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      source.inner.recursiveParameter outputCost)
    (houtput : source.inner.recursiveParameter ≤ outputCost)
    (produced : PrimitiveFrontQuotientCanonicalPhysicalTerminalAt FmarkNative P₀ source data
      Cgeometry C Cbasis K T hp hφ) :
    Nonempty (P₀.Conclusion (3 * outputCost + 2)
      (Real.exp (-(3 * outputCost + 2))) (Real.exp (-(3 * outputCost + 2)))) := by
  classical
  let F := data.factorFamily hp
  obtain ⟨hgeometry, hmark, hjoint, hvars, hproj, hnative, hcost, hshort,
    hscore, hmass, hpGeoFull, hfamilyFull, hmodels⟩ := produced
  let quotientTopology := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))
  let quotientAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let quotientSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
    inferInstance
  let quotientT2 := realification_moduleTopology_t2 data.quotient.basis
  let actualQuotientTopology : TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList)) := quotientTopology
  let actualQuotientAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList)) := quotientAdd
  let actualQuotientSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList)) := quotientSMul
  let actualQuotientT2 : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList)) := quotientT2
  obtain ⟨desc, geometry, markGeometry, hphysical⟩ := hmodels
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    (∀ i : Option (KernelProjectionPresentPivot data.front.prep.selected.code),
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList) (fun j => (F.native j).L) i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
    (∀ i : Option (KernelProjectionPresentPivot data.front.prep.selected.code),
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList) (fun j => (F.native j).L) i)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ]
    (∀ i : Option (KernelProjectionPresentPivot data.front.prep.selected.code),
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η
        (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList)
        (fun j => (F.native j).L) i)) :=
    realification_moduleTopology_t2 geometry.target.basis
  have hpFull : p ≤ source.inner.physicalBudget :=
    source.input_inner.trans source.inner.input_le_physicalBudget
  have hweightFull (x) : ‖weight x‖ ≤ Real.exp source.inner.physicalBudget :=
    (hweight x).trans (Real.exp_le_exp.mpr hpFull)
  have hnetFull : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((source.inner.physicalBudget + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ y ∈ integerBox N, ∃ i, ∀ z,
          ‖(desc.tests y).observable z - (desc.tests (centers i).val).observable z‖ ≤ accuracy := by
    apply desc.member_nets
    intro accuracy haccuracy haccuracy1
    obtain ⟨count, hcount, centers, hcenters⟩ := hnet accuracy haccuracy haccuracy1
    refine ⟨count, hcount.trans ?_, centers, hcenters⟩
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log (1 / accuracy) :=
      Real.log_nonneg ((one_le_div haccuracy).mpr haccuracy1)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hpFull]) e
  have hfactorGeo := source.front.factorGeometryBudget hp
  obtain ⟨retained, hsub, hmassRetained, hpos, result⟩ :=
    F.conclusion_of_actualAdaptedPivotQuotientLongPhysicalTerminal
      (scheduleExponent := source.inner.scheduleExponent) (Cprimitive := source.inner.Cprimitive)
      (x := source.inner.x)
      _ data.retained P₀.centerLift (data.factorFamily_path_eq hp)
      (fun a _ => data.factorFamily_center_eq hp a) (fun a _ i => data.frozen_side a i)
      (fun x => (data.front.prep.selected.tests x).observable) weight
      (Real.exp (-AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)))
      (data.factorFamily_score hp)
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList
      data.quotient (data.factorFamily_quotient_filtration hp) data.ideal_killed
      geometry markGeometry hφ hsurj source.inner.x_nonneg
      hgeometry hmark hjoint hvars hproj hnative hcost hshort hweightFull hscore hmass
      outputCost lowerIH houtput desc.tests desc.recovery
      (by linarith only [hfactorGeo.geometry_two]) (data.quotient_geometry_bound hp)
      desc.unit (fun x => (desc.complexity x).mono hfactorGeo.geometry_descent) hnetFull hphysical
  obtain ⟨result⟩ := result
  exact data.front.conclusion_of_actualNativeQuotient F data.retained data.retained_subset
    (data.factorFamily_sourceChart_eq hp) P₀.centerLift (data.factorFamily_path_eq hp)
    (fun a _ => data.factorFamily_center_eq hp a) (fun a _ i => data.frozen_side a i)
    (data.factorFamily_score hp) retained hsub hmassRetained
    data.front.prep.nativeQuotientIdeal data.front.prep.nativeQuotientIdeal_terminal
    data.quotient data.quotient_filtration data.ideal_killed
    (fun x => (desc.tests x).observable) desc.recovery geometry.target
    (source.inner.recursiveParameter_nonneg.trans houtput) result
    (fun x => (hweight x).trans (Real.exp_le_exp.mpr
      (source.input_inner.trans (source.inner.input_le_recursiveParameter.trans houtput))))
    F.hσ1 F.Cgeo F.hCgeo F.hchart F.hsmall F.hpoly

end PrimitiveResult
end
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedFiniteNestedDegreeSourceProfileScalars
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {X₀ J₀ G X : Type} [Fintype G] [Fintype X]
    (prep : RankPreparationFamily X₀ J₀ m)
    {B : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) → Type}
    [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ ((prep j).Coord → ℝ)}
    {b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ ((prep j).Coord → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern
      (Option (LayerSamplerVariables G (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((prep j).Coord)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

local instance nestedDegreeSourceSiteNonempty : Nonempty sampler.Site := sampler.site_nonempty
local notation "countConstants" => degreeSourceCountConstants

variable (outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect M Jalloc : ℕ)
    (Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold : ℝ)

local notation "Slots" => PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
local notation "count" => Fintype.card (LayerSamplerVariables G
    (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B)
local notation "pnum" => (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)
local notation "seed" => candidateNestedForwardSeed exponent countConstants innerDepth
local notation "native" => preparedFiniteNestedSourceNative m G count (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants
    Bstruct pnum Qstride gainLog stageLog Plate
local notation "slotSeed" => preparedFiniteNestedForwardAllDegreeSeed exponent countConstants Bstruct
local notation "slotStage" => preparedFiniteNestedForwardAllDegreeStage
local notation "slotDegree" => preparedFiniteNestedForwardAllDegreeDegree

attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

noncomputable def preparedFiniteNestedDegreeSourceProfile
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p chartLog : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ m) (hdepth : degree ≤ innerDepth)
    (hFrontExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hCapExponent : preparedCommonRadiusDensityCapNestedExponent m ≤ exponent)
    (hInnerExponent : allocatedCandidateForwardScheduleExponent degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent m
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hInnerSlice : allocatedCandidateStageSliceExponent degree m Cprimitive ≤ Cslice)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hnum : pnum ≤ Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (htags : (Fintype.card (X ⊕ (Σ j, (prep j).Coord)) : ℝ) ≤ Bstruct)
    (hvariables : (count : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1) (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (Vtail : Fin m → ℝ≥0) (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Bstruct)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hendpoint : 0 ≤ endpoint)
    (hE : preparedNestedFrontProjectionEnvelope exponent countConstants innerDepth
      (fun k : Slots => (preparedFiniteNestedForwardAllDegreeOuter k).val)
      (fun k : Slots => (slotStage k).val) native
      Bstruct gainLog stageLog endpoint ≤ E)
    (hNative : ∀ k : Slots, sampler.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants
        (slotStage k).val (slotSeed k) gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k) + 8))))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) sampler.integerBox_nonempty).excessMass
        (sampler.law.siteLaw (sampler.physicalBox hξ hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
          (preparedSamplerTransverse prep j) (R j) (Vtail j)) ≤
        6 * positiveProjectionAccuracy E)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j))
    (hτ : τ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hCbound : ∀ j, C j ≤ Real.exp chartLog) (hallow : chartLog + 1 ≤ Bstruct)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m Bstruct Bstruct) :
    sampler.DegreeSourceProfile degree p e := by
  have hA : 2 ≤ exponent :=
    (preparedFiniteForwardFrontProfileExponent_two_le e).trans hFrontExponent
  have hseed0 (o : ℕ) : 0 ≤ seed o Bstruct :=
    candidateNestedForwardSeed_nonneg exponent countConstants innerDepth o hBstruct
  have hseed (o : ℕ) : Bstruct ≤ seed o Bstruct :=
    le_candidateNestedForwardSeed exponent countConstants innerDepth o hA hBstruct
  have hX : (Fintype.card X : ℝ) ≤ Bstruct := by
    have h : Fintype.card X ≤ Fintype.card (X ⊕ (Σ j, (prep j).Coord)) := by
      rw [Fintype.card_sum]
      exact Nat.le_add_right _ _
    exact (Nat.cast_le.mpr h).trans htags
  obtain ⟨_, hI, hn⟩ := enlargedPreparedCommonSampler_dimensions prep Jalloc hM
  have hmnum : m ≤ enlargedPreparedCommonSamplerDimension m M Jalloc := by
    unfold enlargedPreparedCommonSamplerDimension
    omega
  have hcap := prepared_commonRadius_densityCap_nested_bound m exponent hCapExponent
    prep le_rfl M Jalloc hM Bstruct hBstruct hnum Vtail hVtail hprofile
    countConstants innerDepth outerFront.val 0
  have hcapR : 4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
      (preparedSamplerTransverse prep j) (R j) (Vtail j) ≤
      Real.exp (preparedFiniteForwardWork exponent countConstants 0 (seed outerFront.val Bstruct)) := by
    simpa only [hRadius] using hcap
  let kFront : Slots := (outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false)
  let entry := fun k : Slots => preparedFiniteForwardFrontProjectionPrecision
    (preparedFiniteForwardModelPrecision exponent countConstants (slotStage k).val
      (slotSeed k) gainLog stageLog)
    (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k)) (native k)
  have hentry : ∀ k, 0 ≤ entry k := by
    intro k
    have hsk := hseed (preparedFiniteNestedForwardAllDegreeOuter k).val
    exact preparedFiniteForwardFrontProjectionPrecision_nonneg
      (preparedFiniteForward_model_precision_bounds exponent countConstants (slotStage k).val
        (hseed0 _) ⟨hg.1, hg.2.trans hsk⟩ ⟨hs.1, hs.2.trans hsk⟩).1
      (preparedFiniteForwardWork_nonneg exponent countConstants (slotStage k).val (hseed0 _))
  have hprojection : entry kFront ≤ E := by
    have hsingle : entry kFront ≤ ∑ k, entry k :=
      Finset.single_le_sum (fun k _ => hentry k) (Finset.mem_univ kFront)
    have he : endpoint + 1 + ∑ k, entry k ≤ E := hE
    linarith only [hsingle, he, hendpoint]
  have hfrontDetection := hNative kFront
  simp only [kFront, preparedFiniteNestedForwardAllDegreeStage_slot,
    preparedFiniteNestedForwardAllDegreeDegree_slot, preparedFiniteNestedForwardAllDegreeSeed_slot,
    preparedFiniteNestedForwardAllDegreeIsDirect_slot, Fin.val_zero,
    preparedFiniteForwardParameter_zero, preparedFiniteForwardPairedSourcePrecision_model,
    preparedFiniteNestedSourceNative, preparedFiniteNestedSourceMaster_front] at hfrontDetection
  have hfrontProjection := hprojection
  simp only [entry, kFront, preparedFiniteNestedForwardAllDegreeStage_slot,
    preparedFiniteNestedForwardAllDegreeSeed_slot, Fin.val_zero,
    preparedFiniteNestedSourceNative, preparedFiniteNestedForwardAllDegreeDegree_slot,
    preparedFiniteNestedSourceMaster_front, preparedFiniteForwardFrontProjectionPrecision] at hfrontProjection
  let front := sampler.preparedFiniteForwardActualFrontSourceProfile cutoff exponent Cslice Cdirect
    countConstants hFrontExponent hCslice hSliceExponent (hdegree.trans hcutoff)
    (hseed0 _) hpFront ⟨hg.1, hg.2.trans (hseed _)⟩ ⟨hs.1, hs.2.trans (hseed _)⟩
    ⟨hBstruct, hseed _⟩ ⟨Nat.cast_nonneg _, hnum.trans (hseed _)⟩
    ⟨hBstruct, hseed _⟩ ⟨hQstride.1, hQstride.2.trans (hseed _)⟩
    (hvariables.trans (hseed _)) (hX.trans (hseed _)) (hG.trans (hseed _))
    hξ hmargin hcapR hfrontProjection hfrontDetection hexcess
  have hinnerDetection : ∀ r < degree, sampler.NativeDetection r
      ((preparedFiniteForwardParameter exponent countConstants r (seed outerInner.val Bstruct) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true
            (seed outerInner.val Bstruct) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants r (seed outerInner.val Bstruct))))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m r) (r + 1)
        (preparedFiniteForwardActualLocalMaster m G count (Fintype.card X)
          (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants r
          (seed outerInner.val Bstruct) gainLog stageLog Bstruct pnum Bstruct Qstride) Plate).nativeBudget
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants r
        (seed outerInner.val Bstruct) gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants r (seed outerInner.val Bstruct) + 8))) := by
    intro r hr
    have hi : r < innerDepth + 1 := Nat.lt_succ_of_le (hr.le.trans hdepth)
    have hd : r < cutoff + 1 := Nat.lt_succ_of_le (hr.le.trans hdegree)
    simpa only [preparedFiniteNestedForwardAllDegreeStage_slot,
      preparedFiniteNestedForwardAllDegreeDegree_slot, preparedFiniteNestedForwardAllDegreeSeed_slot,
      preparedFiniteNestedForwardAllDegreeIsDirect_slot, preparedFiniteNestedSourceNative,
      preparedFiniteNestedSourceMaster_direct] using
        hNative (outerInner, ⟨r, hi⟩, ⟨r, hd⟩, true)
  let inner := preparedFiniteForwardActualInnerSourceProfile sampler degree cutoff exponent
    Cprimitive Cslice Cdirect (seed outerInner.val Bstruct) gainLog stageLog Bstruct pnum
    Bstruct Qstride Plate rankThreshold (hseed0 _)
    ⟨hg.1, hg.2.trans (hseed _)⟩ ⟨hs.1, hs.2.trans (hseed _)⟩ hprimitive hdegree hcutoff
    ⟨hBstruct, hseed _⟩ ⟨Nat.cast_nonneg _, hnum.trans (hseed _)⟩
    ⟨hBstruct, hseed _⟩ ⟨hQstride.1, hQstride.2.trans (hseed _)⟩
    (hG.trans (hseed _)) hInnerExponent hInnerSlice hinnerDetection
    (htags.trans (hseed _)) ((Nat.cast_le.mpr hmnum).trans (hnum.trans (hseed _)))
    (hvariables.trans (hseed _)) hsize hrank hsampling
  have hstrong : ∀ r < degree, sampler.NativeDetection r
      (allocatedCandidateStageSlice degree m inner.Cprimitive
        (preparedFiniteForwardParameter inner.scheduleExponent countConstants r inner.x))
      (inner.pTest r) (inner.sourceNative r) (Real.exp (-(seed outerInner.val Bstruct)) / 2) := by
    intro r hr
    have hb0 : 0 ≤ preparedFiniteForwardParameter exponent countConstants r
        (seed outerInner.val Bstruct) :=
      preparedFiniteForwardParameter_nonneg exponent countConstants r (hseed0 _)
    have hCtwo : 2 ≤ Cslice :=
      (allocatedCandidateStageSlice_bounds degree m Cprimitive hb0).1.trans hInnerSlice
    have hslice : allocatedCandidateStageSlice degree m Cprimitive
        (preparedFiniteForwardParameter exponent countConstants r (seed outerInner.val Bstruct)) ≤
        (preparedFiniteForwardParameter exponent countConstants r (seed outerInner.val Bstruct) + Cslice) ^ Cslice := by
      unfold allocatedCandidateStageSlice
      apply (pow_le_pow_left₀ (add_nonneg hb0 (Nat.cast_nonneg _))
        (add_le_add le_rfl (Nat.cast_le.mpr hInnerSlice)) _).trans
      exact pow_le_pow_right₀ (by
        have hCtwoReal : (2 : ℝ) ≤ Cslice := Nat.cast_le.mpr hCtwo
        linarith only [hb0, hCtwoReal]) hInnerSlice
    exact AllocatedExternalCandidateSampler.NativeDetection.mono_tests sampler
      (hinnerDetection r hr) hslice le_rfl
      (preparedFiniteForwardFixedCenterThreshold_le_seed_half exponent countConstants r
        hA (hseed0 _) hg.1 hs.1)
  let innerStrong := inner.with_gain_detection (seed outerInner.val Bstruct)
    (hg.2.trans (hseed _)) le_rfl (fun _ => Real.exp (-(seed outerInner.val Bstruct)) / 2)
    (fun _ _ => div_nonneg (Real.exp_nonneg _) (by norm_num)) (fun _ _ => le_rfl) hstrong
  exact sampler.preparedCommonRadiusDegreeSourceProfile front innerStrong hpInner
    hτ hσone hpoly C hC hchart hCbound hallow hBstruct hvariables
    (fun j => (Nat.cast_le.mpr (hI j)).trans hnum)
    (fun j => (Nat.cast_le.mpr (hn j)).trans hnum) hRadius

noncomputable def preparedFiniteNestedDegreeSourceProfile_of_exponent
    (extra : ℕ) (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ}
    {p chartLog : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ m) (hdepth : degree ≤ innerDepth)
    (hExponent : preparedFiniteNestedSourceExponent m cutoff e Cprimitive Cdirect extra ≤ exponent) :=
  let he := preparedFiniteNestedSourceExponent_bounds m cutoff e Cprimitive Cdirect extra exponent hExponent
  let hc := preparedFiniteNestedSourceSliceExponent_bounds m cutoff Cprimitive
  preparedFiniteNestedDegreeSourceProfile prep sampler outerDepth innerDepth cutoff exponent
    Cprimitive (preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive) Cdirect M Jalloc
    Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold outerFront outerInner
    (e := e) (p := p) (chartLog := chartLog) hdegree hcutoff hdepth he.2.2.1 he.2.2.2.1
    (he.2.2.2.2.2 degree hdegree) hc.1 he.2.2.2.2.1 (hc.2 degree hdegree)

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

private theorem nestedSourceFullScalar_and_rec {a b : Prop} {α : Sort*}
    (f : a → b → α) (h : a ∧ b) : And.rec f h = f h.1 h.2 := by
  cases h
  rfl

variable {m : ℕ} {X₀ J₀ G X : Type} [Fintype G] [Fintype X]
    (prep : RankPreparationFamily X₀ J₀ m)
    {B : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) → Type}
    [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ ((prep j).Coord → ℝ)}
    {b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ ((prep j).Coord → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern
      (Option (LayerSamplerVariables G (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((prep j).Coord)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

local instance nestedDegreeSourceFullScalarsSiteNonempty : Nonempty sampler.Site := sampler.site_nonempty
local notation "countConstants" => degreeSourceCountConstants

variable (outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect M Jalloc : ℕ)
    (Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold : ℝ)

local notation "Slots" => PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
local notation "count" => Fintype.card (LayerSamplerVariables G
    (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B)
local notation "pnum" => (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)
local notation "seed" => candidateNestedForwardSeed exponent countConstants innerDepth
local notation "native" => preparedFiniteNestedSourceNative m G count (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants
    Bstruct pnum Qstride gainLog stageLog Plate
local notation "slotSeed" => preparedFiniteNestedForwardAllDegreeSeed exponent countConstants Bstruct
local notation "slotStage" => preparedFiniteNestedForwardAllDegreeStage
local notation "slotDegree" => preparedFiniteNestedForwardAllDegreeDegree

attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

theorem exists_preparedFiniteNestedDegreeSourceProfile_fullScalars
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p chartLog : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ m) (hdepth : degree ≤ innerDepth)
    (hFrontExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hCapExponent : preparedCommonRadiusDensityCapNestedExponent m ≤ exponent)
    (hInnerExponent : allocatedCandidateForwardScheduleExponent degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent m
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hInnerSlice : allocatedCandidateStageSliceExponent degree m Cprimitive ≤ Cslice)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hnum : pnum ≤ Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (htags : (Fintype.card (X ⊕ (Σ j, (prep j).Coord)) : ℝ) ≤ Bstruct)
    (hvariables : (count : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1) (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (Vtail : Fin m → ℝ≥0) (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Bstruct)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hendpoint : 0 ≤ endpoint)
    (hE : preparedNestedFrontProjectionEnvelope exponent countConstants innerDepth
      (fun k : Slots => (preparedFiniteNestedForwardAllDegreeOuter k).val)
      (fun k : Slots => (slotStage k).val) native
      Bstruct gainLog stageLog endpoint ≤ E)
    (hNative : ∀ k : Slots, sampler.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants
        (slotStage k).val (slotSeed k) gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k) + 8))))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) sampler.integerBox_nonempty).excessMass
        (sampler.law.siteLaw (sampler.physicalBox hξ hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
          (preparedSamplerTransverse prep j) (R j) (Vtail j)) ≤
        6 * positiveProjectionAccuracy E)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j))
    (hτ : τ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hCbound : ∀ j, C j ≤ Real.exp chartLog) (hallow : chartLog + 1 ≤ Bstruct)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m Bstruct Bstruct) :
    ∃ P : sampler.DegreeSourceProfile degree p e,
      P.inner.x = seed outerInner.val Bstruct ∧
      P.inner.gainLog = seed outerInner.val Bstruct ∧
      P.front.u = preparedFiniteForwardModelPrecision exponent countConstants 0
        (seed outerFront.val Bstruct) gainLog stageLog ∧
      P.front.pModel = preparedFiniteForwardWork exponent countConstants 0
        (seed outerFront.val Bstruct) ∧
      P.front.nativeBudget = native
        ((outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false) : Slots) ∧
      P.inner.Cprimitive = Cprimitive ∧
      P.inner.scheduleExponent = exponent ∧
      P.inner.Csource = preparedFiniteNestedSourceNativeExponent m cutoff Cdirect := by
  let P := preparedFiniteNestedDegreeSourceProfile prep sampler
    outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect M Jalloc
    Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold outerFront outerInner
    hdegree hcutoff hdepth hFrontExponent hCapExponent hInnerExponent hCslice hSliceExponent
    hInnerSlice hprimitive hBstruct hg hs hQstride hM hnum hG htags hvariables hpFront hpInner
    hξ hmargin Vtail hVtail hprofile hendpoint hE hNative hexcess hsize hrank hsampling
    hτ hσone hpoly C hC hchart hCbound hallow hRadius
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [P, preparedFiniteNestedDegreeSourceProfile,
    nestedSourceFullScalar_and_rec,
    preparedCommonRadiusDegreeSourceProfile, preparedFiniteForwardActualFrontSourceProfile,
    preparedFiniteForwardFrontSourceProfile, preparedFixedCenterFrontSourceProfile,
    InnerSourceProfile.with_gain_detection, InnerSourceProfile.raise_gain,
    preparedFiniteForwardActualInnerSourceProfile, preparedFiniteForwardInnerSourceProfile,
    preparedFiniteNestedSourceNative, preparedFiniteNestedForwardAllDegreeDegree_slot,
    preparedFiniteNestedSourceMaster_front, preparedFiniteNestedSourceNativeExponent]

theorem exists_preparedFiniteNestedDegreeSourceProfile_of_exponent_fullScalars
    (extra : ℕ)
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p chartLog : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ m) (hdepth : degree ≤ innerDepth)
    (hExponent : preparedFiniteNestedSourceExponent m cutoff e Cprimitive Cdirect extra ≤ exponent)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hnum : pnum ≤ Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (htags : (Fintype.card (X ⊕ (Σ j, (prep j).Coord)) : ℝ) ≤ Bstruct)
    (hvariables : (count : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1) (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (Vtail : Fin m → ℝ≥0) (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Bstruct)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hendpoint : 0 ≤ endpoint)
    (hE : preparedNestedFrontProjectionEnvelope exponent countConstants innerDepth
      (fun k : Slots => (preparedFiniteNestedForwardAllDegreeOuter k).val)
      (fun k : Slots => (slotStage k).val) native
      Bstruct gainLog stageLog endpoint ≤ E)
    (hNative : ∀ k : Slots, sampler.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + (preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive)) ^ (preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive))
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants
        (slotStage k).val (slotSeed k) gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k) + 8))))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) sampler.integerBox_nonempty).excessMass
        (sampler.law.siteLaw (sampler.physicalBox hξ hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
          (preparedSamplerTransverse prep j) (R j) (Vtail j)) ≤
        6 * positiveProjectionAccuracy E)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j))
    (hτ : τ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hCbound : ∀ j, C j ≤ Real.exp chartLog) (hallow : chartLog + 1 ≤ Bstruct)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m Bstruct Bstruct) :
    ∃ P : sampler.DegreeSourceProfile degree p e,
      P.inner.x = seed outerInner.val Bstruct ∧
      P.inner.gainLog = seed outerInner.val Bstruct ∧
      P.front.u = preparedFiniteForwardModelPrecision exponent countConstants 0
        (seed outerFront.val Bstruct) gainLog stageLog ∧
      P.front.pModel = preparedFiniteForwardWork exponent countConstants 0
        (seed outerFront.val Bstruct) ∧
      P.front.nativeBudget = native
        ((outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false) : Slots) ∧
      P.inner.Cprimitive = Cprimitive ∧
      P.inner.scheduleExponent = exponent ∧
      P.inner.Csource = preparedFiniteNestedSourceNativeExponent m cutoff Cdirect := by
  have he := preparedFiniteNestedSourceExponent_bounds m cutoff e Cprimitive Cdirect extra exponent hExponent
  have hc := preparedFiniteNestedSourceSliceExponent_bounds m cutoff Cprimitive
  exact exists_preparedFiniteNestedDegreeSourceProfile_fullScalars prep sampler
    outerDepth innerDepth cutoff exponent Cprimitive
    (preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive) Cdirect M Jalloc
    Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold outerFront outerInner
    hdegree hcutoff hdepth he.2.2.1 he.2.2.2.1 (he.2.2.2.2.2 degree hdegree)
    hc.1 he.2.2.2.2.1 (hc.2 degree hdegree)
    hprimitive hBstruct hg hs hQstride hM hnum hG htags hvariables hpFront hpInner
    hξ hmargin Vtail hVtail hprofile hendpoint hE hNative hexcess hsize hrank hsampling
    hτ hσone hpoly C hC hchart hCbound hallow hRadius

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

private theorem nestedSourceScalar_and_rec {a b : Prop} {α : Sort*}
    (f : a → b → α) (h : a ∧ b) : And.rec f h = f h.1 h.2 := by
  cases h
  rfl

variable {m : ℕ} {X₀ J₀ G X : Type} [Fintype G] [Fintype X]
    (prep : RankPreparationFamily X₀ J₀ m)
    {B : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) → Type}
    [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ ((prep j).Coord → ℝ)}
    {b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ ((prep j).Coord → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern
      (Option (LayerSamplerVariables G (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((prep j).Coord)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

local instance nestedDegreeSourceScalarsSiteNonempty : Nonempty sampler.Site := sampler.site_nonempty
local notation "countConstants" => degreeSourceCountConstants

variable (outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect M Jalloc : ℕ)
    (Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold : ℝ)

local notation "Slots" => PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
local notation "count" => Fintype.card (LayerSamplerVariables G
    (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) B)
local notation "pnum" => (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)
local notation "seed" => candidateNestedForwardSeed exponent countConstants innerDepth
local notation "native" => preparedFiniteNestedSourceNative m G count (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants
    Bstruct pnum Qstride gainLog stageLog Plate
local notation "slotSeed" => preparedFiniteNestedForwardAllDegreeSeed exponent countConstants Bstruct
local notation "slotStage" => preparedFiniteNestedForwardAllDegreeStage
local notation "slotDegree" => preparedFiniteNestedForwardAllDegreeDegree

attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

theorem exists_preparedFiniteNestedDegreeSourceProfile_scalars
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p chartLog : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ m) (hdepth : degree ≤ innerDepth)
    (hFrontExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hCapExponent : preparedCommonRadiusDensityCapNestedExponent m ≤ exponent)
    (hInnerExponent : allocatedCandidateForwardScheduleExponent degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent m
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hInnerSlice : allocatedCandidateStageSliceExponent degree m Cprimitive ≤ Cslice)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hnum : pnum ≤ Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (htags : (Fintype.card (X ⊕ (Σ j, (prep j).Coord)) : ℝ) ≤ Bstruct)
    (hvariables : (count : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1) (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (Vtail : Fin m → ℝ≥0) (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Bstruct)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hendpoint : 0 ≤ endpoint)
    (hE : preparedNestedFrontProjectionEnvelope exponent countConstants innerDepth
      (fun k : Slots => (preparedFiniteNestedForwardAllDegreeOuter k).val)
      (fun k : Slots => (slotStage k).val) native
      Bstruct gainLog stageLog endpoint ≤ E)
    (hNative : ∀ k : Slots, sampler.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants
        (slotStage k).val (slotSeed k) gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k) + 8))))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) sampler.integerBox_nonempty).excessMass
        (sampler.law.siteLaw (sampler.physicalBox hξ hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
          (preparedSamplerTransverse prep j) (R j) (Vtail j)) ≤
        6 * positiveProjectionAccuracy E)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j))
    (hτ : τ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hCbound : ∀ j, C j ≤ Real.exp chartLog) (hallow : chartLog + 1 ≤ Bstruct)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m Bstruct Bstruct) :
    ∃ P : sampler.DegreeSourceProfile degree p e,
      P.inner.x = seed outerInner.val Bstruct ∧
      P.inner.gainLog = seed outerInner.val Bstruct ∧
      P.front.u = preparedFiniteForwardModelPrecision exponent countConstants 0
        (seed outerFront.val Bstruct) gainLog stageLog ∧
      P.front.pModel = preparedFiniteForwardWork exponent countConstants 0
        (seed outerFront.val Bstruct) ∧
      P.front.nativeBudget = native
        ((outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false) : Slots) := by
  let P := preparedFiniteNestedDegreeSourceProfile prep sampler
    outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect M Jalloc
    Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold outerFront outerInner
    hdegree hcutoff hdepth hFrontExponent hCapExponent hInnerExponent hCslice hSliceExponent
    hInnerSlice hprimitive hBstruct hg hs hQstride hM hnum hG htags hvariables hpFront hpInner
    hξ hmargin Vtail hVtail hprofile hendpoint hE hNative hexcess hsize hrank hsampling
    hτ hσone hpoly C hC hchart hCbound hallow hRadius
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [P, preparedFiniteNestedDegreeSourceProfile,
    nestedSourceScalar_and_rec,
    preparedCommonRadiusDegreeSourceProfile, preparedFiniteForwardActualFrontSourceProfile,
    preparedFiniteForwardFrontSourceProfile, preparedFixedCenterFrontSourceProfile,
    InnerSourceProfile.with_gain_detection, InnerSourceProfile.raise_gain,
    preparedFiniteForwardActualInnerSourceProfile, preparedFiniteForwardInnerSourceProfile,
    preparedFiniteNestedSourceNative, preparedFiniteNestedForwardAllDegreeDegree_slot,
    preparedFiniteNestedSourceMaster_front]

theorem exists_preparedFiniteNestedDegreeSourceProfile_of_exponent_scalars
    (extra : ℕ)
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p chartLog : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ m) (hdepth : degree ≤ innerDepth)
    (hExponent : preparedFiniteNestedSourceExponent m cutoff e Cprimitive Cdirect extra ≤ exponent)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hnum : pnum ≤ Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (htags : (Fintype.card (X ⊕ (Σ j, (prep j).Coord)) : ℝ) ≤ Bstruct)
    (hvariables : (count : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1) (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (Vtail : Fin m → ℝ≥0) (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Bstruct)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hendpoint : 0 ≤ endpoint)
    (hE : preparedNestedFrontProjectionEnvelope exponent countConstants innerDepth
      (fun k : Slots => (preparedFiniteNestedForwardAllDegreeOuter k).val)
      (fun k : Slots => (slotStage k).val) native
      Bstruct gainLog stageLog endpoint ≤ E)
    (hNative : ∀ k : Slots, sampler.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + (preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive)) ^ (preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive))
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants
        (slotStage k).val (slotSeed k) gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k) + 8))))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) sampler.integerBox_nonempty).excessMass
        (sampler.law.siteLaw (sampler.physicalBox hξ hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
          (preparedSamplerTransverse prep j) (R j) (Vtail j)) ≤
        6 * positiveProjectionAccuracy E)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j))
    (hτ : τ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hCbound : ∀ j, C j ≤ Real.exp chartLog) (hallow : chartLog + 1 ≤ Bstruct)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m Bstruct Bstruct) :
    ∃ P : sampler.DegreeSourceProfile degree p e,
      P.inner.x = seed outerInner.val Bstruct ∧
      P.inner.gainLog = seed outerInner.val Bstruct ∧
      P.front.u = preparedFiniteForwardModelPrecision exponent countConstants 0
        (seed outerFront.val Bstruct) gainLog stageLog ∧
      P.front.pModel = preparedFiniteForwardWork exponent countConstants 0
        (seed outerFront.val Bstruct) ∧
      P.front.nativeBudget = native
        ((outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false) : Slots) := by
  have he := preparedFiniteNestedSourceExponent_bounds m cutoff e Cprimitive Cdirect extra exponent hExponent
  have hc := preparedFiniteNestedSourceSliceExponent_bounds m cutoff Cprimitive
  exact exists_preparedFiniteNestedDegreeSourceProfile_scalars prep sampler
    outerDepth innerDepth cutoff exponent Cprimitive
    (preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive) Cdirect M Jalloc
    Bstruct gainLog stageLog Qstride Plate E endpoint rankThreshold outerFront outerInner
    hdegree hcutoff hdepth he.2.2.1 he.2.2.2.1 (he.2.2.2.2.2 degree hdegree)
    hc.1 he.2.2.2.2.1 (hc.2 degree hdegree)
    hprimitive hBstruct hg hs hQstride hM hnum hG htags hvariables hpFront hpInner
    hξ hmargin Vtail hVtail hprofile hendpoint hE hNative hexcess hsize hrank hsampling
    hτ hσone hpoly C hC hchart hCbound hallow hRadius

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteNestedForwardCanonicalFixedCenterSource
noncomputable section
namespace OAI

section

namespace Erdos3

theorem unconditionedSpatialTrimFraction_inv_pow_bound {p : ℝ} {d : ℕ}
    (hp : 2 ≤ p) (hd : (d : ℝ) ≤ p) :
    (unconditionedSpatialTrimFraction d (Real.exp (-p)))⁻¹ ≤
      Real.exp ((p + 2) ^ 3) := by
  apply (unconditionedSpatialTrimFraction_inv_exp_bound hd).trans
  apply Real.exp_le_exp.mpr
  have hs : 16 ≤ (p + 2) ^ 2 := by nlinarith
  have hm := mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ p + 2)
  nlinarith

theorem unconditionedSpatialTrimFraction_exp_bounds {p : ℝ} {d : ℕ}
    (hp : 2 ≤ p) (hd : (d : ℝ) ≤ p) :
    let τ := unconditionedSpatialTrimFraction d (Real.exp (-p))
    0 < τ ∧ τ ≤ 1 / 2 ∧ (d : ℝ) * τ ≤ 1 / 2 ∧
      τ⁻¹ ≤ Real.exp ((p + 2) ^ 3) := by
  have hsurplus : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨hτ, hhalf, hdim⟩ :=
    unconditionedSpatialTrimFraction_bounds d (Real.exp_pos _) hsurplus
  refine ⟨hτ, hhalf, ?_, unconditionedSpatialTrimFraction_inv_pow_bound hp hd⟩
  linarith

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators

theorem preparedUniformDegreeDirectLate_extra_le
    (Pmaster Pscale Pphysical coarseTarget extraLate : ℝ) :
    extraLate ≤ preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget extraLate :=
  (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

theorem preparedFiniteScheduleDirectLate_extra_le_sum
    {Stage : Type*} [Fintype Stage] (k₀ : Stage)
    (Pmaster Pphysical : Stage → ℝ) (Pscale coarseTarget extraLate : ℝ)
    (hmaster : ∀ k, 0 ≤ Pmaster k) :
    extraLate ≤ ∑ k, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget extraLate := by
  apply (preparedUniformDegreeDirectLate_extra_le (Pmaster k₀) Pscale
    (Pphysical k₀) coarseTarget extraLate).trans
  exact Finset.single_le_sum
    (f := fun k => preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget extraLate)
    (fun k _ => (hmaster k).trans (le_max_left _ _)) (Finset.mem_univ k₀)

theorem preparedFiniteScheduleScale_le_exp_late
    {Stage : Type*} [Fintype Stage] (k₀ : Stage)
    (Pmaster Pphysical : Stage → ℝ) (Pscale coarseTarget extraLate scale : ℝ)
    (hmaster : ∀ k, 0 ≤ Pmaster k) (hscale : scale ≤ Real.exp extraLate) :
    scale ≤ Real.exp (∑ k, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget extraLate) :=
  hscale.trans (Real.exp_le_exp.mpr (preparedFiniteScheduleDirectLate_extra_le_sum
    k₀ Pmaster Pphysical Pscale coarseTarget extraLate hmaster))

theorem preparedFiniteSchedule_kernel_input_le
    (I G : Type*) [Fintype I] [Fintype G] {R : ℝ} (hR : 0 ≤ R) :
    R ≤ scalarKernelLogarithmicBudget I G R := by
  let base : ℝ := 10 + (Fintype.card I : ℝ) + Fintype.card G +
    Fintype.card G * (Fintype.card I + 1) + R
  have hI : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have hcross : (0 : ℝ) ≤ Fintype.card G * (Fintype.card I + 1) := by positivity
  have hbase : 1 ≤ base := by dsimp only [base]; linarith only [hI, hG, hcross, hR]
  have hRbase : R ≤ base := by dsimp only [base]; linarith only [hI, hG, hcross]
  have hcube : base ≤ base ^ 3 := le_self_pow₀ hbase (by norm_num)
  have hproduct : (0 : ℝ) ≤ (Fintype.card G : ℝ) *
      (Fintype.card I + 1) * Fintype.card I := by positivity
  have hfactor : (1 : ℝ) ≤ 4 + 3 * ((Fintype.card G : ℝ) *
      (Fintype.card I + 1) * Fintype.card I) := by linarith only [hproduct]
  have hinner : 0 ≤ 16 * base ^ 3 + 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hfactor hinner
  rw [scalarKernelLogarithmicBudget_eq]
  change R ≤ 2 * ((4 + 3 * ((Fintype.card G : ℝ) *
    (Fintype.card I + 1) * Fintype.card I)) * (16 * base ^ 3 + 2)) + 8
  linarith only [hRbase, hcube, hmul, hbase]

theorem preparedFiniteForwardPairedSourcePrecision_gain_lower
    (A Cdirect : ℕ) (constants : ℕ → ℕ) (stage : ℕ) (direct : Bool)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    gainLog ≤ preparedFiniteForwardPairedSourcePrecision A Cdirect constants stage direct
      x gainLog stageLog := by
  have hsource := preparedFiniteForwardPairedSourcePrecision_model_lower
    A Cdirect constants stage direct hx hg hs
  have hprefix := (preparedFiniteForward_prefix_bounds A constants stage hx).2.1
  have hwork := preparedFiniteForwardWork_nonneg A constants stage hx
  dsimp only [preparedFiniteForwardModelPrecision] at hsource
  linarith only [hsource, hprefix, hwork, hs.1]

theorem preparedFiniteScheduleLocalPhysical_gain
    (m nX count degree Cdetect : ℕ) (G : Type*) [Fintype G]
    {u pModel gainLog Qstride : ℝ}
    (hu : 0 ≤ u) (hmodel : 0 ≤ pModel) (hgain : gainLog ≤ u) (hstride : 0 ≤ Qstride) :
    let pDetect := allocatedModelTestLog u pModel
    let pGain := slicedDetectionGainLog degree Cdetect count pDetect pDetect
      (2 * u + 4 * pModel + 7)
    let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G (pGain + pDetect + 4)
    gainLog + (nX : ℝ) + 8 ≤ preparedFiniteScheduleLocalPhysical m nX count Qstride Pk := by
  intro pDetect pGain Pk
  have hdetect : 0 ≤ pDetect := by dsimp only [pDetect, allocatedModelTestLog]; positivity
  have hgainDetect : 0 ≤ pGain := slicedDetectionGainLog_nonneg degree Cdetect count
    hdetect hdetect (by positivity)
  have hinput : 0 ≤ pGain + pDetect + 4 := by positivity
  have hkernel := preparedFiniteSchedule_kernel_input_le (Fin (degree + 1)) G hinput
  have hm : (0 : ℝ) ≤ (m + 2 : ℕ) := Nat.cast_nonneg _
  have hcount : (0 : ℝ) ≤ count := Nat.cast_nonneg _
  change pGain + pDetect + 4 ≤ Pk at hkernel
  dsimp only [preparedFiniteScheduleLocalPhysical]
  dsimp only [pDetect, allocatedModelTestLog] at hkernel
  linarith only [hkernel, hm, hcount, hgainDetect, hgain, hu, hmodel, hstride]

theorem preparedFiniteScheduleLocalPhysical_tau_inv
    (m nX count degree Cdetect : ℕ) (G : Type*) [Fintype G]
    {u pModel gainLog Qstride : ℝ}
    (hu : 0 ≤ u) (hmodel : 0 ≤ pModel) (hgain : gainLog ≤ u) (hstride : 0 ≤ Qstride) :
    let pDetect := allocatedModelTestLog u pModel
    let pGain := slicedDetectionGainLog degree Cdetect count pDetect pDetect
      (2 * u + 4 * pModel + 7)
    let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G (pGain + pDetect + 4)
    (Real.exp (-(gainLog + (nX : ℝ) + 8)))⁻¹ ≤
      Real.exp (preparedFiniteScheduleLocalPhysical m nX count Qstride Pk) := by
  intro pDetect pGain Pk
  rw [Real.exp_neg, inv_inv]
  exact Real.exp_le_exp.mpr (preparedFiniteScheduleLocalPhysical_gain
    m nX count degree Cdetect G hu hmodel hgain hstride)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ} (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
variable (τ u p forecastCap : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]

variable (Good : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

variable (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget extraRequired : ℝ)
local notation "r" => preparedModularGeneralDetectorResources
  (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate
local notation "Ctail" =>
  (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap

theorem allocatedExternalCandidatePreparedGood_of_model
    (hGoodModel : SharedWidthPreparedCenteredForecastModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget extraRequired)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart)
    {E : ℝ}
    (hτ : 0 < τ) (hτInv : τ⁻¹ ≤ Real.exp Pphysical)
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog uSource pModel) (allocatedModelTestLog uSource pModel) (α / 2))
      Pphysical coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ i, Real.exp (max
      (max (r).required ((max (r).Pproj E + preparedCenteredMarginalExponent m) ^
        preparedCenteredMarginalExponent m)) extraRequired) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : Real.exp (max
      (max (r).required ((max (r).Pproj E + preparedCenteredMarginalExponent m) ^
        preparedCenteredMarginalExponent m)) extraRequired) ≤ Rrank)
    (hCells : cells.Nonempty)
    (A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hmem τ ξ stride cells) :
    (∀ z, Measurable (fun center => (A.law center).weight z)) ∧
      Good poly hmem (allocatedExternalCandidateWidths B U basis S N τ ξ) (A 0).bases A.law := by
  obtain ⟨hN, hbases, _hbox, hmass, _hnormalizer, _hmargin,
      hnormalizerCenter, hweight, hGood, _hmodel⟩ :=
    hGoodModel hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff hτ hτInv hτHalf hτDim hξ hξSmall hξLate
      cells poly hp hmem hsize hrank hRank hCells
  exact A.measurable_good_of_prepared hbases
    (narrowTrimmedSpatialWidths_pos (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0))
      hτ hξ N hN)
    hmass (fun center => (hnormalizerCenter center).2.2.1) (Good poly hmem) hweight hGood

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedScalarFiniteScheduleLocalPhysical_model_add
    (q nX count degree Cdetect : ℕ) (G : Type*) [Fintype G]
    {sourceU modelLog : ℝ} (hsource : 0 ≤ sourceU) (hmodel : 0 ≤ modelLog) :
    let pDetect := allocatedModelTestLog sourceU modelLog
    let pGain := slicedDetectionGainLog degree Cdetect count pDetect pDetect
      (2 * sourceU + 4 * modelLog + 7)
    let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G
      (pGain + pDetect + 4)
    modelLog + (nX : ℝ) + 8 ≤ preparedFiniteScheduleLocalPhysical q nX count 0 Pk := by
  intro pDetect pGain Pk
  have hdetect : 0 ≤ pDetect := by
    dsimp only [pDetect, allocatedModelTestLog]
    positivity
  have hgain : 0 ≤ pGain := slicedDetectionGainLog_nonneg degree Cdetect count
    hdetect hdetect (by positivity)
  have hinput : 0 ≤ pGain + pDetect + 4 := by positivity
  have hkernel := preparedFiniteSchedule_kernel_input_le (Fin (degree + 1)) G hinput
  change pGain + pDetect + 4 ≤ Pk at hkernel
  have hq : (0 : ℝ) ≤ (q + 2 : ℕ) := Nat.cast_nonneg _
  have hcount : (0 : ℝ) ≤ count := Nat.cast_nonneg _
  dsimp only [preparedFiniteScheduleLocalPhysical]
  dsimp only [pDetect, allocatedModelTestLog] at hkernel
  linarith only [hkernel, hgain, hq, hcount, hsource, hmodel]

theorem preparedScalarFiniteScheduleLocalPhysical_model
    (q nX count degree Cdetect : ℕ) (G : Type*) [Fintype G]
    {sourceU modelLog : ℝ} (hsource : 0 ≤ sourceU) (hmodel : 0 ≤ modelLog) :
    let pDetect := allocatedModelTestLog sourceU modelLog
    let pGain := slicedDetectionGainLog degree Cdetect count pDetect pDetect
      (2 * sourceU + 4 * modelLog + 7)
    let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G
      (pGain + pDetect + 4)
    modelLog ≤ preparedFiniteScheduleLocalPhysical q nX count 0 Pk := by
  intro pDetect pGain Pk
  have h := preparedScalarFiniteScheduleLocalPhysical_model_add
    q nX count degree Cdetect G hsource hmodel
  change modelLog + (nX : ℝ) + 8 ≤
    preparedFiniteScheduleLocalPhysical q nX count 0 Pk at h
  have hnX : (0 : ℝ) ≤ nX := Nat.cast_nonneg _
  linarith only [h, hnX]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForwardWork_cubic_lower
    (A : ℕ) (constants : ℕ → ℕ) (stage : ℕ) {p seed : ℝ}
    (hp : 2 ≤ p) (hA : 3 ≤ A) (hseed : p ≤ seed) :
    (p + 2) ^ 3 ≤ preparedFiniteForwardWork A constants stage seed := by
  have hseed0 : 0 ≤ seed := by linarith
  have hparam := le_preparedFiniteForwardParameter A constants stage hseed0
  have hAreal : (3 : ℝ) ≤ A := by exact_mod_cast hA
  rw [preparedFiniteForwardWork_eq]
  calc
    (p + 2) ^ 3 ≤ (preparedFiniteForwardParameter A constants stage seed + A) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hA

theorem preparedScalarFiniteScheduleLocalPhysical_exp_trim
    (q nX count degree Cdetect A stage : ℕ) (G : Type*) [Fintype G]
    (constants : ℕ → ℕ) {p seed sourceU : ℝ}
    (hp : 2 ≤ p) (hX : (nX : ℝ) ≤ p) (hA : 3 ≤ A)
    (hseed : p ≤ seed) (hsource : 0 ≤ sourceU) :
    let modelLog := preparedFiniteForwardWork A constants stage seed
    let pDetect := allocatedModelTestLog sourceU modelLog
    let gain := slicedDetectionGainLog degree Cdetect count pDetect pDetect
      (2 * sourceU + 4 * modelLog + 7)
    let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G (gain + pDetect + 4)
    let τ := unconditionedSpatialTrimFraction nX (Real.exp (-p))
    τ⁻¹ ≤ Real.exp (preparedFiniteScheduleLocalPhysical q nX count 0 Pk) ∧
      τ ≤ 1 / 2 ∧ (nX : ℝ) * τ ≤ 1 / 2 := by
  intro modelLog pDetect gain Pk τ
  obtain ⟨_, hhalf, hdim, hinv⟩ := unconditionedSpatialTrimFraction_exp_bounds hp hX
  have hmodel : 0 ≤ modelLog :=
    preparedFiniteForwardWork_nonneg A constants stage (by linarith)
  have hdom : modelLog ≤ preparedFiniteScheduleLocalPhysical q nX count 0 Pk :=
    preparedScalarFiniteScheduleLocalPhysical_model q nX count degree Cdetect G hsource hmodel
  refine ⟨hinv.trans (Real.exp_le_exp.mpr (?_)), hhalf, hdim⟩
  exact (preparedFiniteForwardWork_cubic_lower A constants stage hp hA hseed).trans hdom

theorem preparedScalarFiniteScheduleLocalPhysical_nested_exp_trim
    (q nX count degree Cdetect A stage innerDepth outer : ℕ)
    (G : Type*) [Fintype G] (constants : ℕ → ℕ)
    {p Bstruct sourceU : ℝ}
    (hp : 2 ≤ p) (hX : (nX : ℝ) ≤ p) (hA : 3 ≤ A)
    (hB : p ≤ Bstruct) (hsource : 0 ≤ sourceU) :
    let seed := candidateNestedForwardSeed A constants innerDepth outer Bstruct
    let modelLog := preparedFiniteForwardWork A constants stage seed
    let pDetect := allocatedModelTestLog sourceU modelLog
    let gain := slicedDetectionGainLog degree Cdetect count pDetect pDetect
      (2 * sourceU + 4 * modelLog + 7)
    let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G (gain + pDetect + 4)
    let τ := unconditionedSpatialTrimFraction nX (Real.exp (-p))
    τ⁻¹ ≤ Real.exp (preparedFiniteScheduleLocalPhysical q nX count 0 Pk) ∧
      τ ≤ 1 / 2 ∧ (nX : ℝ) * τ ≤ 1 / 2 := by
  apply preparedScalarFiniteScheduleLocalPhysical_exp_trim
    q nX count degree Cdetect A stage G constants hp hX hA
  · exact hB.trans (le_candidateNestedForwardSeed A constants innerDepth outer
      (by omega) (by linarith))
  · exact hsource

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX M : ℕ} {X₀ J₀ : Type}

set_option maxHeartbeats 950000 in
theorem allocatedExternalPreparedProductiveCenter_of_model
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    {Q : Fin m → Type} [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (B0 gainLog gain Pgood : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (Pprod : ℝ)
    (hGoodModel : SharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface
      prep U b hR hσ S selection stride N Pdetect uSource pModel pSlice
      Vtail τ u p forecastCap hb o bW μ
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding Pprod)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart)
    {E : ℝ}
    (hτ : 0 < τ) (hτInv : τ⁻¹ ≤ Real.exp Pphysical)
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (layerSamplerDegree (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))) selection
      (allocatedDetectedKernelCutoff 0 (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        Pdetect (allocatedModelTestLog uSource pModel) (allocatedModelTestLog uSource pModel) (forecastAugmentedUnitThreshold u p (Real.exp (pSlice * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))) (max 1 (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j))) forecastCap / 2))
      Pphysical coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ i, Real.exp (max
      (max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate)).required ((max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate)).Pproj E + preparedCenteredMarginalExponent m) ^
        preparedCenteredMarginalExponent m)) (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
        ((Pprod + preparedModularGeneralProductivityExponent m) ^
          preparedModularGeneralProductivityExponent m))) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : Real.exp (max
      (max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate)).required ((max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate)).Pproj E + preparedCenteredMarginalExponent m) ^
        preparedCenteredMarginalExponent m)) (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
        ((Pprod + preparedModularGeneralProductivityExponent m) ^
          preparedModularGeneralProductivityExponent m))) ≤ Rrank)
    (hCells : cells.Nonempty)
    (A : AllocatedExternalCandidateSamplerFamily (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S hb o hR hσ
      N poly hmem τ ξ stride cells)
    (test : (Fin nX → ℝ) → ℝ)
    (htest : ∀ x, |test x| ≤ 1) (hgain : Real.exp (-gainLog) ≤ gain)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) :
    PreparedCenteredProductiveGoodCenterConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hmem stride
      (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N τ ξ) (A 0).bases
      gainLog gain Qgood spatialEmbedding A.law N test := by
  obtain ⟨hweight, hgood, hproductive⟩ :=
    allocatedExternalCandidatePreparedGood_of_model
      (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ) (Good := _)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
        ((Pprod + preparedModularGeneralProductivityExponent m) ^
          preparedModularGeneralProductivityExponent m)) hGoodModel
      hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff hτ hτInv hτHalf hτDim hξ hξSmall hξLate
      cells poly hp hmem hsize hrank hRank hCells A
  exact preparedCenteredProductiveGoodCenter (m := m) (nX := nX) (M := M)
    prep U b S bW hb o hR hσ μ poly hmem stride
    (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N τ ξ) (A 0).bases
    gainLog gain Qgood spatialEmbedding A.law N test hweight hgood hproductive htest hgain hmean

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX M : ℕ} {X₀ J₀ : Type}
variable (prep : RankPreparationFamily X₀ J₀ m)
noncomputable local instance productiveFixedSourceFinDecidableEq : DecidableEq (Fin nX) := Classical.decEq _
variable (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
variable (basis : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U basis R σ)
variable {Stage : Type} (degree : Stage → ℕ)
variable (selection : ∀ k, Fin (degree k + 1) ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))))
variable (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable (sourceU modelLog sliceLog α : Stage → ℝ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]

set_option maxHeartbeats 950000 in
theorem exists_preparedFiniteScheduleProductiveFixedCenterSource
    (kAnchor : Stage)
    (Pchart Qstride : ℝ) (Pmaster : Stage → ℝ) (Plate : ℝ)
    (Pphysical : Stage → ℝ) (coarseTarget : ℝ) (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDirectSourceAvailability
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride (Pmaster k) Plate (pGain k) (Pphysical k) coarseTarget)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {Pscale D target Pk Prho pRadius E : ℝ}
    (scalar : PreparedUniformDegreeDirectScalarBounds m (degree kAnchor) nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      (sampledSupportedSlicedDetectionConstant (degree kAnchor) Pdetect)
      Pchart Pscale D target Pk Prho Qstride (Pmaster kAnchor) Plate (pGain kAnchor)
      (Pphysical kAnchor) coarseTarget pRadius (sourceU kAnchor) (modelLog kAnchor) (sliceLog kAnchor))
    (geometryAt : PreparedUniformDegreeGeometryAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U basis S (degree kAnchor)
      (sampledSupportedSlicedDetectionConstant (degree kAnchor) Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog (sourceU kAnchor) (modelLog kAnchor))
      pRadius (2 * sourceU kAnchor + 4 * modelLog kAnchor + 7) (pGain kAnchor))
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hαLower : ∀ k, Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2)
    (hαHalfOne : ∀ k, α k / 2 ≤ 1)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart)
    (hτ : 0 < τ) (hτInv : ∀ k, τ⁻¹ ≤ Real.exp (Pphysical k))
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ∀ k, ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (layerSamplerDegree (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))) (selection k)
      (allocatedDetectedKernelCutoff (degree k) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        Pdetect (allocatedModelTestLog (sourceU k) (modelLog k))
        (allocatedModelTestLog (sourceU k) (modelLog k)) (α k / 2))
      (Pphysical k) coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ k i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : ∀ k, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).required ≤ Rrank)
    (hsizeConditional : ∀ i, Real.exp (preparedConditionalExcessRequired m Plate E) ≤ (N i : ℝ))
    (hRankConditional : Real.exp (preparedConditionalExcessRequired m Plate E) ≤ Rrank)
    (hCells : cells.Nonempty)
    (hdimension : ∀ k, (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
    (selectionProductive : Fin (0 + 1) ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))))
    (sourceProductive modelProductive sliceProductive uProductive pProductive forecastProductive : ℝ)
    (PmasterProductive pGainProductive PphysicalProductive : ℝ)
    (B0 gainLog gain Pgood : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (Pprod : ℝ)
    (hProductiveSource : SharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface
      prep U basis hR hσ S selectionProductive stride N Pdetect sourceProductive modelProductive sliceProductive
      Vtail τ uProductive pProductive forecastProductive hb o bW μ
      Pchart Qstride PmasterProductive Plate pGainProductive PphysicalProductive coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding Pprod)
    (hτInvProductive : τ⁻¹ ≤ Real.exp PphysicalProductive)
    (hξSmallProductive : ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (layerSamplerDegree (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))) selectionProductive
      (allocatedDetectedKernelCutoff 0 (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        Pdetect (allocatedModelTestLog sourceProductive modelProductive) (allocatedModelTestLog sourceProductive modelProductive) (forecastAugmentedUnitThreshold uProductive pProductive (Real.exp (sliceProductive * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))) (max 1 (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j))) forecastProductive / 2))
      PphysicalProductive coarseTarget)
    (hsizeProductive : ∀ i, Real.exp (max
      (max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) PmasterProductive Plate)).required ((max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) PmasterProductive Plate)).Pproj E + preparedCenteredMarginalExponent m) ^
        preparedCenteredMarginalExponent m)) (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
        ((Pprod + preparedModularGeneralProductivityExponent m) ^
          preparedModularGeneralProductivityExponent m))) ≤ (N i : ℝ))
    (hRankProductive : Real.exp (max
      (max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) PmasterProductive Plate)).required ((max ((preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) PmasterProductive Plate)).Pproj E + preparedCenteredMarginalExponent m) ^
        preparedCenteredMarginalExponent m)) (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
        ((Pprod + preparedModularGeneralProductivityExponent m) ^
          preparedModularGeneralProductivityExponent m))) ≤ Rrank)
    (test : (Fin nX → ℝ) → ℝ)
    (htest : ∀ x, |test x| ≤ 1) (hgain : Real.exp (-gainLog) ≤ gain)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ)))
    : ∃ hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i,
    ∃ A : AllocatedExternalCandidateSamplerFamily (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U basis S hb o hR hσ N poly hmem τ ξ stride cells,
      PreparedCenteredProductiveGoodCenterReadyConclusion (m := m) (nX := nX) (M := M)
        prep U basis S bW hb o hR hσ μ poly hmem stride
        (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U basis S N τ ξ) (A 0).bases
        gainLog gain Qgood spatialEmbedding A.law N test (fun center =>
    (∀ k, (A center).NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
      letI : Nonempty (A center).Site := (A center).site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) (A center).integerBox_nonempty).excessMass
        ((A center).law.siteLaw ((A center).physicalBox
          ((hξSmall kAnchor).trans (min_le_left _ _)) hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤
          6 * positiveProjectionAccuracy E) := by
  obtain ⟨hmargin, A, hdetect, hexcess⟩ :=
    exists_preparedFiniteScheduleFixedCenterSource
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := basis) (hR := hR) (hσ := hσ) (S := S)
      (degree := degree) (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU) (modelLog := modelLog) (sliceLog := sliceLog)
      (α := α) (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      kAnchor Pchart Qstride Pmaster Plate Pphysical coarseTarget pGain hAvailable μ ν
      scalar geometryAt hSLate hαLower hαHalfOne hstride hstrideBound
      C hC hCbound hchart Cforward hforward hForward hVtail hVactual hprofile hcutoff
      hτ hτInv hτHalf hτDim hξ hξSmall hξLate cells poly hp hmem hsize hrank hRank
      hsizeConditional hRankConditional hCells hdimension
  have hdec : productiveFixedSourceFinDecidableEq = instDecidableEqFin nX := Subsingleton.elim _ _
  have hmeanProductive := hmean
  rw [hdec] at hmeanProductive
  have hselected := allocatedExternalPreparedProductiveCenter_of_model
    (m := m) (nX := nX) (M := M) prep U basis hR hσ S selectionProductive stride N Pdetect
    sourceProductive modelProductive sliceProductive Vtail τ uProductive pProductive forecastProductive
    hb o bW μ Pchart Qstride PmasterProductive Plate pGainProductive PphysicalProductive coarseTarget
    B0 gainLog gain Pgood Qgood spatialEmbedding Pprod hProductiveSource
    hstride hstrideBound C hC hCbound hchart Cforward hforward hForward hVtail hVactual hprofile hcutoff
    hτ hτInvProductive hτHalf hτDim hξ hξSmallProductive hξLate cells poly hp hmem
    hsizeProductive hrank hRankProductive hCells A test htest hgain hmeanProductive
  refine ⟨hmargin, A, ?_⟩
  apply preparedCenteredProductiveGoodCenter_with_ready
    (m := m) (nX := nX) (M := M) prep U basis S bW hb o hR hσ μ poly hmem stride
    (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U basis S N τ ξ) (A 0).bases
    gainLog gain Qgood spatialEmbedding A.law N test _ hselected
  intro center
  exact ⟨fun k => hdetect k center, hexcess center⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
variable {nX : ℕ}
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteNestedForwardProductiveFixedCenterSource
    {m M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m) (outerDepth innerDepth cutoff : ℕ)
    [∀ j : Fin (max m cutoff), DecidableEq (RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse (prep.pad (max m cutoff))) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ)
    (Vtail : Fin (max m cutoff) → ℝ≥0)

    (Q : Fin (max m cutoff) → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    (A Cslice Cdirect : ℕ) (stageCountConstant : ℕ → ℕ)
    (hA : 2 ≤ A) (hSliceExponent : Cslice + 1 ≤ A)
    (Bstruct Qstride forecastCap stageLog Econditional : ℝ)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < max m cutoff) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin (max m cutoff) → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Bstruct)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin (max m cutoff) → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Bstruct)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Bstruct)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) (Fin nX) stride))
    (hCells : cells.Nonempty)
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (Rrank : ℝ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (test : (Fin nX → ℝ) → ℝ) (htest : ∀ x, |test x| ≤ 1)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) :
    let Pdetect := preparedFiniteForwardDetectorPolynomial cutoff
    let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
    let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let kModel : K := preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff
    let sourceU := fun k : K =>
      preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant
        (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork A stageCountConstant
      (preparedFiniteNestedForwardAllDegreeStage k).val
      (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k)
    let sliceLog := fun k : K =>
      (preparedFiniteForwardParameter A stageCountConstant (preparedFiniteNestedForwardAllDegreeStage k).val
        (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) + Cslice) ^ Cslice
    let u := preparedFiniteForwardModelPrecision A stageCountConstant innerDepth
      (candidateNestedForwardSeed A stageCountConstant innerDepth outerDepth Bstruct) gainLog stageLog
    let p := preparedFiniteForwardWork A stageCountConstant innerDepth
      (candidateNestedForwardSeed A stageCountConstant innerDepth outerDepth Bstruct)
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension (max m cutoff) M (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))
    let R : Fin (max m cutoff) → ℝ := fun _ => allocatedCommonProductRadius (max m cutoff) Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog (max m cutoff) Bstruct Bstruct
    let D := allocatedComparisonDimension (max m cutoff) pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical (max m cutoff) nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) Qstride (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun s : K => target s + D * (((max m cutoff) * 2 ^ ((max m cutoff) + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope (max m cutoff) D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => (((max m cutoff) + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog (max m cutoff) D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) * (nX + (max m cutoff) * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    let α := fun k : K => Real.exp (-(2 * preparedFiniteForwardModelPrecision A stageCountConstant
      (preparedFiniteNestedForwardAllDegreeStage k).val
      (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) gainLog stageLog +
      4 * modelLog k + 8))
    let baseB0 := preparedUniformDegreeProductiveCertificateBudget M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
    let Pwidth := 4 * (Plate + 8) ^ 2
    let Bcert := preparedForecastGoodCertificateBudget baseB0 Bstruct Pwidth gainLog Vlog
    let Pgood := preparedForecastGoodAnalyticBudget (preparedCenteredShortForecastSpatialExponent (max m cutoff))
      baseB0 Bstruct Pwidth gainLog Vlog
    let anchorRequired := preparedFiniteScheduleAnchorGoodRequired (max m cutoff) (Pmaster kModel) Plate Econditional Bcert Pgood Pwidth
    let conditionalRequired := preparedConditionalExcessRequired (max m cutoff) Plate Econditional
    let detectorRequired := fun k : K => (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants (max m cutoff) (degree k)) (degree k + 1) (Pmaster k) Plate).required
    let Rreq := preparedFiniteNestedSourceRequired A stageCountConstant innerDepth outerDepth cutoff Bstruct
      anchorRequired conditionalRequired detectorRequired
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    (∀ i, Real.exp Rreq ≤ (N i : ℝ)) → Real.exp Rreq ≤ Rrank →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) («I» := (PreparedSamplerContinuous (prep.pad (max m cutoff)))) («n» := (preparedSamplerTransverse (prep.pad (max m cutoff)))) («J» := (fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds (max m cutoff) (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff)))
          (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection (max m cutoff)
            (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) (degree k) (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff) k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection (max m cutoff)
            (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) (degree k)
              (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff) k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := (max m cutoff)) (nX := nX) (M := M) (prep := (prep.pad (max m cutoff))) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood ∧
      ∃ (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
        (Acandidate : AllocatedExternalCandidateSamplerFamily (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S hb o hR (fun _ => hσ)
          N poly hmem τ (Real.exp (-Plate)) stride cells)
        (hξone : Real.exp (-Plate) ≤ 1),
      PreparedCenteredProductiveGoodCenterReadyConclusion (m := (max m cutoff)) (nX := nX) (M := M)
        (prep.pad (max m cutoff)) U b S bW hb o hR (fun _ => hσ) μ poly hmem stride
        (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S N τ (Real.exp (-Plate))) (Acandidate 0).bases
        gainLog gain Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX) Acandidate.law N test
        (fun center =>
          letI : DecidableEq (Fin nX) := Classical.decEq _
          (∀ k : K, (Acandidate center).NativeDetection (degree k) (sliceLog k)
            (Pdetect.eval₂ (Nat.castRingHom ℝ) (pDetect k))
            (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
              (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
          letI : Nonempty (Acandidate center).Site := (Acandidate center).site_nonempty
          (FiniteProbabilityWeights.uniformFinset (integerBox N) (Acandidate center).integerBox_nonempty).excessMass
            ((Acandidate center).law.siteLaw ((Acandidate center).physicalBox hξone hmargin))
            (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤
              6 * positiveProjectionAccuracy Econditional) := by
  intro Pdetect K degree Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ α baseB0 Pwidth Bcert Pgood
    anchorRequired conditionalRequired detectorRequired Rreq hnum hWexp hCtail hForecastCap hForecastCapP
    hNrequired hRankRequired
  have sourceResult :
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) («I» := (PreparedSamplerContinuous (prep.pad (max m cutoff)))) («n» := (preparedSamplerTransverse (prep.pad (max m cutoff)))) («J» := (fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds (max m cutoff) (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff)))
          (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection (max m cutoff)
            (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) (degree k) (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff) k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection (max m cutoff)
            (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) (degree k)
              (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff) k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := (max m cutoff)) (nX := nX) (M := M) (prep := (prep.pad (max m cutoff))) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
    exact exists_preparedFiniteNestedForwardAllDegreePaddedProductiveSource
      prep outerDepth innerDepth cutoff U b stride N Pdetect Vtail Q hb o bW ν μ μrows
      A Cslice Cdirect stageCountConstant hA hSliceExponent Bstruct Qstride forecastCap stageLog
      Qσ Qw Pmin requestedCoarse gainLog gain Vlog Lmin Qgood hm hnX hCoord hB hstage
      hQstride hQσ hQw hPmin hLmin hg hVlog hQgood hQexp hgain hnChart hgChart
      hnum hWexp hCtail hForecastCap hForecastCapP
  obtain ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, hdirect, hdegreeModel, hproductive⟩ :=
    sourceResult
  have hseedLower (k : K) : Bstruct ≤ preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k :=
    le_preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant hA hB k
  have hseed (k : K) : 0 ≤ preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k := hB.trans (hseedLower k)
  have hseedGain (k : K) : gainLog ∈ Set.Icc 0 (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) :=
    ⟨hg, hgChart.trans (hseedLower k)⟩
  have hseedStage (k : K) : stageLog ∈ Set.Icc 0 (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) :=
    ⟨hstage.1, hstage.2.trans (hseedLower k)⟩
  have hαLower (k : K) : Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2 :=
    preparedFiniteForwardFixedCenterThreshold_lower A Cdirect stageCountConstant
      (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
      (hseed k) (hseedGain k) (hseedStage k)
  have hαHalfOne (k : K) : α k / 2 ≤ 1 :=
    preparedFiniteForwardFixedCenterThreshold_half_le_one A stageCountConstant
      (preparedFiniteNestedForwardAllDegreeStage k).val (hseed k) (hseedGain k) (hseedStage k)
  let selection := (fun k : K => enlargedPreparedCommonCanonicalSelection (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) (degree k) (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff) k))
  have hξSmall (k : K) := preparedFiniteScheduleDirectWidth
    (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S (selection k) Pdetect (Cdetect k) rfl
    Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
    (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)
    (α k / 2) (hscalar k) (hgeometry k) (hαLower k)
  have hξ : 0 < Real.exp (-Plate) := Real.exp_pos _
  have hξLate : (Real.exp (-Plate))⁻¹ ≤ Real.exp Plate := by simp only [Real.exp_neg, inv_inv, le_refl]
  have hξone : Real.exp (-Plate) ≤ 1 := sharedWidthPreparedChoice_le_one
    ((hscalar kModel).master_nonneg.trans (hscalar kModel).late)
  have hSLate : (S.value : ℝ) ≤ Real.exp Plate := by
    exact hS.trans (Real.exp_le_exp.mpr (preparedFiniteScheduleDirectLate_extra_le_sum
      kModel Pmaster Pphysical Pscale coarseTarget (allocatedWitnessScaleLog Pseed Qw)
      (fun k => (hscalar k).master_nonneg)))
  obtain ⟨_, hτ, hτHalf, hτDim, _, hτBudget, _⟩ := preparedEarlySpatialWidth nX hg
  have hτInv (k : K) : τ⁻¹ ≤ Real.exp (Pphysical k) := by
    apply hτBudget
    exact preparedFiniteScheduleLocalPhysical_gain (max m cutoff) nX (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))))
      (degree k) (Cdetect k)
      (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
      (hscalar k).u_master.1 (hscalar k).model_master.1
      (preparedFiniteForwardPairedSourcePrecision_gain_lower A Cdirect stageCountConstant
        (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (hseed k) (hseedGain k) (hseedStage k)) hQstride
  have hcount : ((Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) : ℝ) ≤ Bstruct :=
    (Nat.cast_le.mpr (enlargedPreparedCommonSampler_dimensions (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))
      (prep.pad_coordinate_card_le hCoord)).1).trans hnum
  have hdimension (k : K) : ((Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (pDetect k) := by
    have hwork := preparedFiniteForward_shiftedPower_le_work A 1 stageCountConstant
      (preparedFiniteNestedForwardAllDegreeStage k).val hA (by omega : 1 ≤ A) (hseed k)
    have hseedWork : preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k ≤ modelLog k := by
      have := hwork
      simp only [pow_one, Nat.cast_one] at this
      linarith only [this]
    exact (hcount.trans (hseedLower k)).trans (hseedWork.trans
      (preparedFiniteForwardDetectorPolynomial_stage_bounds cutoff A Cdirect stageCountConstant
        (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (hseed k) (hseedGain k) (hseedStage k)).1)
  have hu : 0 ≤ u := (preparedFiniteForward_model_precision_bounds A stageCountConstant innerDepth
    (hseed kModel) (hseedGain kModel) (hseedStage kModel)).1
  have hpModel : 0 ≤ p := (hscalar kModel).model_master.1
  have hsourceModel : sourceU kModel = u + 2 * p + 1 := by
    change preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant innerDepth false
      (candidateNestedForwardSeed A stageCountConstant innerDepth outerDepth Bstruct) gainLog stageLog = _
    rw [preparedFiniteForwardPairedSourcePrecision_model]
    rfl
  have hsliceModel : sliceLog kModel * (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) ≤ p :=
    (preparedFiniteForward_controlled_slice_bounds A Cslice stageCountConstant innerDepth (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))))
      hA hSliceExponent (hseed kModel) (hcount.trans (hseedLower kModel))).2.2
  have hmodel := hdegreeModel kModel u p forecastCap hsourceModel hu hpModel hsliceModel hCtail hForecastCap hForecastCapP
  rw [hsourceModel] at hmodel
  have hξProductive := (sharedWidthNormalizedTuplePreparedChoice
    (fun _ : Unit => 1)
    (fun _ => allocatedDetectedKernelCutoff 0 (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) Pdetect
      (allocatedModelTestLog (u + 2 * p + 1) (modelLog kModel))
      (allocatedModelTestLog (u + 2 * p + 1) (modelLog kModel))
      (forecastAugmentedUnitThreshold u p (Real.exp (sliceLog kModel * (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))))))
        (max 1 (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j))) forecastCap / 2))
    (fun _ => enlargedPreparedCommonCanonicalSelection (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) 0 (Nat.zero_le _))
    (fun _ => Pphysical kModel) (fun _ => coarseTarget) Plate
    (fun _ => hmodel.2)).2.2 ()
  obtain ⟨⟨hGoodSize, hGoodRank⟩, ⟨hConditionalSize, hConditionalRank⟩, hDirectFloors, _⟩ :=
    preparedFiniteNestedSourceRequired_size_rank A stageCountConstant innerDepth outerDepth cutoff Bstruct
      anchorRequired conditionalRequired detectorRequired N Rrank hNrequired hRankRequired
  obtain ⟨hmargin, Acandidate, hready⟩ :=
    exists_preparedFiniteScheduleProductiveFixedCenterSource
      (m := (max m cutoff)) (nX := nX) (M := M) (prep := (prep.pad (max m cutoff))) (E := Econditional)
      (U := U) (basis := b) (hR := hR) (hσ := fun _ => hσ) (S := S)
      (degree := degree) (selection := selection) (stride := stride) (N := N) (Pdetect := Pdetect)
      (sourceU := sourceU) (modelLog := modelLog) (sliceLog := sliceLog) (α := α)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (bW := bW)
      kModel Bstruct Qstride Pmaster Plate Pphysical coarseTarget detectionGain
      (fun k => preparedScheduledDirectSourceAvailability_decidableTransport (hdirect k)) μ ν
      (hscalar kModel) (preparedUniformDegreeGeometryAt_decidableTransport (hgeometry kModel)) hSLate hαLower hαHalfOne hstride hstrideBound
      C hC hCbound hchart Cforward hforward hForward hVtail hVactual hprofile hcutoff
      hτ hτInv hτHalf hτDim hξ hξSmall hξLate cells poly hp hmem
      (fun k => (hDirectFloors k).1) hrank (fun k => (hDirectFloors k).2)
      hConditionalSize hConditionalRank hCells hdimension
      (enlargedPreparedCommonCanonicalSelection (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) 0 (Nat.zero_le _))
      (u + 2 * p + 1) (modelLog kModel) (sliceLog kModel) u p forecastCap
      (Pmaster kModel) (detectionGain kModel) (Pphysical kModel)
      Bcert gainLog gain Pgood Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX) Pwidth
      hproductive (hτInv kModel) hξProductive hGoodSize hGoodRank test htest hgain
      (by
        have hdec : productiveFixedSourceFinDecidableEq (nX := nX) = instDecidableEqFin nX :=
          Subsingleton.elim _ _
        rw [hdec]
        exact hmean)
  exact ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, hdirect, hdegreeModel, hproductive,
    hmargin, Acandidate, hξone, hready⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
variable {nX : ℕ}
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteNestedForwardCanonicalFixedCenterSource
    {m M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m) (outerDepth innerDepth cutoff : ℕ)
    [∀ j : Fin (max m cutoff), DecidableEq (RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse (prep.pad (max m cutoff))) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ)
    (Vtail : Fin (max m cutoff) → ℝ≥0)

    (Q : Fin (max m cutoff) → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    (e Cprimitive Cdirect extra : ℕ) (stageCountConstant : ℕ → ℕ)
    (Bstruct Qstride stageLog Econditional : ℝ)
    (Qσ Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < max m cutoff) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin (max m cutoff) → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Bstruct)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin (max m cutoff) → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Bstruct)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Bstruct)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vtail j)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) (Fin nX) stride))
    (hCells : cells.Nonempty)
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (Rrank : ℝ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (test : (Fin nX → ℝ) → ℝ) (htest : ∀ x, |test x| ≤ 1)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) :
    let A := preparedFiniteNestedSourceExponent (max m cutoff) cutoff e Cprimitive Cdirect extra
    let Cslice := preparedFiniteNestedSourceSliceExponent (max m cutoff) cutoff Cprimitive
    let forecastCap : ℝ := 1
    let Qw := 2 * Bstruct + 2 * Vlog + 5 * (gainLog + 8) + 24
    let Pdetect := preparedFiniteForwardDetectorPolynomial cutoff
    let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
    let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let kModel : K := preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff
    let sourceU := fun k : K =>
      preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant
        (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork A stageCountConstant
      (preparedFiniteNestedForwardAllDegreeStage k).val
      (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k)
    let sliceLog := fun k : K =>
      (preparedFiniteForwardParameter A stageCountConstant (preparedFiniteNestedForwardAllDegreeStage k).val
        (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) + Cslice) ^ Cslice
    let u := preparedFiniteForwardModelPrecision A stageCountConstant innerDepth
      (candidateNestedForwardSeed A stageCountConstant innerDepth outerDepth Bstruct) gainLog stageLog
    let p := preparedFiniteForwardWork A stageCountConstant innerDepth
      (candidateNestedForwardSeed A stageCountConstant innerDepth outerDepth Bstruct)
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension (max m cutoff) M (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))
    let R : Fin (max m cutoff) → ℝ := fun _ => allocatedCommonProductRadius (max m cutoff) Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog (max m cutoff) Bstruct Bstruct
    let D := allocatedComparisonDimension (max m cutoff) pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical (max m cutoff) nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))))) Qstride (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun s : K => target s + D * (((max m cutoff) * 2 ^ ((max m cutoff) + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope (max m cutoff) D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => (((max m cutoff) + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog (max m cutoff) D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) * (nX + (max m cutoff) * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    let α := fun k : K => Real.exp (-(2 * preparedFiniteForwardModelPrecision A stageCountConstant
      (preparedFiniteNestedForwardAllDegreeStage k).val
      (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct k) gainLog stageLog +
      4 * modelLog k + 8))
    let baseB0 := preparedUniformDegreeProductiveCertificateBudget M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
    let Pwidth := 4 * (Plate + 8) ^ 2
    let Bcert := preparedForecastGoodCertificateBudget baseB0 Bstruct Pwidth gainLog Vlog
    let Pgood := preparedForecastGoodAnalyticBudget (preparedCenteredShortForecastSpatialExponent (max m cutoff))
      baseB0 Bstruct Pwidth gainLog Vlog
    let anchorRequired := preparedFiniteScheduleAnchorGoodRequired (max m cutoff) (Pmaster kModel) Plate Econditional Bcert Pgood Pwidth
    let conditionalRequired := preparedConditionalExcessRequired (max m cutoff) Plate Econditional
    let detectorRequired := fun k : K => (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants (max m cutoff) (degree k)) (degree k + 1) (Pmaster k) Plate).required
    let Rreq := preparedFiniteNestedSourceRequired A stageCountConstant innerDepth outerDepth cutoff Bstruct
      anchorRequired conditionalRequired detectorRequired
    pnum ≤ Bstruct →
    (∀ i, Real.exp Rreq ≤ (N i : ℝ)) → Real.exp Rreq ≤ Rrank →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) («I» := (PreparedSamplerContinuous (prep.pad (max m cutoff)))) («n» := (preparedSamplerTransverse (prep.pad (max m cutoff)))) («J» := (fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds (max m cutoff) (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff)))
          (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection (max m cutoff)
            (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) (degree k) (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff) k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection (max m cutoff)
            (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)) (degree k)
              (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff) k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := (max m cutoff)) (nX := nX) (M := M) (prep := (prep.pad (max m cutoff))) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood ∧
      ∃ (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
        (Acandidate : AllocatedExternalCandidateSamplerFamily (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S hb o hR (fun _ => hσ)
          N poly hmem τ (Real.exp (-Plate)) stride cells)
        (hξone : Real.exp (-Plate) ≤ 1),
      PreparedCenteredProductiveGoodCenterReadyConclusion (m := (max m cutoff)) (nX := nX) (M := M)
        (prep.pad (max m cutoff)) U b S bW hb o hR (fun _ => hσ) μ poly hmem stride
        (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S N τ (Real.exp (-Plate))) (Acandidate 0).bases
        gainLog gain Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX) Acandidate.law N test
        (fun center =>
          letI : DecidableEq (Fin nX) := Classical.decEq _
          (∀ k : K, (Acandidate center).NativeDetection (degree k) (sliceLog k)
            (Pdetect.eval₂ (Nat.castRingHom ℝ) (pDetect k))
            (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
              (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
          letI : Nonempty (Acandidate center).Site := (Acandidate center).site_nonempty
          (FiniteProbabilityWeights.uniformFinset (integerBox N) (Acandidate center).integerBox_nonempty).excessMass
            ((Acandidate center).law.siteLaw ((Acandidate center).physicalBox hξone hmargin))
            (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤
              6 * positiveProjectionAccuracy Econditional) := by
  intro A Cslice forecastCap Qw Pdetect K degree Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ α baseB0 Pwidth Bcert Pgood
    anchorRequired conditionalRequired detectorRequired Rreq hnum hNrequired hRankRequired
  obtain ⟨hA, _hextra, _hfront, hDensity, hSliceExponent, _hdegrees⟩ :=
    preparedFiniteNestedSourceExponent_bounds (max m cutoff) cutoff e Cprimitive Cdirect extra A
      (show preparedFiniteNestedSourceExponent (max m cutoff) cutoff e Cprimitive Cdirect extra ≤ A from le_rfl)
  have hQw : 0 ≤ Qw := by
    dsimp only [Qw]
    positivity
  have hWexp : W ≤ Real.exp Qw :=
    (preparedBadProductWitnessGap_bounds (max m cutoff) nX M hnum
      (show 0 ≤ gainLog + 8 by linarith only [hg]) hVlog Qgood hQgood hQexp).2
  have hCtail := prepared_commonRadius_densityCap_nested_bound (max m cutoff) A hDensity
    (prep.pad (max m cutoff)) le_rfl M
    (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))
    (prep.pad_coordinate_card_le hCoord) Bstruct hB hnum Vtail hVtail hprofile
    stageCountConstant innerDepth outerDepth innerDepth
  have hpnonneg : 0 ≤ p := preparedFiniteForwardWork_nonneg A stageCountConstant innerDepth
    (candidateNestedForwardSeed_nonneg A stageCountConstant innerDepth outerDepth hB)
  have hForecastCap : 0 ≤ forecastCap := by change (0 : ℝ) ≤ 1; norm_num
  have hForecastCapP : forecastCap ≤ Real.exp p := Real.one_le_exp_iff.mpr hpnonneg
  exact exists_preparedFiniteNestedForwardProductiveFixedCenterSource
    prep outerDepth innerDepth cutoff U b stride N Vtail Q hb o bW ν μ μrows
    A Cslice Cdirect stageCountConstant hA hSliceExponent
    Bstruct Qstride forecastCap stageLog Econditional Qσ Qw Pmin requestedCoarse gainLog gain Vlog
    Lmin Qgood hm hnX hCoord hB hstage hQstride hQσ hQw hPmin hLmin hg hVlog
    hQgood hQexp hgain hnChart hgChart hstride hstrideBound
    C hC hCbound hchart Cforward hforward hForward hVtail hVactual hprofile hcutoff
    cells hCells poly hp hmem Rrank hrank test htest hmean
    hnum hWexp hCtail hForecastCap hForecastCapP hNrequired hRankRequired

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedCanonicalPaddedSamplerData
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open Module Submodule MeasureTheory VectorPolynomial

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
    (K : Type) [Fintype K]

structure CanonicalSamplerMeasures where
  lattice : ∀ j, IsZLattice ℝ
    (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space))
  coefficientCompact : CompactSpace (CoefficientTorus (K := K) (fun j => (L j).space))
  coefficientBorel : BorelSpace (CoefficientTorus (K := K) (fun j => (L j).space))
  rowCompact : CompactSpace (CoefficientTorus (K := Fin (0 + 1)) (fun j => (L j).space))
  rowBorel : BorelSpace (CoefficientTorus (K := Fin (0 + 1)) (fun j => (L j).space))
  siteBorel : BorelSpace (SiteTorus (Finset (Fin (0 + 1))) (fun j => (L j).space))
  layer : ∀ j, Measure (euclideanSubspace (L j).space ⧸
    (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)).toAddSubgroup)
  layerInvariant : ∀ j, (layer j).IsAddLeftInvariant
  layerProbability : ∀ j, IsProbabilityMeasure (layer j)
  coefficient : Measure (CoefficientTorus (K := K) (fun j => (L j).space))
  coefficientInvariant : coefficient.IsAddLeftInvariant
  coefficientProbability : IsProbabilityMeasure coefficient
  row : Measure (CoefficientTorus (K := Fin (0 + 1)) (fun j => (L j).space))
  rowInvariant : row.IsAddLeftInvariant
  rowProbability : IsProbabilityMeasure row

noncomputable def PreparedHeights.canonicalSamplerMeasures
    {p : ℝ} {R : ℕ} (hL : L.PreparedHeights p R) (hp : 0 ≤ p) (hR : 1 ≤ R) :
    L.CanonicalSamplerMeasures K := by
  let : ∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)) :=
    hL.lattice_full L hp hR
  let : CompactSpace (CoefficientTorus (K := K) (fun j => (L j).space)) :=
    hL.coefficientTorus_compact L hp hR
  let : CompactSpace (CoefficientTorus (K := Fin (0 + 1)) (fun j => (L j).space)) :=
    hL.coefficientTorus_compact L hp hR
  let : BorelSpace (CoefficientTorus (K := K) (fun j => (L j).space)) :=
    QuotientAddGroup.borelSpace
  let : BorelSpace (CoefficientTorus (K := Fin (0 + 1)) (fun j => (L j).space)) :=
    QuotientAddGroup.borelSpace
  let : ∀ j, BorelSpace (SubspaceArrayTorus (Finset (Fin (0 + 1))) (L j).space) :=
    fun _ => QuotientAddGroup.borelSpace
  let : BorelSpace (SiteTorus (Finset (Fin (0 + 1))) (fun j => (L j).space)) :=
    Pi.borelSpace
  let : ∀ j, CompactSpace (euclideanSubspace (L j).space ⧸
      (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)).toAddSubgroup) :=
    hL.euclideanLayerTorus_compact L hp hR
  let : ∀ j, BorelSpace (euclideanSubspace (L j).space ⧸
      (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)).toAddSubgroup) :=
    fun _ => QuotientAddGroup.borelSpace
  exact {
    lattice := inferInstance
    coefficientCompact := inferInstance
    coefficientBorel := inferInstance
    rowCompact := inferInstance
    rowBorel := inferInstance
    siteBorel := inferInstance
    layer := fun j => probabilityAddHaar (euclideanSubspace (L j).space ⧸
      (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)).toAddSubgroup)
    layerInvariant := fun _ => inferInstance
    layerProbability := fun _ => inferInstance
    coefficient := probabilityAddHaar _
    coefficientInvariant := inferInstance
    coefficientProbability := inferInstance
    row := probabilityAddHaar _
    rowInvariant := inferInstance
    rowProbability := inferInstance }

noncomputable def PreparedHeights.paddedCanonicalSamplerMeasures
    {q : ℕ} {p : ℝ} {R : ℕ} (hL : L.PreparedHeights p R)
    (hmq : m ≤ q) (hp : 0 ≤ p) (hR : 1 ≤ R) :
    (L.pad q).CanonicalSamplerMeasures K :=
  (hL.pad hmq hp).canonicalSamplerMeasures (L.pad q) K hp hR

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3.RankPreparationFamily

open Module Submodule MeasureTheory VectorPolynomial

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
    (K : Type) [Fintype K]

structure CanonicalSamplerData (M : ℕ) (pLate : ℝ) where
  measures : L.CanonicalSamplerMeasures K
  b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ
    (euclideanSubspace (L j).space)ᗮ
  o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ
    (euclideanSubspace (L j).space)
  bW : ∀ j, Basis (PreparedSamplerContinuous L j) ℤ
    (latticeSection (standardEuclideanLattice (L j).Coord)
      (euclideanSubspace (L j).space))
  span_eq : ∀ j, span ℤ (Set.range (b j)) =
    projectedIntegerLattice (euclideanSubspace (L j).space)
  chart_bound : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (L j).space) (b j) z‖ ≤
    Real.exp (allocatedUniformChartLog (M : ℝ)) * ‖z‖
  inverse_chart_bound : ∀ j z,
    ‖(normalizedOrthogonalChart (euclideanSubspace (L j).space) (b j)).symm z‖ ≤
      Real.exp (allocatedUniformChartLog (M : ℝ)) * ‖z‖
  covolume_bound : ∀ j,
    0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (L j).space) (b j) ∧
    mixedDensityCovolumeRatio (euclideanSubspace (L j).space) (b j) ≤
      Real.exp (allocatedUniformChartLog (M : ℝ))
  integral_basis_bound : ∀ j a, ‖(bW j a).val‖ ≤
    Real.exp ((pLate + 2) ^ preparedIntegralBasisExponent m)
  axis_bound : ∀ j i, (basisAxisScale (b j) i : ℝ) ≤
    Real.exp ((pLate + 2) ^ preparedIntegralBasisExponent m)

noncomputable def PreparedHeights.canonicalPaddedSamplerData
    {q : ℕ} {pPrep pLate : ℝ} {R D t T : ℕ} (hL : L.PreparedHeights pPrep R)
    (hmq : m ≤ q) (hpPrep : 0 ≤ pPrep) (hR : 1 ≤ R) (hPrepLate : pPrep ≤ pLate)
    (hRLate : (R : ℝ) ≤ Real.exp pLate)
    (hsize : L.Sized D t) (ht : t ≤ T)
    (hcapLate : (preparationCoordinateCap q D T : ℝ) ≤ pLate) :
    (L.pad q).CanonicalSamplerData K (preparationCoordinateCap q D T) pLate :=
  Classical.choice (by
    obtain ⟨b, o, bW, hb, hchart, hinverse, hcov, hnorm, haxis⟩ :=
      hL.exists_padded_early_late_sampler_geometry L hmq hpPrep hR hPrepLate hRLate
        hsize ht hcapLate
    exact ⟨{
      measures := hL.paddedCanonicalSamplerMeasures L K hmq hpPrep hR
      b := b
      o := o
      bW := bW
      span_eq := hb
      chart_bound := hchart
      inverse_chart_bound := hinverse
      covolume_bound := hcov
      integral_basis_bound := hnorm
      axis_bound := haxis }⟩)

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedNestedSourceDegreeGlobalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

theorem exists_degreeGlobalizationAt_source_successor (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Nonempty G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    (weight : (X → ℤ) → ℂ) (p : ℝ) (e : ℕ)
    (source : A.DegreeSourceProfile (s + 1) p e),
    0 ≤ p →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
    (source.front.familyParameter + 2) ^ C ≤ source.inner.x →
    source.inner.x ≤ source.inner.gainLog →
    Real.exp source.inner.x ≤ (S.value : ℝ) →
    ∀ outputCost : ℝ,
    A.DegreeGlobalizationAt (E := E) weight s
      (refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      source.inner.recursiveParameter outputCost →
    source.inner.recursiveParameter ≤ outputCost →
    A.DegreeGlobalizationAt (E := E) weight (s + 1) e p (3 * outputCost + 2) := by
  classical
  obtain ⟨Cgeometry, Cpair, Cbasis, K, T, C, _, _, _, _, _, hC, hterminal⟩ :=
    exists_primitiveFrontQuotient_canonical_physical_terminal s
  refine ⟨C, hC, ?_⟩
  intro m G X _ _ _ I E J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells
    center _ A weight p e source hp hvariables hfit hgain hscale outputCost lowerIH houtput
    L M _ _ _ _ _ _ _ _ d f D Fmark φ hφ hsurj hD hFmark hmark
    marked observable ℓ hℓ hLip hpositive hnet hweight P
  obtain ⟨data⟩ := P.exists_primitiveFrontQuotientData Fmark source (by omega) hp hp le_rfl
    hvariables hD hFmark (fun i j => hmark j i) ℓ hℓ hLip hpositive hweight
    le_rfl le_rfl hnet
  have produced := hterminal Fmark P source data hp hφ le_rfl hfit hgain hscale
  exact AllocatedExternalCandidateProblem.PrimitiveFrontQuotientData.conclusion_of_canonicalPhysicalTerminal
    Fmark P source data hp hφ hsurj hweight hnet outputCost lowerIH houtput produced

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

theorem exists_degreeGlobalizationAt_of_nested_source_profiles (total : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Nonempty G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    (weight : (X → ℤ) → ℂ) (initial exponent innerDepth : ℕ) (x : ℝ)
    (source : ∀ j : Fin total,
      A.DegreeSourceProfile (total - (j.val + 1) + 1)
        (candidateNestedForwardSeed exponent
          AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * j.val) x)
        (candidateNestedDegreeNetExponent total initial j.val)),
    2 ≤ exponent → 0 ≤ x →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x →
    (∀ j, (source j).inner.x = candidateNestedForwardSeed exponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * j.val + 1) x) →
    (∀ j, ((source j).front.familyParameter + 2) ^ C ≤ (source j).inner.x) →
    (∀ j, (source j).inner.x ≤ (source j).inner.gainLog) →
    Real.exp (candidateNestedForwardSeed exponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * total) x) ≤
        (S.value : ℝ) →
    (∀ j, (source j).inner.recursiveParameter ≤ candidateNestedForwardSeed exponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * (j.val + 1)) x) →
    A.DegreeGlobalizationAt (E := E) weight total initial x
      (candidateDegreeReturnBudget total (candidateNestedForwardSeed exponent
        AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * total) x)) := by
  classical
  let Cstep : ℕ → ℕ := fun s => Classical.choose (exists_degreeGlobalizationAt_source_successor s)
  let C := 2 + ∑ s ∈ Finset.range total, Cstep s
  have hC : 2 ≤ C := by dsimp [C]; omega
  have hstepC {s : ℕ} (hs : s < total) : Cstep s ≤ C := by
    have hsum := Finset.single_le_sum (f := Cstep) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hs)
    dsimp only [C]
    omega
  refine ⟨C, hC, ?_⟩
  intro m G X _ _ _ I E J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells
    center _ A weight initial exponent innerDepth x source hA hx hvariables
    hinner hfront hgain hscale hrecursive
  apply A.degreeGlobalizationAt_nested (E := E) weight total initial exponent innerDepth
    AllocatedExternalCandidateSampler.degreeSourceCountConstants hA hx
  intro j hj q hq lower
  let index : Fin total := ⟨j, hj⟩
  let profile := source index
  have hp : 0 ≤ candidateNestedForwardSeed exponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * j) x :=
    candidateNestedForwardSeed_nonneg exponent _ innerDepth (2 * j) hx
  have hvars := hvariables.trans
    (le_candidateNestedForwardSeed exponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * j) hA hx)
  have hsmall : Cstep (total - (j + 1)) ≤ C := hstepC (by omega)
  have hf0 := (profile.front.familyBudget hp).hpFamily
  have hfit : (profile.front.familyParameter + 2) ^ Cstep (total - (j + 1)) ≤
      profile.inner.x :=
    (pow_le_pow_right₀ (by linarith only [hf0]) hsmall).trans (hfront index)
  have hsize : Real.exp profile.inner.x ≤ (S.value : ℝ) := by
    apply le_trans _ hscale
    apply Real.exp_le_exp.mpr
    rw [show profile.inner.x = candidateNestedForwardSeed exponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * j + 1) x from hinner index]
    exact candidateNestedForwardSeed_monotone exponent _ innerDepth hA hx (by omega)
  have hrec := hrecursive index
  have recur := AllocatedExternalCandidateSampler.DegreeGlobalizationAt.mono_input A lower
    profile.inner.recursiveParameter_nonneg hrec
  have current := (Classical.choose_spec
    (exists_degreeGlobalizationAt_source_successor (total - (j + 1)))).2
    (E := E) A weight _ _ profile hp hvars hfit (hgain index) hsize q recur (hrec.trans hq)
  have hd : total - j = total - (j + 1) + 1 := by omega
  simpa only [hd] using current

end Erdos3.VectorPolynomial

end

end OAI
end

