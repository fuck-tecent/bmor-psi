import Conjectures.Erdos.ProgressionsPort.G0192

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteForwardProductiveSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteScheduleProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    {K : Type} [Fintype K] (degree Cdetect : K → ℕ) (kModel : K)
    (hdegree : ∀ k, degree k ≤ m) (hdegreeZero : degree kModel = 0)
    (hCzero : Cdetect kModel = sampledSupportedSlicedDetectionConstant 0 Pdetect)
    (Bstruct Qstride u p forecastCap : ℝ)
    (sourceU modelLog sliceLog : K → ℝ)
    (hModelSource : sourceU kModel = u + 2 * p + 1)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hsourceU : ∀ k, 0 ≤ sourceU k) (hmodelLog : ∀ k, 0 ≤ modelLog k)
    (hsliceModel : ∀ k, sliceLog k ≤ modelLog k)
    (hcountModel : ∀ k, (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤ Real.exp (modelLog k))
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) + Qstride + ∑ k, Pk k
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog Pphysical
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := preparedFiniteScheduleDirectMaster Bstruct D pRadius Qstride Pphysical sourceU modelLog Prho target detectionGain
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    sliceLog kModel * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
        (detectionGain k) Pphysical coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, Cdetect k = sampledSupportedSlicedDetectionConstant (degree k) Pdetect →
        PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      (∀ k, degree k = 0 →
        Cdetect k = sampledSupportedSlicedDetectionConstant 0 Pdetect →
        PreparedScheduledModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride Pmaster Plate (detectionGain kModel) Pphysical coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hSliceLog hCtail hForecastCap hForecastCapP
  have hpnum : 0 ≤ pnum := Nat.cast_nonneg _
  obtain ⟨hvars, hI, hn⟩ := enlargedPreparedCommonSampler_dimensions prep (modularInitialBlockCount m (nX + m * M)) hCoord
  have hblocks (s : K) (a : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)) :
      (boundedBooleanJetRows (Fin (degree s + 1)) (a.1.val + 1)).card ≤ Fintype.card ((EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) a) := by
    calc
      _ = Fintype.card (BoundedBooleanJet (Fin (degree s + 1)) (a.1.val + 1)) :=
        (Fintype.card_coe _).symm.trans (Fintype.card_congr (boundedBooleanJetRowsEquiv _ _))
      _ ≤ _ := enlargedPreparedCommonSamplerBlock_jets prep (modularInitialBlockCount m (nX + m * M)) (degree s) (hdegree s) a
  have hpDetect (k) : 0 ≤ pDetect k := by
    dsimp only [pDetect, allocatedModelTestLog]
    linarith only [hsourceU k, hmodelLog k]
  have haDetect (k) : 0 ≤ aDetect k := by
    dsimp only [aDetect]
    linarith only [hsourceU k, hmodelLog k]
  have hgainDetect (k) : 0 ≤ detectionGain k :=
    slicedDetectionGainLog_nonneg (degree k) (Cdetect k) _ (hpDetect k) (hpDetect k) (haDetect k)
  have hkernel (k) : 0 ≤ Pk k := by
    dsimp only [Pk]
    rw [scalarKernelLogarithmicBudget_eq]
    have := hgainDetect k
    have := hpDetect k
    positivity
  have hkernelSum : 0 ≤ ∑ k, Pk k := Finset.sum_nonneg (fun k _ => hkernel k)
  have hphysical : 0 ≤ Pphysical := by
    dsimp only [Pphysical]
    positivity
  have hphysicalX : (nX : ℝ) ≤ Pphysical := by
    dsimp only [Pphysical]
    have hcount : (0 : ℝ) ≤ Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) := Nat.cast_nonneg _
    have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hcount, hm2, hkernelSum, hQstride]
  have htarget (k) : 0 ≤ target k := by
    have he := coefficientErrorSpatialLog_nonneg hphysical
    dsimp only [target]
    linarith only [hgainDetect k, he]
  have hactual := exists_preparedFiniteScheduleGeometry m degree Cdetect (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) nX pDetect aDetect target
    hm hdegree hB ⟨hpnum, hnum⟩ (Nat.cast_le.mpr hvars) (fun j => Nat.cast_le.mpr (hI j))
    (fun j => Nat.cast_le.mpr (hn j)) hblocks hpDetect haDetect hQstride htarget
  obtain ⟨hpRadius, hR, hD, hlogs, t, ht, hsamplers⟩ := hactual
  obtain ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hDscale, hPkScale, hscales⟩ := hsamplers hQσ
  have hW : 1 ≤ W := (physicalBadProductGap_budget _
    (show 0 ≤ gainLog + 8 by linarith only [hg]) hVlog Qgood hQgood hQexp).1
  obtain ⟨S, hFloor, hS, hgap, hGeometryAll⟩ := hscales Lmin hW hQw hWexp hPmin hLmin U b
  let σ := preparedUniformDegreeTolerance t Qσ
  have hF (s) : 0 ≤ pDetect s + 2 := by linarith only [hpDetect s]
  have hTmod (s) : 0 ≤ Tmod s :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlogs s).2.1)
      (mul_nonneg (Nat.cast_nonneg _) hQstride)
  have hLengths (s) : 0 ≤ lengthLogs s :=
    (allocatedAffineLengthLog_bounds m hD hPscale (hlogs s).2.2.1 (hlogs s).2.1
      (htarget s) (hF s) (hTmod s)).2.2.1
  have hPseed : 0 ≤ Pseed := allocatedScaleLog_nonneg
    (add_nonneg (add_nonneg (add_nonneg hPscale (Finset.sum_nonneg (fun s _ => hLengths s))) hPmin)
      (by norm_num))
  have scalarAll := preparedFiniteScheduleDirectScalarBounds_explicit m degree Cdetect hdegree (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    nX (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) Bstruct D pRadius Qstride Pscale
    requestedCoarse (allocatedWitnessScaleLog Pseed Qw) sourceU modelLog sliceLog Prho
    hB hD hpRadius.1 hsourceU hmodelLog hQstride (fun k => (hlogs k).2.2.1)
    hsliceModel hcountModel hPkScale
  have scalar : PreparedUniformDegreeDirectScalarBounds m 0 nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      (sampledSupportedSlicedDetectionConstant 0 Pdetect)
      Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride Pmaster Plate
      (detectionGain kModel) Pphysical coarseTarget pRadius (u + 2 * p + 1)
      (modelLog kModel) (sliceLog kModel) := by
    have hstage : PreparedUniformDegreeDirectScalarBounds m (degree kModel) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect kModel) Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel)
        Qstride Pmaster Plate (detectionGain kModel) Pphysical coarseTarget pRadius
        (sourceU kModel) (modelLog kModel) (sliceLog kModel) := scalarAll kModel
    rw [hdegreeZero, hCzero, hModelSource] at hstage
    exact hstage
  have hGeometryZero : PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S 0
      (sampledSupportedSlicedDetectionConstant 0 Pdetect) nX
      Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride
      (allocatedModelTestLog (u + 2 * p + 1) (modelLog kModel)) pRadius
      (2 * (u + 2 * p + 1) + 4 * modelLog kModel + 7) (detectionGain kModel) := by
    have hstage : PreparedUniformDegreeGeometryAt
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
        U b S (degree kModel) (Cdetect kModel) nX
        Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride
        (pDetect kModel) pRadius (aDetect kModel) (detectionGain kModel) := hGeometryAll kModel
    have hpd : pDetect kModel = allocatedModelTestLog (u + 2 * p + 1) (modelLog kModel) := by
      change allocatedModelTestLog (sourceU kModel) (modelLog kModel) = _
      rw [hModelSource]
    have had : aDetect kModel = 2 * (u + 2 * p + 1) + 4 * modelLog kModel + 7 := by
      change 2 * sourceU kModel + 4 * modelLog kModel + 7 = _
      rw [hModelSource]
    rw [hdegreeZero, hCzero, hpd, had] at hstage
    exact hstage
  have hWitnessLate : allocatedWitnessScaleLog Pseed Qw ≤ Plate :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hentry (k) : 0 ≤ sourceU k + modelLog k + pDetect k + Prho k + target k + detectionGain k + 32 := by
    have hr := (hlogs k).2.2.1
    linarith only [hsourceU k, hmodelLog k, hpDetect k, hr, htarget k, hgainDetect k]
  have htotal := Finset.single_le_sum (fun k _ => hentry k) (Finset.mem_univ kModel)
  have hGainMaster : gainLog + (nX : ℝ) + 8 ≤ Pmaster := by
    have hr := (hlogs kModel).2.2.1
    change gainLog + (nX : ℝ) + 8 ≤ Bstruct + D + pRadius + Qstride + Pphysical +
      ∑ k, (sourceU k + modelLog k + pDetect k + Prho k + target k + detectionGain k + 32)
    linarith only [hgChart, hD, hpRadius.1, hQstride, hphysicalX, htotal,
      hsourceU kModel, hmodelLog kModel, hpDetect kModel, hr, htarget kModel, hgainDetect kModel]
  refine ⟨(fun j => (hR j).1), σ, hσ, S, hpRadius.1,
    (fun j => (hR j).2), hσone, hσexp, hσinv, hFloor, hS, hgap, hGeometryAll, scalarAll, ?_, ?_, ?_⟩
  · intro k hconstant
    exact preparedFiniteScheduleGeometryDirectSource
      (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
      (U := U) (basis := b) (S := S) (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
      (selection := enlargedPreparedCommonCanonicalSelection m
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
      (stride := stride) (N := N) (Pdetect := Pdetect) (sourceU := sourceU k)
      (pModel := modelLog k) (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
      (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ)
      (Cdetect k) hconstant (hdegree k)
      Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
      (detectionGain k) Pphysical coarseTarget pRadius (scalarAll k) (hGeometryAll k)
      (fun j => (hR j).2.1) (fun j => (hR j).2.2) (fun _ => hσone)
      (hS.trans (Real.exp_le_exp.mpr hWitnessLate))
      (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
      (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
      (enlargedPreparedCommonKernel_analytic_capacity m
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
  · intro k hzero hconstant
    exact preparedFiniteScheduleGeometryModel
      (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
      (U := U) (basis := b) (S := S) (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
      (selection := enlargedPreparedCommonCanonicalSelection m
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
      (stride := stride) (N := N) (Pdetect := Pdetect) (sourceU := sourceU k)
      (pModel := modelLog k) (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
      (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := μrows)
      (degree k) (Cdetect k) hzero hconstant
      Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
      (detectionGain k) Pphysical coarseTarget pRadius (scalarAll k) (hGeometryAll k)
      (fun j => (hR j).2.1) (fun j => (hR j).2.2) (fun _ => hσone)
      (hS.trans (Real.exp_le_exp.mpr hWitnessLate))
      (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m) ⟨j, Sum.inr i⟩)
      (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m) ⟨j, Sum.inr i⟩)
      (enlargedPreparedCommonKernel_analytic_capacity m
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
  · exact preparedUniformDegreeProductiveSource
      (prep := prep) (U := U) (b := b) (S := S) (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
      (stride := stride) (N := N) (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := μrows)
      Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride Pmaster Plate (detectionGain kModel)
      Pphysical coarseTarget pRadius scalar hGeometryZero
      (fun j => (hR j).2.1) (fun j => (hR j).2.2)
      hu hp hSliceLog hCtail hForecastCap hForecastCapP
      Qgood hm hnX hCoord hpRadius.1 hPseed hQw hVlog hg hQgood hQexp
      hWitnessLate hgain hB hnChart hgChart hGainMaster rfl hS hgap

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem exists_preparedFiniteForwardProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    (depth A : ℕ) (stageCountConstant : ℕ → ℕ)
    (hdepth : depth ≤ m) (hA : 2 ≤ A)
    (Bstruct Qstride forecastCap stageLog : ℝ)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let K := PreparedFiniteForwardSlot depth
    let degree : K → ℕ := preparedFiniteForwardSlotDegree
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let kModel : K := preparedFiniteForwardModelSlot 0
    let sourceU := fun k : K =>
      preparedFiniteForwardSourcePrecision A stageCountConstant k.1.val Bstruct gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork A stageCountConstant k.1.val Bstruct
    let sliceLog := fun k : K => preparedFiniteForwardParameter A stageCountConstant k.1.val Bstruct
    let u := preparedFiniteForwardModelPrecision A stageCountConstant 0 Bstruct gainLog stageLog
    let p := preparedFiniteForwardWork A stageCountConstant 0 Bstruct
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) + Qstride + ∑ k, Pk k
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog Pphysical
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := preparedFiniteScheduleDirectMaster Bstruct D pRadius Qstride Pphysical sourceU modelLog Prho target detectionGain
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
        (detectionGain k) Pphysical coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (preparedFiniteForwardSlot_degree_le hdepth k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      (∀ n : Fin (depth + 1),
        let k : K := preparedFiniteForwardModelSlot n
        PreparedScheduledModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride Pmaster Plate (detectionGain kModel) Pphysical coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro K degree Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hCtail hForecastCap hForecastCapP
  have hcount : (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ)
      ≤ Bstruct :=
    (Nat.cast_le.mpr (enlargedPreparedCommonSampler_dimensions prep
      (modularInitialBlockCount m (nX + m * M)) hCoord).1).trans hnum
  obtain ⟨hdegree, hsourceU, hmodelLog, hsliceModel, hcountModel, hmodels⟩ :=
    preparedFiniteForwardSourceSlots_inputs depth m A
      (Fintype.card (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      stageCountConstant hdepth hA hB ⟨hg, hgChart⟩ hstage hcount
  have hModelSource : sourceU kModel = u + 2 * p + 1 := (hmodels 0).1
  have hSliceLog : sliceLog kModel * Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p :=
    (hmodels 0).2
  have hu : 0 ≤ u :=
    (preparedFiniteForward_model_precision_bounds A stageCountConstant 0 hB
      ⟨hg, hgChart⟩ hstage).1
  have hp : 0 ≤ p := hmodelLog kModel
  have original := exists_preparedFiniteScheduleProductiveSource
    (m := m) (nX := nX) (M := M) prep U b stride N Pdetect Vtail
    Q hb o bW ν μ μrows degree Cdetect kModel hdegree rfl rfl
    Bstruct Qstride u p forecastCap sourceU modelLog sliceLog hModelSource
    Qσ Qw Pmin requestedCoarse gainLog gain Vlog Lmin Qgood hm hnX hCoord
    hB hu hp hsourceU hmodelLog hsliceModel hcountModel hQstride hQσ hQw hPmin hLmin
    hg hVlog hQgood hQexp hgain hnChart hgChart
  obtain ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, hdirect, hmodel, hproductive⟩ :=
    original hnum hWexp hSliceLog hCtail hForecastCap hForecastCapP
  refine ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, ?_, ?_, hproductive⟩
  · intro k
    exact hdirect k rfl
  · intro n
    exact hmodel (preparedFiniteForwardModelSlot n) rfl rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteScheduleUniversalMaskProductiveGood
noncomputable section
namespace OAI

section

namespace Erdos3

structure FinitePrecenterInputFamily (X : Type*) (p countLog : ℝ) where
  Branch : Type
  [branchFintype : Fintype Branch]
  input : Branch → X → ℂ
  norm : ∀ branch x, ‖input branch x‖ ≤ Real.exp p
  card : (Fintype.card Branch : ℝ) ≤ Real.exp countLog

attribute [instance] FinitePrecenterInputFamily.branchFintype

structure FinitePrecenterSelectedModels (X : Type*) where
  Branch : Type
  [branchFintype : Fintype Branch]
  input : Branch → X → ℂ
  models : Branch → CenteredForecastModel X

attribute [instance] FinitePrecenterSelectedModels.branchFintype

def FinitePrecenterInputFamily.withModels {X : Type*} {p countLog : ℝ}
    (family : FinitePrecenterInputFamily X p countLog)
    (models : family.Branch → CenteredForecastModel X) :
    FinitePrecenterSelectedModels X where
  Branch := family.Branch
  input := family.input
  models := models

abbrev FinitePrecenterValidPrefix (X : Type*)
    (Bounds : ℕ → FinitePrecenterSelectedModels X → Prop) (n : ℕ) :=
  (i : Fin n) → {raw : FinitePrecenterSelectedModels X // Bounds i.val raw}

namespace FinitePrecenterModelSelection

variable {X : Type*} {depth : ℕ}
    (p countLog : Fin depth → ℝ)
    (Bounds : ℕ → FinitePrecenterSelectedModels X → Prop)
    (next : (n : Fin depth) → FinitePrecenterValidPrefix X Bounds n.val →
      FinitePrecenterInputFamily X (p n) (countLog n))
    (hmodels : ∀ n modelPrefix, ∃ models : (next n modelPrefix).Branch → CenteredForecastModel X,
      Bounds n.val ((next n modelPrefix).withModels models))

noncomputable def step (n : Fin depth) (modelPrefix : FinitePrecenterValidPrefix X Bounds n.val) :
    {raw : FinitePrecenterSelectedModels X // Bounds n.val raw} :=
  ⟨(next n modelPrefix).withModels (Classical.choose (hmodels n modelPrefix)),
    Classical.choose_spec (hmodels n modelPrefix)⟩

theorem step_eq (n : Fin depth) (modelPrefix : FinitePrecenterValidPrefix X Bounds n.val) :
    ∃ models : (next n modelPrefix).Branch → CenteredForecastModel X,
      (step p countLog Bounds next hmodels n modelPrefix).val = (next n modelPrefix).withModels models ∧
      Bounds n.val ((next n modelPrefix).withModels models) :=
  ⟨Classical.choose (hmodels n modelPrefix), rfl, Classical.choose_spec (hmodels n modelPrefix)⟩

noncomputable def modelPrefix
    (p countLog : Fin depth → ℝ)
    (Bounds : ℕ → FinitePrecenterSelectedModels X → Prop)
    (next : (n : Fin depth) → FinitePrecenterValidPrefix X Bounds n.val →
      FinitePrecenterInputFamily X (p n) (countLog n))
    (hmodels : ∀ n history, ∃ models : (next n history).Branch → CenteredForecastModel X,
      Bounds n.val ((next n history).withModels models)) :
    (n : ℕ) → n ≤ depth → FinitePrecenterValidPrefix X Bounds n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, hn => Fin.snoc
      (modelPrefix p countLog Bounds next hmodels n (Nat.le_of_succ_le hn))
      (step p countLog Bounds next hmodels ⟨n, Nat.lt_of_succ_le hn⟩
        (modelPrefix p countLog Bounds next hmodels n (Nat.le_of_succ_le hn)))

@[simp] theorem prefix_zero (h : 0 ≤ depth) :
    modelPrefix p countLog Bounds next hmodels 0 h = (fun i => Fin.elim0 i) := rfl

@[simp] theorem prefix_succ (n : ℕ) (hn : n + 1 ≤ depth) :
    modelPrefix p countLog Bounds next hmodels (n + 1) hn =
      Fin.snoc (modelPrefix p countLog Bounds next hmodels n (Nat.le_of_succ_le hn))
        (step p countLog Bounds next hmodels ⟨n, Nat.lt_of_succ_le hn⟩
          (modelPrefix p countLog Bounds next hmodels n (Nat.le_of_succ_le hn))) := rfl

@[simp] theorem prefix_castSucc (n : ℕ) (hn : n + 1 ≤ depth) (i : Fin n) :
    modelPrefix p countLog Bounds next hmodels (n + 1) hn i.castSucc =
      modelPrefix p countLog Bounds next hmodels n (Nat.le_of_succ_le hn) i := by
  exact Fin.snoc_castSucc _ _ _

@[simp] theorem prefix_last (n : ℕ) (hn : n + 1 ≤ depth) :
    modelPrefix p countLog Bounds next hmodels (n + 1) hn (Fin.last n) =
      step p countLog Bounds next hmodels ⟨n, Nat.lt_of_succ_le hn⟩
        (modelPrefix p countLog Bounds next hmodels n (Nat.le_of_succ_le hn)) := by
  exact Fin.snoc_last _ _

theorem prefix_castLE : ∀ (k : ℕ) (hk : k ≤ depth) (n : ℕ) (hn : n ≤ depth)
    (hnk : n ≤ k) (i : Fin n),
    modelPrefix p countLog Bounds next hmodels k hk (i.castLE hnk) =
      modelPrefix p countLog Bounds next hmodels n hn i := by
  intro k
  induction k with
  | zero =>
      intro hk n hn hnk i
      have : n = 0 := Nat.eq_zero_of_le_zero hnk
      subst n
      exact Fin.elim0 i
  | succ k ih =>
      intro hk n hn hnk i
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · rfl
      · have hnk' : n ≤ k := Nat.le_of_lt_succ hlt
        change modelPrefix p countLog Bounds next hmodels (k + 1) hk
          ((i.castLE hnk').castSucc) = _
        rw [prefix_castSucc]
        exact ih _ n hn hnk' i

noncomputable def selected : FinitePrecenterValidPrefix X Bounds depth :=
  modelPrefix p countLog Bounds next hmodels depth le_rfl

theorem selected_eq_step (n : Fin depth) :
    selected p countLog Bounds next hmodels n =
      step p countLog Bounds next hmodels n
        (modelPrefix p countLog Bounds next hmodels n.val (Nat.le_of_lt n.isLt)) := by
  have h := prefix_castLE p countLog Bounds next hmodels depth le_rfl
    (n.val + 1) n.isLt n.isLt (Fin.last n.val)
  change selected p countLog Bounds next hmodels n = _ at h
  exact h.trans (prefix_last p countLog Bounds next hmodels n.val n.isLt)

theorem selected_eq_withModels (n : Fin depth) :
    let family := next n (modelPrefix p countLog Bounds next hmodels n.val (Nat.le_of_lt n.isLt))
    ∃ models : family.Branch → CenteredForecastModel X,
      (selected p countLog Bounds next hmodels n).val = family.withModels models ∧
      Bounds n.val (family.withModels models) := by
  rw [selected_eq_step]
  exact step_eq p countLog Bounds next hmodels n _

theorem selected_castLE (n : ℕ) (hn : n ≤ depth) (i : Fin n) :
    selected p countLog Bounds next hmodels (i.castLE hn) =
      modelPrefix p countLog Bounds next hmodels n hn i :=
  prefix_castLE p countLog Bounds next hmodels depth le_rfl n hn hn i

include hmodels in

theorem exists_selection :
    ∃ chosen : FinitePrecenterValidPrefix X Bounds depth,
      ∀ n : Fin depth,
      let history : FinitePrecenterValidPrefix X Bounds n.val :=
        fun i => chosen (i.castLE (Nat.le_of_lt n.isLt))
      let family := next n history
      ∃ models : family.Branch → CenteredForecastModel X,
        (chosen n).val = family.withModels models ∧
        Bounds n.val (family.withModels models) := by
  refine ⟨selected p countLog Bounds next hmodels, ?_⟩
  intro n
  have hhistory :
      (fun i : Fin n.val => selected p countLog Bounds next hmodels
        (i.castLE (Nat.le_of_lt n.isLt))) =
      modelPrefix p countLog Bounds next hmodels n.val (Nat.le_of_lt n.isLt) := by
    funext i
    exact selected_castLE p countLog Bounds next hmodels n.val (Nat.le_of_lt n.isLt) i
  dsimp only
  rw [hhistory]
  exact selected_eq_withModels p countLog Bounds next hmodels n

end FinitePrecenterModelSelection
end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

abbrev ExternalHistoryMaskIndex {History : Type*}
    (Freq Bin : History → Type*) := Σ h, Freq h × Bin h

noncomputable def externalHistoryMaskFamily
    {History X : Type*} {Freq Bin Y : History → Type*}
    (F : ∀ h, Freq h → X → Y h → ℂ)
    (centers : ∀ h, Freq h → Bin h → Y h → ℂ) {ε : History → ℝ}
    (hnet : ∀ h f x, ∃ i, ∀ y, ‖F h f x y - centers h f i y‖ ≤ ε h)
    (input : X → ℂ) : ExternalHistoryMaskIndex Freq Bin → X → ℂ :=
  fun b => externalNetMaskFamily (F b.1) (centers b.1) (hnet b.1) input b.2

theorem externalHistoryMaskFamily_at
    {History X : Type*} {Freq Bin Y : History → Type*}
    (F : ∀ h, Freq h → X → Y h → ℂ)
    (centers : ∀ h, Freq h → Bin h → Y h → ℂ) {ε : History → ℝ}
    (hnet : ∀ h f x, ∃ i, ∀ y, ‖F h f x y - centers h f i y‖ ≤ ε h)
    (input : X → ℂ) (h : History) (b : Freq h × Bin h) :
    externalHistoryMaskFamily F centers hnet input ⟨h, b⟩ =
      externalNetMaskFamily (F h) (centers h) (hnet h) input b := rfl

theorem externalNetMaskFamily_norm_le
    {Freq X Y I : Type*} (F : Freq → X → Y → ℂ)
    (centers : Freq → I → Y → ℂ) {ε : ℝ}
    (hnet : ∀ f x, ∃ i, ∀ y, ‖F f x y - centers f i y‖ ≤ ε)
    (input : X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hinput : ∀ x, ‖input x‖ ≤ B) (b : Freq × I) (x : X) :
    ‖externalNetMaskFamily F centers hnet input b x‖ ≤ B := by
  unfold externalNetMaskFamily
  split_ifs
  · exact hinput x
  · simpa only [norm_zero] using hB

theorem externalHistoryMaskFamily_norm_le
    {History X : Type*} {Freq Bin Y : History → Type*}
    (F : ∀ h, Freq h → X → Y h → ℂ)
    (centers : ∀ h, Freq h → Bin h → Y h → ℂ) {ε : History → ℝ}
    (hnet : ∀ h f x, ∃ i, ∀ y, ‖F h f x y - centers h f i y‖ ≤ ε h)
    (input : X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hinput : ∀ x, ‖input x‖ ≤ B)
    (b : ExternalHistoryMaskIndex Freq Bin) (x : X) :
    ‖externalHistoryMaskFamily F centers hnet input b x‖ ≤ B :=
  externalNetMaskFamily_norm_le (F b.1) (centers b.1) (hnet b.1)
    input hB hinput b.2 x

theorem externalHistoryMaskFamily_real_norm_le_exp
    {History X : Type*} {Freq Bin Y : History → Type*}
    (F : ∀ h, Freq h → X → Y h → ℂ)
    (centers : ∀ h, Freq h → Bin h → Y h → ℂ) {ε : History → ℝ}
    (hnet : ∀ h f x, ∃ i, ∀ y, ‖F h f x y - centers h f i y‖ ≤ ε h)
    (input : X → ℝ) {p : ℝ} (hinput : ∀ x, |input x| ≤ Real.exp p)
    (b : ExternalHistoryMaskIndex Freq Bin) (x : X) :
    ‖externalHistoryMaskFamily F centers hnet (fun x => (input x : ℂ)) b x‖ ≤
      Real.exp p := by
  apply externalHistoryMaskFamily_norm_le F centers hnet _ (Real.exp_nonneg p)
  intro y
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hinput y

theorem externalHistoryMaskIndex_card_le_exp
    {History : Type*} [Fintype History] (Freq Bin : History → Type*)
    [∀ h, Fintype (Freq h)] [∀ h, Fintype (Bin h)]
    {historyLog frequencyLog binLog : ℝ}
    (hh : (Fintype.card History : ℝ) ≤ Real.exp historyLog)
    (hf : ∀ h, (Fintype.card (Freq h) : ℝ) ≤ Real.exp frequencyLog)
    (hi : ∀ h, (Fintype.card (Bin h) : ℝ) ≤ Real.exp binLog) :
    (Fintype.card (ExternalHistoryMaskIndex Freq Bin) : ℝ) ≤
      Real.exp (historyLog + frequencyLog + binLog) := by
  classical
  simp only [ExternalHistoryMaskIndex, Fintype.card_sigma, Fintype.card_prod,
    Nat.cast_sum, Nat.cast_mul]
  calc
    ∑ h, (Fintype.card (Freq h) : ℝ) * Fintype.card (Bin h)
        ≤ ∑ _h : History, Real.exp frequencyLog * Real.exp binLog := by
      exact Finset.sum_le_sum (fun h _ =>
        mul_le_mul (hf h) (hi h) (Nat.cast_nonneg _) (Real.exp_nonneg _))
    _ = (Fintype.card History : ℝ) * (Real.exp frequencyLog * Real.exp binLog) := by
      simp
    _ ≤ Real.exp historyLog * (Real.exp frequencyLog * Real.exp binLog) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = Real.exp (historyLog + frequencyLog + binLog) := by
      rw [Real.exp_add, Real.exp_add]
      ring

end Erdos3

end

section

namespace Erdos3

variable {History : Type} {X : Type*} {Freq Bin : History → Type}
    {Y : History → Type*} [Fintype History]
    [∀ h, Fintype (Freq h)] [∀ h, Fintype (Bin h)]
    (F : ∀ h, Freq h → X → Y h → ℂ)
    (netCenters : ∀ h, Freq h → Bin h → Y h → ℂ) {ε : History → ℝ}
    (hnet : ∀ h f x, ∃ i, ∀ y, ‖F h f x y - netCenters h f i y‖ ≤ ε h)
    (a : X → ℝ) {p historyLog frequencyLog binLog : ℝ}
    (ha : ∀ x, |a x| ≤ Real.exp p)
    (hHistory : (Fintype.card History : ℝ) ≤ Real.exp historyLog)
    (hFrequency : ∀ h, (Fintype.card (Freq h) : ℝ) ≤ Real.exp frequencyLog)
    (hBin : ∀ h, (Fintype.card (Bin h) : ℝ) ≤ Real.exp binLog)

noncomputable def externalHistoryPrecenterInputFamily :
    FinitePrecenterInputFamily X p (historyLog + frequencyLog + binLog) where
  Branch := ExternalHistoryMaskIndex Freq Bin
  input := externalHistoryMaskFamily F netCenters hnet (fun x => (a x : ℂ))
  norm := externalHistoryMaskFamily_real_norm_le_exp F netCenters hnet a ha
  card := externalHistoryMaskIndex_card_le_exp Freq Bin hHistory hFrequency hBin

@[simp] theorem externalHistoryPrecenterInputFamily_input
    (branch : ExternalHistoryMaskIndex Freq Bin) (x : X) :
    (externalHistoryPrecenterInputFamily F netCenters hnet a ha
      hHistory hFrequency hBin).input branch x =
      externalHistoryMaskFamily F netCenters hnet (fun x => (a x : ℂ)) branch x := rfl

@[simp] theorem externalHistoryPrecenterInputFamily_at
    (h : History) (branch : Freq h × Bin h) :
    (externalHistoryPrecenterInputFamily F netCenters hnet a ha
      hHistory hFrequency hBin).input ⟨h, branch⟩ =
      externalNetMaskFamily (F h) (netCenters h) (hnet h)
        (fun x => (a x : ℂ)) branch := rfl

@[simp] theorem externalHistoryPrecenterInputFamily_withModels_input
    (models : ExternalHistoryMaskIndex Freq Bin → CenteredForecastModel X) :
    ((externalHistoryPrecenterInputFamily F netCenters hnet a ha
      hHistory hFrequency hBin).withModels models).input =
      externalHistoryMaskFamily F netCenters hnet (fun x => (a x : ℂ)) := rfl

@[simp] theorem externalHistoryPrecenterInputFamily_withModels_models
    (models : ExternalHistoryMaskIndex Freq Bin → CenteredForecastModel X) :
    ((externalHistoryPrecenterInputFamily F netCenters hnet a ha
      hHistory hFrequency hBin).withModels models).models = models := rfl

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

noncomputable section

attribute [local irreducible] preparedSamplerTransverse preparedCommonBlockCount RankPreparationLayer.rank
attribute [local irreducible] PreparedFiniteScheduleDegreeModelsAtLaw integerBox allocatedPrincipalSides

variable
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
    (bW : ∀ j, Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    [IsProbabilityMeasure μ]
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (hgood : PreparedCenteredShortForecastGoodConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law)
    (hproductive : PreparedCenteredForecastProductiveConclusion (nX := nX) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S
      hb o hR hσ μ poly hm N width bases gainLog law)
    (htest : ∀ x, |test x| ≤ 1) (hgain : Real.exp (-gainLog) ≤ gain)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ)))

local instance (j : Fin m) : DecidableEq (PreparedSamplerContinuous prep j) := Classical.decEq _
local instance (a : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)) :
    DecidableEq (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)) a) :=
  Classical.decEq _

variable
    (Pdetect : Polynomial ℕ) (hbox : (integerBox N).Nonempty)
    (physical : (bases × rectangularWeightIndices 0 width 1) → integerBox (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value)
      (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)) → integerBox N)
variable
    {Stage : Type} [Fintype Stage]
    (degree : Stage → ℕ) (u p cap sliceLog testLog budget E : Stage → ℝ)
variable
    (hModel : ∀ k : Stage, PreparedFiniteScheduleDegreeModelsAtLaw
      (m := m) (nX := nX) (R := R) (σ := σ)
      (Path := bases × rectangularWeightIndices 0 width 1) (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N Pdetect μ poly hbox law hweight
      physical (degree k) (u k) (p k) (cap k) (sliceLog k) (testLog k) (budget k) (E k))
variable
    {Tests : Stage → (bases × rectangularWeightIndices 0 width 1) → Type} [∀ k z, Nonempty (Tests k z)]
    {Ldetect : ∀ k z, Tests k z → Type} [∀ k z j, LieRing (Ldetect k z j)]
    [∀ k z j, LieAlgebra ℚ (Ldetect k z j)] {dims : ∀ k z, Tests k z → ℕ}
    [∀ k z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, T2Space (ℝ ⊗[ℚ] Ldetect k z j)]
variable
    (Ddetect : ∀ k z j, RationalFilteredNilmanifold (Ldetect k z j) (degree k) (dims k z j))
    (Vdetect : ∀ k z j, (Ddetect k z j).Niltest (fun _ : LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) => 1))
variable
    (slices : ∀ k z, Tests k z → Finset (integerBox
      (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value) (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S))))
    (cdetect : ∀ k z, Tests k z → LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ)
    (stepdetect : ∀ k z, Tests k z → ℕ)
    (Hdetect : ∀ k z, Tests k z → LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℕ)
variable
    (hstep : ∀ k z j, 0 < stepdetect k z j)
    (hSlices : ∀ k z j, (slices k z j).image Subtype.val =
      commonStrideBox (cdetect k z j) (stepdetect k z j) (Hdetect k z j))
    (hDense : ∀ k z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value) (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)) (sliceLog k)
      ((slices k z j).image Subtype.val))
variable
    (hnum : ∀ k, (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k))
    (hcomplex : ∀ k z j, (Vdetect k z j).ComplexityLE
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k)))
    (hcap : ∀ k z j, ((Vdetect k z j).normBound : ℝ) ≤ 1)
variable
    {Forecast : Stage → Type} [∀ k, Nonempty (Forecast k)]
    (Pnative massLog capLog Edata : Stage → ℝ)
    (data : ∀ k, Forecast k → ActualForecastData N poly (Pnative k) (massLog k) (capLog k) (Edata k))
variable
    (hNative : ∀ k, 0 ≤ Pnative k)
    (hAccuracy : ∀ k, 2 * u k + 4 * p k + 12 ≤ Edata k)
    (hCap : ∀ k, Real.exp (capLog k) ≤ cap k)
    (hPrecision : ∀ k, actualForecastDataModelRequired (budget k) (Pnative k) (massLog k)
      (u k) (p k) ≤ E k)
variable
    {History : Stage → Type} [∀ k, Fintype (History k)]
    {Freq Bin Y : ∀ k, History k → Type}
    [∀ k h, Fintype (Freq k h)] [∀ k h, Fintype (Bin k h)]
    (F : ∀ k h, Freq k h → integerBox N → Y k h → ℂ)
    (netCenters : ∀ k h, Freq k h → Bin k h → Y k h → ℂ)
    {ε : ∀ k, History k → ℝ}
    (hnet : ∀ k h f x, ∃ i, ∀ y, ‖F k h f x y - netCenters k h f i y‖ ≤ ε k h)
variable
    (a : integerBox N → ℝ) (inputCap : ℝ)
    (ha : ∀ x, |a x| ≤ Real.exp inputCap)
    (hInputCap : ∀ k, inputCap ≤ p k)
variable
    (historyLog frequencyLog binLog Eres : Stage → ℝ) (stageLog : ℝ)
    (hHistory : ∀ k, (Fintype.card (History k) : ℝ) ≤ Real.exp (historyLog k))
    (hFrequency : ∀ k h, (Fintype.card (Freq k h) : ℝ) ≤ Real.exp (frequencyLog k))
    (hBin : ∀ k h, (Fintype.card (Bin k h) : ℝ) ≤ Real.exp (binLog k))
    (hStageCount : (Fintype.card Stage : ℝ) + 1 ≤ Real.exp stageLog)
    (hErrorBudget : ∀ k, historyLog k + frequencyLog k + binLog k + gainLog +
      Eres k + stageLog + 6 ≤ u k)

include hgood hproductive htest hgain hmean hModel hstep hSlices hDense hnum hcomplex hcap
  hNative hAccuracy hCap hPrecision ha hInputCap hHistory hFrequency hBin
  hStageCount hErrorBudget in

theorem exists_preparedFiniteScheduleExternalMaskProductiveGood :
    let input : ∀ k, ExternalHistoryMaskIndex (Freq k) (Bin k) → integerBox N → ℂ :=
      fun k => externalHistoryMaskFamily (F k) (netCenters k) (hnet k)
        (fun x => (a x : ℂ))
    let tests : ∀ k z, Tests k z → integerBox
        (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value) (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)) → ℂ :=
      fun k z j t => star ((Vdetect k z j).eval
        (commonStrideIndex (cdetect k z j) (stepdetect k z j) t.val))
    let commonBudget := fun k => max (budget k) (3 * Pnative k + 3)
    let Qmodel := fun k => max (commonBudget k) (2 * u k + 4 * p k + max 0 (massLog k) + 20)
    let native := fun k => twistedNativeSampleFunctions (1 : Fin nX → ℕ) (degree k) (commonBudget k)
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, (fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)
        (Real.exp (commonBudget k)) (Real.exp (commonBudget k))
        ⟨Real.exp (commonBudget k), Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm : Stage → (integerBox N → ℂ) → ℝ := fun k =>
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical (slices k) (tests k)
    let selectedLocal : Stage → (integerBox N → ℂ) →
        (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U × (bases × rectangularWeightIndices 0 width 1) → ℂ) → Prop :=
      fun k err errLocal => ∀ center z, ∃ j, errLocal (center, z) =
        𝔼 t ∈ slices k z j, err (physical z t) * tests k z j t
    ∃ models : ∀ k, ExternalHistoryMaskIndex (Freq k) (Bin k) → CenteredForecastModel (integerBox N),
      (∀ k branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        (native k) (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox)
        (fun f => (data k f).target) (localSeminorm k) (selectedLocal k) (input k branch)
        (Real.exp (Qmodel k + 2)) (Real.exp (-u k))
        (Real.exp (2 * Qmodel k + 2 * u k + 4 * p k + 34)) (models k branch)) ∧
      PreparedCenteredStagedModelProductiveGoodConclusion (m := m) (nX := nX) (M := M)
        prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
        physical slices tests models Eres := by
  intro input
  have hinput (k) (branch) (x) : ‖input k branch x‖ ≤ Real.exp (p k) :=
    (externalHistoryMaskFamily_real_norm_le_exp (F k) (netCenters k) (hnet k) a ha
      branch x).trans (Real.exp_le_exp.mpr (hInputCap k))
  have hBranch (k) :
      (Fintype.card (ExternalHistoryMaskIndex (Freq k) (Bin k)) : ℝ) ≤
        Real.exp (historyLog k + frequencyLog k + binLog k) :=
    externalHistoryMaskIndex_card_le_exp (Freq k) (Bin k) (hHistory k) (hFrequency k) (hBin k)
  exact exists_preparedFiniteScheduleActualDegreeProductiveGood
    (prep := prep) (U := U) (b := b) (S := S) (bW := bW) (hb := hb) (o := o)
    (hR := hR) (hσ := hσ) (μ := μ) (poly := poly) (hm := hm) (stride := stride)
    (width := width) (bases := bases) (gainLog := gainLog) (gain := gain) (Q := Q)
    (e := e) (law := law) (N := N) (test := test) (hweight := hweight)
    (hgood := hgood) (hproductive := hproductive) (htest := htest) (hgain := hgain) (hmean := hmean)
    (Pdetect := Pdetect) (hbox := hbox) (physical := physical)
    (degree := degree) (u := u) (p := p) (cap := cap) (sliceLog := sliceLog)
    (testLog := testLog) (budget := budget) (E := E) (hModel := hModel)
    (Ddetect := Ddetect) (Vdetect := Vdetect) (slices := slices) (cdetect := cdetect)
    (stepdetect := stepdetect) (Hdetect := Hdetect) (hstep := hstep) (hSlices := hSlices)
    (hDense := hDense) (hnum := hnum) (hcomplex := hcomplex) (hcap := hcap)
    (Pnative := Pnative) (massLog := massLog) (capLog := capLog) (Edata := Edata)
    (data := data) (hNative := hNative) (hAccuracy := hAccuracy) (hCap := hCap)
    (hPrecision := hPrecision) (input := input) (hinput := hinput)
    (Bbranch := fun k => historyLog k + frequencyLog k + binLog k) (Eres := Eres)
    (stageLog := stageLog) (hBranch := hBranch) (hStageCount := hStageCount)
    (hErrorBudget := hErrorBudget)

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

noncomputable section

attribute [local irreducible] preparedSamplerTransverse preparedCommonBlockCount RankPreparationLayer.rank
attribute [local irreducible] PreparedFiniteScheduleDegreeModelsAtLaw integerBox allocatedPrincipalSides

variable
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
    (bW : ∀ j, Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    [IsProbabilityMeasure μ]
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (hgood : PreparedCenteredShortForecastGoodConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law)
    (hproductive : PreparedCenteredForecastProductiveConclusion (nX := nX) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S
      hb o hR hσ μ poly hm N width bases gainLog law)
    (htest : ∀ x, |test x| ≤ 1) (hgain : Real.exp (-gainLog) ≤ gain)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ)))

local instance (j : Fin m) : DecidableEq (PreparedSamplerContinuous prep j) := Classical.decEq _
local instance (a : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)) :
    DecidableEq (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)) a) :=
  Classical.decEq _

variable
    (Pdetect : Polynomial ℕ) (hbox : (integerBox N).Nonempty)
    (physical : (bases × rectangularWeightIndices 0 width 1) → integerBox (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value)
      (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)) → integerBox N)
variable
    {Stage : Type} [Fintype Stage]
    (degree : Stage → ℕ) (u p cap sliceLog testLog budget E : Stage → ℝ)
variable
    (hModel : ∀ k : Stage, PreparedFiniteScheduleDegreeModelsAtLaw
      (m := m) (nX := nX) (R := R) (σ := σ)
      (Path := bases × rectangularWeightIndices 0 width 1) (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N Pdetect μ poly hbox law hweight
      physical (degree k) (u k) (p k) (cap k) (sliceLog k) (testLog k) (budget k) (E k))
variable
    {L : Stage → Type} [∀ k, LieRing (L k)] [∀ k, LieAlgebra ℚ (L k)]
    {dims : Stage → ℕ}
    [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L k)]
    [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L k)]
    [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L k)] [∀ k, T2Space (ℝ ⊗[ℚ] L k)]
    (D : ∀ k, RationalFilteredNilmanifold (L k) (degree k) (dims k))
variable
    (hSliceLog : ∀ k, 0 ≤ sliceLog k)
    (hDetectorBudget : ∀ k, 1 ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k))
    (hGeometry : ∀ k, (D k).GeometryComplexityLE
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k)))
    (hnum : ∀ k, (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k))
variable
    {Forecast : Stage → Type} [∀ k, Nonempty (Forecast k)]
    (Pnative massLog capLog Edata : Stage → ℝ)
    (data : ∀ k, Forecast k → ActualForecastData N poly (Pnative k) (massLog k) (capLog k) (Edata k))
variable
    (hNative : ∀ k, 0 ≤ Pnative k)
    (hAccuracy : ∀ k, 2 * u k + 4 * p k + 12 ≤ Edata k)
    (hCap : ∀ k, Real.exp (capLog k) ≤ cap k)
    (hPrecision : ∀ k, actualForecastDataModelRequired (budget k) (Pnative k) (massLog k)
      (u k) (p k) ≤ E k)
variable
    {History : Stage → Type} [∀ k, Fintype (History k)]
    {Freq Bin Y : ∀ k, History k → Type}
    [∀ k h, Fintype (Freq k h)] [∀ k h, Fintype (Bin k h)]
    (F : ∀ k h, Freq k h → integerBox N → Y k h → ℂ)
    (netCenters : ∀ k h, Freq k h → Bin k h → Y k h → ℂ)
    {ε : ∀ k, History k → ℝ}
    (hnet : ∀ k h f x, ∃ i, ∀ y, ‖F k h f x y - netCenters k h f i y‖ ≤ ε k h)
variable
    (a : integerBox N → ℝ) (inputCap : ℝ)
    (ha : ∀ x, |a x| ≤ Real.exp inputCap)
    (hInputCap : ∀ k, inputCap ≤ p k)
variable
    (historyLog frequencyLog binLog Eres : Stage → ℝ) (stageLog : ℝ)
    (hHistory : ∀ k, (Fintype.card (History k) : ℝ) ≤ Real.exp (historyLog k))
    (hFrequency : ∀ k h, (Fintype.card (Freq k h) : ℝ) ≤ Real.exp (frequencyLog k))
    (hBin : ∀ k h, (Fintype.card (Bin k h) : ℝ) ≤ Real.exp (binLog k))
    (hStageCount : (Fintype.card Stage : ℝ) + 1 ≤ Real.exp stageLog)
    (hErrorBudget : ∀ k, historyLog k + frequencyLog k + binLog k + gainLog +
      Eres k + stageLog + 6 ≤ u k)

include hgood hproductive htest hgain hmean hModel hSliceLog hDetectorBudget hGeometry hnum
  hNative hAccuracy hCap hPrecision ha hInputCap hHistory hFrequency hBin
  hStageCount hErrorBudget in

theorem exists_preparedFiniteScheduleUniversalMaskProductiveGood :
    let input : ∀ k, ExternalHistoryMaskIndex (Freq k) (Bin k) → integerBox N → ℂ :=
      fun k => externalHistoryMaskFamily (F k) (netCenters k) (hnet k)
        (fun x => (a x : ℂ))
    let Packet := fun k => LocalMajorSliceTest (D k)
      (Sum.elim (fun _ : EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)) => S.value)
        (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S))
      (sliceLog k) (Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k))
    let commonBudget := fun k => max (budget k) (3 * Pnative k + 3)
    let Qmodel := fun k => max (commonBudget k) (2 * u k + 4 * p k + max 0 (massLog k) + 20)
    let native := fun k => twistedNativeSampleFunctions (1 : Fin nX → ℕ) (degree k) (commonBudget k)
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, (fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)
        (Real.exp (commonBudget k)) (Real.exp (commonBudget k))
        ⟨Real.exp (commonBudget k), Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm : Stage → (integerBox N → ℂ) → ℝ := fun k =>
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical
        (fun _ (j : Packet k) => j.slice.subtypeSites)
        (fun _ (j : Packet k) t => j.weight t.val)
    let selectedLocal : Stage → (integerBox N → ℂ) →
        (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U × (bases × rectangularWeightIndices 0 width 1) → ℂ) → Prop :=
      fun k err errLocal => ∀ center z, ∃ j : Packet k, errLocal (center, z) =
        𝔼 t ∈ j.slice.subtypeSites, err (physical z t) * j.weight t.val
    ∃ models : ∀ k, ExternalHistoryMaskIndex (Freq k) (Bin k) → CenteredForecastModel (integerBox N),
      (∀ k branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        (native k) (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox)
        (fun f => (data k f).target) (localSeminorm k) (selectedLocal k) (input k branch)
        (Real.exp (Qmodel k + 2)) (Real.exp (-u k))
        (Real.exp (2 * Qmodel k + 2 * u k + 4 * p k + 34)) (models k branch)) ∧
      PreparedCenteredStagedModelProductiveGoodConclusion (m := m) (nX := nX) (M := M)
        prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
        physical (fun k _ (j : Packet k) => j.slice.subtypeSites)
        (fun k _ (j : Packet k) t => j.weight t.val) models Eres := by
  intro input Packet commonBudget Qmodel native localSeminorm selectedLocal
  let sides := Sum.elim
    (fun _ : EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)) => S.value)
    (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)
  have hSides (i : LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) :
      0 < sides i := by
    cases i with
    | inl g => exact S.positive
    | inr j =>
      exact allocatedPrincipalSides_pos
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S j
  let : ∀ k, Nonempty (Packet k) := fun k => LocalMajorSliceTest.nonempty (D k) sides hSides
    (sliceLog k) (Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k))
    (hSliceLog k) (hDetectorBudget k) (hGeometry k)
  exact exists_preparedFiniteScheduleExternalMaskProductiveGood
    (prep := prep) (U := U) (b := b) (S := S) (bW := bW) (hb := hb) (o := o)
    (hR := hR) (hσ := hσ) (μ := μ) (poly := poly) (hm := hm) (stride := stride)
    (width := width) (bases := bases) (gainLog := gainLog) (gain := gain) (Q := Q)
    (e := e) (law := law) (N := N) (test := test) (hweight := hweight)
    (hgood := hgood) (hproductive := hproductive) (htest := htest) (hgain := hgain) (hmean := hmean)
    (Pdetect := Pdetect) (hbox := hbox) (physical := physical)
    (degree := degree) (u := u) (p := p) (cap := cap) (sliceLog := sliceLog)
    (testLog := testLog) (budget := budget) (E := E) (hModel := hModel)
    (Tests := fun k _ => Packet k) (Ldetect := fun k _ _ => L k) (dims := fun k _ _ => dims k)
    (Ddetect := fun k _ _ => D k) (Vdetect := fun k _ j => j.test)
    (slices := fun k _ j => j.slice.subtypeSites)
    (cdetect := fun k _ j i => (j.slice.start i : ℤ))
    (stepdetect := fun k _ j => j.stride) (Hdetect := fun k _ j => j.slice.length)
    (hstep := fun k _ j => j.stride_pos)
    (hSlices := fun k _ j => j.slice.subtypeSites_image_val.trans j.slice.integerPoints_eq_commonStrideBox)
    (hDense := fun k _ j => j.slice.subtypeSites_dense j.dense) (hnum := hnum)
    (hcomplex := fun k _ j => j.complexity) (hcap := fun k _ j => j.norm)
    (Pnative := Pnative) (massLog := massLog) (capLog := capLog) (Edata := Edata)
    (data := data) (hNative := hNative) (hAccuracy := hAccuracy) (hCap := hCap)
    (hPrecision := hPrecision) (F := F) (netCenters := netCenters) (hnet := hnet)
    (a := a) (inputCap := inputCap) (ha := ha) (hInputCap := hInputCap)
    (historyLog := historyLog) (frequencyLog := frequencyLog) (binLog := binLog)
    (hHistory := hHistory) (hFrequency := hFrequency) (hBin := hBin) (Eres := Eres)
    (stageLog := stageLog) (hStageCount := hStageCount) (hErrorBudget := hErrorBudget)

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateCoveredFamilySuccessor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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

namespace AllocatedExternalCandidateSampler

def FamilyGlobalizationAt
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {degree d f : ℕ} (D : RationalFilteredNilmanifold L degree d)
    (Fmark : RationalFilteredNilmanifold M degree f) (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (ℓ : ℝ≥0) (netExponent : ℕ) (p outputCost : ℝ) : Prop :=
  (∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j) →
  (∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
  D.GeometryComplexityLE p → Fmark.GeometryComplexityLE p →
  (∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p) →
  (ℓ : ℝ) ≤ Real.exp p →
  (∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x)) →
  (∀ x y, (observable x y).im = 0 ∧ 0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1) →
  (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
    (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + netExponent) ^ netExponent) ∧
    ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
      ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η) →
  (∀ x, ‖weight x‖ ≤ Real.exp p) →
  ∀ P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
    observable weight p (Real.exp (-p)) (Real.exp (-p)),
  Nonempty (P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost)))

theorem DegreeGlobalizationAt.family
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {degree d f netExponent : ℕ} {p outputCost : ℝ} {weight : (X → ℤ) → ℂ}
    (rule : A.DegreeGlobalizationAt (E := E) weight degree netExponent p outputCost)
    (D : RationalFilteredNilmanifold L degree d)
    (Fmark : RationalFilteredNilmanifold M degree f) (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (observable : (X → ℤ) → D.Space → ℂ) (ℓ : ℝ≥0) :
    A.FamilyGlobalizationAt (E := E) D Fmark φ marked observable weight ℓ netExponent p outputCost := by
  intro hφ hsurj hD hF hmap
  exact rule D Fmark φ hφ hsurj hD hF hmap marked observable ℓ

theorem familyGlobalizationAt_zero
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d f : ℕ} (D : RationalFilteredNilmanifold L 0 d)
    (Fmark : RationalFilteredNilmanifold M 0 f) (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (ℓ : ℝ≥0) (netExponent : ℕ) (p : ℝ) :
    A.FamilyGlobalizationAt (E := E) D Fmark φ marked observable weight ℓ netExponent p p := by
  intro hφ hsurj hD hF hmap hℓ hLip hpositive hnet hweight P
  exact P.conclusion_stepZero A D Fmark.filtration φ marked observable weight

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

universe uL uM uX

namespace Erdos3.RationalFilteredNilmanifold

noncomputable def refilteredQuotientNetExponent (s r e : ℕ) : ℕ :=
  Classical.choose (exists_uniform_controlled_native_external_nets.{uL, uM, uX, 0, uL, uL} (s + 1) (s + 1) r e)

theorem refilteredQuotientNetExponent_ge_two (s r e : ℕ) :
    2 ≤ refilteredQuotientNetExponent.{uL, uM, uX} s r e :=
  (Classical.choose_spec (exists_uniform_controlled_native_external_nets.{uL, uM, uX, 0, uL, uL}
    (s + 1) (s + 1) r e)).1

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G : Type*} {X : Type uX} [Fintype G] [Fintype X]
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

namespace AllocatedExternalCandidateProblem

variable {L : Type uL} {M : Type uM} {ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = Dref.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hQF : QF.filtration = Fref.filtration.quotientTop)
    [TopologicalSpace (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]

variable (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (K : ℝ≥0)

variable
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [T2Space (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]

set_option maxHeartbeats 950000 in
theorem exists_refilteredQuotient_uniform_nets
    (r e : ℕ) (cap ℓ : ℝ≥0) {p dictBound : ℝ} {rightDenominator : ℕ}
    (rightDictionary : D.NativeGridRightDictionary rightDenominator dictBound)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hF : Fref.GeometryComplexityLE p)
    (hcap : 1 ≤ cap) (hcapBound : (cap : ℝ) ≤ Real.exp ((p + 2) ^ r))
    (hK : (K : ℝ) ≤ Real.exp p) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hcount : (rightDictionary.count : ℝ) ≤ Real.exp p)
    (hLip : ∀ x ∈ integerBox N, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x ∈ integerBox N, ∀ y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (hleft : ∀ x ∈ integerBox N, ∀ i,
      |(D.basis.baseChange ℝ).repr
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) left).coord i| ≤ cap)
    (hright : ∀ x ∈ integerBox N,
      (D.basis.baseChange ℝ).equivFun
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) right).coord ∈ realDenominatorGrid rightDenominator)
    (hrecovery :
      letI := Q.metricSpace
      letI := Fref.metricSpace
      let diagram := Dref.markedTopQuotientDiagram Fref
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q
      ∀ x ∈ integerBox N, ∀ a r₀ : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ cap) →
        (D.basis.baseChange ℝ).equivFun r₀.coord ∈
          realDenominatorGrid rightDictionary.denominator →
        let frozen := fun source : Dref.RealGroup => observable x (QuotientGroup.mk
          (a * realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl source * r₀))
        ∀ source, positiveImageSlice diagram K frozen
          (diagram source).2 (diagram source).1 = frozen source) :
    letI := Q.metricSpace
    letI := Fref.metricSpace
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / ε) +
        RationalFilteredNilmanifold.refilteredQuotientNetExponent.{uL, uM, uX} s r e) ^
        RationalFilteredNilmanifold.refilteredQuotientNetExponent.{uL, uM, uX} s r e) ∧
      ∃ centers : Fin n → Q.Space → ℂ,
        (∀ i, LipschitzWith K (centers i)) ∧
        (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
        (∀ i y, ‖centers i y‖ ≤ 1) ∧
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q
            left right markedMiddle K x y - centers i y‖ ≤ ε := by
  let := Q.metricSpace
  let := Fref.metricSpace
  let sites := {x : X → ℤ // x ∈ integerBox N}
  let family : sites → D.Space → ℂ := fun x => observable x.val
  let inclusion : Dref.RealGroup → D.RealGroup :=
    realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra W).incl
  let diagram := Dref.markedTopQuotientDiagram Fref
    (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q
  let leftAt (x : sites) : coordinateBox
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ) cap :=
    ⟨D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      (P.physicalIntegerPoint x.val) left, hleft x.val x.property⟩
  let rightAt (x : sites) : D.RealGroup :=
    D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
      (P.physicalIntegerPoint x.val) right
  obtain ⟨label, hlabel⟩ := rightDictionary.labeling rightAt
    (fun x => hright x.val x.property)
  have hmember η hη hη1 := hnet η hη hη1
  have hmember' : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → sites, ∀ x, ∃ i, ∀ y, ‖family x y - family (oc i) y‖ ≤ η := by
    intro η hη hη1
    obtain ⟨n, hn, oc, hoc⟩ := hmember η hη hη1
    exact ⟨n, hn, oc, fun x => hoc x.val x.property⟩
  have hrec (x : sites) (a : coordinateBox
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ) cap)
      (j : Fin rightDictionary.count) :=
    exists_lipschitz_reconstruction_of_positiveImageSlice_eq diagram K
      (fun source => family x (QuotientGroup.mk (a.val * inclusion source * rightDictionary.representative j)))
      (fun _ => (hpositive x.val x.property _).2.1)
      (hrecovery x.val x.property a.val (rightDictionary.representative j) a.property
        (rightDictionary.representative_bounds j).2)
  have hfixed := (Classical.choose_spec
    (RationalFilteredNilmanifold.exists_uniform_controlled_native_external_nets.{uL, uM, uX, 0, uL, uL}
      (s + 1) (s + 1) r e)).2 D Fref cap K ℓ hp hD hF hcap hcapBound hK hℓ
    (by simpa only [Fintype.card_fin] using hcount)
    family inclusion rightDictionary.representative diagram
    (fun x => hLip x.val x.property) (fun x y => hpositive x.val x.property y) hmember' hrec
  dsimp only at hfixed ⊢
  intro ε hε hε1
  obtain ⟨n, hn, centers, hcentersLip, hunit, hnorm, _, hcover⟩ := hfixed ε hε hε1
  refine ⟨n, hn, centers, hcentersLip, hunit, hnorm, ?_⟩
  intro x hx
  let site : sites := ⟨x, hx⟩
  have hfrozen : P.refilteredFrozenObservable A Fmark φ W Dref left right x =
      fun source => family site (QuotientGroup.mk
        ((leftAt site).val * inclusion source * rightDictionary.representative (label site))) := by
    funext source
    exact congrArg (observable x) ((hlabel site).2 ((leftAt site).val * inclusion source))
  obtain ⟨i, hi⟩ := hcover site (leftAt site) (label site)
    (QuotientGroup.mk (Fref.filtration.realification.polynomialOrbitEval
      (fullTaggedVariableWeight (X := X) J) (P.physicalIntegerPoint x) markedMiddle))
  refine ⟨i, ?_⟩
  simpa only [refilteredQuotientObservable, hfrozen] using hi

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

universe uL uM uX

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G : Type*} {X : Type uX} [Fintype G] [Fintype X]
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

namespace AllocatedExternalCandidateProblem

variable {L : Type uL} {M : Type uM} {ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = Dref.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hQF : QF.filtration = Fref.filtration.quotientTop)
    [TopologicalSpace (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]

variable (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (K : ℝ≥0)

variable
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]
    [T2Space (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))]

theorem exists_refilteredQuotient_uniform_member_nets
    (r e : ℕ) (cap ℓ : ℝ≥0) {p dictBound : ℝ} {rightDenominator : ℕ}
    (rightDictionary : D.NativeGridRightDictionary rightDenominator dictBound)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hF : Fref.GeometryComplexityLE p)
    (hcap : 1 ≤ cap) (hcapBound : (cap : ℝ) ≤ Real.exp ((p + 2) ^ r))
    (hK : (K : ℝ) ≤ Real.exp p) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hcount : (rightDictionary.count : ℝ) ≤ Real.exp p)
    (hLip : ∀ x ∈ integerBox N, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x ∈ integerBox N, ∀ y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (hleft : ∀ x ∈ integerBox N, ∀ i,
      |(D.basis.baseChange ℝ).repr
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) left).coord i| ≤ cap)
    (hright : ∀ x ∈ integerBox N,
      (D.basis.baseChange ℝ).equivFun
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) right).coord ∈ realDenominatorGrid rightDenominator)
    (hrecovery :
      letI := Q.metricSpace
      letI := Fref.metricSpace
      let diagram := Dref.markedTopQuotientDiagram Fref
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q
      ∀ x ∈ integerBox N, ∀ a r₀ : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ cap) →
        (D.basis.baseChange ℝ).equivFun r₀.coord ∈
          realDenominatorGrid rightDictionary.denominator →
        let frozen := fun source : Dref.RealGroup => observable x (QuotientGroup.mk
          (a * realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl source * r₀))
        ∀ source, positiveImageSlice diagram K frozen
          (diagram source).2 (diagram source).1 = frozen source) :
    letI := Q.metricSpace
    letI := Fref.metricSpace
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / ε) +
        (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{uL, uM, uX} s r e + 2 : ℕ)) ^
        (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{uL, uM, uX} s r e + 2)) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q
            left right markedMiddle K x y -
            P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q
              left right markedMiddle K (oc i).val y‖ ≤ ε := by
  let := Q.metricSpace
  let := Fref.metricSpace
  let sites := {x : X → ℤ // x ∈ integerBox N}
  have hzero : (fun _ : X => (0 : ℤ)) ∈ integerBox N := by
    apply (mem_integerBox N _).mpr
    intro x
    exact ⟨le_rfl, by exact_mod_cast A.size_pos x⟩
  let : Nonempty sites := ⟨⟨fun _ => 0, hzero⟩⟩
  let family : sites → Q.Space → ℂ := fun x =>
    P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q
      left right markedMiddle K x.val
  have hfixed := P.exists_refilteredQuotient_uniform_nets A Fmark φ hφ W Dref Fref Q
    left right markedMiddle K r e cap ℓ rightDictionary hp hD hF hcap hcapBound
    hK hℓ hcount hLip hpositive hnet hleft hright hrecovery
  have hfunctions : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) +
        RationalFilteredNilmanifold.refilteredQuotientNetExponent.{uL, uM, uX} s r e) ^
        RationalFilteredNilmanifold.refilteredQuotientNetExponent.{uL, uM, uX} s r e) ∧
      ∃ centers : Fin n → Q.Space → ℂ, ∀ x, ∃ i, ∀ y,
        ‖family x y - centers i y‖ ≤ η := by
    intro η hη hη1
    obtain ⟨n, hn, centers, _, _, _, hcover⟩ := hfixed η hη hη1
    exact ⟨n, hn, centers, fun x => hcover x.val x.property⟩
  intro ε hε hε1
  obtain ⟨n, hn, oc, hoc⟩ := exists_uniform_family_member_net_of_polynomial_log
    family hp (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{uL, uM, uX} s r e)
    hfunctions ε hε hε1
  exact ⟨n, hn, oc, fun x hx => hoc ⟨x, hx⟩⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

universe u uX

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G : Type*} {X : Type uX} [Fintype G] [Fintype X]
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

namespace AllocatedExternalCandidateProblem

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

set_option maxHeartbeats 950000 in
theorem exists_covered_refilteredQuotient_uniform_member_nets
    (k e : ℕ) {p coverCost pNext dictBound : ℝ} {rightDenominator : ℕ}
    (rightDictionary : D.NativeGridRightDictionary rightDenominator dictBound)
    (covered : RationalFilteredNilmanifold.AllocatedMarkedCoveredLowerDiagram
      D Fmark φ hφ W k rightDictionary.denominator p coverCost)
    (left right : D.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : covered.Fref.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (ℓ : ℝ≥0) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hpNext : p ≤ pNext) (hcoverNext : coverCost ≤ pNext)
    (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hcount : (rightDictionary.count : ℝ) ≤ Real.exp pNext)
    (hLip : ∀ x ∈ integerBox N, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x ∈ integerBox N, ∀ y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (hleft : ∀ x ∈ integerBox N, ∀ i,
      |(D.basis.baseChange ℝ).repr
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) left).coord i| ≤ Real.exp ((p + 2) ^ k))
    (hright : ∀ x ∈ integerBox N,
      (D.basis.baseChange ℝ).equivFun
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          (P.physicalIntegerPoint x) right).coord ∈ realDenominatorGrid rightDenominator) :
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    letI := realification_moduleTopology_t2 covered.Fref.basis
    letI := moduleTopology ℝ (ℝ ⊗[ℚ]
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1)))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ]
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1))) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    letI := realification_moduleTopology_t2 covered.Q.basis
    letI := covered.Q.metricSpace
    letI := covered.Fref.metricSpace
    let K : ℝ≥0 := ⟨Real.exp covered.pCover, (Real.exp_pos _).le⟩
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pNext + Real.log (1 / ε) +
        (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{u, u, uX} s k e + 2 : ℕ)) ^
        (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{u, u, uX} s k e + 2)) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖P.refilteredQuotientObservable A Fmark φ hφ W covered.Dref covered.Fref covered.Q
            left right markedMiddle K x y -
            P.refilteredQuotientObservable A Fmark φ hφ W covered.Dref covered.Fref covered.Q
              left right markedMiddle K (oc i).val y‖ ≤ ε := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Fref.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Q.basis
  let := covered.Q.metricSpace
  let := covered.Fref.metricSpace
  let K : ℝ≥0 := ⟨Real.exp covered.pCover, (Real.exp_pos _).le⟩
  let cap : ℝ≥0 := ⟨Real.exp ((p + 2) ^ k), (Real.exp_pos _).le⟩
  have hnetNext : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pNext + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η := by
    intro η hη hη1
    obtain ⟨n, hn, oc, hoc⟩ := hnet η hη hη1
    refine ⟨n, hn.trans (Real.exp_le_exp.mpr ?_), oc, hoc⟩
    have hlog : 0 ≤ Real.log (1 / η) :=
      Real.log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hη1))
    exact pow_le_pow_left₀ (by positivity) (by linarith) e
  refine P.exists_refilteredQuotient_uniform_member_nets A Fmark φ hφ W
    covered.Dref covered.Fref covered.Q left right markedMiddle K k e cap ℓ
    rightDictionary (hp.trans hpNext) (hD.mono D hpNext)
    (covered.Fref_geometry.mono covered.Fref hcoverNext) ?_ ?_ ?_
    (hℓ.trans (Real.exp_le_exp.mpr hpNext)) hcount hLip hpositive hnetNext hleft hright ?_
  · change (1 : ℝ) ≤ Real.exp ((p + 2) ^ k)
    exact Real.one_le_exp_iff.mpr (pow_nonneg (by linarith) _)
  · exact Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by linarith : 0 ≤ p + 2) (by linarith) k)
  · exact Real.exp_le_exp.mpr (covered.pCover_le.trans hcoverNext)
  · dsimp only
    intro x hx a r ha hr
    exact covered.recovery a r ha hr (observable x) ℓ hℓ (hLip x hx) (hpositive x hx)

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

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

namespace AllocatedExternalCandidateProblem

variable {L M κ : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {inputDenominator k e : ℕ} {pGeo geoCost dictBound : ℝ}
    (rightDictionary : D.NativeGridRightDictionary inputDenominator dictBound)
    (covered : RationalFilteredNilmanifold.AllocatedMarkedCoveredLowerDiagram
      D Fmark φ hφ W k rightDictionary.denominator pGeo geoCost)
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (ν : κ → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include covered htests hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 950000 in
theorem conclusion_of_covered_nativeReset_degreeRule
    {Bweight Bobs Lip densityCost p budgetLog massLog : ℝ}
    (C : ℕ) (hp0 : 0 ≤ p) (hC : 2 ≤ C)
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt denominator
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (finiteFreezingInitialPrecision p) (Real.exp budgetLog))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * (Real.exp budgetLog) * max 1 (Real.exp budgetLog)) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hweightCap : Bweight ≤ Real.exp p) (hobsCap : Bobs ≤ Real.exp p)
    (hlipCap : Lip ≤ Real.exp p) (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ (p + C) ^ C) (hdensityInput : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C)
    (hcount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ (p + C) ^ C)
    (hmassLog : massLog ≤ (p + C) ^ C) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0) (hpGeo : 0 ≤ pGeo) (hDGeo : D.GeometryComplexityLE pGeo)
    (hpGeoInput : p ≤ pGeo)
    (hpGeoRec : pGeo ≤ finiteFreezingRecursiveParameter C p)
    (hcoveredRec : geoCost ≤ finiteFreezingRecursiveParameter C p)
    (hℓ : (ℓ : ℝ) ≤ Real.exp pGeo)
    (hRightCount : (rightDictionary.count : ℝ) ≤ Real.exp (finiteFreezingRecursiveParameter C p))
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (hfullLeft : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ x ∈ integerBox N, ∀ i,
      |(D.basis.baseChange ℝ).repr
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x)
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight J)
            sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1))).coord i| ≤
        Real.exp ((pGeo + 2) ^ k))
    (hfullRight : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ x ∈ integerBox N,
      (D.basis.baseChange ℝ).equivFun
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x)
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight J)
            sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2))).coord ∈
        realDenominatorGrid inputDenominator)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s k e + 2)
      (finiteFreezingRecursiveParameter C p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Fref.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Q.basis
  let := covered.Q.metricSpace
  let := covered.Fref.metricSpace
  let K : ℝ≥0 := ⟨Real.exp covered.pCover, (Real.exp_pos _).le⟩
  let left (ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) :=
    D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight J)
      sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1)
  let right (ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) :=
    D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight J)
      sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2)
  have hrecovery (ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) :=
    (P₀.withKeep keep hkeep).refilteredFrozenObservable_recovery_of_coveredDiagram
      A Fmark φ hφ W rightDictionary covered (left ij) (right ij) ℓ hℓ
      (fun x _ => hOriginalLip x) (fun x _ => hpositive x) (hfullLeft ij) (hfullRight ij)
  apply P₀.conclusion_of_globalNativeReset_dictionary_successor Fmark φ hφ keep hkeep W
    covered.Dref covered.Dref_filtration covered.Fref covered.Fref_filtration
    sectionMap hSectionFilt c ν hF factors reset tests htests hσ1 H hH hchart hsmall hp
    covered.Q covered.Q_filtration covered.Fquot covered.Fquot_filtration K
    C hp0 hC dictionary hslowMark hgrid hdensity hfloor hBweight hBobs hLip hweight hnorm hlip
    hweightCap hobsCap hlipCap hscoreInput hcostInput hdensityInput hbudgetLog0 hbudgetLog hcount
    hmassLog hmassInput hsection dw hdb hW hsurj hξ1 hrecovery
  intro ij lowerProblem
  have hnet := (P₀.withKeep keep hkeep).exists_covered_refilteredQuotient_uniform_member_nets
    A Fmark φ hφ W k e rightDictionary covered (left ij) (right ij)
    (factors.markedMiddleOn covered.Fref covered.Fref_filtration) ℓ hpGeo hDGeo hpGeoRec hcoveredRec
    hℓ hRightCount (fun x _ => hOriginalLip x) (fun x _ => hpositive x) hOriginalNet
    (hfullLeft ij) (hfullRight ij)
  let lowerObservable := (P₀.withKeep keep hkeep).refilteredQuotientObservable
    A Fmark φ hφ W covered.Dref covered.Fref covered.Q (left ij) (right ij)
    (factors.markedMiddleOn covered.Fref covered.Fref_filtration) K
  have hLowerLip (x : X → ℤ) : LipschitzWith K (lowerObservable x) := by
    apply positiveImageSlice_lipschitz
    intro source
    exact (hpositive x _).2.1
  have hLowerPositive (x : X → ℤ) (y : covered.Q.Space) :
      (lowerObservable x y).im = 0 ∧ 0 ≤ (lowerObservable x y).re ∧
        (lowerObservable x y).re ≤ 1 :=
    positiveImageExtension_unit_interval _ _ _ _
  exact lowerIH covered.Q covered.Fquot
    (covered.Dref.topQuotientMarkedMap covered.Fref
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
      (D.refilteredMarkedMap_mem_layer Fmark φ hφ W covered.Dref covered.Dref_filtration
        covered.Fref covered.Fref_filtration))
    covered.lower_mark_filtered covered.lower_mark_strong
    (covered.Q_geometry.mono covered.Q hcoveredRec)
    (covered.Fquot_geometry.mono covered.Fquot hcoveredRec)
    (fun i j => (covered.lower_mark_height i j).trans hcoveredRec)
    (covered.Fref.topQuotientOrbit covered.Fquot covered.Fquot_filtration
      (factors.markedMiddleOn covered.Fref covered.Fref_filtration))
    lowerObservable K (Real.exp_le_exp.mpr (covered.pCover_le.trans hcoveredRec))
    hLowerLip hLowerPositive hnet
    (fun x => (hweight x).trans (hweightCap.trans
      (Real.exp_le_exp.mpr (hpGeoInput.trans hpGeoRec)))) lowerProblem

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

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

namespace AllocatedExternalCandidateProblem

variable {L M κ : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {inputDenominator k e : ℕ} {pGeo geoCost dictBound : ℝ}
    (rightDictionary : D.NativeGridRightDictionary inputDenominator dictBound)
    (covered : RationalFilteredNilmanifold.AllocatedMarkedCoveredLowerDiagram
      D Fmark φ hφ W k rightDictionary.denominator pGeo geoCost)
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (ν : κ → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include covered htests hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 950000 in
theorem conclusion_of_covered_nativeReset_familyRule
    {Bweight Bobs Lip densityCost p budgetLog massLog : ℝ}
    (C : ℕ) (hp0 : 0 ≤ p) (hC : 2 ≤ C)
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt denominator
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (finiteFreezingInitialPrecision p) (Real.exp budgetLog))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * (Real.exp budgetLog) * max 1 (Real.exp budgetLog)) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hweightCap : Bweight ≤ Real.exp p) (hobsCap : Bobs ≤ Real.exp p)
    (hlipCap : Lip ≤ Real.exp p) (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ (p + C) ^ C) (hdensityInput : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C)
    (hcount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ (p + C) ^ C)
    (hmassLog : massLog ≤ (p + C) ^ C) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0) (hpGeo : 0 ≤ pGeo) (hDGeo : D.GeometryComplexityLE pGeo)
    (hpGeoInput : p ≤ pGeo)
    (hpGeoRec : pGeo ≤ finiteFreezingRecursiveParameter C p)
    (hcoveredRec : geoCost ≤ finiteFreezingRecursiveParameter C p)
    (hℓ : (ℓ : ℝ) ≤ Real.exp pGeo)
    (hRightCount : (rightDictionary.count : ℝ) ≤ Real.exp (finiteFreezingRecursiveParameter C p))
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (hfullLeft : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ x ∈ integerBox N, ∀ i,
      |(D.basis.baseChange ℝ).repr
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x)
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight J)
            sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1))).coord i| ≤
        Real.exp ((pGeo + 2) ^ k))
    (hfullRight : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ x ∈ integerBox N,
      (D.basis.baseChange ℝ).equivFun
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x)
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight J)
            sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2))).coord ∈
        realDenominatorGrid inputDenominator)
    (outputCost : ℝ)
    (lowerIH :
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      letI := realification_moduleTopology_t2 covered.Fref.basis
      letI := moduleTopology ℝ (ℝ ⊗[ℚ]
        ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1)))
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ]
        ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1))) :=
        IsModuleTopology.isTopologicalAddGroup ℝ _
      letI := realification_moduleTopology_t2 covered.Q.basis
      letI := covered.Q.metricSpace
      letI := covered.Fref.metricSpace
      let K : ℝ≥0 := ⟨Real.exp covered.pCover, (Real.exp_pos _).le⟩
      ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
        A.FamilyGlobalizationAt (E := E) covered.Q covered.Fquot
          (covered.Dref.topQuotientMarkedMap covered.Fref
            (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
            (D.refilteredMarkedMap_mem_layer Fmark φ hφ W covered.Dref covered.Dref_filtration
              covered.Fref covered.Fref_filtration))
          (covered.Fref.topQuotientOrbit covered.Fquot covered.Fquot_filtration
            (factors.markedMiddleOn covered.Fref covered.Fref_filtration))
          ((P₀.withKeep keep hkeep).refilteredQuotientObservable
            A Fmark φ hφ W covered.Dref covered.Fref covered.Q
            (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight J)
              sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1))
            (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight J)
              sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2))
            (factors.markedMiddleOn covered.Fref covered.Fref_filtration) K)
          weight K
          (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s k e + 2)
          (finiteFreezingRecursiveParameter C p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fmark.filtration.gradedRefiltrationSubalgebra
    (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Fref.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ]
    ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ covered.Dref.filtration.layerIdeal (s + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 covered.Q.basis
  let := covered.Q.metricSpace
  let := covered.Fref.metricSpace
  let K : ℝ≥0 := ⟨Real.exp covered.pCover, (Real.exp_pos _).le⟩
  let left (ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) :=
    D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight J)
      sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1)
  let right (ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) :=
    D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight J)
      sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2)
  have hrecovery (ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) :=
    (P₀.withKeep keep hkeep).refilteredFrozenObservable_recovery_of_coveredDiagram
      A Fmark φ hφ W rightDictionary covered (left ij) (right ij) ℓ hℓ
      (fun x _ => hOriginalLip x) (fun x _ => hpositive x) (hfullLeft ij) (hfullRight ij)
  apply P₀.conclusion_of_globalNativeReset_dictionary_successor Fmark φ hφ keep hkeep W
    covered.Dref covered.Dref_filtration covered.Fref covered.Fref_filtration
    sectionMap hSectionFilt c ν hF factors reset tests htests hσ1 H hH hchart hsmall hp
    covered.Q covered.Q_filtration covered.Fquot covered.Fquot_filtration K
    C hp0 hC dictionary hslowMark hgrid hdensity hfloor hBweight hBobs hLip hweight hnorm hlip
    hweightCap hobsCap hlipCap hscoreInput hcostInput hdensityInput hbudgetLog0 hbudgetLog hcount
    hmassLog hmassInput hsection dw hdb hW hsurj hξ1 hrecovery
  intro ij lowerProblem
  have hnet := (P₀.withKeep keep hkeep).exists_covered_refilteredQuotient_uniform_member_nets
    A Fmark φ hφ W k e rightDictionary covered (left ij) (right ij)
    (factors.markedMiddleOn covered.Fref covered.Fref_filtration) ℓ hpGeo hDGeo hpGeoRec hcoveredRec
    hℓ hRightCount (fun x _ => hOriginalLip x) (fun x _ => hpositive x) hOriginalNet
    (hfullLeft ij) (hfullRight ij)
  let lowerObservable := (P₀.withKeep keep hkeep).refilteredQuotientObservable
    A Fmark φ hφ W covered.Dref covered.Fref covered.Q (left ij) (right ij)
    (factors.markedMiddleOn covered.Fref covered.Fref_filtration) K
  have hLowerLip (x : X → ℤ) : LipschitzWith K (lowerObservable x) := by
    apply positiveImageSlice_lipschitz
    intro source
    exact (hpositive x _).2.1
  have hLowerPositive (x : X → ℤ) (y : covered.Q.Space) :
      (lowerObservable x y).im = 0 ∧ 0 ≤ (lowerObservable x y).re ∧
        (lowerObservable x y).re ≤ 1 :=
    positiveImageExtension_unit_interval _ _ _ _
  exact lowerIH ij
    covered.lower_mark_filtered covered.lower_mark_strong
    (covered.Q_geometry.mono covered.Q hcoveredRec)
    (covered.Fquot_geometry.mono covered.Fquot hcoveredRec)
    (fun i j => (covered.lower_mark_height i j).trans hcoveredRec)
    (Real.exp_le_exp.mpr (covered.pCover_le.trans hcoveredRec))
    hLowerLip hLowerPositive hnet
    (fun x => (hweight x).trans (hweightCap.trans
      (Real.exp_le_exp.mpr (hpGeoInput.trans hpGeoRec)))) lowerProblem

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedFiniteForwardPrescribedDegreeProductiveSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem exists_preparedFiniteScheduleDegreeProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    {K : Type} [Fintype K] (degree Cdetect : K → ℕ) (kModel : K)
    (hdegree : ∀ k, degree k ≤ m) (hdegreeZero : degree kModel = 0)
    (hCzero : Cdetect kModel = sampledSupportedSlicedDetectionConstant 0 Pdetect)
    (Bstruct Qstride u p forecastCap : ℝ)
    (sourceU modelLog sliceLog : K → ℝ)
    (hModelSource : sourceU kModel = u + 2 * p + 1)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hsourceU : ∀ k, 0 ≤ sourceU k) (hmodelLog : ∀ k, 0 ≤ modelLog k)
    (hsliceModel : ∀ k, sliceLog k ≤ modelLog k)
    (hcountModel : ∀ k, (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤ Real.exp (modelLog k))
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) + Qstride + ∑ k, Pk k
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog Pphysical
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := preparedFiniteScheduleDirectMaster Bstruct D pRadius Qstride Pphysical sourceU modelLog Prho target detectionGain
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    sliceLog kModel * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
        (detectionGain k) Pphysical coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, Cdetect k = sampledSupportedSlicedDetectionConstant (degree k) Pdetect →
        PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      (∀ k, degree k = 0 →
        Cdetect k = sampledSupportedSlicedDetectionConstant 0 Pdetect →
        PreparedScheduledModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      (∀ k, Cdetect k = sampledSupportedSlicedDetectionConstant (degree k) Pdetect →
        PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride Pmaster Plate (detectionGain kModel) Pphysical coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hSliceLog hCtail hForecastCap hForecastCapP
  obtain ⟨hR, σ, hσ, S, hpRadius, hRbounds, hσone, hσexp, hσinv,
      hFloor, hS, hgap, hGeometryAll, scalarAll, directAll, modelZero, productive⟩ :=
    exists_preparedFiniteScheduleProductiveSource prep U b stride N Pdetect Vtail
      Q hb o bW ν μ μrows degree Cdetect kModel hdegree hdegreeZero hCzero
      Bstruct Qstride u p forecastCap sourceU modelLog sliceLog hModelSource
      Qσ Qw Pmin requestedCoarse gainLog gain Vlog Lmin Qgood
      hm hnX hCoord hB hu hp hsourceU hmodelLog hsliceModel hcountModel
      hQstride hQσ hQw hPmin hLmin hg hVlog hQgood hQexp hgain hnChart hgChart
      hnum hWexp hSliceLog hCtail hForecastCap hForecastCapP
  refine ⟨hR, σ, hσ, S, hpRadius, hRbounds, hσone, hσexp, hσinv,
    hFloor, hS, hgap, hGeometryAll, scalarAll, directAll, modelZero, ?_, productive⟩
  intro k hconstant
  have hWitnessLate : allocatedWitnessScaleLog Pseed Qw ≤ Plate :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact preparedFiniteScheduleDegreeGeometryModel
    (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
    (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
    (selection := enlargedPreparedCommonCanonicalSelection m
      (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
    (stride := stride) (N := N) (Pdetect := Pdetect) (sourceU := sourceU k)
    (pModel := modelLog k) (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ)
    (Cdetect k) hconstant (hdegree k)
    Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
    (detectionGain k) Pphysical coarseTarget pRadius (scalarAll k) (hGeometryAll k)
    (fun j => (hRbounds j).1) (fun j => (hRbounds j).2) (fun _ => hσone)
    (hS.trans (Real.exp_le_exp.mpr hWitnessLate))
    (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep
      (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
    (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep
      (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
    (enlargedPreparedCommonKernel_analytic_capacity m
      (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

def preparedFiniteForwardStageDegree {depth : ℕ}
    (k : PreparedFiniteForwardSlot depth) : ℕ := k.1.val

@[simp] theorem preparedFiniteForwardModelSlot_stageDegree {depth : ℕ}
    (n : Fin (depth + 1)) :
    preparedFiniteForwardStageDegree (preparedFiniteForwardModelSlot n) = n.val := rfl

@[simp] theorem preparedFiniteForwardDetectionSlot_stageDegree {depth : ℕ}
    (n : Fin (depth + 1)) :
    preparedFiniteForwardStageDegree (preparedFiniteForwardDetectionSlot n) = n.val := rfl

theorem preparedFiniteForwardStageDegree_le {depth m : ℕ} (hdepth : depth ≤ m)
    (k : PreparedFiniteForwardSlot depth) : preparedFiniteForwardStageDegree k ≤ m :=
  (Nat.le_of_lt_succ k.1.isLt).trans hdepth

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteForwardDegreeProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    (depth A Cslice : ℕ) (stageCountConstant : ℕ → ℕ)
    (hdepth : depth ≤ m) (hA : 2 ≤ A) (hSliceExponent : Cslice + 1 ≤ A)
    (Bstruct Qstride forecastCap stageLog : ℝ)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let K := PreparedFiniteForwardSlot depth
    let degree : K → ℕ := preparedFiniteForwardStageDegree
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let kModel : K := preparedFiniteForwardModelSlot 0
    let sourceU := fun k : K =>
      preparedFiniteForwardSourcePrecision A stageCountConstant k.1.val Bstruct gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork A stageCountConstant k.1.val Bstruct
    let sliceLog := fun k : K =>
      (preparedFiniteForwardParameter A stageCountConstant k.1.val Bstruct + Cslice) ^ Cslice
    let u := preparedFiniteForwardModelPrecision A stageCountConstant 0 Bstruct gainLog stageLog
    let p := preparedFiniteForwardWork A stageCountConstant 0 Bstruct
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) + Qstride + ∑ k, Pk k
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog Pphysical
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := preparedFiniteScheduleDirectMaster Bstruct D pRadius Qstride Pphysical sourceU modelLog Prho target detectionGain
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
        (detectionGain k) Pphysical coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (preparedFiniteForwardStageDegree_le hdepth k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      (∀ k, PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k)
              (preparedFiniteForwardStageDegree_le hdepth k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      (∀ n : Fin (depth + 1),
        let k : K := preparedFiniteForwardModelSlot n
        PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) n.val
              ((Nat.le_of_lt_succ n.isLt).trans hdepth))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride Pmaster Plate (detectionGain kModel) Pphysical coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro K degree Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hCtail hForecastCap hForecastCapP
  have hcount : (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ)
      ≤ Bstruct :=
    (Nat.cast_le.mpr (enlargedPreparedCommonSampler_dimensions prep
      (modularInitialBlockCount m (nX + m * M)) hCoord).1).trans hnum
  obtain ⟨_hdegreeZeroSlots, hsourceU, hmodelLog, _hsliceModelBase, hcountModel, hmodels⟩ :=
    preparedFiniteForwardSourceSlots_inputs depth m A
      (Fintype.card (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      stageCountConstant hdepth hA hB ⟨hg, hgChart⟩ hstage hcount
  have hcontrolledSlice (k : K) := preparedFiniteForward_controlled_slice_bounds
    A Cslice stageCountConstant k.1.val
    (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
    hA hSliceExponent hB hcount
  have hsliceModel : ∀ k, sliceLog k ≤ modelLog k := fun k => (hcontrolledSlice k).2.1
  have hdegree : ∀ k : K, degree k ≤ m := preparedFiniteForwardStageDegree_le hdepth
  have hModelSource : sourceU kModel = u + 2 * p + 1 := (hmodels 0).1
  have hSliceLog : sliceLog kModel * Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p :=
    (hcontrolledSlice kModel).2.2
  have hu : 0 ≤ u :=
    (preparedFiniteForward_model_precision_bounds A stageCountConstant 0 hB
      ⟨hg, hgChart⟩ hstage).1
  have hp : 0 ≤ p := hmodelLog kModel
  have original := exists_preparedFiniteScheduleDegreeProductiveSource
    (m := m) (nX := nX) (M := M) prep U b stride N Pdetect Vtail
    Q hb o bW ν μ μrows degree Cdetect kModel hdegree rfl rfl
    Bstruct Qstride u p forecastCap sourceU modelLog sliceLog hModelSource
    Qσ Qw Pmin requestedCoarse gainLog gain Vlog Lmin Qgood hm hnX hCoord
    hB hu hp hsourceU hmodelLog hsliceModel hcountModel hQstride hQσ hQw hPmin hLmin
    hg hVlog hQgood hQexp hgain hnChart hgChart
  obtain ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, hdirect, _hmodelZero, hdegreeModel, hproductive⟩ :=
    original hnum hWexp hSliceLog hCtail hForecastCap hForecastCapP
  refine ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, ?_, ?_, ?_, hproductive⟩
  · intro k
    exact hdirect k rfl
  · intro k
    exact hdegreeModel k rfl
  · intro n
    exact hdegreeModel (preparedFiniteForwardModelSlot n) rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteForwardAnchoredDegreeProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    (depth A Cslice Cdirect : ℕ) (stageCountConstant : ℕ → ℕ)
    (degree : PreparedFiniteForwardSlot depth → ℕ)
    (anchorStage : Fin (depth + 1))
    (hdegree : ∀ k, degree k ≤ m)
    (hanchor : degree (preparedFiniteForwardModelSlot anchorStage) = 0)
    (hdepth : depth ≤ m) (hA : 2 ≤ A) (hSliceExponent : Cslice + 1 ≤ A)
    (Bstruct Qstride forecastCap stageLog : ℝ)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let K := PreparedFiniteForwardSlot depth
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let kModel : K := preparedFiniteForwardModelSlot anchorStage
    let sourceU := fun k : K =>
      preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant k.1.val k.2 Bstruct gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork A stageCountConstant k.1.val Bstruct
    let sliceLog := fun k : K =>
      (preparedFiniteForwardParameter A stageCountConstant k.1.val Bstruct + Cslice) ^ Cslice
    let u := preparedFiniteForwardModelPrecision A stageCountConstant anchorStage.val Bstruct gainLog stageLog
    let p := preparedFiniteForwardWork A stageCountConstant anchorStage.val Bstruct
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical m nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) Qstride (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k)
              (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro K Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hCtail hForecastCap hForecastCapP
  have hcount : (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ)
      ≤ Bstruct :=
    (Nat.cast_le.mpr (enlargedPreparedCommonSampler_dimensions prep
      (modularInitialBlockCount m (nX + m * M)) hCoord).1).trans hnum
  obtain ⟨_hdegreeZeroSlots, _hsourceUBase, hmodelLog, _hsliceModelBase, hcountModel, hmodels⟩ :=
    preparedFiniteForwardSourceSlots_inputs depth m A
      (Fintype.card (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      stageCountConstant hdepth hA hB ⟨hg, hgChart⟩ hstage hcount
  have hcontrolledSlice (k : K) := preparedFiniteForward_controlled_slice_bounds
    A Cslice stageCountConstant k.1.val
    (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
    hA hSliceExponent hB hcount
  have hsliceModel : ∀ k, sliceLog k ≤ modelLog k := fun k => (hcontrolledSlice k).2.1
  have hsourceU (k : K) : 0 ≤ sourceU k :=
    preparedFiniteForwardPairedSourcePrecision_nonneg A Cdirect stageCountConstant
      k.1.val k.2 hB ⟨hg, hgChart⟩ hstage
  have hModelSource : sourceU kModel = u + 2 * p + 1 := by
    simpa [sourceU, kModel, preparedFiniteForwardModelSlot,
      preparedFiniteForwardPairedSourcePrecision_model, u, p] using (hmodels anchorStage).1
  have hSliceLog : sliceLog kModel * Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p :=
    (hcontrolledSlice kModel).2.2
  have hu : 0 ≤ u :=
    (preparedFiniteForward_model_precision_bounds A stageCountConstant anchorStage.val hB
      ⟨hg, hgChart⟩ hstage).1
  have hp : 0 ≤ p := hmodelLog kModel
  have original := exists_preparedFiniteScheduleLocalProductiveSource
    (m := m) (nX := nX) (M := M) prep U b stride N Pdetect Vtail
    Q hb o bW ν μ μrows degree Cdetect kModel hdegree hanchor
    (by simp only [Cdetect, kModel, hanchor])
    Bstruct Qstride u p forecastCap sourceU modelLog sliceLog hModelSource
    Qσ Qw Pmin requestedCoarse gainLog gain Vlog Lmin Qgood hm hnX hCoord
    hB hu hp hsourceU hmodelLog hsliceModel hcountModel hQstride hQσ hQw hPmin hLmin
    hg hVlog hQgood hQexp hgain hnChart hgChart
  obtain ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, hdirect, _hmodelZero, hdegreeModel, hproductive⟩ :=
    original hnum hWexp hSliceLog hCtail hForecastCap hForecastCapP
  refine ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, ?_, ?_, hproductive⟩
  · intro k
    exact hdirect k rfl
  · intro k
    exact hdegreeModel k rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem exists_preparedFiniteForwardPrescribedDegreeProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    (depth A Cslice Cdirect : ℕ) (stageCountConstant : ℕ → ℕ)
    (degree : PreparedFiniteForwardSlot depth → ℕ)
    (hdegree : ∀ k, degree k ≤ m)
    (hanchor : degree (preparedFiniteForwardModelSlot 0) = 0)
    (hdepth : depth ≤ m) (hA : 2 ≤ A) (hSliceExponent : Cslice + 1 ≤ A)
    (Bstruct Qstride forecastCap stageLog : ℝ)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let K := PreparedFiniteForwardSlot depth
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let kModel : K := preparedFiniteForwardModelSlot 0
    let sourceU := fun k : K =>
      preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant k.1.val k.2 Bstruct gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork A stageCountConstant k.1.val Bstruct
    let sliceLog := fun k : K =>
      (preparedFiniteForwardParameter A stageCountConstant k.1.val Bstruct + Cslice) ^ Cslice
    let u := preparedFiniteForwardModelPrecision A stageCountConstant 0 Bstruct gainLog stageLog
    let p := preparedFiniteForwardWork A stageCountConstant 0 Bstruct
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical m nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) Qstride (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k)
              (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro K Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hCtail hForecastCap hForecastCapP
  have hcount : (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ)
      ≤ Bstruct :=
    (Nat.cast_le.mpr (enlargedPreparedCommonSampler_dimensions prep
      (modularInitialBlockCount m (nX + m * M)) hCoord).1).trans hnum
  obtain ⟨_hdegreeZeroSlots, _hsourceUBase, hmodelLog, _hsliceModelBase, hcountModel, hmodels⟩ :=
    preparedFiniteForwardSourceSlots_inputs depth m A
      (Fintype.card (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      stageCountConstant hdepth hA hB ⟨hg, hgChart⟩ hstage hcount
  have hcontrolledSlice (k : K) := preparedFiniteForward_controlled_slice_bounds
    A Cslice stageCountConstant k.1.val
    (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
    hA hSliceExponent hB hcount
  have hsliceModel : ∀ k, sliceLog k ≤ modelLog k := fun k => (hcontrolledSlice k).2.1
  have hsourceU (k : K) : 0 ≤ sourceU k :=
    preparedFiniteForwardPairedSourcePrecision_nonneg A Cdirect stageCountConstant
      k.1.val k.2 hB ⟨hg, hgChart⟩ hstage
  have hModelSource : sourceU kModel = u + 2 * p + 1 := by
    simpa [sourceU, kModel, preparedFiniteForwardModelSlot,
      preparedFiniteForwardPairedSourcePrecision_model, u, p] using (hmodels 0).1
  have hSliceLog : sliceLog kModel * Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p :=
    (hcontrolledSlice kModel).2.2
  have hu : 0 ≤ u :=
    (preparedFiniteForward_model_precision_bounds A stageCountConstant 0 hB
      ⟨hg, hgChart⟩ hstage).1
  have hp : 0 ≤ p := hmodelLog kModel
  have original := exists_preparedFiniteScheduleLocalProductiveSource
    (m := m) (nX := nX) (M := M) prep U b stride N Pdetect Vtail
    Q hb o bW ν μ μrows degree Cdetect kModel hdegree hanchor
    (by simp only [Cdetect, kModel, hanchor])
    Bstruct Qstride u p forecastCap sourceU modelLog sliceLog hModelSource
    Qσ Qw Pmin requestedCoarse gainLog gain Vlog Lmin Qgood hm hnX hCoord
    hB hu hp hsourceU hmodelLog hsliceModel hcountModel hQstride hQσ hQw hPmin hLmin
    hg hVlog hQgood hQexp hgain hnChart hgChart
  obtain ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, hdirect, _hmodelZero, hdegreeModel, hproductive⟩ :=
    original hnum hWexp hSliceLog hCtail hForecastCap hForecastCapP
  refine ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, ?_, ?_, hproductive⟩
  · intro k
    exact hdirect k rfl
  · intro k
    exact hdegreeModel k rfl

def preparedFiniteForwardTerminalDegree {depth : ℕ}
    (k : PreparedFiniteForwardSlot depth) : ℕ :=
  if k.1.val < depth then k.1.val else 0

@[simp] theorem preparedFiniteForwardTerminalDegree_before {depth : ℕ}
    (k : PreparedFiniteForwardSlot depth) (hk : k.1.val < depth) :
    preparedFiniteForwardTerminalDegree k = k.1.val := by
  simp [preparedFiniteForwardTerminalDegree, hk]

@[simp] theorem preparedFiniteForwardTerminalDegree_last (depth : ℕ) (direct : Bool) :
    preparedFiniteForwardTerminalDegree (⟨depth, Nat.lt_succ_self depth⟩, direct) = 0 := by
  simp [preparedFiniteForwardTerminalDegree]

@[simp] theorem preparedFiniteForwardTerminalDegree_anchor (depth : ℕ) :
    preparedFiniteForwardTerminalDegree (preparedFiniteForwardModelSlot (0 : Fin (depth + 1))) = 0 := by
  change (if (0 : ℕ) < depth then (0 : ℕ) else 0) = 0
  exact ite_self 0

theorem preparedFiniteForwardTerminalDegree_le {depth m : ℕ} (hdepth : depth ≤ m)
    (k : PreparedFiniteForwardSlot depth) : preparedFiniteForwardTerminalDegree k ≤ m := by
  unfold preparedFiniteForwardTerminalDegree
  split_ifs with hk
  · exact hk.le.trans hdepth
  · exact Nat.zero_le _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateLocalFixedCenterFront
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable {B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance fixedCenterUniversalSiteNonempty : Nonempty A.Site := A.site_nonempty

theorem exists_fixedCenter_universal_forecast_model (degree : ℕ)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget Pnative massLog capLog Edata P C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hNative : 0 ≤ Pnative)
    (hSliceNonneg : 0 ≤ pSlice) (hTestBudget : 2 ≤ pTest)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hPrecision : u + 2 * p + max (max localBudget (3 * Pnative + 3))
      (2 * u + 4 * p + max 0 massLog + 20) + 32 ≤ P)
    (hdirect : A.NativeDetection degree pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp capLog)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy P)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let Packet := UniversalLocalMajorSliceTest A.sides degree pSlice pTest
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : X → ℕ) degree commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    ∃ model : CenteredForecastModel (integerBox N),
      (∀ i, model.models i ∈ native) ∧
      input = (∑ i, model.coefficient i • model.models i) + model.residual ∧
      (∑ i, |model.coefficient i|) ≤ Real.exp (Qmodel + 2) ∧
      sampledSliceSeminorm A.law (A.physicalBox hξone hmargin)
        (fun _ (packet : Packet) => packet.slice.subtypeSites)
        (fun _ (packet : Packet) site => packet.weight site.val) model.residual ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).correlation
        model.residual (data f).target‖ ≤ Real.exp (-u)) ∧
      (model.nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) := by
  classical
  intro Packet commonBudget Qmodel native
  have hSides (i : LayerSamplerVariables G I n B) : 0 < A.sides i := by
    cases i with
    | inl g => exact S.positive
    | inr j => exact allocatedPrincipalSides_pos B U b S j
  let : Nonempty Packet := UniversalLocalMajorSliceTest.nonempty A.sides hSides
    degree pSlice pTest hSliceNonneg hTestBudget
  have hmodel := A.exists_fixedCenter_degree_forecast_model degree hξone hmargin
    hu hp hbudget hNative hSliceLog hC hCp hCap hAccuracy hPrecision hdirect hexcess
    (Tests := fun _ => Packet) (Ldetect := fun _ packet => packet.nativeModel.L)
    (dims := fun _ packet => packet.nativeModel.dim)
    (fun _ packet => packet.nativeModel.model) (fun _ packet => packet.nativeModel.test)
    (fun _ packet => packet.slice.subtypeSites)
    (fun _ packet i => (packet.slice.start i : ℤ))
    (fun _ packet => packet.stride) (fun _ packet => packet.slice.length)
    (fun _ packet => packet.stride_pos)
    (fun _ packet => packet.slice.subtypeSites_image_val.trans packet.slice.integerPoints_eq_commonStrideBox)
    (fun _ packet => packet.slice.subtypeSites_dense packet.dense)
    (fun _ packet => packet.nativeModel.complexity)
    (fun _ packet => by exact_mod_cast packet.nativeModel.norm)
    data input hinput
  simpa only [UniversalLocalMajorSliceTest.weight_eq_native_eval] using hmodel

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable {B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance fixedCenterMaskSiteNonempty : Nonempty A.Site := A.site_nonempty

theorem exists_fixedCenter_mask_models (degree : ℕ)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget Pnative massLog capLog Edata P C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hNative : 0 ≤ Pnative)
    (hSliceNonneg : 0 ≤ pSlice) (hTestBudget : 2 ≤ pTest)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hPrecision : u + 2 * p + max (max localBudget (3 * Pnative + 3))
      (2 * u + 4 * p + max 0 massLog + 20) + 32 ≤ P)
    (hdirect : A.NativeDetection degree pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp capLog)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy P)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    {Freq Bin Y : Type*}
    (F : Freq → integerBox N → Y → ℂ) (centers : Freq → Bin → Y → ℂ)
    {ε : ℝ} (hnet : ∀ f x, ∃ i, ∀ y, ‖F f x y - centers f i y‖ ≤ ε)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let Packet := UniversalLocalMajorSliceTest A.sides degree pSlice pTest
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : X → ℕ) degree commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    ∃ models : Freq × Bin → CenteredForecastModel (integerBox N), ∀ branch,
      (∀ i, (models branch).models i ∈ native) ∧
      externalNetMaskFamily F centers hnet input branch =
        (∑ i, (models branch).coefficient i • (models branch).models i) +
          (models branch).residual ∧
      (∑ i, |(models branch).coefficient i|) ≤ Real.exp (Qmodel + 2) ∧
      sampledSliceSeminorm A.law (A.physicalBox hξone hmargin)
        (fun _ (packet : Packet) => packet.slice.subtypeSites)
        (fun _ (packet : Packet) site => packet.weight site.val) (models branch).residual ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).correlation
        (models branch).residual (data f).target‖ ≤ Real.exp (-u)) ∧
      ((models branch).nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) := by
  classical
  intro Packet commonBudget Qmodel native
  have hmodel := fun branch : Freq × Bin =>
    A.exists_fixedCenter_universal_forecast_model degree hξone hmargin
      hu hp hbudget hNative hSliceNonneg hTestBudget hSliceLog hC hCp hCap hAccuracy
      hPrecision hdirect hexcess data (externalNetMaskFamily F centers hnet input branch)
      (externalNetMaskFamily_norm_le F centers hnet input (Real.exp_nonneg p) hinput branch)
  choose models hmodels using hmodel
  exact ⟨models, hmodels⟩

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable {B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance fixedCenterUniformSiteNonempty : Nonempty A.Site := A.site_nonempty

theorem exists_fixedCenter_uniform_forecast_model (degree : ℕ)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget Pnative massLog capLog Edata P C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hNative : 0 ≤ Pnative)
    (hSliceNonneg : 0 ≤ pSlice) (hTestBudget : 2 ≤ pTest)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hPrecision : u + 2 * p + max (max localBudget (3 * Pnative + 3))
      (2 * u + 4 * p + max 0 massLog + 20) + 32 ≤ P)
    (hdirect : A.NativeDetection degree pSlice pTest localBudget
      (Real.exp (-(2 * u + 4 * p + 8))))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy P)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let Packet := UniversalLocalMajorSliceTest A.sides degree pSlice pTest
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : X → ℕ) degree commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    ∃ model : CenteredForecastModel (integerBox N),
      (∀ i, model.models i ∈ native) ∧
      input = (∑ i, model.coefficient i • model.models i) + model.residual ∧
      (∑ i, |model.coefficient i|) ≤ Real.exp (Qmodel + 2) ∧
      sampledSliceSeminorm A.law (A.physicalBox hξone hmargin)
        (fun _ (packet : Packet) => packet.slice.subtypeSites)
        (fun _ (packet : Packet) site => packet.weight site.val) model.residual ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).correlation
        model.residual (data f).target‖ ≤ Real.exp (-u)) ∧
      (model.nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) := by
  have hthreshold := (forecastAugmentedUnitThreshold_bounds hu hp (Real.exp_nonneg _)
    (zero_le_one.trans hC) (Real.exp_le_exp.mpr hSliceLog) hCp
    (Real.exp_le_exp.mpr hCap)).2.2
  exact A.exists_fixedCenter_universal_forecast_model degree hξone hmargin
    hu hp hbudget hNative hSliceNonneg hTestBudget hSliceLog hC hCp hCap
    hAccuracy hPrecision (NativeDetection.mono_tests A hdirect le_rfl le_rfl hthreshold) hexcess data input hinput

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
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
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace PrecenterKernelSelection
variable {P} {p q : ℝ}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    {early : ExternalFamilyPrecenterProjectionData T p q}
    {top : Submodule ℚ L} {htop : top ≤ D.filtration.layer s}
    {hpos : 0 < A.law.mass P.productive}
    (selected : P.PrecenterKernelSelection early top htop hpos)

omit [∀ j, Fintype (J j)] in

theorem contracted_member_net {Bin : Type} (representative : Bin → integerBox N)
    {ε : ℝ}
    (hnet : ∀ x : integerBox N, ∃ i, ∀ y,
      ‖(T x.val).observable y - (T (representative i).val).observable y‖ ≤ ε) :
    ∀ f (x : integerBox N), ∃ i, ∀ y,
      ‖(early.U f x.val).observable y - (early.U f (representative i).val).observable y‖ ≤ ε := by
  intro f x
  obtain ⟨i, hi⟩ := hnet x
  exact ⟨i, early.contractive f x.val (representative i).val ε hi⟩

theorem mass_after_native_selection
    {retained : Finset A.Path} {selectionLog : ℝ}
    (hmass : Real.exp (-selectionLog) * A.law.mass selected.retained ≤ A.law.mass retained) :
    Real.exp (-(q + selectionLog)) * A.law.mass P.productive ≤ A.law.mass retained := by
  calc
    _ = Real.exp (-selectionLog) * (A.law.mass P.productive * Real.exp (-q)) := by
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ Real.exp (-selectionLog) * A.law.mass selected.retained :=
      mul_le_mul_of_nonneg_left selected.mass (Real.exp_nonneg _)
    _ ≤ A.law.mass retained := hmass

set_option maxHeartbeats 950000 in
theorem exists_spatialNativeFamily
    {Bin : Type} [Fintype Bin] [Nonempty Bin]
    (representative : Bin → integerBox N)
    (hnet : ∀ x : integerBox N, ∃ i, ∀ y,
      ‖(T x.val).observable y - (T (representative i).val).observable y‖ ≤
        Real.exp (-(p + q + 2)))
    (models : (early.Freq × Bin) → CenteredForecastModel (integerBox N))
    {pNative coefficientLog termLog binLog dimensionLog Eres sliceBudget testBudget : ℝ}
    (periodCap coverCap : ℝ) (Lip : ℝ≥0)
    {Y Forecast : Type} [MeasurableSpace Y]
    (jointLaw : Measure Y) (referenceLaw : FiniteProbabilityWeights (integerBox N))
    (forecast : Forecast → integerBox N → ℂ)
    (localSeminorm : (integerBox N → ℂ) → ℝ)
    (selectedLocal : (integerBox N → ℂ) → (Y → ℂ) → Prop)
    (residualBound : ℝ)
    (hmodels : ∀ branch, CenteredForecastModelBounds jointLaw
      (twistedNativeSampleFunctions (fun _ : X => 1) s pNative
        (fun x : integerBox N => x.val)
        (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
          (x : integerBox N) => twist.eval N poly x.val))
      referenceLaw forecast localSeminorm selectedLocal
      (externalNetMaskFamily (fun f (x : integerBox N) => (early.U f x.val).observable)
        (fun f i => (early.U f (representative i).val).observable)
        (contracted_member_net (early := early) representative hnet) (fun x => weight x.val) branch)
      (Real.exp coefficientLog) residualBound (Real.exp termLog) (models branch))
    (hq : 0 ≤ q) (hcoefficient : 0 ≤ coefficientLog)
    (hterm : 0 ≤ termLog) (hbin : 0 ≤ binLog)
    (hcard : (Fintype.card Bin : ℝ) ≤ Real.exp binLog)
    (hdim : (finrank ℚ top : ℝ) ≤ dimensionLog)
    (hξ1 : ξ ≤ 1)
    (hweight : ∀ x ∈ integerBox N, ‖weight x‖ ≤ Real.exp p)
    (hcost0 : 0 ≤ cost) (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : q ≤ testBudget)
    (hUniform : ∀ a ∈ P.productive, ∀ f i,
      ∀ packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget,
        ‖𝔼 site ∈ packet.slice.subtypeSites,
          (models (f, i)).residual (A.boxedPhysical hξ1 a site) *
            packet.weight site.val‖ ≤ Real.exp (-Eres))
    (hresBudget : q + q + binLog + 4 ≤ Eres)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ a, (P.chart a).keep = keep)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    {pFamily : ℝ} (hpFamily : 0 ≤ pFamily)
    (hcost : cost ≤ pFamily) (hlocal : q ≤ pFamily) (hnative : pNative ≤ pFamily)
    (hperiod : periodCap * coverCap ≤ Real.exp pFamily)
    (hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
      ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp pFamily)
    (hK : (Fintype.card {i // keep i} : ℝ) ≤ pFamily) :
    ∃ (retained : Finset A.Path), retained ⊆ selected.retained ∧
      0 < A.law.mass retained ∧
      Real.exp (-(dimensionLog * (binLog + termLog))) * A.law.mass selected.retained ≤
        A.law.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A E A.Path
          (KernelProjectionPresentPivot selected.code) D Fmark φ marked keep cost pFamily q pNative
          (q + binLog + coefficientLog + 4) periodCap coverCap Lip,
        F.sourceChart = P.precenterChart hpos ∧
        (∀ a, HEq (F.sourceCandidate a) (P.precenterCandidate hpos a)) ∧
        F.η = (fun k => early.eta (kernelProjectionSelectedPivot selected.code k)) ∧
        (∀ a ∈ retained, ∀ k,
          Real.exp (-(q + binLog + coefficientLog + 4)) ≤ ‖F.correlation a k‖) ∧
        (∀ a ∈ retained, (F.sourceChart a).path = a) ∧
        (∀ a, (F.sourceChart a).centerLift = P.centerLift) ∧
        (∀ a ∈ retained, Real.exp (-q) ≤
          (F.sourceCandidate a).score (fun x => (selected.tests x).observable) weight) := by
  have hU : ∀ f (i : integerBox N), (early.U f i.val).ComplexityLE q := fun f i => (early.U_bounds f i.val).1
  have hnetU := contracted_member_net (early := early) representative hnet
  have hmodelError := precenter_native_selection_model_error_budget p q
  have hres := precenter_native_selection_residual_budget (rFreq := q) (pLocal := q) hcard hresBudget
  have hcorr := precenter_native_selection_correlation_budget (rFreq := q)
    (c := coefficientLog) hcard
  obtain ⟨retained, hsub, hmassPos, hmass, F, hFC, hFcandidate, hFeta, hFcorr⟩ :=
    A.exists_precenter_spatial_native_family D (P.precenterChart hpos) (P.precenterCandidate hpos)
      hξ1 (fun f x => early.U f x.val) representative early.eta hU hnetU
      (fun x => weight x.val) models periodCap coverCap Lip jointLaw referenceLaw forecast
      localSeminorm selectedLocal hmodels (Real.exp_pos _) (Real.one_le_exp_iff.mpr hterm)
      selected.code A.law selected.retained selected.positive_mass (Real.exp_nonneg _)
      (Real.exp_pos _) hmodelError (fun x => hweight x.val x.property)
      hcost0 (fun a _ i => P.precenterChart_frozen hpos a i) hSliceBudget hTestBudget
      (by
        intro a ha f i packet
        rw [P.precenterChart_path hpos a (selected.subset ha)]
        exact hUniform a (selected.subset ha) f i packet)
      hres (fun a ha i f hif => (selected.pivots a ha i f hif).le) hcorr keep
      (P.precenterChart_keep hpos keep hkeep) hpoly hτ1 hσ1 Cgeo hCgeo hchart hsmall
      hpFamily hq (by positivity) hcost hlocal hnative hperiod hvariation
      (fun f i => (early.eta_height f i).trans hlocal) (fun f x => early.vertical f x.val) hK
  refine ⟨retained, hsub, hmassPos, ?_, F, hFC, hFcandidate, hFeta, hFcorr, ?_, ?_, ?_⟩
  · exact (precenter_native_selection_mass_budget (finrank ℚ top) hbin hterm hdim hcard
      (A.law.mass_nonneg selected.retained)).trans hmass
  · intro a ha
    rw [hFC]
    exact P.precenterChart_path hpos a (selected.subset (hsub ha))
  · intro a
    rw [hFC]
    exact P.precenterChart_center hpos a
  · intro a ha
    have hs := selected.scores a (hsub ha)
    have hchartEq := congrFun hFC a
    have heq : (F.sourceCandidate a).score (fun x => (selected.tests x).observable) weight =
        (P.precenterCandidate hpos a).score (fun x => (selected.tests x).observable) weight := by
      exact AllocatedExternalLocalCandidate.score_of_heq hchartEq (hFcandidate a) _ _
    exact hs.trans_eq heq.symm

end PrecenterKernelSelection
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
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
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace PrecenterKernelSelection
variable {P} {p q : ℝ}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    {early : ExternalFamilyPrecenterProjectionData T p q}
    {top : Submodule ℚ L} {htop : top ≤ D.filtration.layer s}
    {hpos : 0 < A.law.mass P.productive}
    (selected : P.PrecenterKernelSelection early top htop hpos)

theorem fixedCenter_residual_budget
    {Bin : Type} [Fintype Bin] {binLog massLog Eres u : ℝ}
    (hmass : Real.exp (-massLog) ≤ A.law.mass P.productive)
    (hbin : (Fintype.card Bin : ℝ) ≤ Real.exp binLog)
    (hu : (q + binLog) + Eres + (massLog + q) + 2 ≤ u) :
    (Fintype.card (early.Freq × Bin) : ℝ) * Real.exp (-u) ≤
      Real.exp (-Eres) * A.law.mass selected.retained / 2 := by
  have hselected : Real.exp (-(massLog + q)) ≤ A.law.mass selected.retained := by
    calc
      _ = Real.exp (-massLog) * Real.exp (-q) := by rw [neg_add, Real.exp_add]
      _ ≤ A.law.mass P.productive * Real.exp (-q) :=
        mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)
      _ ≤ _ := selected.mass
  have hcard : (Fintype.card (early.Freq × Bin) : ℝ) ≤ Real.exp (q + binLog) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul early.card_bound hbin (Nat.cast_nonneg _) (Real.exp_nonneg _)
  exact FiniteProbabilityWeights.uniformResidualGood_exp_budget hselected hcard hu

theorem fixedCenter_mass_after_native_selection
    {retained : Finset A.Path} {selectionLog : ℝ}
    (hmass : Real.exp (-selectionLog) * (A.law.mass selected.retained / 2) ≤
      A.law.mass retained) :
    Real.exp (-(q + selectionLog + 2)) * A.law.mass P.productive ≤ A.law.mass retained := by
  have hhalf : Real.exp (-(selectionLog + 2)) ≤ Real.exp (-selectionLog) / 2 := by
    simpa using precenter_native_selection_model_error_budget 0 selectionLog
  have h := selected.mass_after_native_selection (selectionLog := selectionLog + 2) (by
    calc
      _ ≤ (Real.exp (-selectionLog) / 2) * A.law.mass selected.retained :=
        mul_le_mul_of_nonneg_right hhalf (A.law.mass_nonneg _)
      _ = Real.exp (-selectionLog) * (A.law.mass selected.retained / 2) := by ring
      _ ≤ _ := hmass)
  simpa only [add_assoc] using h

set_option maxHeartbeats 950000 in
theorem exists_fixedCenter_spatialNativeFamily
    {Bin : Type} [Fintype Bin] [Nonempty Bin]
    (representative : Bin → integerBox N)
    (hnet : ∀ x : integerBox N, ∃ i, ∀ y,
      ‖(T x.val).observable y - (T (representative i).val).observable y‖ ≤
        Real.exp (-(p + q + 2)))
    (models : (early.Freq × Bin) → CenteredForecastModel (integerBox N))
    {pNative coefficientLog termLog binLog dimensionLog Eres sliceBudget testBudget : ℝ}
    (periodCap coverCap : ℝ) (Lip : ℝ≥0)
    (hnativeModels : ∀ branch i, (models branch).models i ∈
      twistedNativeSampleFunctions (fun _ : X => 1) s pNative
        (fun x : integerBox N => x.val)
        (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
          (x : integerBox N) => twist.eval N poly x.val))
    (hmodel : ∀ branch, externalNetMaskFamily
        (fun f (x : integerBox N) => (early.U f x.val).observable)
        (fun f i => (early.U f (representative i).val).observable)
        (contracted_member_net (early := early) representative hnet) (fun x => weight x.val) branch =
      (∑ i, (models branch).coefficient i • (models branch).models i) + (models branch).residual)
    (hcoefficientModels : ∀ branch,
      (∑ i, |(models branch).coefficient i|) ≤ Real.exp coefficientLog)
    (hterms : ∀ branch, ((models branch).nterms : ℝ) ≤ Real.exp termLog)
    (hq : 0 ≤ q) (hcoefficient : 0 ≤ coefficientLog)
    (hterm : 0 ≤ termLog) (hbin : 0 ≤ binLog)
    (hcard : (Fintype.card Bin : ℝ) ≤ Real.exp binLog)
    (hdim : (finrank ℚ top : ℝ) ≤ dimensionLog)
    (hξ1 : ξ ≤ 1)
    (hweight : ∀ x ∈ integerBox N, ‖weight x‖ ≤ Real.exp p)
    (hcost0 : 0 ≤ cost) (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : q ≤ testBudget)
    {u : ℝ}
    (hlocalResidual : ∀ branch, sampledSliceSeminorm A.law (A.boxedPhysical hξ1)
      (fun _ (packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget) =>
        packet.slice.subtypeSites)
      (fun _ packet site => packet.weight site.val) (models branch).residual ≤ Real.exp (-u))
    (hMarkovBudget : (Fintype.card (early.Freq × Bin) : ℝ) * Real.exp (-u) ≤
      Real.exp (-Eres) * A.law.mass selected.retained / 2)
    (hresBudget : q + q + binLog + 4 ≤ Eres)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ a, (P.chart a).keep = keep)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    {pFamily : ℝ} (hpFamily : 0 ≤ pFamily)
    (hcost : cost ≤ pFamily) (hlocal : q ≤ pFamily) (hnative : pNative ≤ pFamily)
    (hperiod : periodCap * coverCap ≤ Real.exp pFamily)
    (hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
      ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp pFamily)
    (hK : (Fintype.card {i // keep i} : ℝ) ≤ pFamily) :
    ∃ (retained : Finset A.Path), retained ⊆ selected.retained ∧
      0 < A.law.mass retained ∧
      Real.exp (-(dimensionLog * (binLog + termLog))) * (A.law.mass selected.retained / 2) ≤
        A.law.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A E A.Path
          (KernelProjectionPresentPivot selected.code) D Fmark φ marked keep cost pFamily q pNative
          (q + binLog + coefficientLog + 4) periodCap coverCap Lip,
        F.sourceChart = P.precenterChart hpos ∧
        (∀ a, HEq (F.sourceCandidate a) (P.precenterCandidate hpos a)) ∧
        F.η = (fun k => early.eta (kernelProjectionSelectedPivot selected.code k)) ∧
        (∀ a ∈ retained, ∀ k,
          Real.exp (-(q + binLog + coefficientLog + 4)) ≤ ‖F.correlation a k‖) ∧
        (∀ a ∈ retained, (F.sourceChart a).path = a) ∧
        (∀ a, (F.sourceChart a).centerLift = P.centerLift) ∧
        (∀ a ∈ retained, Real.exp (-q) ≤
          (F.sourceCandidate a).score (fun x => (selected.tests x).observable) weight) := by
  let : Nonempty A.Site := A.site_nonempty
  let slices := fun (_ : A.Path)
    (packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget) => packet.slice.subtypeSites
  let tests := fun (_ : A.Path)
    (packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget) (site : A.Site) =>
      packet.weight site.val
  have hDense : ∀ a packet, IsDenseCommonStrideBox A.sides sliceBudget
      ((slices a packet).image Subtype.val) := fun _ packet => packet.slice.subtypeSites_dense packet.dense
  have hsize := preparedCenteredForecast_slice_family_bounds B U b S slices hDense
  obtain ⟨good, hgoodSub, hgoodMass, hgoodPos, hgood⟩ :=
    A.law.exists_uniformSliceResidualGood selected.retained (A.boxedPhysical hξ1) slices tests
      (fun branch => (models branch).residual) hsize.1 hsize.2
      (fun _ packet site => packet.weight_norm site.val) hlocalResidual selected.positive_mass
      (Real.exp_pos (-Eres)) hMarkovBudget
  have hU : ∀ f (i : integerBox N), (early.U f i.val).ComplexityLE q := fun f i => (early.U_bounds f i.val).1
  have hnetU := contracted_member_net (early := early) representative hnet
  have hmodelError := precenter_native_selection_model_error_budget p q
  have hres := precenter_native_selection_residual_budget (rFreq := q) (pLocal := q) hcard hresBudget
  have hcorr := precenter_native_selection_correlation_budget (rFreq := q)
    (c := coefficientLog) hcard
  obtain ⟨retained, hsub, hmassPos, hmass, F, hFC, hFcandidate, hFeta, hFcorr⟩ :=
    A.exists_fixedLaw_spatial_native_family D (P.precenterChart hpos) (P.precenterCandidate hpos)
      hξ1 (fun f x => early.U f x.val) representative early.eta hU hnetU
      (fun x => weight x.val) models periodCap coverCap Lip hnativeModels hmodel hcoefficientModels hterms (Real.exp_pos _) (Real.one_le_exp_iff.mpr hterm)
      selected.code A.law good hgoodPos (Real.exp_nonneg _)
      (Real.exp_pos _) hmodelError (fun x => hweight x.val x.property)
      hcost0 (fun a _ i => P.precenterChart_frozen hpos a i) hSliceBudget hTestBudget
      (by
        intro a ha f i packet
        rw [P.precenterChart_path hpos a (selected.subset (hgoodSub ha))]
        exact hgood a ha (f, i) packet)
      hres (fun a ha i f hif => (selected.pivots a (hgoodSub ha) i f hif).le) hcorr keep
      (P.precenterChart_keep hpos keep hkeep) hpoly hτ1 hσ1 Cgeo hCgeo hchart hsmall
      hpFamily hq (by positivity) hcost hlocal hnative hperiod hvariation
      (fun f i => (early.eta_height f i).trans hlocal) (fun f x => early.vertical f x.val) hK
  refine ⟨retained, fun a ha => hgoodSub (hsub ha), hmassPos, ?_, F, hFC, hFcandidate, hFeta, hFcorr, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hgoodMass (Real.exp_nonneg _)).trans
      ((precenter_native_selection_mass_budget (finrank ℚ top) hbin hterm hdim hcard
        (A.law.mass_nonneg good)).trans hmass)
  · intro a ha
    rw [hFC]
    exact P.precenterChart_path hpos a (selected.subset (hgoodSub (hsub ha)))
  · intro a
    rw [hFC]
    exact P.precenterChart_center hpos a
  · intro a ha
    have hs := selected.scores a (hgoodSub (hsub ha))
    have hchartEq := congrFun hFC a
    have heq : (F.sourceCandidate a).score (fun x => (selected.tests x).observable) weight =
        (P.precenterCandidate hpos a).score (fun x => (selected.tests x).observable) weight := by
      exact AllocatedExternalLocalCandidate.score_of_heq hchartEq (hFcandidate a) _ _
    exact hs.trans_eq heq.symm

end PrecenterKernelSelection
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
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
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace PrecenterKernelSelection
variable {P} {p q : ℝ}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    {early : ExternalFamilyPrecenterProjectionData T p q}
    {top : Submodule ℚ L} {htop : top ≤ D.filtration.layer s}
    {hpos : 0 < A.law.mass P.productive}
    (selected : P.PrecenterKernelSelection early top htop hpos)

local instance actualFixedCenterFrontSiteNonempty : Nonempty A.Site := A.site_nonempty

set_option maxHeartbeats 950000 in
theorem exists_actualFixedCenter_spatialNativeFamily
    {Bin : Type} [Fintype Bin] [Nonempty Bin]
    (representative : Bin → integerBox N)
    (hnet : ∀ x : integerBox N, ∃ i, ∀ y,
      ‖(T x.val).observable y - (T (representative i).val).observable y‖ ≤
        Real.exp (-(p + q + 2)))
    {u pModel sliceBudget testBudget localBudget forecastNative forecastMassLog capLog
      Edata projectionPrecision marginalCap binLog dimensionLog Eres sourceMassLog : ℝ}
    (hξ1 : ξ ≤ 1)
    (hu : 0 ≤ u) (hpModel : 0 ≤ pModel) (hinputBudget : p ≤ pModel)
    (hlocalBudget : 0 ≤ localBudget) (hforecastNative : 0 ≤ forecastNative)
    (hSliceNonneg : 0 ≤ sliceBudget) (hTestNontrivial : 2 ≤ testBudget)
    (hSliceLog : sliceBudget * Fintype.card (LayerSamplerVariables G I n B) ≤ pModel)
    (hMarginalCap : 1 ≤ marginalCap) (hMarginalBound : marginalCap ≤ Real.exp pModel)
    (hCap : capLog ≤ pModel)
    (hAccuracy : 2 * u + 4 * pModel + 12 ≤ Edata)
    (hPrecision : u + 2 * pModel + max (max localBudget (3 * forecastNative + 3))
      (2 * u + 4 * pModel + max 0 forecastMassLog + 20) + 32 ≤ projectionPrecision)
    (hdirect : A.NativeDetection s sliceBudget testBudget localBudget
      (Real.exp (-(2 * u + 4 * pModel + 8))))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξ1 (fun x => (A.trimMargin_proper x).le))) marginalCap ≤
        6 * positiveProjectionAccuracy projectionPrecision)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly forecastNative forecastMassLog capLog Edata)
    (hq : 0 ≤ q) (hbin : 0 ≤ binLog)
    (hcard : (Fintype.card Bin : ℝ) ≤ Real.exp binLog)
    (hdim : (finrank ℚ top : ℝ) ≤ dimensionLog)
    (hweight : ∀ x ∈ integerBox N, ‖weight x‖ ≤ Real.exp p)
    (hcost0 : 0 ≤ cost) (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : q ≤ testBudget)
    (hsourceMass : Real.exp (-sourceMassLog) ≤ A.law.mass P.productive)
    (hMarkovPrecision : (q + binLog) + Eres + (sourceMassLog + q) + 2 ≤ u)
    (hresBudget : q + q + binLog + 4 ≤ Eres)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ a, (P.chart a).keep = keep)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    {pFamily : ℝ} (hpFamily : 0 ≤ pFamily)
    (hcost : cost ≤ pFamily) (hlocal : q ≤ pFamily)
    (hperiod : 2 * max localBudget (3 * forecastNative + 3) ≤ pFamily)
    (hvariation : Real.exp (max localBudget (3 * forecastNative + 3)) *
      (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp pFamily)
    (hK : (Fintype.card {i // keep i} : ℝ) ≤ pFamily) :
    let commonBudget := max localBudget (3 * forecastNative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * pModel + max 0 forecastMassLog + 20)
    let coefficientLog := Qmodel + 2
    let termLog := 2 * Qmodel + 2 * u + 4 * pModel + 34
    ∃ (retained : Finset A.Path), retained ⊆ selected.retained ∧
      0 < A.law.mass retained ∧
      Real.exp (-(dimensionLog * (binLog + termLog))) * (A.law.mass selected.retained / 2) ≤
        A.law.mass retained ∧
      Real.exp (-(q + dimensionLog * (binLog + termLog) + 2)) * A.law.mass P.productive ≤
        A.law.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A E A.Path
          (KernelProjectionPresentPivot selected.code) D Fmark φ marked keep cost pFamily q commonBudget
          (q + binLog + coefficientLog + 4) (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩,
        F.sourceChart = P.precenterChart hpos ∧
        (∀ a, HEq (F.sourceCandidate a) (P.precenterCandidate hpos a)) ∧
        F.η = (fun k => early.eta (kernelProjectionSelectedPivot selected.code k)) ∧
        (∀ a ∈ retained, ∀ k,
          Real.exp (-(q + binLog + coefficientLog + 4)) ≤ ‖F.correlation a k‖) ∧
        (∀ a ∈ retained, (F.sourceChart a).path = a) ∧
        (∀ a, (F.sourceChart a).centerLift = P.centerLift) ∧
        (∀ a ∈ retained, Real.exp (-q) ≤
          (F.sourceCandidate a).score (fun x => (selected.tests x).observable) weight) := by
  intro commonBudget Qmodel coefficientLog termLog
  have hcommon : 0 ≤ commonBudget := hlocalBudget.trans (le_max_left _ _)
  have hQ : 0 ≤ Qmodel := hcommon.trans (le_max_left _ _)
  have hnative : commonBudget ≤ pFamily := by
    have := hperiod
    change 2 * commonBudget ≤ pFamily at this
    linarith only [this, hcommon]
  have hperiod' : Real.exp commonBudget * Real.exp commonBudget ≤ Real.exp pFamily := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hperiod]
  have hweightModel (x : integerBox N) : ‖weight x.val‖ ≤ Real.exp pModel :=
    (hweight x.val x.property).trans (Real.exp_le_exp.mpr hinputBudget)
  have hthreshold := (forecastAugmentedUnitThreshold_bounds hu hpModel (Real.exp_nonneg _)
    (zero_le_one.trans hMarginalCap) (Real.exp_le_exp.mpr hSliceLog) hMarginalBound
    (Real.exp_le_exp.mpr hCap)).2.2
  have hdirect' : A.NativeDetection s sliceBudget testBudget localBudget
      (forecastAugmentedUnitThreshold u pModel
        (Real.exp (sliceBudget * Fintype.card (LayerSamplerVariables G I n B)))
        marginalCap (Real.exp capLog)) :=
    AllocatedExternalCandidateSampler.NativeDetection.mono_tests
      A hdirect le_rfl le_rfl hthreshold
  obtain ⟨models, hmodels⟩ := A.exists_fixedCenter_mask_models s hξ1
    (fun x => (A.trimMargin_proper x).le) hu hpModel hlocalBudget hforecastNative
    hSliceNonneg hTestNontrivial hSliceLog hMarginalCap hMarginalBound hCap hAccuracy
    hPrecision hdirect' hexcess data (fun f (x : integerBox N) => (early.U f x.val).observable)
    (fun f i => (early.U f (representative i).val).observable)
    (contracted_member_net (early := early) representative hnet) (fun x => weight x.val) hweightModel
  obtain ⟨retained, hsub, hpos', hmass, F, hFC, hFcandidate, hFeta, hcorr, hpath, hcenter, hscore⟩ :=
    selected.exists_fixedCenter_spatialNativeFamily representative hnet models
      (Real.exp commonBudget) (Real.exp commonBudget) ⟨Real.exp commonBudget, Real.exp_nonneg _⟩
      (fun branch => (hmodels branch).1) (fun branch => (hmodels branch).2.1)
      (fun branch => (hmodels branch).2.2.1) (fun branch => (hmodels branch).2.2.2.2.2)
      hq (by positivity) (by positivity)
      hbin hcard hdim hξ1 hweight hcost0 hSliceBudget hTestBudget
      (fun branch => (hmodels branch).2.2.2.1)
      (selected.fixedCenter_residual_budget hsourceMass hcard hMarkovPrecision) hresBudget
      keep hkeep hpoly hτ1 hσ1 Cgeo hCgeo hchart hsmall hpFamily hcost hlocal hnative
      hperiod' hvariation hK
  exact ⟨retained, hsub, hpos', hmass, selected.fixedCenter_mass_after_native_selection hmass,
    F, hFC, hFcandidate, hFeta, hcorr, hpath, hcenter, hscore⟩

end PrecenterKernelSelection
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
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
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace PrecenterKernelSelection
variable {P} {p q : ℝ}
    {T : (X → ℤ) → D.Niltest (fullTaggedVariableWeight (X := X) J)}
    {early : ExternalFamilyPrecenterProjectionData T p q}
    {top : Submodule ℚ L} {htop : top ≤ D.filtration.layer s}
    {hpos : 0 < A.law.mass P.productive}
    (selected : P.PrecenterKernelSelection early top htop hpos)

local instance localFixedCenterFrontSiteNonempty : Nonempty A.Site := A.site_nonempty

theorem exists_localFixedCenter_spatialNativeFamily
    {Bin : Type} [Fintype Bin] [Nonempty Bin]
    (representative : Bin → integerBox N)
    (hnet : ∀ x : integerBox N, ∃ i, ∀ y,
      ‖(T x.val).observable y - (T (representative i).val).observable y‖ ≤
        Real.exp (-(p + q + 2)))
    {u pModel sliceBudget testBudget localBudget projectionPrecision marginalCap binLog dimensionLog Eres sourceMassLog : ℝ}
    (hξ1 : ξ ≤ 1)
    (hu : 0 ≤ u) (hpModel : 0 ≤ pModel) (hinputBudget : p ≤ pModel)
    (hlocalBudget : 0 ≤ localBudget)
    (hSliceNonneg : 0 ≤ sliceBudget) (hTestNontrivial : 2 ≤ testBudget)
    (hSliceLog : sliceBudget * Fintype.card (LayerSamplerVariables G I n B) ≤ pModel)
    (hMarginalCap : 1 ≤ marginalCap) (hMarginalBound : marginalCap ≤ Real.exp pModel)
    (hPrecision : u + 2 * pModel + max (max localBudget 3)
      (2 * u + 4 * pModel + 20) + 32 ≤ projectionPrecision)
    (hdirect : A.NativeDetection s sliceBudget testBudget localBudget
      (Real.exp (-(2 * u + 4 * pModel + 8))))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξ1 (fun x => (A.trimMargin_proper x).le))) marginalCap ≤
        6 * positiveProjectionAccuracy projectionPrecision)
    (hq : 0 ≤ q) (hbin : 0 ≤ binLog)
    (hcard : (Fintype.card Bin : ℝ) ≤ Real.exp binLog)
    (hdim : (finrank ℚ top : ℝ) ≤ dimensionLog)
    (hweight : ∀ x ∈ integerBox N, ‖weight x‖ ≤ Real.exp p)
    (hcost0 : 0 ≤ cost) (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : q ≤ testBudget)
    (hsourceMass : Real.exp (-sourceMassLog) ≤ A.law.mass P.productive)
    (hMarkovPrecision : (q + binLog) + Eres + (sourceMassLog + q) + 2 ≤ u)
    (hresBudget : q + q + binLog + 4 ≤ Eres)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ a, (P.chart a).keep = keep)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    {pFamily : ℝ} (hpFamily : 0 ≤ pFamily)
    (hcost : cost ≤ pFamily) (hlocal : q ≤ pFamily)
    (hperiod : 2 * max localBudget 3 ≤ pFamily)
    (hvariation : Real.exp (max localBudget 3) *
      (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp pFamily)
    (hK : (Fintype.card {i // keep i} : ℝ) ≤ pFamily) :
    let commonBudget := max localBudget 3
    let Qmodel := max commonBudget (2 * u + 4 * pModel + 20)
    let coefficientLog := Qmodel + 2
    let termLog := 2 * Qmodel + 2 * u + 4 * pModel + 34
    ∃ (retained : Finset A.Path), retained ⊆ selected.retained ∧
      0 < A.law.mass retained ∧
      Real.exp (-(dimensionLog * (binLog + termLog))) * (A.law.mass selected.retained / 2) ≤
        A.law.mass retained ∧
      Real.exp (-(q + dimensionLog * (binLog + termLog) + 2)) * A.law.mass P.productive ≤
        A.law.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A E A.Path
          (KernelProjectionPresentPivot selected.code) D Fmark φ marked keep cost pFamily q commonBudget
          (q + binLog + coefficientLog + 4) (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩,
        F.sourceChart = P.precenterChart hpos ∧
        (∀ a, HEq (F.sourceCandidate a) (P.precenterCandidate hpos a)) ∧
        F.η = (fun k => early.eta (kernelProjectionSelectedPivot selected.code k)) ∧
        (∀ a ∈ retained, ∀ k,
          Real.exp (-(q + binLog + coefficientLog + 4)) ≤ ‖F.correlation a k‖) ∧
        (∀ a ∈ retained, (F.sourceChart a).path = a) ∧
        (∀ a, (F.sourceChart a).centerLift = P.centerLift) ∧
        (∀ a ∈ retained, Real.exp (-q) ≤
          (F.sourceCandidate a).score (fun x => (selected.tests x).observable) weight) := by
  let data : PUnit → ActualForecastData N poly 0 0 0 (2 * u + 4 * pModel + 12) :=
    fun _ => ActualForecastData.zero N poly 0 0 0 (2 * u + 4 * pModel + 12)
  have hprecision' : u + 2 * pModel + max (max localBudget (3 * (0 : ℝ) + 3))
      (2 * u + 4 * pModel + max 0 0 + 20) + 32 ≤ projectionPrecision := by
    simpa only [mul_zero, zero_add, max_self, add_zero] using hPrecision
  have hperiod' : 2 * max localBudget (3 * (0 : ℝ) + 3) ≤ pFamily := by
    simpa only [mul_zero, zero_add] using hperiod
  have hvariation' : Real.exp (max localBudget (3 * (0 : ℝ) + 3)) *
      (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp pFamily := by
    simpa only [mul_zero, zero_add] using hvariation
  have result := selected.exists_actualFixedCenter_spatialNativeFamily representative hnet hξ1
      hu hpModel hinputBudget hlocalBudget (le_refl 0) hSliceNonneg hTestNontrivial hSliceLog
      hMarginalCap hMarginalBound hpModel le_rfl hprecision' hdirect hexcess data hq hbin
      hcard hdim hweight hcost0 hSliceBudget hTestBudget hsourceMass hMarkovPrecision hresBudget
      keep hkeep hpoly hτ1 hσ1 Cgeo hCgeo hchart hsmall hpFamily hcost hlocal hperiod'
      hvariation' hK
  rw [show (3 : ℝ) * 0 + 3 = 3 by ring] at result
  rw [show max (0 : ℝ) 0 = 0 from max_self 0, add_zero] at result
  exact result

end PrecenterKernelSelection
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CandidateNestedDegreeNetSchedule
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def candidateDegreeReturnBudget (degree : ℕ) (q : ℝ) : ℝ :=
  (3 : ℝ) ^ degree * (q + 1) - 1

@[simp] theorem candidateDegreeReturnBudget_zero (q : ℝ) :
    candidateDegreeReturnBudget 0 q = q := by
  simp [candidateDegreeReturnBudget]

theorem candidateDegreeReturnBudget_succ (degree : ℕ) (q : ℝ) :
    candidateDegreeReturnBudget (degree + 1) q =
      3 * candidateDegreeReturnBudget degree q + 2 := by
  simp only [candidateDegreeReturnBudget, pow_succ]
  ring

theorem candidateDegreeReturnBudget_nonneg (degree : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ candidateDegreeReturnBudget degree q := by
  induction degree with
  | zero => simpa using hq
  | succ degree ih =>
    rw [candidateDegreeReturnBudget_succ]
    positivity

theorem candidateDegreeReturnBudget_mono (degree : ℕ) :
    Monotone (candidateDegreeReturnBudget degree) := by
  intro q r hqr
  unfold candidateDegreeReturnBudget
  have h := mul_le_mul_of_nonneg_left hqr
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) degree)
  linarith only [h]

theorem candidateDegreeReturnBudget_monotone_degree {q : ℝ} (hq : 0 ≤ q) :
    Monotone (fun degree => candidateDegreeReturnBudget degree q) := by
  apply monotone_nat_of_le_succ
  intro degree
  rw [candidateDegreeReturnBudget_succ]
  have h := candidateDegreeReturnBudget_nonneg degree hq
  linarith only [h]

theorem le_candidateDegreeReturnBudget (degree : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    q ≤ candidateDegreeReturnBudget degree q := by
  simpa only [candidateDegreeReturnBudget_zero] using
    candidateDegreeReturnBudget_monotone_degree hq (Nat.zero_le degree)

theorem candidateDegreeReturnBudget_bounds_sequence (a : ℕ → ℝ) {q : ℝ}
    (hzero : a 0 ≤ q) (hstep : ∀ i, a (i + 1) ≤ 3 * a i + 2) :
    ∀ i, a i ≤ candidateDegreeReturnBudget i q := by
  intro i
  induction i with
  | zero => simpa using hzero
  | succ i ih =>
    rw [candidateDegreeReturnBudget_succ]
    have h := hstep i
    linarith only [h, ih]

theorem exists_candidateDegreeReturn_nested_power_budget
    (degreeMax A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth : ℕ)
    (Q : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x q : ℝ}, 0 ≤ x → 0 ≤ q →
      ∀ outer ≤ outerDepth, q ≤ Q.eval₂ (Nat.castRingHom ℝ)
        (candidateNestedForwardSeed A constants innerDepth outer x) →
      ∀ degree ≤ degreeMax, candidateDegreeReturnBudget degree q ≤ (x + 2) ^ C := by
  let P : Polynomial ℕ := Polynomial.C (3 ^ degreeMax) * (Q + 1)
  obtain ⟨C, hC, hbound⟩ :=
    exists_candidateNestedForwardSeed_polynomial_budget A constants innerDepth outerDepth P
  refine ⟨C, hC, ?_⟩
  intro x q hx hq outer ho hqBound degree hd
  apply (candidateDegreeReturnBudget_monotone_degree hq hd).trans
  apply (candidateDegreeReturnBudget_mono degreeMax hqBound).trans
  have hp := hbound hx outer ho
  have heval : P.eval₂ (Nat.castRingHom ℝ)
      (candidateNestedForwardSeed A constants innerDepth outer x) =
      (3 : ℝ) ^ degreeMax *
        (Q.eval₂ (Nat.castRingHom ℝ)
          (candidateNestedForwardSeed A constants innerDepth outer x) + 1) := by
    change (Polynomial.C (3 ^ degreeMax) * (Q + 1)).eval₂
      (Nat.castRingHom ℝ) _ = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_add,
      Polynomial.eval₂_one]
    simp only [map_pow, map_ofNat]
  rw [heval] at hp
  dsimp only [candidateDegreeReturnBudget]
  linarith only [hp]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_candidateNestedForward_polynomial_next_seed (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (constants : ℕ → ℕ) (innerDepth outer : ℕ)
      {x : ℝ}, C ≤ A → 1 ≤ innerDepth → 0 ≤ x →
      P.eval₂ (Nat.castRingHom ℝ)
        (candidateNestedForwardSeed A constants innerDepth outer x) ≤
      candidateNestedForwardSeed A constants innerDepth (outer + 1) x := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_preparedFiniteForward_local_polynomial_le_later_work 1 P
  refine ⟨C, hC, ?_⟩
  intro A constants innerDepth outer x hCA hdepth hx
  let seed := candidateNestedForwardSeed A constants innerDepth outer x
  have hseed : 0 ≤ seed := candidateNestedForwardSeed_nonneg A constants innerDepth outer hx
  have hzero : (0 : ℝ) ∈ Set.Icc 0 seed := ⟨le_rfl, hseed⟩
  have hsource := preparedFiniteForwardPairedSourcePrecision_nonneg A 0 constants 0 false
    hseed hzero hzero
  have hwork := (preparedFiniteForward_model_scalar_bounds A constants 0 0
    (hC.trans hCA) hseed (by simpa only [Nat.cast_zero] using hseed)).2.1
  have hseedwork := (le_preparedFiniteForwardParameter A constants 0 hseed).trans hwork
  have hfit : seed ∈ Set.Icc 0
      ((preparedFiniteForwardPairedSourcePrecision A 0 constants 0 false seed 0 0 +
        preparedFiniteForwardWork A constants 0 seed + (1 : ℕ)) ^ 1) := by
    refine ⟨hseed, ?_⟩
    simp only [Nat.cast_one, pow_one]
    linarith only [hsource, hseedwork]
  have hpoly := hbound A 0 constants innerDepth hseed hzero hzero hCA hdepth hfit
  simpa only [candidateNestedForwardSeed_succ] using hpoly

theorem exists_candidateDegreeReturn_next_seed (degree : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (constants : ℕ → ℕ) (innerDepth outer : ℕ)
      {x : ℝ}, C ≤ A → 1 ≤ innerDepth → 0 ≤ x →
      candidateDegreeReturnBudget degree
        (candidateNestedForwardSeed A constants innerDepth outer x) ≤
      candidateNestedForwardSeed A constants innerDepth (outer + 1) x := by
  let P : Polynomial ℕ := Polynomial.C (3 ^ degree) * (Polynomial.X + 1)
  obtain ⟨C, hC, hbound⟩ := exists_candidateNestedForward_polynomial_next_seed P
  refine ⟨C, hC, ?_⟩
  intro A constants innerDepth outer x hCA hdepth hx
  have hpoly := hbound A constants innerDepth outer hCA hdepth hx
  have heval : P.eval₂ (Nat.castRingHom ℝ)
      (candidateNestedForwardSeed A constants innerDepth outer x) =
      (3 : ℝ) ^ degree * (candidateNestedForwardSeed A constants innerDepth outer x + 1) := by
    change (Polynomial.C (3 ^ degree) * (Polynomial.X + 1)).eval₂
      (Nat.castRingHom ℝ) _ = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_one]
    simp only [map_pow, map_ofNat]
  rw [heval] at hpoly
  dsimp only [candidateDegreeReturnBudget]
  linarith only [hpoly]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def candidateNestedDegreeNetExponent (total initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | j + 1 => RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0}
      (total - (j + 1)) 1 (candidateNestedDegreeNetExponent total initial j) + 2

@[simp] theorem candidateNestedDegreeNetExponent_zero (total initial : ℕ) :
    candidateNestedDegreeNetExponent total initial 0 = initial := rfl

@[simp] theorem candidateNestedDegreeNetExponent_succ (total initial j : ℕ) :
    candidateNestedDegreeNetExponent total initial (j + 1) =
      RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0}
        (total - (j + 1)) 1 (candidateNestedDegreeNetExponent total initial j) + 2 := rfl

noncomputable def candidateNestedDegreeConstantBound (total initial : ℕ)
    (requirement : ℕ → ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (total + 1),
    requirement (total - j) (candidateNestedDegreeNetExponent total initial j)

theorem candidateNestedDegreeConstant_le_bound (total initial : ℕ)
    (requirement : ℕ → ℕ → ℕ) {j : ℕ} (hj : j ≤ total) :
    requirement (total - j) (candidateNestedDegreeNetExponent total initial j) ≤
      candidateNestedDegreeConstantBound total initial requirement := by
  unfold candidateNestedDegreeConstantBound
  exact Finset.single_le_sum (f := fun j =>
    requirement (total - j) (candidateNestedDegreeNetExponent total initial j))
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

noncomputable def candidateNestedDegreeNetBound (total initial : ℕ) : ℕ :=
  candidateNestedDegreeConstantBound total initial (fun _ e => e)

theorem candidateNestedDegreeNetExponent_le_bound (total initial : ℕ)
    {j : ℕ} (hj : j ≤ total) :
    candidateNestedDegreeNetExponent total initial j ≤ candidateNestedDegreeNetBound total initial :=
  candidateNestedDegreeConstant_le_bound total initial (fun _ e => e) hj

theorem exists_candidateNestedDegreeReturn_power_budget
    (total A : ℕ) (constants : ℕ → ℕ) (innerDepth : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x : ℝ}, 0 ≤ x →
      candidateDegreeReturnBudget total
        (candidateNestedForwardSeed A constants innerDepth (2 * total) x) ≤ (x + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_candidateDegreeReturn_nested_power_budget
    total A constants innerDepth (2 * total) Polynomial.X
  refine ⟨C, hC, ?_⟩
  intro x hx
  apply hbound hx
    (candidateNestedForwardSeed_nonneg A constants innerDepth (2 * total) hx)
    (2 * total) le_rfl _ total le_rfl
  simp only [Polynomial.eval₂_X, le_refl]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteForwardSeededIndexedProductiveSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteForwardSeededIndexedProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    (depth A Cslice Cdirect : ℕ) (stageCountConstant : ℕ → ℕ)
    {Stage : Type} [Fintype Stage]
    (stageIndex : Stage → Fin (depth + 1)) (isDirect : Stage → Bool)
    (stageSeed : Stage → ℝ)
    (degree : Stage → ℕ) (anchorStage : Stage)
    (hdegree : ∀ k, degree k ≤ m)
    (hanchor : degree anchorStage = 0) (hanchorModel : isDirect anchorStage = false)
    (hA : 2 ≤ A) (hSliceExponent : Cslice + 1 ≤ A)
    (Bstruct Qstride forecastCap stageLog : ℝ)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hSeedLower : ∀ k, Bstruct ≤ stageSeed k)
    (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let K := Stage
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let kModel : K := anchorStage
    let sourceU := fun k : K =>
      preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant (stageIndex k).val (isDirect k) (stageSeed k) gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork A stageCountConstant (stageIndex k).val (stageSeed k)
    let sliceLog := fun k : K =>
      (preparedFiniteForwardParameter A stageCountConstant (stageIndex k).val (stageSeed k) + Cslice) ^ Cslice
    let u := preparedFiniteForwardModelPrecision A stageCountConstant (stageIndex anchorStage).val (stageSeed anchorStage) gainLog stageLog
    let p := preparedFiniteForwardWork A stageCountConstant (stageIndex anchorStage).val (stageSeed anchorStage)
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical m nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) Qstride (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k)
              (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro K Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hCtail hForecastCap hForecastCapP
  have hcount : (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ)
      ≤ Bstruct :=
    (Nat.cast_le.mpr (enlargedPreparedCommonSampler_dimensions prep
      (modularInitialBlockCount m (nX + m * M)) hCoord).1).trans hnum
  have hseed (k : K) : 0 ≤ stageSeed k := hB.trans (hSeedLower k)
  have hseedGain (k : K) : gainLog ∈ Set.Icc 0 (stageSeed k) :=
    ⟨hg, hgChart.trans (hSeedLower k)⟩
  have hseedStage (k : K) : stageLog ∈ Set.Icc 0 (stageSeed k) :=
    ⟨hstage.1, hstage.2.trans (hSeedLower k)⟩
  have hmodelLog (k : K) : 0 ≤ modelLog k :=
    preparedFiniteForwardWork_nonneg A stageCountConstant (stageIndex k).val (hseed k)
  have hcountModel (k : K) : (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ)
      ≤ Real.exp (modelLog k) :=
    (preparedFiniteForward_model_scalar_bounds A stageCountConstant (stageIndex k).val
      (Fintype.card (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      hA (hseed k) (hcount.trans (hSeedLower k))).2.2.1
  have hcontrolledSlice (k : K) := preparedFiniteForward_controlled_slice_bounds
    A Cslice stageCountConstant (stageIndex k).val
    (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
    hA hSliceExponent (hseed k) (hcount.trans (hSeedLower k))
  have hsliceModel : ∀ k, sliceLog k ≤ modelLog k := fun k => (hcontrolledSlice k).2.1
  have hsourceU (k : K) : 0 ≤ sourceU k :=
    preparedFiniteForwardPairedSourcePrecision_nonneg A Cdirect stageCountConstant
      (stageIndex k).val (isDirect k) (hseed k) (hseedGain k) (hseedStage k)
  have hModelSource : sourceU kModel = u + 2 * p + 1 := by
    dsimp only [sourceU, kModel, u, p]
    rw [hanchorModel, preparedFiniteForwardPairedSourcePrecision_model]
    rfl
  have hSliceLog : sliceLog kModel * Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p :=
    (hcontrolledSlice kModel).2.2
  have hu : 0 ≤ u :=
    (preparedFiniteForward_model_precision_bounds A stageCountConstant (stageIndex anchorStage).val
      (hseed anchorStage) (hseedGain anchorStage) (hseedStage anchorStage)).1
  have hp : 0 ≤ p := hmodelLog kModel
  have original := exists_preparedFiniteScheduleLocalProductiveSource
    (m := m) (nX := nX) (M := M) prep U b stride N Pdetect Vtail
    Q hb o bW ν μ μrows degree Cdetect kModel hdegree hanchor
    (by simp only [Cdetect, kModel, hanchor])
    Bstruct Qstride u p forecastCap sourceU modelLog sliceLog hModelSource
    Qσ Qw Pmin requestedCoarse gainLog gain Vlog Lmin Qgood hm hnX hCoord
    hB hu hp hsourceU hmodelLog hsliceModel hcountModel hQstride hQσ hQw hPmin hLmin
    hg hVlog hQgood hQexp hgain hnChart hgChart
  obtain ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, hdirect, _hmodelZero, hdegreeModel, hproductive⟩ :=
    original hnum hWexp hSliceLog hCtail hForecastCap hForecastCapP
  refine ⟨hR, σ, hσ, S, hRadius, hRbounds, hσone, hσexp, hσinv, hFloor,
    hS, hgap, hgeometry, hscalar, ?_, ?_, hproductive⟩
  · intro k
    exact hdirect k rfl
  · intro k
    exact hdegreeModel k rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedFiniteNestedForwardAllDegreePaddedSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

abbrev PreparedFiniteNestedForwardAllDegreeSlot (outerDepth innerDepth cutoff : ℕ) :=
  Fin (outerDepth + 1) × Fin (innerDepth + 1) × Fin (cutoff + 1) × Bool

def preparedFiniteNestedForwardAllDegreeOuter {outerDepth innerDepth cutoff : ℕ}
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) :
    Fin (outerDepth + 1) := k.1

def preparedFiniteNestedForwardAllDegreeStage {outerDepth innerDepth cutoff : ℕ}
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) :
    Fin (innerDepth + 1) := k.2.1

def preparedFiniteNestedForwardAllDegreeIsDirect {outerDepth innerDepth cutoff : ℕ}
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) : Bool :=
  k.2.2.2

def preparedFiniteNestedForwardAllDegreeDegree {outerDepth innerDepth cutoff : ℕ}
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) : ℕ :=
  k.2.2.1.val

noncomputable def preparedFiniteNestedForwardAllDegreeSeed
    {outerDepth innerDepth cutoff : ℕ} (A : ℕ) (constants : ℕ → ℕ) (x : ℝ)
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) : ℝ :=
  candidateNestedForwardSeed A constants innerDepth k.1.val x

def preparedFiniteNestedForwardAllDegreeAnchor (outerDepth innerDepth cutoff : ℕ) :
    PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff :=
  (⟨outerDepth, Nat.lt_succ_self outerDepth⟩,
    ⟨innerDepth, Nat.lt_succ_self innerDepth⟩, 0, false)

@[simp] theorem preparedFiniteNestedForwardAllDegreeOuter_slot {outerDepth innerDepth cutoff : ℕ}
    (outer : Fin (outerDepth + 1)) (inner : Fin (innerDepth + 1))
    (degree : Fin (cutoff + 1)) (direct : Bool) :
    preparedFiniteNestedForwardAllDegreeOuter (outer, inner, degree, direct) = outer := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeStage_slot {outerDepth innerDepth cutoff : ℕ}
    (outer : Fin (outerDepth + 1)) (inner : Fin (innerDepth + 1))
    (degree : Fin (cutoff + 1)) (direct : Bool) :
    preparedFiniteNestedForwardAllDegreeStage (outer, inner, degree, direct) = inner := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeIsDirect_slot {outerDepth innerDepth cutoff : ℕ}
    (outer : Fin (outerDepth + 1)) (inner : Fin (innerDepth + 1))
    (degree : Fin (cutoff + 1)) (direct : Bool) :
    preparedFiniteNestedForwardAllDegreeIsDirect (outer, inner, degree, direct) = direct := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeDegree_slot {outerDepth innerDepth cutoff : ℕ}
    (outer : Fin (outerDepth + 1)) (inner : Fin (innerDepth + 1))
    (degree : Fin (cutoff + 1)) (direct : Bool) :
    preparedFiniteNestedForwardAllDegreeDegree (outer, inner, degree, direct) = degree.val := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeSeed_slot {outerDepth innerDepth cutoff : ℕ}
    (A : ℕ) (constants : ℕ → ℕ) (x : ℝ)
    (outer : Fin (outerDepth + 1)) (inner : Fin (innerDepth + 1))
    (degree : Fin (cutoff + 1)) (direct : Bool) :
    preparedFiniteNestedForwardAllDegreeSeed A constants x (outer, inner, degree, direct) =
      candidateNestedForwardSeed A constants innerDepth outer.val x := rfl

theorem preparedFiniteNestedForwardAllDegreeDegree_le {outerDepth innerDepth cutoff m : ℕ}
    (hcutoff : cutoff ≤ m)
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) :
    preparedFiniteNestedForwardAllDegreeDegree k ≤ m :=
  (Nat.le_of_lt_succ k.2.2.1.isLt).trans hcutoff

theorem le_preparedFiniteNestedForwardAllDegreeSeed {outerDepth innerDepth cutoff : ℕ}
    (A : ℕ) (constants : ℕ → ℕ) {x : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x)
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) :
    x ≤ preparedFiniteNestedForwardAllDegreeSeed A constants x k :=
  le_candidateNestedForwardSeed A constants innerDepth k.1.val hA hx

@[simp] theorem preparedFiniteNestedForwardAllDegreeAnchor_outer
    (outerDepth innerDepth cutoff : ℕ) :
    preparedFiniteNestedForwardAllDegreeOuter
      (preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff) =
      ⟨outerDepth, Nat.lt_succ_self outerDepth⟩ := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeAnchor_stage
    (outerDepth innerDepth cutoff : ℕ) :
    preparedFiniteNestedForwardAllDegreeStage
      (preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff) =
      ⟨innerDepth, Nat.lt_succ_self innerDepth⟩ := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeAnchor_model
    (outerDepth innerDepth cutoff : ℕ) :
    preparedFiniteNestedForwardAllDegreeIsDirect
      (preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff) = false := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeAnchor_degree
    (outerDepth innerDepth cutoff : ℕ) :
    preparedFiniteNestedForwardAllDegreeDegree
      (preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff) = 0 := rfl

@[simp] theorem preparedFiniteNestedForwardAllDegreeAnchor_seed
    (outerDepth innerDepth cutoff A : ℕ) (constants : ℕ → ℕ) (x : ℝ) :
    preparedFiniteNestedForwardAllDegreeSeed A constants x
      (preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff) =
      candidateNestedForwardSeed A constants innerDepth outerDepth x := rfl

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteNestedForwardAllDegreePaddedProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m) (outerDepth innerDepth cutoff : ℕ)
    [∀ j : Fin (max m cutoff), DecidableEq (RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin (max m cutoff) => RankPreparationLayer.Coord ((prep.pad (max m cutoff)) j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse (prep.pad (max m cutoff))) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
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
    (Bstruct Qstride forecastCap stageLog : ℝ)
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
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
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
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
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
  exact exists_preparedFiniteForwardSeededIndexedProductiveSource
    (m := max m cutoff) (nX := nX) (M := M) (prep.pad (max m cutoff)) U b stride N Pdetect Vtail
    Q hb o bW ν μ μrows innerDepth A Cslice Cdirect stageCountConstant
    preparedFiniteNestedForwardAllDegreeStage preparedFiniteNestedForwardAllDegreeIsDirect
    (preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant Bstruct)
    preparedFiniteNestedForwardAllDegreeDegree (preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth cutoff)
    (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_max_right m cutoff))
    (preparedFiniteNestedForwardAllDegreeAnchor_degree outerDepth innerDepth cutoff)
    (preparedFiniteNestedForwardAllDegreeAnchor_model outerDepth innerDepth cutoff)
    hA hSliceExponent
    Bstruct Qstride forecastCap stageLog Qσ Qw Pmin requestedCoarse gainLog gain Vlog
    Lmin Qgood hm hnX
    (prep.pad_coordinate_card_le hCoord)
    hB (fun k => le_preparedFiniteNestedForwardAllDegreeSeed A stageCountConstant hA hB k)
    hstage hQstride hQσ hQw hPmin hLmin hg hVlog hQgood hQexp hgain hnChart hgChart

end Erdos3.VectorPolynomial

end

end OAI
end

