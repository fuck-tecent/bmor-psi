import Conjectures.Erdos.ProgressionsPort.G0200

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.PreparedScalarNestedPowerDetection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

noncomputable def preparedEmptyLayerLocalLengthLog
    (m : ℕ) {K G : Type} [Fintype K] [Fintype G]
    (degree Cdetect : K → ℕ) (nX count : ℕ)
    (Bstruct pnum Qstride Qσ : ℝ) (u model : K → ℝ) (k : K) : ℝ :=
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := fun k => allocatedModelTestLog (u k) (model k)
  let aDetect := fun k => 2 * u k + 4 * model k + 7
  let gain := fun k => slicedDetectionGainLog (degree k) (Cdetect k) count
    (pDetect k) (pDetect k) (aDetect k)
  let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
    (gain k + pDetect k + 4)
  let physical := fun k => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
  let target := fun k => gain k + 40 + coefficientErrorSpatialLog (physical k)
  let E := fun k => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
  let rho := fun k => 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2) + 2
  let tail := fun k => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
  let scale := preparedUniformDegreeScaleLog (D + pRadius) tail Qσ
  let tmod := fun k => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
  allocatedAffineLengthLog m D scale (rho k) (Pk k) (target k) (pDetect k + 2) (tmod k)

noncomputable def preparedEmptyLayerLocalScaleFloor
    (m : ℕ) {K G : Type} [Fintype K] [Fintype G]
    (degree Cdetect : K → ℕ) (nX count : ℕ)
    (Bstruct pnum Qstride Qσ : ℝ) (u model : K → ℝ) : ℝ :=
  max (preparedEmptyLayerLocalTailWidthLog (G := G) m degree Cdetect nX count
    Bstruct pnum Qstride Qσ u model)
    (∑ k, max 0 (preparedEmptyLayerLocalLengthLog (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ u model k))

theorem PreparedEmptyLayerLocalScheduleBudget.lengthLog_mem
    {m : ℕ} {K G : Type} [Fintype K] [Fintype G]
    {degree Cdetect : K → ℕ} {nX count : ℕ}
    {Bstruct pnum Qstride Qσ requestedCoarse extraLate : ℝ}
    {u model : K → ℝ} {cap : ℝ}
    (h : PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ requestedCoarse extraLate u model cap) (k : K) :
    preparedEmptyLayerLocalLengthLog (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ u model k ∈ Set.Icc 0 cap :=
  (h.2.2.2.2.2 k).2.2.2.2.2.2.1

theorem PreparedEmptyLayerLocalScheduleBudget.scaleFloor_le
    {m nStages : ℕ} {K G : Type} [Fintype K] [Fintype G]
    {degree Cdetect : K → ℕ} {nX count : ℕ}
    {Bstruct pnum Qstride Qσ requestedCoarse extraLate : ℝ}
    {u model : K → ℝ} {cap : ℝ}
    (h : PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ requestedCoarse extraLate u model cap)
    (hCard : Fintype.card K ≤ nStages) (hcap : 0 ≤ cap) :
    preparedEmptyLayerLocalScaleFloor (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ u model ≤
      (probabilityProfileLipschitz : ℝ) + 12 + ((nStages : ℝ) + 3) * cap := by
  have hsum : (∑ k, max 0 (preparedEmptyLayerLocalLengthLog (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ u model k)) ≤ (nStages : ℝ) * cap := by
    calc
      _ ≤ ∑ _k : K, cap := Finset.sum_le_sum (fun k _ => max_le hcap (h.lengthLog_mem k).2)
      _ = (Fintype.card K : ℝ) * cap := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hcap
  unfold preparedEmptyLayerLocalScaleFloor
  apply max_le
  · have hwidth := h.tailWidthLog_le
    have hprod : 0 ≤ (nStages : ℝ) * cap := mul_nonneg (Nat.cast_nonneg _) hcap
    nlinarith only [hwidth, hprod]
  · have hprofile := NNReal.coe_nonneg probabilityProfileLipschitz
    nlinarith only [hsum, hprofile, hcap]

theorem exists_preparedScalarFiniteSchedule_early_scale_power_budget
    (s nStages inputPower : ℕ) (Pdetect : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ {nX : ℕ} {K : Type} [Fintype K]
        (degree : K → ℕ) (Bstruct : ℝ) (sourceU modelLog : K → ℝ),
        Fintype.card K ≤ nStages → (∀ k, degree k ≤ s) → (nX : ℝ) ≤ p →
        Bstruct ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        (∀ k, sourceU k ∈ Set.Icc 0 ((p + 2) ^ inputPower)) →
        (∀ k, modelLog k ∈ Set.Icc 0 ((p + 2) ^ inputPower)) →
        let Cdetect := fun k => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
        PreparedEmptyLayerLocalScheduleBudget (G := Fin (scalarNativeDimension s))
          (max s 1) degree Cdetect nX (scalarNativeDimension s)
          Bstruct (scalarNativeDimension s : ℝ) 0 0 0 0 sourceU modelLog ((p + 2) ^ C) ∧
        preparedEmptyLayerLocalScaleFloor (G := Fin (scalarNativeDimension s))
          (max s 1) degree Cdetect nX (scalarNativeDimension s)
          Bstruct (scalarNativeDimension s : ℝ) 0 0 sourceU modelLog ≤ (p + 2) ^ C := by
  obtain ⟨A, _, hCore⟩ := exists_preparedScalarFiniteSchedule_power_budget s nStages inputPower Pdetect
  let poly : Polynomial ℕ := Polynomial.C (⌈(probabilityProfileLipschitz : ℝ)⌉₊ + 12) +
    Polynomial.C (nStages + 4) * (Polynomial.X + 2) ^ A
  obtain ⟨C, hC, hPoly⟩ := exists_natPolynomial_fixed_power_budget poly
  refine ⟨C, hC, ?_⟩
  intro p hp nX K _ degree Bstruct sourceU modelLog hCard hdegree hnX hB hu hmodel Cdetect
  obtain ⟨hSchedule, _⟩ := hCore hp degree Bstruct 0 sourceU modelLog
    hCard hdegree hnX hB ⟨le_rfl, by positivity⟩ hu hmodel
  have hcap : 0 ≤ (p + 2) ^ A := by positivity
  have hmajor : (⌈(probabilityProfileLipschitz : ℝ)⌉₊ : ℝ) + 12 +
      ((nStages : ℝ) + 4) * (p + 2) ^ A ≤ (p + 2) ^ C := by
    simpa [poly, Polynomial.eval₂_pow] using hPoly p hp
  have hceil0 : (0 : ℝ) ≤ ⌈(probabilityProfileLipschitz : ℝ)⌉₊ := Nat.cast_nonneg _
  have hprod : 0 ≤ (nStages : ℝ) * (p + 2) ^ A := mul_nonneg (Nat.cast_nonneg _) hcap
  have hcapUp : (p + 2) ^ A ≤ (p + 2) ^ C := by nlinarith only [hmajor, hceil0, hprod, hcap]
  refine ⟨hSchedule.mono hcapUp, ?_⟩
  have hfloor := hSchedule.scaleFloor_le hCard hcap
  have hprofile := Nat.le_ceil (probabilityProfileLipschitz : ℝ)
  exact hfloor.trans (by nlinarith only [hmajor, hprofile, hcap])

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedFiniteNestedForwardFixedCenterThreshold
    {outerDepth innerDepth cutoff : ℕ} (A : ℕ) (constants : ℕ → ℕ)
    (x gainLog stageLog : ℝ)
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) : ℝ :=
  let seed := preparedFiniteNestedForwardAllDegreeSeed A constants x k
  Real.exp (-(2 * preparedFiniteForwardModelPrecision A constants k.2.1.val seed gainLog stageLog +
    4 * preparedFiniteForwardWork A constants k.2.1.val seed + 8))

theorem preparedFiniteNestedForwardFixedCenterThreshold_bounds
    {outerDepth innerDepth cutoff : ℕ} (A Cdirect : ℕ) (constants : ℕ → ℕ)
    {x gainLog stageLog : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) :
    let seed := preparedFiniteNestedForwardAllDegreeSeed A constants x k
    let sourceU := preparedFiniteForwardPairedSourcePrecision A Cdirect constants k.2.1.val
      k.2.2.2 seed gainLog stageLog
    let work := preparedFiniteForwardWork A constants k.2.1.val seed
    let α := preparedFiniteNestedForwardFixedCenterThreshold A constants x gainLog stageLog k
    0 < α ∧ Real.exp (-(2 * sourceU + 4 * work + 7)) ≤ α / 2 ∧
      α / 2 ≤ 1 ∧ α ≤ Real.exp (-gainLog) / 2 := by
  intro seed sourceU work α
  have hseed : x ≤ seed := le_preparedFiniteNestedForwardAllDegreeSeed A constants hA hx k
  have hseed0 : 0 ≤ seed := hx.trans hseed
  have hg' : gainLog ∈ Set.Icc 0 seed := ⟨hg.1, hg.2.trans hseed⟩
  have hs' : stageLog ∈ Set.Icc 0 seed := ⟨hs.1, hs.2.trans hseed⟩
  exact ⟨Real.exp_pos _,
    preparedFiniteForwardFixedCenterThreshold_lower A Cdirect constants k.2.1.val k.2.2.2
      hseed0 hg' hs',
    preparedFiniteForwardFixedCenterThreshold_half_le_one A constants k.2.1.val hseed0 hg' hs',
    preparedFiniteForwardInnerDetectionThreshold_bound A constants k.2.1.val hseed0 hg' hs'⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteNestedForwardScalarBounds
    {outerDepth innerDepth cutoff : ℕ} (A Cdirect Cslice : ℕ)
    (constants : ℕ → ℕ) (count : ℕ) {x gainLog stageLog : ℝ}
    (hA : 2 ≤ A) (hSlice : Cslice + 1 ≤ A)
    (hx : 0 ≤ x) (hcount : (count : ℝ) ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    ∀ k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff,
    let seed := preparedFiniteNestedForwardAllDegreeSeed A constants x k
    let sourceU := preparedFiniteForwardPairedSourcePrecision A Cdirect constants k.2.1.val
      k.2.2.2 seed gainLog stageLog
    let work := preparedFiniteForwardWork A constants k.2.1.val seed
    let sliceLog := (preparedFiniteForwardParameter A constants k.2.1.val seed + Cslice) ^ Cslice
    let α := preparedFiniteNestedForwardFixedCenterThreshold A constants x gainLog stageLog k
    0 ≤ sourceU ∧ 0 ≤ work ∧ sliceLog ≤ work ∧ (count : ℝ) ≤ Real.exp work ∧
      Real.exp (-(2 * sourceU + 4 * work + 7)) ≤ α / 2 ∧ α / 2 ≤ 1 ∧
      (count : ℝ) ≤ (preparedFiniteForwardDetectorPolynomial cutoff).eval₂
        (Nat.castRingHom ℝ) (allocatedModelTestLog sourceU work) := by
  intro k seed sourceU work sliceLog α
  have hseed : x ≤ seed := le_preparedFiniteNestedForwardAllDegreeSeed A constants hA hx k
  have hseed0 : 0 ≤ seed := hx.trans hseed
  have hg' : gainLog ∈ Set.Icc 0 seed := ⟨hg.1, hg.2.trans hseed⟩
  have hs' : stageLog ∈ Set.Icc 0 seed := ⟨hs.1, hs.2.trans hseed⟩
  have hcountSeed : (count : ℝ) ≤ seed := hcount.trans hseed
  have hu : 0 ≤ sourceU := preparedFiniteForwardPairedSourcePrecision_nonneg
    A Cdirect constants k.2.1.val k.2.2.2 hseed0 hg' hs'
  have hscalar := preparedFiniteForward_model_scalar_bounds A constants k.2.1.val count
    hA hseed0 hcountSeed
  have hslice := preparedFiniteForward_controlled_slice_bounds A Cslice constants k.2.1.val
    count hA hSlice hseed0 hcountSeed
  have hthreshold := preparedFiniteNestedForwardFixedCenterThreshold_bounds
    A Cdirect constants hA hx hg hs k
  have hcountWork : (count : ℝ) ≤ work :=
    hcountSeed.trans ((le_preparedFiniteForwardParameter A constants k.2.1.val hseed0).trans
      hscalar.2.1)
  exact ⟨hu, hscalar.1, hslice.2.1, hscalar.2.2.1,
    hthreshold.2.1, hthreshold.2.2.1,
    hcountWork.trans (preparedFiniteForwardDetectorPolynomial_bounds cutoff hu hscalar.1).1⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

theorem preparedRelativePositiveTerminalDetection
    (s Aexp Cdirect Cslice : ℕ) (constants : ℕ → ℕ)
    (Bstruct gainLog stageLog Plate : ℝ)
    (Pmaster : PreparedFiniteNestedForwardAllDegreeSlot (2 * s + 2) (s + 1) s → ℝ)
    (hdirect : ∀ k : PreparedFiniteNestedForwardAllDegreeSlot (2 * s + 2) (s + 1) s,
      A.NativeDetection (preparedFiniteNestedForwardAllDegreeDegree k)
        ((preparedFiniteForwardParameter Aexp constants
          (preparedFiniteNestedForwardAllDegreeStage k).val
          (preparedFiniteNestedForwardAllDegreeSeed Aexp constants Bstruct k) + Cslice) ^ Cslice)
        ((preparedFiniteForwardDetectorPolynomial s).eval₂ (Nat.castRingHom ℝ)
          (allocatedModelTestLog
            (preparedFiniteForwardPairedSourcePrecision Aexp Cdirect constants
              (preparedFiniteNestedForwardAllDegreeStage k).val
              (preparedFiniteNestedForwardAllDegreeIsDirect k)
              (preparedFiniteNestedForwardAllDegreeSeed Aexp constants Bstruct k) gainLog stageLog)
            (preparedFiniteForwardWork Aexp constants
              (preparedFiniteNestedForwardAllDegreeStage k).val
              (preparedFiniteNestedForwardAllDegreeSeed Aexp constants Bstruct k))))
        (preparedModularGeneralDetectorResources
          (preparedModularGeneralDetectorConstants m (preparedFiniteNestedForwardAllDegreeDegree k))
          (preparedFiniteNestedForwardAllDegreeDegree k + 1) (Pmaster k) Plate).nativeBudget
        (preparedFiniteNestedForwardFixedCenterThreshold Aexp constants Bstruct gainLog stageLog k)) :
    let seed := candidateNestedForwardSeed Aexp constants (s + 1) (2 * s + 2) Bstruct
    let u := preparedFiniteForwardModelPrecision Aexp constants (s + 1) seed gainLog stageLog
    let p := preparedFiniteForwardWork Aexp constants (s + 1) seed
    let sliceLog := (preparedFiniteForwardParameter Aexp constants (s + 1) seed + Cslice) ^ Cslice
    let testLog := (preparedFiniteForwardDetectorPolynomial s).eval₂ (Nat.castRingHom ℝ)
      (allocatedModelTestLog
        (preparedFiniteForwardSourcePrecision Aexp constants (s + 1) seed gainLog stageLog) p)
    let native := (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants m 0) 1
      (Pmaster (preparedFiniteNestedForwardAllDegreeAnchor (2 * s + 2) (s + 1) s)) Plate).nativeBudget
    A.NativeDetection 0 sliceLog testLog native (Real.exp (-(2 * u + 4 * p + 8))) := by
  simpa only [preparedFiniteNestedForwardFixedCenterThreshold,
    preparedFiniteNestedForwardAllDegreeAnchor, preparedFiniteNestedForwardAllDegreeDegree,
    preparedFiniteNestedForwardAllDegreeStage, preparedFiniteNestedForwardAllDegreeIsDirect,
    preparedFiniteNestedForwardAllDegreeSeed, preparedFiniteForwardPairedSourcePrecision_model,
    Fin.val_zero, Nat.zero_add]
    using hdirect (preparedFiniteNestedForwardAllDegreeAnchor (2 * s + 2) (s + 1) s)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

theorem exists_preparedScalarNestedInput_power_budget
    (outerDepth innerDepth cutoff exponent Cdirect basePower : ℕ)
    (constants : ℕ → ℕ) (hA : 2 ≤ exponent) :
    ∃ inputPower : ℕ, 2 ≤ inputPower ∧ ∀ {p : ℝ}, 0 ≤ p →
      let B := (p + 2) ^ basePower
      B ∈ Set.Icc 0 ((p + 2) ^ inputPower) ∧
      ∀ k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff,
        preparedFiniteForwardPairedSourcePrecision exponent Cdirect constants
          (preparedFiniteNestedForwardAllDegreeStage k).val
          (preparedFiniteNestedForwardAllDegreeIsDirect k)
          (preparedFiniteNestedForwardAllDegreeSeed exponent constants B k) B B ∈
            Set.Icc 0 ((p + 2) ^ inputPower) ∧
        preparedFiniteForwardWork exponent constants
          (preparedFiniteNestedForwardAllDegreeStage k).val
          (preparedFiniteNestedForwardAllDegreeSeed exponent constants B k) ∈
            Set.Icc 0 ((p + 2) ^ inputPower) := by
  obtain ⟨D, _, hlocal⟩ := exists_candidateNestedForwardLocal_budget
    exponent Cdirect constants innerDepth outerDepth hA
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ basePower +
    ((Polynomial.X + 2) ^ basePower + 2) ^ D
  obtain ⟨inputPower, hInput, hQ⟩ := exists_natPolynomial_fixed_power_budget Q
  refine ⟨inputPower, hInput, ?_⟩
  intro p hp B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmajor : B + (B + 2) ^ D ≤ (p + 2) ^ inputPower := by
    simpa [Q, B, Polynomial.eval₂_pow] using hQ p hp
  have hnonneg : 0 ≤ (B + 2) ^ D := by positivity
  have hcap : (B + 2) ^ D ≤ (p + 2) ^ inputPower := by
    linarith only [hmajor, hB]
  refine ⟨⟨hB, by linarith only [hmajor, hnonneg]⟩, ?_⟩
  intro k
  have h := hlocal (gainLog := B) (stageLog := B) hB ⟨hB, le_rfl⟩ ⟨hB, le_rfl⟩
    k.1.val (Nat.le_of_lt_succ k.1.isLt) k.2.1.val (Nat.le_of_lt_succ k.2.1.isLt)
  have hu := h.2.2.2.2.2 k.2.2.2
  have hw := h.2.2.1
  exact ⟨⟨hu.1, hu.2.trans hcap⟩, ⟨hw.1, hw.2.trans hcap⟩⟩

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
theorem nativeDetection_of_preparedScalarNestedSchedule
    (A₀ : AllocatedExternalCandidateSampler B₀ U₀ b₀ S₀ hb₀ o₀ hR₀ hσ₀
      N poly₀ hmem₀ τ ξ₀ (fun _ : Fin nX => 1) {0} center₀)
    (outerDepth innerDepth exponent Cslice Cdirect : ℕ) (constants : ℕ → ℕ)
    (Bstruct gainLog stageLog extraLate p : ℝ)
    (hA : 3 ≤ exponent) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hnum : (scalarNativeDimension s : ℝ) ≤ Bstruct)
    (hg : gainLog ∈ Set.Icc 0 Bstruct) (hs : stageLog ∈ Set.Icc 0 Bstruct)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (hp : 2 ≤ p) (hX : (nX : ℝ) ≤ p) (hpB : p ≤ Bstruct)
    (htrim : τ = unconditionedSpatialTrimFraction nX (Real.exp (-p))) :
    let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth s
    let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
    let stage : K → ℕ := fun k => (preparedFiniteNestedForwardAllDegreeStage k).val
    let direct : K → Bool := preparedFiniteNestedForwardAllDegreeIsDirect
    let seed : K → ℝ := preparedFiniteNestedForwardAllDegreeSeed exponent constants Bstruct
    let sourceU := fun k : K => preparedFiniteForwardPairedSourcePrecision exponent Cdirect
      constants (stage k) (direct k) (seed k) gainLog stageLog
    let modelLog := fun k : K => preparedFiniteForwardWork exponent constants (stage k) (seed k)
    let sliceLog := fun k : K =>
      (preparedFiniteForwardParameter exponent constants (stage k) (seed k) + Cslice) ^ Cslice
    let α := preparedFiniteNestedForwardFixedCenterThreshold exponent constants Bstruct gainLog stageLog
    let Pdetect := preparedFiniteForwardDetectorPolynomial s
    let q := max s 1
    let count := scalarNativeDimension s
    let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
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
    let detectorRequired := fun k : K =>
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q (degree k))
        (degree k + 1) (Pmaster k) Plate).required
    let scaleFloor := max (((probabilityProfileLipschitz : ℝ) + 8) + (D + 4) + pRadius + Pscale)
      (∑ k : K, max 0 (lengthLogs k))
    let spatialFloor := preparedFiniteNestedSourceRequired exponent constants innerDepth outerDepth s
      Bstruct 0 0 detectorRequired
    Real.exp scaleFloor ≤ S₀.value →
    (S₀.value : ℝ) ≤ Real.exp extraLate →
    (∀ i, Real.exp spatialFloor ≤ (N i : ℝ)) →
    ∀ k : K, A₀.NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedFiniteNestedSourceNative q (Fin (scalarNativeDimension s)) count nX Pdetect
        exponent Cdirect constants Bstruct count 0 gainLog stageLog Plate k) (α k) := by
  intro K degree stage direct seed sourceU modelLog sliceLog α Pdetect q count Cdetect
    pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pmaster coarseTarget localLate Plate detectorRequired scaleFloor spatialFloor
    hscale hSupper hsize
  have hB : 0 ≤ Bstruct := by linarith
  have hA2 : 2 ≤ exponent := by omega
  have hscalar := preparedFiniteNestedForwardScalarBounds
    (outerDepth := outerDepth) (innerDepth := innerDepth) (cutoff := s) exponent Cdirect Cslice constants
    count hA2 hSliceExponent hB hnum hg hs
  have hu (k : K) : 0 ≤ sourceU k := (hscalar k).1
  have hw (k : K) : 0 ≤ modelLog k := (hscalar k).2.1
  have hslice (k : K) : sliceLog k ≤ modelLog k := (hscalar k).2.2.1
  have hcount (k : K) : (count : ℝ) ≤ Real.exp (modelLog k) := (hscalar k).2.2.2.1
  have hαLower (k : K) : Real.exp (-(2 * sourceU k + 4 * modelLog k + 7)) ≤ α k / 2 :=
    (hscalar k).2.2.2.2.1
  have hαHalf (k : K) : α k / 2 ≤ 1 := (hscalar k).2.2.2.2.2.1
  have hdimension (k : K) : (count : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)) :=
    (hscalar k).2.2.2.2.2.2
  have hlength (k : K) : Real.exp (lengthLogs k) ≤ S₀.value := by
    apply le_trans (Real.exp_le_exp.mpr (?_)) hscale
    exact (le_max_right 0 (lengthLogs k)).trans
      ((Finset.single_le_sum (fun _ _ => le_max_left (0 : ℝ) _) (Finset.mem_univ k)).trans
        (le_max_right _ _))
  have hwidth : Real.exp (((probabilityProfileLipschitz : ℝ) + 8) + (D + 4) + pRadius + Pscale) ≤
      S₀.value := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hscale
  have hsizeEach (k : K) (i) : Real.exp (detectorRequired k) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (detectorRequired_le_preparedFiniteNestedSourceRequired exponent
      constants innerDepth outerDepth s Bstruct 0 0 detectorRequired k)).trans (hsize i)
  have htrimBounds (k : K) : τ⁻¹ ≤ Real.exp (Pphysical k) ∧
      τ ≤ 1 / 2 ∧ (nX : ℝ) * τ ≤ 1 / 2 := by
    rw [htrim]
    exact preparedScalarFiniteScheduleLocalPhysical_nested_exp_trim q nX count (degree k)
      (Cdetect k) exponent (stage k) innerDepth k.1.val (Fin (scalarNativeDimension s))
      constants hp hX hA hpB (hu k)
  let anchor : K := preparedFiniteNestedForwardAllDegreeAnchor outerDepth innerDepth s
  have hdetect : ∀ k : K, A₀.NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget (α k) :=
    A₀.nativeDetection_of_preparedScalarFiniteSchedule degree
      (preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_refl s))
      Pdetect Bstruct extraLate sourceU modelLog sliceLog α hB hnum hu hw hslice hcount
      hαLower hαHalf hprofile hcutoff hdimension hlength hwidth hSupper hsizeEach
      (fun k => (htrimBounds k).1) (htrimBounds anchor).2.1 (htrimBounds anchor).2.2
  intro k
  exact @hdetect k

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

def PreparedScalarNestedPowerDetection
    (s outerDepth innerDepth exponent Cslice Cdirect : ℕ) (constants : ℕ → ℕ)
    (basePower earlyExponent latePower sizeExponent : ℕ) : Prop :=
  ∀ {nX : ℕ} {p : ℝ}, 2 ≤ p → (nX : ℝ) ≤ p →
    ∀ {I₀ J₀ : Fin 0 → Type} [∀ j, Fintype (I₀ j)] [∀ j, Fintype (J₀ j)]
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
      {center₀ : CoefficientTorus
        (K := LayerSamplerVariables (Fin (scalarNativeDimension s)) I₀ n₀ B₀) U₀}
      [∀ j, IsZLattice ℝ
        (latticeSection (standardEuclideanLattice (J₀ j)) (euclideanSubspace (U₀ j)))]
      (A₀ : AllocatedExternalCandidateSampler B₀ U₀ b₀ S₀ hb₀ o₀ hR₀ hσ₀
        N poly₀ hmem₀ τ ξ₀ (fun _ : Fin nX => 1) {0} center₀),
      τ = unconditionedSpatialTrimFraction nX (Real.exp (-p)) →
      Real.exp ((p + 2) ^ earlyExponent) ≤ S₀.value →
      (S₀.value : ℝ) ≤ Real.exp ((p + 2) ^ latePower) →
      (∀ i, Real.exp ((p + 2) ^ sizeExponent) ≤ (N i : ℝ)) →
      let Bstruct := (p + 2) ^ basePower
      let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth s
      let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
      let stage : K → ℕ := fun k => (preparedFiniteNestedForwardAllDegreeStage k).val
      let seed : K → ℝ := preparedFiniteNestedForwardAllDegreeSeed exponent constants Bstruct
      let sourceU := fun k : K => preparedFiniteForwardPairedSourcePrecision exponent Cdirect
        constants (stage k) (preparedFiniteNestedForwardAllDegreeIsDirect k) (seed k) Bstruct Bstruct
      let modelLog := fun k : K => preparedFiniteForwardWork exponent constants (stage k) (seed k)
      let sliceLog := fun k : K =>
        (preparedFiniteForwardParameter exponent constants (stage k) (seed k) + Cslice) ^ Cslice
      let α := preparedFiniteNestedForwardFixedCenterThreshold exponent constants Bstruct Bstruct Bstruct
      let Pdetect := preparedFiniteForwardDetectorPolynomial s
      ∃ Plate : ℝ, 0 ≤ Plate ∧
        (∀ k : K, A₀.NativeDetection (degree k) (sliceLog k)
          (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
          (preparedFiniteNestedSourceNative (max s 1) (Fin (scalarNativeDimension s))
            (scalarNativeDimension s) nX Pdetect exponent Cdirect constants
            Bstruct (scalarNativeDimension s) 0 Bstruct Bstruct Plate k) (α k)) ∧
        ∀ (outer : Fin (outerDepth + 1)) (degree : Fin (s + 1)) (i : Fin nX),
          Real.exp (preparedFiniteForwardCumulative exponent constants degree.val
            (candidateNestedForwardSeed exponent constants innerDepth outer.val Bstruct)) ≤ (N i : ℝ)

theorem exists_preparedScalarNestedSchedule_power_detection
    (s outerDepth innerDepth exponent Cslice Cdirect : ℕ) (constants : ℕ → ℕ)
    (hA : 3 ≤ exponent) (hSlice : Cslice + 1 ≤ exponent) (hcutoff : s ≤ innerDepth) :
    ∃ baseMin : ℕ, 1 ≤ baseMin ∧ ∀ basePower : ℕ, baseMin ≤ basePower →
      ∃ earlyExponent : ℕ, 2 ≤ earlyExponent ∧ ∀ latePower : ℕ,
        ∃ sizeExponent : ℕ, 2 ≤ sizeExponent ∧
          PreparedScalarNestedPowerDetection s outerDepth innerDepth exponent Cslice Cdirect
            constants basePower earlyExponent latePower sizeExponent := by
  obtain ⟨baseMin, hBaseMin, hstruct⟩ := exists_preparedScalarStructuralBasePower s
  refine ⟨baseMin, hBaseMin, ?_⟩
  intro basePower hBasePower
  have hBase : 1 ≤ basePower := hBaseMin.trans hBasePower
  have hA2 : 2 ≤ exponent := by omega
  let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth s
  let nStages := Fintype.card K
  let Pdetect := preparedFiniteForwardDetectorPolynomial s
  obtain ⟨inputPower, _, hinput⟩ := exists_preparedScalarNestedInput_power_budget
    outerDepth innerDepth s exponent Cdirect basePower constants hA2
  obtain ⟨earlyExponent, hEarly, hearly⟩ :=
    exists_preparedScalarFiniteSchedule_early_scale_power_budget s nStages inputPower Pdetect
  refine ⟨earlyExponent, hEarly, ?_⟩
  intro latePower
  obtain ⟨lateExponent, _, hlate⟩ :=
    exists_preparedScalarFiniteSchedule_power_budget s nStages (max inputPower latePower) Pdetect
  obtain ⟨sizeExponent, hSize, hrequired⟩ :=
    exists_preparedFiniteNestedSourceRequired_raised_power_budget exponent constants
      innerDepth outerDepth basePower lateExponent nStages hA2 hBase
  refine ⟨sizeExponent, hSize, ?_⟩
  intro nX p hp hX I₀ J₀ _ _ n₀ B₀ _ U₀ b₀ R₀ σ₀ S₀ hb₀ o₀ hR₀ hσ₀
    N poly₀ hmem₀ τ ξ₀ center₀ _ A₀ htrim hscale hSupper hsize
  let Bstruct : ℝ := (p + 2) ^ basePower
  let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
  let stage : K → ℕ := fun k => (preparedFiniteNestedForwardAllDegreeStage k).val
  let seed : K → ℝ := preparedFiniteNestedForwardAllDegreeSeed exponent constants Bstruct
  let sourceU := fun k : K => preparedFiniteForwardPairedSourcePrecision exponent Cdirect
    constants (stage k) (preparedFiniteNestedForwardAllDegreeIsDirect k) (seed k) Bstruct Bstruct
  let modelLog := fun k : K => preparedFiniteForwardWork exponent constants (stage k) (seed k)
  let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
  have hp0 : 0 ≤ p := by linarith
  have hB : 0 ≤ Bstruct := by dsimp [Bstruct]; positivity
  have hstructData := hstruct basePower hBasePower p hp
  have hinputData := hinput hp0
  have hcard : Fintype.card K ≤ nStages := le_rfl
  have hdegree (k : K) : degree k ≤ s :=
    preparedFiniteNestedForwardAllDegreeDegree_le (Nat.le_refl s) k
  have hu (k : K) : sourceU k ∈ Set.Icc 0 ((p + 2) ^ inputPower) := (hinputData.2 k).1
  have hm (k : K) : modelLog k ∈ Set.Icc 0 ((p + 2) ^ inputPower) := (hinputData.2 k).2
  have hEarlyData := hearly hp0 degree Bstruct sourceU modelLog hcard hdegree hX hinputData.1 hu hm
  have hbase : 1 ≤ p + 2 := by linarith
  have hInputLift : (p + 2) ^ inputPower ≤ (p + 2) ^ max inputPower latePower :=
    pow_le_pow_right₀ hbase (le_max_left inputPower latePower)
  have hLateLift : (p + 2) ^ latePower ≤ (p + 2) ^ max inputPower latePower :=
    pow_le_pow_right₀ hbase (le_max_right inputPower latePower)
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 ((p + 2) ^ inputPower)) :
      x ∈ Set.Icc 0 ((p + 2) ^ max inputPower latePower) := ⟨hx.1, hx.2.trans hInputLift⟩
  have hLateData := (hlate hp0 degree Bstruct ((p + 2) ^ latePower) sourceU modelLog
    hcard hdegree hX (lift hinputData.1) ⟨by positivity, hLateLift⟩
    (fun k => lift (hu k)) (fun k => lift (hm k))).1
  have hActual := A₀.nativeDetection_of_preparedScalarNestedSchedule
    outerDepth innerDepth exponent Cslice Cdirect constants Bstruct Bstruct Bstruct
    ((p + 2) ^ latePower) p hA hSlice hstructData.1 ⟨hB, le_rfl⟩ ⟨hB, le_rfl⟩
    hstructData.2.1 hstructData.2.2.1 hp hX hstructData.2.2.2 htrim
  refine ⟨_, hLateData.2.2.2.2.1.1, ?_, ?_⟩
  · apply hActual
    · exact (Real.exp_le_exp.mpr hEarlyData.2).trans hscale
    · exact hSupper
    · intro i
      apply (Real.exp_le_exp.mpr (hrequired hp K s hcutoff hcard _ ?_)).trans (hsize i)
      intro k
      exact (hLateData.2.2.2.2.2 k).2.2.2.2.2.2.2.2.required.2
  · intro outer degree i
    exact (Real.exp_le_exp.mpr ((cumulative_le_preparedFiniteNestedSourceRequired
      exponent constants innerDepth outerDepth s Bstruct 0 0 (fun _ : K => 0) outer degree).trans
      (hrequired hp K s hcutoff hcard (fun _ : K => 0) (fun _ => by positivity)))).trans (hsize i)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedCanonicalInitializedRelativeSourceConclusion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
variable {nX : ℕ}
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteNestedForwardCompleteFixedCenterSource_fullScalars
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

    (e Cprimitive Cdirect extra : ℕ) (hprimitive : 1 ≤ Cprimitive)
    (Bstruct Qstride stageLog endpoint chartLog : ℝ)
    (hendpoint : 0 ≤ endpoint) (hchartLog : chartLog + 1 ≤ Bstruct)
    (Qσ Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < max m cutoff) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hQσ : 0 ≤ Qσ) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin (max m cutoff) → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp chartLog)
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
    let stageCountConstant := AllocatedExternalCandidateSampler.degreeSourceCountConstants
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
    let native : K → ℝ := fun k =>
      (preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget
    let Econditional := preparedNestedFrontProjectionEnvelope A stageCountConstant innerDepth
      (fun k : K => k.1.val) (fun k : K => k.2.1.val) native
      Bstruct gainLog stageLog endpoint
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
          let _ : DecidableEq (Fin nX) := Classical.decEq _
          ((∀ k : K, (Acandidate center).NativeDetection (degree k) (sliceLog k)
            (Pdetect.eval₂ (Nat.castRingHom ℝ) (pDetect k))
            (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
              (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
          letI : Nonempty (Acandidate center).Site := (Acandidate center).site_nonempty
          (FiniteProbabilityWeights.uniformFinset (integerBox N) (Acandidate center).integerBox_nonempty).excessMass
            ((Acandidate center).law.siteLaw ((Acandidate center).physicalBox hξone hmargin))
            (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤
              6 * positiveProjectionAccuracy Econditional) ∧
          ∀ (outerFront outerInner : Fin (outerDepth + 1)) (d : ℕ),
            ∀ (hd : d ≤ cutoff), d ≤ innerDepth → ∀ (pInput : ℝ),
            pInput ∈ Set.Icc 0 (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) →
            pInput ≤ candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct →
            ∃ profile : (Acandidate center).DegreeSourceProfile d pInput e,
              profile.inner.x = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.inner.gainLog = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.front.u = preparedFiniteForwardModelPrecision A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) gainLog stageLog ∧
              profile.front.pModel = preparedFiniteForwardWork A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) ∧
              profile.front.nativeBudget = native (outerFront, 0, ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
              profile.inner.Cprimitive = Cprimitive ∧
              profile.inner.scheduleExponent = A ∧
              profile.inner.Csource = preparedFiniteNestedSourceNativeExponent (max m cutoff) cutoff Cdirect) := by
  intro stageCountConstant A Cslice forecastCap Qw Pdetect K degree Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate native Econditional τ α baseB0 Pwidth Bcert Pgood
    anchorRequired conditionalRequired detectorRequired Rreq hnum hNrequired hRankRequired
  have hCB (j) : C j ≤ Real.exp Bstruct :=
    (hCbound j).trans (Real.exp_le_exp.mpr (by linarith only [hchartLog]))
  obtain ⟨hR, σ, hσ, S, hpRadius, hRadiusBounds, hσone, hσQ, hσinv, hSmin, hSmax,
    hgap, hgeometry, hscalars, havailable, hmodels, hproductive, hmargin, Acandidate,
    hξone, hready⟩ := exists_preparedFiniteNestedForwardCanonicalFixedCenterSource
      prep outerDepth innerDepth cutoff U b stride N Vtail Q hb o bW ν μ μrows
      e Cprimitive Cdirect extra stageCountConstant Bstruct Qstride stageLog Econditional
      Qσ Pmin requestedCoarse gainLog gain Vlog Lmin Qgood hm hnX hCoord hB hstage
      hQstride.1 hQσ hPmin hLmin hg hVlog hQgood hQexp hgain hnChart hgChart
      hstride hstrideBound C hC hCB hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff cells hCells poly hp hmem Rrank hrank test htest hmean
      hnum hNrequired hRankRequired
  refine ⟨hR, σ, hσ, S, hpRadius, hRadiusBounds, hσone, hσQ, hσinv, hSmin, hSmax,
    hgap, hgeometry, hscalars, havailable, hmodels, hproductive, hmargin, Acandidate,
    hξone, ?_⟩
  apply preparedCenteredProductiveGoodCenterReady_mono
    (prep.pad (max m cutoff)) U b S bW hb o hR (fun _ => hσ) μ poly hmem stride
    _ (Acandidate 0).bases gainLog gain Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX)
    Acandidate.law N test _ _ hready
  intro center hactual
  refine ⟨hactual, ?_⟩
  intro outerFront outerInner d hd hdepth pInput hpFront hpInner
  let _ : DecidableEq (Fin nX) := Classical.decEq _
  obtain ⟨hNative, hexcess⟩ := hactual
  have hcumulative := (preparedFiniteNestedSourceRequired_size_rank A stageCountConstant
    innerDepth outerDepth cutoff Bstruct anchorRequired conditionalRequired detectorRequired
    N Rrank hNrequired hRankRequired).2.2.2 outerInner ⟨d, Nat.lt_succ_of_le hd⟩
  have hτ : τ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hg, (Nat.cast_nonneg nX : (0 : ℝ) ≤ (nX : ℝ))])
  obtain ⟨hG, htags, hvariables, _hq⟩ :=
    preparedFiniteNestedSource_counts prep nX M cutoff hCoord hnum
  have hdec : Classical.decEq (Fin nX) = (fun a b => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hdec] at hNative
  have hNativeEq : preparedFiniteNestedSourceNative (max m cutoff)
      (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
      (Fintype.card (LayerSamplerVariables
        (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
        (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff)))
        (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))))
      nX Pdetect A Cdirect stageCountConstant Bstruct pnum Qstride gainLog stageLog Plate = native := by
    funext k
    rfl
  dsimp only [Pdetect, stageCountConstant, pnum] at hNativeEq
  have hcard : Fintype.card (Fin nX) = nX := Fintype.card_fin nX
  obtain ⟨profile, hx, hgain, hu, hpmodel, hnative, hprim, hschedule, hsource⟩ :=
    AllocatedExternalCandidateSampler.exists_preparedFiniteNestedDegreeSourceProfile_of_exponent_fullScalars
    (prep.pad (max m cutoff)) (Acandidate center) outerDepth innerDepth cutoff A Cprimitive Cdirect M
    (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))
    Bstruct gainLog stageLog Qstride Plate Econditional endpoint Rrank extra outerFront outerInner
    (e := e) (p := pInput) (chartLog := chartLog) hd (Nat.le_max_right m cutoff) hdepth le_rfl
    hprimitive hB ⟨hg, hgChart⟩ hstage hQstride (prep.pad_coordinate_card_le hCoord) hnum
    hG htags hvariables hpFront hpInner hξone hmargin Vtail hVtail hprofile hendpoint
    (by rw [hcard, hNativeEq]; exact le_rfl)
    (by rw [hcard, hNativeEq]; exact hNative) hexcess hcumulative.1 hcumulative.2 hrank
    hτ (fun _ => hσone) hp C hC hchart hCbound hchartLog (fun _ => rfl)
  refine ⟨profile, hx, hgain, hu, hpmodel, ?_, hprim, hschedule, hsource⟩
  rw [hcard, hNativeEq] at hnative
  exact hnative

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
variable {nX : ℕ}
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection integerBox

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteNestedInitializedRelativeSource_fullScalars
    {m M Dold Erest s : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin Dold) m) (outerDepth innerDepth cutoff : ℕ)
    (oldPatch : PolynomialPatch (Fin nX) s (Dold + Erest)) (F : oldPatch.LowestLayerModel m)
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

    (e Cprimitive Cdirect extra : ℕ) (hprimitive : 1 ≤ Cprimitive)
    (Bstruct Qstride stageLog endpoint chartLog : ℝ)
    (hendpoint : 0 ≤ endpoint) (hchartLog : chartLog + 1 ≤ Bstruct)
    (Qσ Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < max m cutoff) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hQσ : 0 ≤ Qσ) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct)
    (hstride : ∀ i, 0 < stride i)
    (hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin (max m cutoff) → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp chartLog)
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
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) ((fun j => (prep.pad (max m cutoff) j).poly) j))
    (hmem : ∀ j ex, coefficients ((fun j => (prep.pad (max m cutoff) j).poly) j) ex ∈ U j)
    (Rrank : ℝ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) ((fun j => (prep.pad (max m cutoff) j).poly) j))
    (ip : Fin Dold → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin Dold → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin Dold → ℝ))
    (hprepare : ofCoordinates (Pi.basisFun ℝ (Fin Dold)) F.normalizedOrigin =
      prep.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    {δ pInit Pearly : ℝ} (hδ : 0 ≤ δ) (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    (hpInit : 2 ≤ pInit)
    (hDlog : (Dold : ℝ) ≤ Real.exp pInit)
    (hqlog : ((max m cutoff : ℕ) : ℝ) ≤ Real.exp pInit)
    (hLlog : (oldPatch.kernel.lip : ℝ) ≤ Real.exp pInit)
    (hNlog : ∀ j, (Fintype.card (prep.pad (max m cutoff) j).Coord : ℝ) ≤ Real.exp pInit)
    (hClog : ∀ j, C j ≤ Real.exp pInit)
    (hgainlog : Real.exp (-pInit) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * pInit + 130)))
    (hPearly : 6 * pInit + 35 ≤ Pearly)
    (hEarlyRadius : ∀ j,
      Real.exp Pearly * ((Fintype.card (PreparedSamplerContinuous (prep.pad (max m cutoff)) j) : ℝ) + 1) *
        allocatedCommonProductRadius (max m cutoff) Bstruct Bstruct ≤ 1 / 4)
    (hPhysicalSize : ∀ x, 4 ≤ Real.exp (-(gainLog + (nX : ℝ) + 8)) * (N x : ℝ))
    {n₀ stage d₀ : ℕ} {discount : ℝ} {childCutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount childCutoff childCost)
    {pchild a Λ : ℝ} (hpchild : pInit + 2 ≤ pchild)
    (ha : Real.exp (-pInit) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ pInit a Λ d₀)
    (hDim : (Fintype.card (LayerSamplerVariables
      (EnlargedPreparedCommonKernel (max m cutoff) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))
      (PreparedSamplerContinuous (prep.pad (max m cutoff))) (preparedSamplerTransverse (prep.pad (max m cutoff)))
      (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M)))) : ℝ) ≤ pchild)
    (H : ℕ) (hHLmin : H ≤ Lmin) (hHcut : Real.exp (childCutoff pchild) ≤ H)
    (hDpos : 0 < Dold) (hrest : ∀ i : Fin Erest, m < oldPatch.weight (i.natAdd Dold))
    (hOldComplexity : relativePatchComplexity oldPatch ≤ pchild)
    (hOldStage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hscore : gain ≤ relativePatchBoxScore N f a oldPatch)
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hchildCost : 0 ≤ childCost pchild) (initialCost : ℝ)
    (hCost : childCost pchild ≤ initialCost) (hHcost : (H : ℝ) ≤ Real.exp initialCost) :
    let stageCountConstant := AllocatedExternalCandidateSampler.degreeSourceCountConstants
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
    let native : K → ℝ := fun k =>
      (preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget
    let Econditional := preparedNestedFrontProjectionEnvelope A stageCountConstant innerDepth
      (fun k : K => k.1.val) (fun k : K => k.2.1.val) native
      Bstruct gainLog stageLog endpoint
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
          N (fun j => (prep.pad (max m cutoff) j).poly) hmem τ (Real.exp (-Plate)) stride cells)
        (hξone : Real.exp (-Plate) ≤ 1),
      PreparedCenteredProductiveGoodCenterEnhancedConclusion (m := (max m cutoff)) (nX := nX) (M := M)
        (prep.pad (max m cutoff)) U b S bW hb o hR (fun _ => hσ) μ (fun j => (prep.pad (max m cutoff) j).poly) hmem stride
        (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S N τ (Real.exp (-Plate))) (Acandidate 0).bases
        gainLog gain Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX) Acandidate.law N (relativePatchSourceTest N f a oldPatch)
        (fun center =>
          let _ : DecidableEq (Fin nX) := Classical.decEq _
          ((∀ k : K, (Acandidate center).NativeDetection (degree k) (sliceLog k)
            (Pdetect.eval₂ (Nat.castRingHom ℝ) (pDetect k))
            (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
              (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
          letI : Nonempty (Acandidate center).Site := (Acandidate center).site_nonempty
          (FiniteProbabilityWeights.uniformFinset (integerBox N) (Acandidate center).integerBox_nonempty).excessMass
            ((Acandidate center).law.siteLaw ((Acandidate center).physicalBox hξone hmargin))
            (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤
              6 * positiveProjectionAccuracy Econditional) ∧
          ∀ (outerFront outerInner : Fin (outerDepth + 1)) (d : ℕ),
            ∀ (hd : d ≤ cutoff), d ≤ innerDepth → ∀ (pInput : ℝ),
            pInput ∈ Set.Icc 0 (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) →
            pInput ≤ candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct →
            ∃ profile : (Acandidate center).DegreeSourceProfile d pInput e,
              profile.inner.x = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.inner.gainLog = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.front.u = preparedFiniteForwardModelPrecision A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) gainLog stageLog ∧
              profile.front.pModel = preparedFiniteForwardWork A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) ∧
              profile.front.nativeBudget = native (outerFront, 0, ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
              profile.inner.Cprimitive = Cprimitive ∧
              profile.inner.scheduleExponent = A ∧
              profile.inner.Csource = preparedFiniteNestedSourceNativeExponent (max m cutoff) cutoff Cdirect)
        (fun center centerLift productive =>
          AllocatedNormalizedCandidateConclusion (E := Q) (A := Acandidate center)
            s (fun k => H ≤ (Acandidate center).sides k) centerLift productive
            (childCost pchild) initialCost (d₀ + s * Erest) f
            ((1 - discount) ^ (stage + 1) * Λ)) := by
  intro stageCountConstant A Cslice forecastCap Qw Pdetect K degree Cdetect kModel sourceU modelLog sliceLog u p
    pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate native Econditional τ α baseB0 Pwidth Bcert Pgood
    anchorRequired conditionalRequired detectorRequired Rreq hnum hNrequired hRankRequired
  have ha01 : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le.trans ha, haΛ.trans hΛ⟩
  obtain ⟨htest, hmean⟩ := relativePatchSourceTest_fin_productive_data_of_box
    N f a oldPatch hf ha01 hscore
  obtain ⟨hR, σ, hσ, S, hpRadius, hRadiusBounds, hσone, hσQ, hσinv, hSmin, hSmax,
    hgap, hgeometry, hscalars, havailable, hmodels, hproductive, hmargin, Acandidate,
    hξone, hready⟩ := exists_preparedFiniteNestedForwardCompleteFixedCenterSource_fullScalars
      prep outerDepth innerDepth cutoff U b stride N Vtail Q hb o bW ν μ μrows
      e Cprimitive Cdirect extra hprimitive Bstruct Qstride stageLog endpoint chartLog
      hendpoint hchartLog Qσ Pmin requestedCoarse gainLog gain Vlog Lmin Qgood
      hm hnX hCoord hB hstage hQstride hQσ hPmin hLmin hg hVlog hQgood hQexp hgain
      hnChart hgChart hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff cells hCells
      (fun j => (prep.pad (max m cutoff) j).poly) hp hmem Rrank hrank
      (relativePatchSourceTest N f a oldPatch) htest hmean hnum hNrequired hRankRequired
  refine ⟨hR, σ, hσ, S, hpRadius, hRadiusBounds, hσone, hσQ, hσinv, hSmin, hSmax,
    hgap, hgeometry, hscalars, havailable, hmodels, hproductive, hmargin, Acandidate, hξone, ?_⟩
  have hearly : ∀ C' : Fin (max m cutoff) → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (PreparedSamplerContinuous (prep.pad (max m cutoff)) j) : ℝ) + 1) * R j ≤ 1 / 4 := by
    intro C' _hC' hC'bound j
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC'bound j) (by positivity)) (hR j).le).trans (hEarlyRadius j)
  have hτhalf : τ ≤ 1 / 2 := (relativePatchSourceTrim_bounds hg nX).2
  exact F.exists_normalizedProblem_of_preparedReady_relative_induction
    prep (Nat.le_max_left m cutoff) U b hb o S hR (fun _ => hσ) bW μ
    ip hip c₀ err hprepare hmem hp (fun _ => hσone) C hC hchart N hτhalf hξone
    hPhysicalSize stride cells Acandidate hδ ((Real.exp_pos _).trans_le hgain) hgain1
    herr (by linarith only [hpInit]) hDlog hqlog hLlog hNlog hClog hgainlog hδearly hPearly hearly
    ih hpInit hpchild ha haΛ hΛ habsolute hDim H (hHLmin.trans hSmin) hHcut
    hDpos hrest hOldComplexity hOldStage f hf hfree hdiscount hchildCost initialCost hCost hHcost
    gainLog Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX) _ hready

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection integerBox
  RankPreparationFamily.PreparedHeights.canonicalPaddedSamplerData

noncomputable def preparedCanonicalInitializedRelativeSourceConclusion
    {nX m s D Erest : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (oldPatch : PolynomialPatch (Fin nX) s (D + Erest)) (F : oldPatch.LowestLayerModel m)
    (outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {p pRelative Bstruct knob pPrep pLate precisionBudget : ℝ} {Rrank : ℕ}
    (hheight : prep.PreparedHeights pPrep Rrank) (hsize : prep.Sized D (m * D))
    (hms : m ≤ s) (_hs : 1 ≤ s) (_hnX : 0 < nX)
    (_hp : 2 ≤ p) (hpPrep : 0 ≤ pPrep) (hRank : 1 ≤ Rrank)
    (hPrepLate : pPrep ≤ pLate) (hRankLate : (Rrank : ℝ) ≤ Real.exp pLate)
    (hCapLate : (preparationCoordinateCap (max m s) D (s * D) : ℝ) ≤ pLate)
    (_hprimitive : 1 ≤ Cprimitive) (_hknob : 0 ≤ knob)
    (_hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (_hBrelative : 6 * pRelative + 35 ≤ Bstruct)
    (_hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (_hnXp : (nX : ℝ) ≤ p)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (N : Fin nX → ℕ)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
      (Rrank : ℝ) (prep j).space (prep j).poly)
    (_hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (_hSourceRank : Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (Rrank : ℝ))
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (_hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (_hprepare : ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      prep.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (_herr : ∀ x ∈ integerBox N, ∀ i,
      |eval (fun z => (x z : ℝ)) err i| ≤ Real.exp (-precisionBudget))
    {n₀ stage d₀ : ℕ} {discount : ℝ} {childCutoff childCost : ℝ → ℝ}
    (_ih : RelativePatchInductionRule s n₀ stage discount childCutoff childCost)
    {a Λ initialCost : ℝ}
    (_ha : Real.exp (-p) ≤ a) (_haΛ : a ≤ Λ) (_hΛ : Λ ≤ 1)
    (_habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (_hOldComplexity : relativePatchComplexity oldPatch ≤ p)
    (_hDpos : 0 < D) (_hrest : ∀ i : Fin Erest, m < oldPatch.weight (i.natAdd D))
    (_hOldStage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (_hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (_hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (_hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a oldPatch)
    (_hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (_hchildCost : 0 ≤ childCost (pRelative + 2))
    (_hCost : childCost (pRelative + 2) ≤ initialCost)
    (H Lmin Qgood : ℕ) (_hHLmin : H ≤ Lmin)
    (_hHcut : Real.exp (childCutoff (pRelative + 2)) ≤ (H : ℝ))
    (_hHcost : (H : ℝ) ≤ Real.exp initialCost)
    (_hLmin : (Lmin : ℝ) ≤ Real.exp knob)
    (_hQgood : 1 ≤ Qgood) (_hQexp : (Qgood : ℝ) ≤ Real.exp knob) : Prop :=
    let q := max m s
    let M := preparationCoordinateCap q D (s * D)
    let Jalloc := modularInitialBlockCount q (nX + q * M)
    let G := EnlargedPreparedCommonKernel q Jalloc
    let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
      (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
    let data := hheight.canonicalPaddedSamplerData prep Vars (Nat.le_max_left m s)
      hpPrep hRank hPrepLate hRankLate hsize (Nat.mul_le_mul_right D hms) hCapLate
    let U := fun j => (prep.pad q j).space
    letI : ∀ j, DecidableEq (prep.pad q j).Coord := fun _ => Classical.decEq _
    letI := data.measures.lattice
    letI := data.measures.coefficientCompact
    letI := data.measures.coefficientBorel
    letI := data.measures.rowCompact
    letI := data.measures.rowBorel
    letI := data.measures.siteBorel
    letI := data.measures.layerInvariant
    letI := data.measures.layerProbability
    letI := data.measures.coefficientInvariant
    letI := data.measures.coefficientProbability
    letI := data.measures.rowInvariant
    letI := data.measures.rowProbability
    let b := data.b
    let hb := data.span_eq
    let o := data.o
    let bW := data.bW
    let _ν := data.measures.layer
    let μ := data.measures.coefficient
    let _μrows := data.measures.row
    let cutoff := s
    let Q := PreparedSamplerContinuous (prep.pad q)
    let Qstride : ℝ := 0
    let stageLog : ℝ := 0
    let endpoint := knob
    let Qσ := knob
    let Pmin := knob
    let requestedCoarse := knob
    let gainLog := p
    let gain := Real.exp (-p)
    let Vlog := knob
    let pchild := pRelative + 2
    let chartLog := allocatedUniformChartLog (M : ℝ)
    let Vtail : Fin q → ℝ≥0 := fun _ => ⟨Real.exp chartLog, (Real.exp_pos _).le⟩
    let stride : Fin nX → ℕ := fun _ => 1
    let cells : Finset (ColumnResiduePattern (Option Vars) (Fin nX) stride) := {0}
    let hmem := prep.pad_coefficients_mem (q := q) (fun j => (hheight j).2.1)
    let stageCountConstant := AllocatedExternalCandidateSampler.degreeSourceCountConstants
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
    let native : K → ℝ := fun k =>
      (preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget
    let Econditional := preparedNestedFrontProjectionEnvelope A stageCountConstant innerDepth
      (fun k : K => k.1.val) (fun k : K => k.2.1.val) native
      Bstruct gainLog stageLog endpoint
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
    let _Rreq := preparedFiniteNestedSourceRequired A stageCountConstant innerDepth outerDepth cutoff Bstruct
      anchorRequired conditionalRequired detectorRequired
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
          N (fun j => (prep.pad (max m cutoff) j).poly) hmem τ (Real.exp (-Plate)) stride cells)
        (hξone : Real.exp (-Plate) ≤ 1),
      PreparedCenteredProductiveGoodCenterEnhancedConclusion (m := (max m cutoff)) (nX := nX) (M := M)
        (prep.pad (max m cutoff)) U b S bW hb o hR (fun _ => hσ) μ (fun j => (prep.pad (max m cutoff) j).poly) hmem stride
        (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S N τ (Real.exp (-Plate))) (Acandidate 0).bases
        gainLog gain Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX) Acandidate.law N (relativePatchSourceTest N f a oldPatch)
        (fun center =>
          let _ : DecidableEq (Fin nX) := Classical.decEq _
          ((∀ k : K, (Acandidate center).NativeDetection (degree k) (sliceLog k)
            (Pdetect.eval₂ (Nat.castRingHom ℝ) (pDetect k))
            (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
              (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
          letI : Nonempty (Acandidate center).Site := (Acandidate center).site_nonempty
          (FiniteProbabilityWeights.uniformFinset (integerBox N) (Acandidate center).integerBox_nonempty).excessMass
            ((Acandidate center).law.siteLaw ((Acandidate center).physicalBox hξone hmargin))
            (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤
              6 * positiveProjectionAccuracy Econditional) ∧
          ∀ (outerFront outerInner : Fin (outerDepth + 1)) (d : ℕ),
            ∀ (hd : d ≤ cutoff), d ≤ innerDepth → ∀ (pInput : ℝ),
            pInput ∈ Set.Icc 0 (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) →
            pInput ≤ candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct →
            ∃ profile : (Acandidate center).DegreeSourceProfile d pInput e,
              profile.inner.x = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.inner.gainLog = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.front.u = preparedFiniteForwardModelPrecision A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) gainLog stageLog ∧
              profile.front.pModel = preparedFiniteForwardWork A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) ∧
              profile.front.nativeBudget = native (outerFront, 0, ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
              profile.inner.Cprimitive = Cprimitive ∧
              profile.inner.scheduleExponent = A ∧
              profile.inner.Csource = preparedFiniteNestedSourceNativeExponent (max m cutoff) cutoff Cdirect)
        (fun center centerLift productive =>
          AllocatedNormalizedCandidateConclusion (E := Q) (A := Acandidate center)
            s (fun k => H ≤ (Acandidate center).sides k) centerLift productive
            (childCost pchild) initialCost (d₀ + s * Erest) f
            ((1 - discount) ^ (stage + 1) * Λ))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedRelativePositiveNativeRuleCanonical
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

noncomputable def preparedRelativeEndpointCapExponent (s : ℕ) : ℕ :=
  2 + (∑ m : Fin (s + 1), preparedConcreteSlicedForecastPrimitiveCapExponent
    m.val 1 1 (preparedCommonRadiusPrimitiveExponent s)) +
      preparedCommonRadiusDensityCapNestedExponent s

theorem preparedRelativeEndpointCapExponent_two_le (s : ℕ) :
    2 ≤ preparedRelativeEndpointCapExponent s := by
  unfold preparedRelativeEndpointCapExponent
  omega

theorem preparedRelativeEndpointCapExponent_primitive_le {s m : ℕ} (hm : m ≤ s) :
    preparedConcreteSlicedForecastPrimitiveCapExponent
      m 1 1 (preparedCommonRadiusPrimitiveExponent s) ≤
        preparedRelativeEndpointCapExponent s := by
  classical
  let j : Fin (s + 1) := ⟨m, by omega⟩
  have hsum : preparedConcreteSlicedForecastPrimitiveCapExponent
      m 1 1 (preparedCommonRadiusPrimitiveExponent s) ≤
      ∑ i : Fin (s + 1), preparedConcreteSlicedForecastPrimitiveCapExponent
        i.val 1 1 (preparedCommonRadiusPrimitiveExponent s) :=
    by
      have h := Finset.single_le_sum
        (f := fun i : Fin (s + 1) => preparedConcreteSlicedForecastPrimitiveCapExponent
          i.val 1 1 (preparedCommonRadiusPrimitiveExponent s))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact h
  unfold preparedRelativeEndpointCapExponent
  omega

theorem preparedRelativeEndpointCapExponent_density_le (s : ℕ) :
    preparedCommonRadiusDensityCapNestedExponent s ≤
      preparedRelativeEndpointCapExponent s := by
  unfold preparedRelativeEndpointCapExponent
  omega

theorem preparedRelativeEndpointForecastCap_le_work
    (s m A : ℕ) (hm : m ≤ s)
    (hA : preparedRelativeEndpointCapExponent s ≤ A)
    (constants : ℕ → ℕ) (innerDepth outer inner M nX Jalloc : ℕ)
    {p gainLog Pchart childLog : ℝ} (hp : 0 ≤ p)
    (hgain : gainLog ∈ Set.Icc 0 p) (hchart : Pchart ∈ Set.Icc 0 p)
    (hchild : childLog ∈ Set.Icc 0 p) :
    let x := candidateNestedForwardSeed A constants innerDepth outer p
    let b := preparedFiniteForwardParameter A constants inner x
    allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ b →
    ((nX + m * M : ℕ) : ℝ) ≤ b →
    preparedConcreteSlicedForecastCapLog m M nX Jalloc
      p (b + 1) (allocatedCommonProductRadiusLog m p p) gainLog 0 Pchart childLog ≤
      preparedFiniteForwardWork A constants inner x := by
  intro x b hDbase hDmod
  have hAtwo := (preparedRelativeEndpointCapExponent_two_le s).trans hA
  have hx : 0 ≤ x := candidateNestedForwardSeed_nonneg A constants innerDepth outer hp
  have hpb : p ≤ b :=
    (le_candidateNestedForwardSeed A constants innerDepth outer hAtwo hp).trans
      (le_preparedFiniteForwardParameter A constants inner hx)
  have hb : 0 ≤ b := hp.trans hpb
  let C := preparedCommonRadiusPrimitiveExponent s
  have hC : 2 ≤ C := preparedCommonRadiusPrimitiveExponent_two_le s
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hbase : 1 ≤ b + C := by linarith only [hb, hCreal]
  have hpower : b + C ≤ (b + C) ^ C := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (show 1 ≤ C by omega)
  have hpbound : p ≤ (b + C) ^ C := (by linarith only [hpb, hCreal] : p ≤ b + C).trans hpower
  have lift {a : ℝ} (ha : a ∈ Set.Icc 0 p) : a ∈ Set.Icc 0 ((b + C) ^ C) :=
    ⟨ha.1, ha.2.trans hpbound⟩
  have hrad := preparedCommonRadiusPrimitive_bound s m hm hp
  have hrad' : allocatedCommonProductRadiusLog m p p ∈ Set.Icc 0 ((b + C) ^ C) :=
    ⟨hrad.1, hrad.2.trans (pow_le_pow_left₀ (by positivity)
      (add_le_add hpb le_rfl) C)⟩
  have hchild' : childLog ∈ Set.Icc 0 ((b + (1 : ℕ)) ^ (1 : ℕ)) := by
    simp only [Nat.cast_one, pow_one]
    exact ⟨hchild.1, by linarith only [hchild.2, hpb]⟩
  have hcap := preparedConcreteSlicedForecastPrimitiveCapLog_le_work m 1 1 C A
    constants inner M nX Jalloc hAtwo
    ((preparedRelativeEndpointCapExponent_primitive_le hm).trans hA) hx
    hDbase hDmod (lift ⟨hp, le_rfl⟩) hrad' (lift hgain)
    (lift ⟨le_rfl, hp⟩) (lift hchart) hchild'
  simpa only [Nat.cast_one, pow_one] using hcap

theorem preparedRelativeEndpointMarginalCap_le_exp_work
    (s A : ℕ) (hA : preparedRelativeEndpointCapExponent s ≤ A)
    {X J : Type} {m : ℕ} (prep : RankPreparationFamily X J m)
    (hm : m ≤ s) (M Jalloc : ℕ)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M)
    {p : ℝ} (hp : 0 ≤ p)
    (hnum : (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ p)
    (V : Fin m → ℝ≥0) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp p)
    (constants : ℕ → ℕ) (innerDepth outer inner : ℕ) :
    max 1 (4 * ∏ j, earlyConstantDensityCap
      (Fintype.card (PreparedSamplerContinuous prep j))
      (preparedSamplerTransverse prep j) (allocatedCommonProductRadius m p p) (V j)) ≤
      Real.exp (preparedFiniteForwardWork A constants inner
        (candidateNestedForwardSeed A constants innerDepth outer p)) := by
  apply max_le
  · exact Real.one_le_exp (preparedFiniteForwardWork_nonneg A constants inner
      (candidateNestedForwardSeed_nonneg A constants innerDepth outer hp))
  · exact prepared_commonRadius_densityCap_nested_bound s A
      ((preparedRelativeEndpointCapExponent_density_le s).trans hA)
      prep hm M Jalloc hM p hp hnum V hV hprofile constants innerDepth outer inner

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module
open scoped BigOperators TensorProduct

noncomputable def candidateSourceRecursiveNextSeedExponent (s Cprimitive : ℕ) : ℕ :=
  (exists_allocatedCandidateNestedTerminal_uniformLayers_polynomial_budget
    (s + 1) Cprimitive (candidateSourceBackendPolynomial s)).choose

theorem candidateSourceRecursiveNextSeedExponent_ge_two (s Cprimitive : ℕ) :
    2 ≤ candidateSourceRecursiveNextSeedExponent s Cprimitive :=
  (exists_allocatedCandidateNestedTerminal_uniformLayers_polynomial_budget
    (s + 1) Cprimitive (candidateSourceBackendPolynomial s)).choose_spec.1

theorem candidateSourceBackendPolynomial_le_next_seed
    (s Cprimitive m exponent innerDepth outer : ℕ) {x : ℝ}
    (hExponent : candidateSourceRecursiveNextSeedExponent s Cprimitive ≤ exponent)
    (hdepth : s + 2 ≤ innerDepth) (hx : 0 ≤ x)
    (hm : (m : ℝ) ≤ candidateNestedForwardSeed exponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth outer x) :
    (candidateSourceBackendPolynomial s).eval₂ (Nat.castRingHom ℝ)
      (nativePhysicalTerminalFullBudget (s + 1) m Cprimitive exponent
        (candidateNestedForwardSeed exponent
          AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth outer x)) ≤
      candidateNestedForwardSeed exponent
        AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (outer + 1) x := by
  exact (exists_allocatedCandidateNestedTerminal_uniformLayers_polynomial_budget
    (s + 1) Cprimitive (candidateSourceBackendPolynomial s)).choose_spec.2
      m exponent AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth outer
      hExponent hdepth hx hm

noncomputable def candidateSourceRecursiveUniformExponent (cutoff Cprimitive : ℕ) : ℕ :=
  2 + ∑ s ∈ Finset.range cutoff, candidateSourceRecursiveNextSeedExponent s Cprimitive

theorem candidateSourceRecursiveUniformExponent_ge_two (cutoff Cprimitive : ℕ) :
    2 ≤ candidateSourceRecursiveUniformExponent cutoff Cprimitive := by
  unfold candidateSourceRecursiveUniformExponent
  omega

theorem candidateSourceRecursiveNextSeedExponent_le_uniform (Cprimitive : ℕ)
    {s cutoff : ℕ} (hs : s < cutoff) :
    candidateSourceRecursiveNextSeedExponent s Cprimitive ≤
      candidateSourceRecursiveUniformExponent cutoff Cprimitive := by
  have hsingle : candidateSourceRecursiveNextSeedExponent s Cprimitive ≤
      ∑ r ∈ Finset.range cutoff, candidateSourceRecursiveNextSeedExponent r Cprimitive :=
    Finset.single_le_sum
      (fun r _ => Nat.zero_le (candidateSourceRecursiveNextSeedExponent r Cprimitive))
      (Finset.mem_range.mpr hs)
  unfold candidateSourceRecursiveUniformExponent
  omega

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler.InnerSourceProfile
variable {s : ℕ} (source : A.InnerSourceProfile (s + 1))

theorem recursiveParameter_le_next_seed (Cprimitive exponent innerDepth outer : ℕ)
    {x : ℝ}
    (hExponent : candidateSourceRecursiveNextSeedExponent s Cprimitive ≤ exponent)
    (hdepth : s + 2 ≤ innerDepth) (hx : 0 ≤ x)
    (hprimitive : source.Cprimitive = Cprimitive)
    (hschedule : source.scheduleExponent = exponent)
    (hseed : source.x = candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth outer x) :
    source.recursiveParameter ≤ candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth (outer + 1) x := by
  have hlayers : (m : ℝ) ≤ candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth outer x := by
    rw [← hseed]
    exact source.layers_input
  apply source.recursiveParameter_polynomial.trans
  simpa only [physicalBudget, hprimitive, hschedule, hseed] using
    candidateSourceBackendPolynomial_le_next_seed s Cprimitive m exponent innerDepth outer
      hExponent hdepth hx hlayers

theorem recursiveParameter_le_next_degree_seed (Cprimitive exponent innerDepth j : ℕ)
    {x : ℝ}
    (hExponent : candidateSourceRecursiveNextSeedExponent s Cprimitive ≤ exponent)
    (hdepth : s + 2 ≤ innerDepth) (hx : 0 ≤ x)
    (hprimitive : source.Cprimitive = Cprimitive)
    (hschedule : source.scheduleExponent = exponent)
    (hseed : source.x = candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth (2 * j + 1) x) :
    source.recursiveParameter ≤ candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth (2 * (j + 1)) x := by
  simpa only [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using
    source.recursiveParameter_le_next_seed Cprimitive exponent innerDepth (2 * j + 1)
      hExponent hdepth hx hprimitive hschedule hseed

theorem recursiveParameter_le_next_degree_seed_of_uniform
    (Cprimitive exponent innerDepth cutoff j : ℕ) {x : ℝ}
    (hs : s < cutoff)
    (hExponent : candidateSourceRecursiveUniformExponent cutoff Cprimitive ≤ exponent)
    (hdepth : cutoff + 1 ≤ innerDepth) (hx : 0 ≤ x)
    (hprimitive : source.Cprimitive = Cprimitive)
    (hschedule : source.scheduleExponent = exponent)
    (hseed : source.x = candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth (2 * j + 1) x) :
    source.recursiveParameter ≤ candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth (2 * (j + 1)) x :=
  source.recursiveParameter_le_next_degree_seed Cprimitive exponent innerDepth j
    ((candidateSourceRecursiveNextSeedExponent_le_uniform Cprimitive hs).trans hExponent)
    (by omega) hx hprimitive hschedule hseed

end AllocatedExternalCandidateSampler.InnerSourceProfile
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

noncomputable def preparedFiniteNestedFrontFitExponent
    (resourceLayers : ℕ) (Pdetect : Polynomial ℕ) (Cstep : ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteNestedFrontFamily_polynomial_next_seed
    resourceLayers Pdetect ((Polynomial.X + 2) ^ Cstep))

theorem preparedFiniteNestedFrontFitExponent_ge_two
    (resourceLayers : ℕ) (Pdetect : Polynomial ℕ) (Cstep : ℕ) :
    2 ≤ preparedFiniteNestedFrontFitExponent resourceLayers Pdetect Cstep :=
  (Classical.choose_spec (exists_preparedFiniteNestedFrontFamily_polynomial_next_seed
    resourceLayers Pdetect ((Polynomial.X + 2) ^ Cstep))).1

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

namespace AllocatedExternalCandidateSampler.FrontSourceProfile

variable {degree e : ℕ} {p : ℝ} (source : A.FrontSourceProfile degree p e)

theorem familyParameter_pow_le_next_seed
    (resourceLayers : ℕ) (Pdetect : Polynomial ℕ) (Cstep exponent Cdirect : ℕ)
    (constants : ℕ → ℕ) (outerDepth innerDepth cutoff : ℕ)
    (outer : Fin (outerDepth + 1)) (Bstruct pnum Qstride gainLog stageLog Plate : ℝ)
    (hExponent : preparedFiniteNestedFrontFitExponent resourceLayers Pdetect Cstep ≤ exponent)
    (hdepth : 1 ≤ innerDepth) (hB : 0 ≤ Bstruct)
    (hdegree : degree ≤ cutoff) (hresource : degree ≤ resourceLayers)
    (hnum : pnum ∈ Set.Icc 0 Bstruct) (hstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hg : gainLog ∈ Set.Icc 0 Bstruct) (hs : stageLog ∈ Set.Icc 0 Bstruct)
    (hm : (m : ℝ) ≤ Bstruct)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Bstruct)
    (hX : (Fintype.card X : ℝ) ≤ Bstruct) (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (hp : p ∈ Set.Icc 0
      (candidateNestedForwardSeed exponent constants innerDepth outer.val Bstruct))
    (hu : source.u = preparedFiniteForwardModelPrecision exponent constants 0
      (candidateNestedForwardSeed exponent constants innerDepth outer.val Bstruct) gainLog stageLog)
    (hmodel : source.pModel = preparedFiniteForwardWork exponent constants 0
      (candidateNestedForwardSeed exponent constants innerDepth outer.val Bstruct))
    (hnative : source.nativeBudget = preparedFiniteNestedSourceNative resourceLayers G
      (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X) Pdetect
      exponent Cdirect constants Bstruct pnum Qstride gainLog stageLog Plate
      (outer, (0 : Fin (innerDepth + 1)), ⟨degree, Nat.lt_succ_of_le hdegree⟩, false)) :
    (source.familyParameter + 2) ^ Cstep ≤
      candidateNestedForwardSeed exponent constants innerDepth (outer.val + 1) Bstruct := by
  have hbound := (Classical.choose_spec
    (exists_preparedFiniteNestedFrontFamily_polynomial_next_seed resourceLayers Pdetect
      ((Polynomial.X + 2) ^ Cstep))).2
    exponent Cdirect constants outerDepth innerDepth cutoff m
    (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X) G
    outer ⟨degree, Nat.lt_succ_of_le hdegree⟩ Bstruct pnum Qstride gainLog stageLog Plate p
    hExponent hdepth hB hresource hnum hstride hg hs hm hvars hX hG hp
  dsimp only [familyParameter, familyCap]
  rw [hu, hmodel, hnative]
  simpa only [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat] using hbound

end AllocatedExternalCandidateSampler.FrontSourceProfile
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open AllocatedExternalCandidateSampler
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

theorem exists_degreeGlobalizationAt_of_nested_source_data
    (total resourceLayers Cprimitive : ℕ) (Pdetect : Polynomial ℕ) :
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
    (weight : (X → ℤ) → ℂ) (initial exponent outerDepth innerDepth cutoff Cdirect : ℕ)
    (x pnum Qstride gainLog stageLog Plate : ℝ)
    (hExponent : C ≤ exponent) (houter : 2 * total ≤ outerDepth)
    (hdepth : total + 1 ≤ innerDepth) (hcutoff : total ≤ cutoff)
    (hresource : total ≤ resourceLayers)
    (hx : 0 ≤ x) (hnum : pnum ∈ Set.Icc 0 x) (hstride : Qstride ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hX : (Fintype.card X : ℝ) ≤ x) (hG : (Fintype.card G : ℝ) ≤ x)
    (source : ∀ j : Fin total,
      A.DegreeSourceProfile (total - (j.val + 1) + 1)
        (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth (2 * j.val) x)
        (candidateNestedDegreeNetBound total initial)),
    (∀ j, (source j).inner.x = candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth (2 * j.val + 1) x) →
    (∀ j, (source j).inner.gainLog = candidateNestedForwardSeed exponent
      degreeSourceCountConstants innerDepth (2 * j.val + 1) x) →
    (∀ j, (source j).front.u = preparedFiniteForwardModelPrecision exponent degreeSourceCountConstants
      0 (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth (2 * j.val) x)
      gainLog stageLog) →
    (∀ j, (source j).front.pModel = preparedFiniteForwardWork exponent degreeSourceCountConstants
      0 (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth (2 * j.val) x)) →
    (∀ j, (source j).front.nativeBudget = preparedFiniteNestedSourceNative resourceLayers G
      (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X) Pdetect
      exponent Cdirect degreeSourceCountConstants x pnum Qstride gainLog stageLog Plate
      ((⟨2 * j.val, by omega⟩ : Fin (outerDepth + 1)), (0 : Fin (innerDepth + 1)),
        (⟨total - (j.val + 1) + 1, by omega⟩ : Fin (cutoff + 1)), false)) →
    (∀ j, (source j).inner.Cprimitive = Cprimitive) →
    (∀ j, (source j).inner.scheduleExponent = exponent) →
    Real.exp (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth (2 * total) x) ≤
      (S.value : ℝ) →
    A.DegreeGlobalizationAt (E := E) weight total initial x
      (candidateDegreeReturnBudget total
        (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth (2 * total) x)) := by
  obtain ⟨Cstep, hCstep, hglobal⟩ := exists_degreeGlobalizationAt_of_nested_source_profiles total
  let Cfront := preparedFiniteNestedFrontFitExponent resourceLayers Pdetect Cstep
  let Crec := candidateSourceRecursiveUniformExponent total Cprimitive
  let C := 2 + Cfront + Crec
  have hC : 2 ≤ C := by dsimp only [C]; omega
  refine ⟨C, hC, ?_⟩
  intro m G X _ _ _ I E J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells
    center _ A weight initial exponent outerDepth innerDepth cutoff Cdirect
    x pnum Qstride gainLog stageLog Plate hExponent houter hdepth hcutoff hresource
    hx hnum hstride hg hs hlayers hvariables hX hG source hinner hgain hu hmodel hnative
    hprimitive hschedule hscale
  have hA : 2 ≤ exponent := hC.trans hExponent
  have hfrontExp : Cfront ≤ exponent := by dsimp only [C] at hExponent; omega
  have hrecExp : Crec ≤ exponent := by dsimp only [C] at hExponent; omega
  let reduced := fun j : Fin total => (source j).mono_netExponent
    (candidateNestedForwardSeed_nonneg exponent degreeSourceCountConstants innerDepth (2 * j.val) hx)
    (candidateNestedDegreeNetExponent_le_bound total initial (Nat.le_of_lt j.isLt))
  apply hglobal (E := E) A weight initial exponent innerDepth x reduced hA hx hvariables
  · exact hinner
  · intro j
    have hd : total - (j.val + 1) + 1 ≤ total := by omega
    have hfit := (source j).front.familyParameter_pow_le_next_seed
      resourceLayers Pdetect Cstep exponent Cdirect degreeSourceCountConstants
      outerDepth innerDepth cutoff ⟨2 * j.val, by omega⟩
      x pnum Qstride gainLog stageLog Plate hfrontExp (by omega) hx
      (hd.trans hcutoff) (hd.trans hresource) hnum hstride hg hs hlayers hvariables hX hG
      ⟨candidateNestedForwardSeed_nonneg exponent degreeSourceCountConstants innerDepth (2 * j.val) hx,
        le_rfl⟩ (hu j) (hmodel j) (hnative j)
    change ((source j).front.familyParameter + 2) ^ Cstep ≤ (source j).inner.x
    rw [hinner j]
    exact hfit
  · intro j
    change (source j).inner.x ≤ (source j).inner.gainLog
    rw [hinner j, hgain j]
  · exact hscale
  · intro j
    exact (source j).inner.recursiveParameter_le_next_degree_seed_of_uniform
      Cprimitive exponent innerDepth total j.val (by omega) hrecExp hdepth hx
      (hprimitive j) (hschedule j) (hinner j)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open AllocatedExternalCandidateSampler
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

theorem exists_degreeGlobalizationAt_of_complete_nested_source_data
    (total resourceLayers Cprimitive : ℕ) (Pdetect : Polynomial ℕ) :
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
    (weight : (X → ℤ) → ℂ) (initial exponent outerDepth innerDepth cutoff Cdirect Csource : ℕ)
    (x pnum Qstride gainLog stageLog Plate : ℝ)
    (_hExponent : C ≤ exponent) (_houter : 2 * total + 1 ≤ outerDepth)
    (_hdepth : total + 1 ≤ innerDepth) (_hcutoff : total ≤ cutoff)
    (_hresource : total ≤ resourceLayers)
    (_hx : 0 ≤ x) (_hnum : pnum ∈ Set.Icc 0 x) (_hstride : Qstride ∈ Set.Icc 0 x)
    (_hg : gainLog ∈ Set.Icc 0 x) (_hs : stageLog ∈ Set.Icc 0 x)
    (_hlayers : (m : ℝ) ≤ x)
    (_hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (_hX : (Fintype.card X : ℝ) ≤ x) (_hG : (Fintype.card G : ℝ) ≤ x),
    (∀ (outerFront outerInner : Fin (outerDepth + 1)) (d : ℕ),
      ∀ (hd : d ≤ cutoff), d ≤ innerDepth → ∀ pInput : ℝ,
      pInput ∈ Set.Icc 0
        (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth outerFront.val x) →
      pInput ≤ candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth outerInner.val x →
      ∃ profile : A.DegreeSourceProfile d pInput (candidateNestedDegreeNetBound total initial),
        profile.inner.x = candidateNestedForwardSeed exponent degreeSourceCountConstants
          innerDepth outerInner.val x ∧
        profile.inner.gainLog = candidateNestedForwardSeed exponent degreeSourceCountConstants
          innerDepth outerInner.val x ∧
        profile.front.u = preparedFiniteForwardModelPrecision exponent degreeSourceCountConstants 0
          (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth outerFront.val x)
          gainLog stageLog ∧
        profile.front.pModel = preparedFiniteForwardWork exponent degreeSourceCountConstants 0
          (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth outerFront.val x) ∧
        profile.front.nativeBudget = preparedFiniteNestedSourceNative resourceLayers G
          (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X) Pdetect exponent Cdirect
          degreeSourceCountConstants x pnum Qstride gainLog stageLog Plate
          (outerFront, (0 : Fin (innerDepth + 1)), ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
        profile.inner.Cprimitive = Cprimitive ∧
        profile.inner.scheduleExponent = exponent ∧ profile.inner.Csource = Csource) →
    Real.exp (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth outerDepth x) ≤
      (S.value : ℝ) →
    A.DegreeGlobalizationAt (E := E) weight total initial x
      (preparedFiniteForwardParameter exponent degreeSourceCountConstants innerDepth
        (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth outerDepth x) + 1) := by
  classical
  obtain ⟨Cdata, hCdata, hglobal⟩ :=
    exists_degreeGlobalizationAt_of_nested_source_data total resourceLayers Cprimitive Pdetect
  let C := 2 + Cdata + preparedNestedEndpointReturnExponent total
  have hC : 2 ≤ C := by dsimp only [C]; omega
  refine ⟨C, hC, ?_⟩
  intro m G X _ _ _ I E J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells
    center _ A weight initial exponent outerDepth innerDepth cutoff Cdirect Csource
    x pnum Qstride gainLog stageLog Plate hExponent houter hdepth hcutoff hresource
    hx hnum hstride hg hs hlayers hvariables hX hG hprofiles hscale
  have hA : 2 ≤ exponent := hC.trans hExponent
  have hdata : Cdata ≤ exponent := by dsimp only [C] at hExponent; omega
  have hreturn : preparedNestedEndpointReturnExponent total ≤ exponent := by
    dsimp only [C] at hExponent
    omega
  let front : Fin total → Fin (outerDepth + 1) := fun j => ⟨2 * j.val, by omega⟩
  let inner : Fin total → Fin (outerDepth + 1) := fun j => ⟨2 * j.val + 1, by omega⟩
  have hchosen := fun j : Fin total => hprofiles (front j) (inner j)
    (total - (j.val + 1) + 1) (by omega) (by omega)
    (candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth (2 * j.val) x)
    ⟨candidateNestedForwardSeed_nonneg exponent degreeSourceCountConstants innerDepth (2 * j.val) hx,
      le_rfl⟩
    (candidateNestedForwardSeed_monotone exponent degreeSourceCountConstants innerDepth hA hx
      (show 2 * j.val ≤ 2 * j.val + 1 by omega))
  choose source hproperties using hchosen
  have hterminalScale : Real.exp (candidateNestedForwardSeed exponent degreeSourceCountConstants
      innerDepth (2 * total) x) ≤ (S.value : ℝ) :=
    (Real.exp_le_exp.mpr (candidateNestedForwardSeed_monotone exponent degreeSourceCountConstants
      innerDepth hA hx (by omega : 2 * total ≤ outerDepth))).trans hscale
  have rule := hglobal (E := E) A weight initial exponent outerDepth innerDepth cutoff Cdirect
    x pnum Qstride gainLog stageLog Plate hdata (by omega) hdepth hcutoff hresource
    hx hnum hstride hg hs hlayers hvariables hX hG source
    (fun j => (hproperties j).1) (fun j => (hproperties j).2.1)
    (fun j => (hproperties j).2.2.1) (fun j => (hproperties j).2.2.2.1)
    (fun j => (hproperties j).2.2.2.2.1) (fun j => (hproperties j).2.2.2.2.2.1)
    (fun j => (hproperties j).2.2.2.2.2.2.1) hterminalScale
  have hout := candidateDegreeReturnBudget_le_endpointParameter total exponent degreeSourceCountConstants
    innerDepth outerDepth innerDepth hreturn (by omega) houter hx
  exact DegreeGlobalizationAt.mono_output A rule (by linarith only [hout])

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedRelativeNativeSourceExponent (s : ℕ) : ℕ :=
  (exists_degreeGlobalizationAt_of_complete_nested_source_data s s
    (preparedCommonRadiusPrimitiveExponent s) (preparedFiniteForwardDetectorPolynomial s)).choose

noncomputable def preparedRelativePositiveExtra (s : ℕ) : ℕ :=
  4 + preparedRelativeNativeSourceExponent s + preparedRelativeEndpointCapExponent s +
    preparedNestedEndpointDimensionExponent s

noncomputable def preparedRelativePositiveSourceExponent (s : ℕ) : ℕ :=
  preparedFiniteNestedSourceExponent s s (candidateNestedDegreeNetBound s 0)
    (preparedCommonRadiusPrimitiveExponent s) 2 (preparedRelativePositiveExtra s)

theorem preparedRelativePositiveSourceExponent_bounds (s : ℕ) :
    2 ≤ preparedRelativePositiveSourceExponent s ∧
    preparedRelativeNativeSourceExponent s ≤ preparedRelativePositiveSourceExponent s ∧
    preparedRelativeEndpointCapExponent s ≤ preparedRelativePositiveSourceExponent s ∧
    preparedNestedEndpointDimensionExponent s ≤ preparedRelativePositiveSourceExponent s ∧
    preparedFiniteNestedSourceSliceExponent s s (preparedCommonRadiusPrimitiveExponent s) + 1 ≤
      preparedRelativePositiveSourceExponent s := by
  obtain ⟨hA, hExtra, _, _, hSlice, _⟩ :=
    preparedFiniteNestedSourceExponent_bounds s s (candidateNestedDegreeNetBound s 0)
      (preparedCommonRadiusPrimitiveExponent s) 2 (preparedRelativePositiveExtra s)
      (preparedRelativePositiveSourceExponent s) le_rfl
  unfold preparedRelativePositiveExtra at hExtra
  exact ⟨hA, by omega, by omega, by omega, hSlice⟩

noncomputable def preparedRelativePositiveEarlyExponent (s : ℕ) : ℕ :=
  (exists_preparedFiniteNestedCanonicalEarlyPrimitive_budget s (2 * s + 2) (s + 1) s
    (candidateNestedDegreeNetBound s 0) (preparedCommonRadiusPrimitiveExponent s) 2
    (preparedRelativePositiveExtra s) AllocatedExternalCandidateSampler.degreeSourceCountConstants).choose

theorem preparedRelativePositiveEarlyExponent_two_le (s : ℕ) :
    2 ≤ preparedRelativePositiveEarlyExponent s :=
  (exists_preparedFiniteNestedCanonicalEarlyPrimitive_budget s (2 * s + 2) (s + 1) s
    (candidateNestedDegreeNetBound s 0) (preparedCommonRadiusPrimitiveExponent s) 2
    (preparedRelativePositiveExtra s) AllocatedExternalCandidateSampler.degreeSourceCountConstants).choose_spec.1

noncomputable def preparedRelativePositiveInputExponent (s : ℕ) : ℕ :=
  (exists_preparedRelativeEndpointInputScale_power_budget s
    (preparedRelativePositiveEarlyExponent s)).choose

theorem preparedRelativePositiveInputExponent_spec (s : ℕ) :
    2 ≤ preparedRelativePositiveInputExponent s ∧ ∀ {B : ℝ}, 0 ≤ B →
      preparedRelativeEndpointUniformKnob s
        (preparedRelativeEndpointInputScale s (preparedRelativePositiveEarlyExponent s) B) ≤
          (B + 2) ^ preparedRelativePositiveInputExponent s :=
  (exists_preparedRelativeEndpointInputScale_power_budget s
    (preparedRelativePositiveEarlyExponent s)).choose_spec

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open AllocatedExternalCandidateSampler
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

variable {m : ℕ} {G X : Type} [Fintype G] [Nonempty G] [Fintype X]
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

theorem degreeGlobalizationAt_of_preparedRelativePositiveSource
    (s : ℕ) (weight : (X → ℤ) → ℂ)
    (x pnum Qstride gainLog stageLog Plate : ℝ)
    (hx : 0 ≤ x) (hnum : pnum ∈ Set.Icc 0 x) (hstride : Qstride ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hX : (Fintype.card X : ℝ) ≤ x) (hG : (Fintype.card G : ℝ) ≤ x)
    (hprofiles :
      ∀ (outerFront outerInner : Fin (2 * s + 2 + 1)) (d : ℕ),
      ∀ (hd : d ≤ s), d ≤ s + 1 → ∀ pInput : ℝ,
      pInput ∈ Set.Icc 0
        (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) outerFront.val x) →
      pInput ≤ candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
        degreeSourceCountConstants (s + 1) outerInner.val x →
      ∃ profile : A.DegreeSourceProfile d pInput (candidateNestedDegreeNetBound s 0),
        profile.inner.x = candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) outerInner.val x ∧
        profile.inner.gainLog = candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) outerInner.val x ∧
        profile.front.u = preparedFiniteForwardModelPrecision (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants 0
          (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
            degreeSourceCountConstants (s + 1) outerFront.val x) gainLog stageLog ∧
        profile.front.pModel = preparedFiniteForwardWork (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants 0
          (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
            degreeSourceCountConstants (s + 1) outerFront.val x) ∧
        profile.front.nativeBudget = preparedFiniteNestedSourceNative s G
          (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
          (preparedFiniteForwardDetectorPolynomial s) (preparedRelativePositiveSourceExponent s) 2
          degreeSourceCountConstants x pnum Qstride gainLog stageLog Plate
          (outerFront, (0 : Fin (s + 1 + 1)), ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
        profile.inner.Cprimitive = preparedCommonRadiusPrimitiveExponent s ∧
        profile.inner.scheduleExponent = preparedRelativePositiveSourceExponent s ∧
        profile.inner.Csource = preparedFiniteNestedSourceNativeExponent s s 2)
    (hscale : Real.exp (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
        degreeSourceCountConstants (s + 1) (2 * s + 2) x) ≤ (S.value : ℝ)) :
    A.DegreeGlobalizationAt (E := E) weight s 0 x
      (preparedFiniteForwardParameter (preparedRelativePositiveSourceExponent s)
        degreeSourceCountConstants (s + 1)
        (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) (2 * s + 2) x) + 1) := by
  classical
  exact (exists_degreeGlobalizationAt_of_complete_nested_source_data s s
    (preparedCommonRadiusPrimitiveExponent s) (preparedFiniteForwardDetectorPolynomial s)).choose_spec.2
    (E := E) A weight 0 (preparedRelativePositiveSourceExponent s)
    (2 * s + 2) (s + 1) s 2 (preparedFiniteNestedSourceNativeExponent s s 2)
    x pnum Qstride gainLog stageLog Plate
    (preparedRelativePositiveSourceExponent_bounds s).2.1
    (by omega) (by omega) le_rfl le_rfl hx hnum hstride hg hs
    hlayers hvariables hX hG hprofiles hscale

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open AllocatedExternalCandidateSampler
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

variable {m : ℕ} {G X : Type} [Fintype G] [Nonempty G] [Fintype X]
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

theorem degreeGlobalizationAt_of_preparedRelativePositiveSource_eq
    (s : ℕ) (hms : m = s) (weight : (X → ℤ) → ℂ)
    (x pnum Qstride gainLog stageLog Plate : ℝ)
    (hx : 0 ≤ x) (hnum : pnum ∈ Set.Icc 0 x) (hstride : Qstride ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hX : (Fintype.card X : ℝ) ≤ x) (hG : (Fintype.card G : ℝ) ≤ x)
    (hprofiles :
      ∀ (outerFront outerInner : Fin (2 * s + 2 + 1)) (d : ℕ),
      ∀ (hd : d ≤ s), d ≤ s + 1 → ∀ pInput : ℝ,
      pInput ∈ Set.Icc 0
        (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) outerFront.val x) →
      pInput ≤ candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
        degreeSourceCountConstants (s + 1) outerInner.val x →
      ∃ profile : A.DegreeSourceProfile d pInput (candidateNestedDegreeNetBound s 0),
        profile.inner.x = candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) outerInner.val x ∧
        profile.inner.gainLog = candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) outerInner.val x ∧
        profile.front.u = preparedFiniteForwardModelPrecision (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants 0
          (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
            degreeSourceCountConstants (s + 1) outerFront.val x) gainLog stageLog ∧
        profile.front.pModel = preparedFiniteForwardWork (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants 0
          (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
            degreeSourceCountConstants (s + 1) outerFront.val x) ∧
        profile.front.nativeBudget = preparedFiniteNestedSourceNative m G
          (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
          (preparedFiniteForwardDetectorPolynomial s) (preparedRelativePositiveSourceExponent s) 2
          degreeSourceCountConstants x pnum Qstride gainLog stageLog Plate
          (outerFront, (0 : Fin (s + 1 + 1)), ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
        profile.inner.Cprimitive = preparedCommonRadiusPrimitiveExponent s ∧
        profile.inner.scheduleExponent = preparedRelativePositiveSourceExponent s ∧
        profile.inner.Csource = preparedFiniteNestedSourceNativeExponent m s 2)
    (hscale : Real.exp (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
        degreeSourceCountConstants (s + 1) (2 * s + 2) x) ≤ (S.value : ℝ)) :
    A.DegreeGlobalizationAt (E := E) weight s 0 x
      (preparedFiniteForwardParameter (preparedRelativePositiveSourceExponent s)
        degreeSourceCountConstants (s + 1)
        (candidateNestedForwardSeed (preparedRelativePositiveSourceExponent s)
          degreeSourceCountConstants (s + 1) (2 * s + 2) x) + 1) := by
  classical
  have hthreshold : (exists_degreeGlobalizationAt_of_complete_nested_source_data s m
      (preparedCommonRadiusPrimitiveExponent s) (preparedFiniteForwardDetectorPolynomial s)).choose ≤
      preparedRelativePositiveSourceExponent s := by
    simpa only [hms, preparedRelativeNativeSourceExponent] using
      (preparedRelativePositiveSourceExponent_bounds s).2.1
  exact (exists_degreeGlobalizationAt_of_complete_nested_source_data s m
    (preparedCommonRadiusPrimitiveExponent s) (preparedFiniteForwardDetectorPolynomial s)).choose_spec.2
    (E := E) A weight 0 (preparedRelativePositiveSourceExponent s)
    (2 * s + 2) (s + 1) s 2 (preparedFiniteNestedSourceNativeExponent m s 2)
    x pnum Qstride gainLog stageLog Plate hthreshold
    (by omega) (by omega) le_rfl (by omega) hx hnum hstride hg hs
    hlayers hvariables hX hG hprofiles hscale

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open AllocatedExternalCandidateSampler
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

variable {m : ℕ} {G X : Type} [Fintype G] [Nonempty G] [Fintype X]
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

theorem degreeGlobalizationAt_of_preparedRelativePositiveSource_canonical
    (s : ℕ) (hms : m = s)
    (sourceExponent : ℕ)
    (hExponent : sourceExponent = preparedRelativePositiveSourceExponent s)
    (weight : (X → ℤ) → ℂ)
    (x pnum Qstride gainLog stageLog Plate : ℝ)
    (hx : 0 ≤ x) (hnum : pnum ∈ Set.Icc 0 x) (hstride : Qstride ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hX : (Fintype.card X : ℝ) ≤ x) (hG : (Fintype.card G : ℝ) ≤ x)
    (hprofiles :
      ∀ (outerFront outerInner : Fin (2 * s + 2 + 1)) (d : ℕ),
      ∀ (hd : d ≤ s), d ≤ s + 1 → ∀ pInput : ℝ,
      pInput ∈ Set.Icc 0
        (candidateNestedForwardSeed sourceExponent
          degreeSourceCountConstants (s + 1) outerFront.val x) →
      pInput ≤ candidateNestedForwardSeed sourceExponent
        degreeSourceCountConstants (s + 1) outerInner.val x →
      ∃ profile : A.DegreeSourceProfile d pInput (candidateNestedDegreeNetBound s 0),
        profile.inner.x = candidateNestedForwardSeed sourceExponent
          degreeSourceCountConstants (s + 1) outerInner.val x ∧
        profile.inner.gainLog = candidateNestedForwardSeed sourceExponent
          degreeSourceCountConstants (s + 1) outerInner.val x ∧
        profile.front.u = preparedFiniteForwardModelPrecision sourceExponent
          degreeSourceCountConstants 0
          (candidateNestedForwardSeed sourceExponent
            degreeSourceCountConstants (s + 1) outerFront.val x) gainLog stageLog ∧
        profile.front.pModel = preparedFiniteForwardWork sourceExponent
          degreeSourceCountConstants 0
          (candidateNestedForwardSeed sourceExponent
            degreeSourceCountConstants (s + 1) outerFront.val x) ∧
        profile.front.nativeBudget = preparedFiniteNestedSourceNative m G
          (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
          (preparedFiniteForwardDetectorPolynomial s) sourceExponent 2
          degreeSourceCountConstants x pnum Qstride gainLog stageLog Plate
          (outerFront, (0 : Fin (s + 1 + 1)), ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
        profile.inner.Cprimitive = preparedCommonRadiusPrimitiveExponent s ∧
        profile.inner.scheduleExponent = sourceExponent ∧
        profile.inner.Csource = preparedFiniteNestedSourceNativeExponent m s 2)
    (hscale : Real.exp (candidateNestedForwardSeed sourceExponent
        degreeSourceCountConstants (s + 1) (2 * s + 2) x) ≤ (S.value : ℝ)) :
    A.DegreeGlobalizationAt (E := E) weight s 0 x
      (preparedFiniteForwardParameter sourceExponent
        degreeSourceCountConstants (s + 1)
        (candidateNestedForwardSeed sourceExponent
          degreeSourceCountConstants (s + 1) (2 * s + 2) x) + 1) := by
  classical
  have hthreshold : (exists_degreeGlobalizationAt_of_complete_nested_source_data s m
      (preparedCommonRadiusPrimitiveExponent s) (preparedFiniteForwardDetectorPolynomial s)).choose ≤
      sourceExponent := by
    rw [hExponent]
    simpa only [hms, preparedRelativeNativeSourceExponent] using
      (preparedRelativePositiveSourceExponent_bounds s).2.1
  have rawRule := (exists_degreeGlobalizationAt_of_complete_nested_source_data s m
    (preparedCommonRadiusPrimitiveExponent s) (preparedFiniteForwardDetectorPolynomial s)).choose_spec.2
    (E := E) A weight 0 sourceExponent
    (2 * s + 2) (s + 1) s 2 (preparedFiniteNestedSourceNativeExponent m s 2)
    x pnum Qstride gainLog stageLog Plate hthreshold
    (by omega) (by omega) le_rfl (by omega) hx hnum hstride hg hs
    hlayers hvariables hX hG hprofiles hscale
  exact rawRule

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedRelativePositiveForecastSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance : Nonempty A.Site := A.site_nonempty

theorem preparedRelativePositiveForecastSource
    (s Aexp Cdirect Cslice : ℕ) (constants : ℕ → ℕ)
    (Bstruct gainLog stageLog Plate : ℝ)
    (Pmaster : PreparedFiniteNestedForwardAllDegreeSlot (2 * s + 2) (s + 1) s → ℝ)
    (hdirect : ∀ k : PreparedFiniteNestedForwardAllDegreeSlot (2 * s + 2) (s + 1) s,
      A.NativeDetection (preparedFiniteNestedForwardAllDegreeDegree k)
        ((preparedFiniteForwardParameter Aexp constants
          (preparedFiniteNestedForwardAllDegreeStage k).val
          (preparedFiniteNestedForwardAllDegreeSeed Aexp constants Bstruct k) + Cslice) ^ Cslice)
        ((preparedFiniteForwardDetectorPolynomial s).eval₂ (Nat.castRingHom ℝ)
          (allocatedModelTestLog
            (preparedFiniteForwardPairedSourcePrecision Aexp Cdirect constants
              (preparedFiniteNestedForwardAllDegreeStage k).val
              (preparedFiniteNestedForwardAllDegreeIsDirect k)
              (preparedFiniteNestedForwardAllDegreeSeed Aexp constants Bstruct k) gainLog stageLog)
            (preparedFiniteForwardWork Aexp constants
              (preparedFiniteNestedForwardAllDegreeStage k).val
              (preparedFiniteNestedForwardAllDegreeSeed Aexp constants Bstruct k))))
        (preparedModularGeneralDetectorResources
          (preparedModularGeneralDetectorConstants m (preparedFiniteNestedForwardAllDegreeDegree k))
          (preparedFiniteNestedForwardAllDegreeDegree k + 1) (Pmaster k) Plate).nativeBudget
        (preparedFiniteNestedForwardFixedCenterThreshold Aexp constants Bstruct gainLog stageLog k))
    (hAexp : 2 ≤ Aexp) (hB : 0 ≤ Bstruct)
    (hgain : gainLog ∈ Set.Icc 0 Bstruct) (hstage : stageLog ∈ Set.Icc 0 Bstruct)
    (hξsource hξtarget : ξ ≤ 1)
    (hmarginSource hmarginTarget : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    (knob rawCap capLog : ℝ) :
    let seed := candidateNestedForwardSeed Aexp constants (s + 1) (2 * s + 2) Bstruct
    let u := preparedFiniteForwardModelPrecision Aexp constants (s + 1) seed gainLog stageLog
    let p := preparedFiniteForwardWork Aexp constants (s + 1) seed
    let sliceLog := (preparedFiniteForwardParameter Aexp constants (s + 1) seed + Cslice) ^ Cslice
    let testLog := (preparedFiniteForwardDetectorPolynomial s).eval₂ (Nat.castRingHom ℝ)
      (allocatedModelTestLog
        (preparedFiniteForwardSourcePrecision Aexp constants (s + 1) seed gainLog stageLog) p)
    let native := (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants m 0) 1
      (Pmaster (preparedFiniteNestedForwardAllDegreeAnchor (2 * s + 2) (s + 1) s)) 0).nativeBudget
    let Econditional := preparedNestedFrontProjectionEnvelope Aexp constants (s + 1)
      (fun k : PreparedFiniteNestedForwardAllDegreeSlot (2 * s + 2) (s + 1) s => k.1.val)
      (fun k : PreparedFiniteNestedForwardAllDegreeSlot (2 * s + 2) (s + 1) s => k.2.1.val)
      (fun k : PreparedFiniteNestedForwardAllDegreeSlot (2 * s + 2) (s + 1) s =>
        (preparedModularGeneralDetectorResources
          (preparedModularGeneralDetectorConstants m (preparedFiniteNestedForwardAllDegreeDegree k))
          (preparedFiniteNestedForwardAllDegreeDegree k + 1) (Pmaster k) Plate).nativeBudget)
      Bstruct gainLog stageLog knob
    sliceLog * Fintype.card (LayerSamplerVariables G I n B) ≤ p →
    rawCap ≤ Real.exp p → capLog ≤ p →
    (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξsource hmarginSource)) rawCap ≤
        6 * positiveProjectionAccuracy Econditional →
    1 ≤ max 1 rawCap ∧ max 1 rawCap ≤ Real.exp p ∧
      A.NativeDetection 0 sliceLog testLog native
        (forecastAugmentedUnitThreshold u p
          (Real.exp (sliceLog * Fintype.card (LayerSamplerVariables G I n B)))
          (max 1 rawCap) (Real.exp capLog)) ∧
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
        (A.law.siteLaw (A.physicalBox hξtarget hmarginTarget)) (max 1 rawCap) ≤
          6 * positiveProjectionAccuracy knob := by
  intro seed u p sliceLog testLog native Econditional hSliceLog hRawCap hCap hexcess
  have hseed0 : 0 ≤ seed :=
    candidateNestedForwardSeed_nonneg Aexp constants (s + 1) (2 * s + 2) hB
  have hseed : Bstruct ≤ seed :=
    le_candidateNestedForwardSeed Aexp constants (s + 1) (2 * s + 2) hAexp hB
  have hu : 0 ≤ u := (preparedFiniteForward_model_precision_bounds Aexp constants (s + 1)
    hseed0 ⟨hgain.1, hgain.2.trans hseed⟩ ⟨hstage.1, hstage.2.trans hseed⟩).1
  have hp : 0 ≤ p := preparedFiniteForwardWork_nonneg Aexp constants (s + 1) hseed0
  have hPrecision : knob ≤ Econditional :=
    preparedNestedFrontProjectionEnvelope_endpoint_le Aexp constants (s + 1)
      _ _ _ knob hAexp hB hgain hstage
  have hterminal := preparedRelativePositiveTerminalDetection A s Aexp Cdirect Cslice constants
    Bstruct gainLog stageLog Plate Pmaster hdirect
  have hnative := preparedModularGeneralDetectorResources_nativeBudget_eq
    (preparedModularGeneralDetectorConstants m 0) 1
    (Pmaster (preparedFiniteNestedForwardAllDegreeAnchor (2 * s + 2) (s + 1) s)) Plate (0 : ℝ)
  dsimp only at hterminal
  rw [hnative] at hterminal
  exact A.fixedCenter_forecast_source_bounds hξsource hξtarget hmarginSource hmarginTarget
    A.integerBox_nonempty hu hp hSliceLog hRawCap hCap hPrecision hterminal hexcess

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedCanonicalInitializedRelativeSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

noncomputable def preparedFiniteNestedSourceLiteralRequired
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
  let native : K → ℝ := fun k =>
    (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants m (degree k))
      (degree k + 1) (Pmaster k) Plate).nativeBudget
  let Econditional := preparedNestedFrontProjectionEnvelope A constants innerDepth
    (fun k : K => k.1.val) (fun k : K => k.2.1.val) native
    Bstruct gainLog stageLog endpoint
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

theorem preparedFiniteNestedSourceLiteralRequired_eq
    (m cutoff A Cdirect outerDepth innerDepth : ℕ) (constants : ℕ → ℕ)
    (G : Type) [Fintype G] (M count nX : ℕ)
    (Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint : ℝ) :
    preparedFiniteNestedSourceLiteralRequired m cutoff A Cdirect outerDepth innerDepth constants
      G M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint =
    preparedFiniteNestedSourceRequiredLog m cutoff A Cdirect outerDepth innerDepth constants
      G M count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse endpoint := by
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection integerBox
  RankPreparationFamily.PreparedHeights.canonicalPaddedSamplerData

noncomputable def preparedCanonicalInitializedRelativeSourceDataConclusion
    {nX m s D Erest : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (oldPatch : PolynomialPatch (Fin nX) s (D + Erest)) (F : oldPatch.LowestLayerModel m)
    (outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {p pRelative Bstruct knob pPrep pLate precisionBudget : ℝ} {Rrank : ℕ}
    (hheight : prep.PreparedHeights pPrep Rrank) (_hsize : prep.Sized D (m * D))
    (_hms : m ≤ s) (_hs : 1 ≤ s) (_hnX : 0 < nX)
    (_hp : 2 ≤ p) (_hpPrep : 0 ≤ pPrep) (_hRank : 1 ≤ Rrank)
    (_hPrepLate : pPrep ≤ pLate) (_hRankLate : (Rrank : ℝ) ≤ Real.exp pLate)
    (_hCapLate : (preparationCoordinateCap (max m s) D (s * D) : ℝ) ≤ pLate)
    (_hprimitive : 1 ≤ Cprimitive) (_hknob : 0 ≤ knob)
    (_hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (_hBrelative : 6 * pRelative + 35 ≤ Bstruct)
    (_hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (_hnXp : (nX : ℝ) ≤ p)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (N : Fin nX → ℕ)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
      (Rrank : ℝ) (prep j).space (prep j).poly)
    (_hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (_hSourceRank : Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (Rrank : ℝ))
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (_hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (_hprepare : ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      prep.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (_herr : ∀ x ∈ integerBox N, ∀ i,
      |eval (fun z => (x z : ℝ)) err i| ≤ Real.exp (-precisionBudget))
    {n₀ stage d₀ : ℕ} {discount : ℝ} {childCutoff childCost : ℝ → ℝ}
    (_ih : RelativePatchInductionRule s n₀ stage discount childCutoff childCost)
    {a Λ initialCost : ℝ}
    (_ha : Real.exp (-p) ≤ a) (_haΛ : a ≤ Λ) (_hΛ : Λ ≤ 1)
    (_habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (_hOldComplexity : relativePatchComplexity oldPatch ≤ p)
    (_hDpos : 0 < D) (_hrest : ∀ i : Fin Erest, m < oldPatch.weight (i.natAdd D))
    (_hOldStage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (_hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (_hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (_hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a oldPatch)
    (_hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (_hchildCost : 0 ≤ childCost (pRelative + 2))
    (_hCost : childCost (pRelative + 2) ≤ initialCost)
    (H Lmin Qgood : ℕ) (_hHLmin : H ≤ Lmin)
    (_hHcut : Real.exp (childCutoff (pRelative + 2)) ≤ (H : ℝ))
    (_hHcost : (H : ℝ) ≤ Real.exp initialCost)
    (_hLmin : (Lmin : ℝ) ≤ Real.exp knob)
    (_hQgood : 1 ≤ Qgood) (_hQexp : (Qgood : ℝ) ≤ Real.exp knob)
    (data :
      let q := max m s
      let M := preparationCoordinateCap q D (s * D)
      let Jalloc := modularInitialBlockCount q (nX + q * M)
      let G := EnlargedPreparedCommonKernel q Jalloc
      let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
        (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
      (prep.pad q).CanonicalSamplerData Vars M pLate) : Prop :=
    let q := max m s
    let M := preparationCoordinateCap q D (s * D)
    let Jalloc := modularInitialBlockCount q (nX + q * M)
    let G := EnlargedPreparedCommonKernel q Jalloc
    let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
      (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
    let U := fun j => (prep.pad q j).space
    letI : ∀ j, DecidableEq (prep.pad q j).Coord := fun _ => Classical.decEq _
    letI := data.measures.lattice
    letI := data.measures.coefficientCompact
    letI := data.measures.coefficientBorel
    letI := data.measures.rowCompact
    letI := data.measures.rowBorel
    letI := data.measures.siteBorel
    letI := data.measures.layerInvariant
    letI := data.measures.layerProbability
    letI := data.measures.coefficientInvariant
    letI := data.measures.coefficientProbability
    letI := data.measures.rowInvariant
    letI := data.measures.rowProbability
    let b := data.b
    let hb := data.span_eq
    let o := data.o
    let bW := data.bW
    let _ν := data.measures.layer
    let μ := data.measures.coefficient
    let _μrows := data.measures.row
    let cutoff := s
    let Q := PreparedSamplerContinuous (prep.pad q)
    let Qstride : ℝ := 0
    let stageLog : ℝ := 0
    let endpoint := knob
    let Qσ := knob
    let Pmin := knob
    let requestedCoarse := knob
    let gainLog := p
    let gain := Real.exp (-p)
    let Vlog := knob
    let pchild := pRelative + 2
    let chartLog := allocatedUniformChartLog (M : ℝ)
    let Vtail : Fin q → ℝ≥0 := fun _ => ⟨Real.exp chartLog, (Real.exp_pos _).le⟩
    let stride : Fin nX → ℕ := fun _ => 1
    let cells : Finset (ColumnResiduePattern (Option Vars) (Fin nX) stride) := {0}
    let hmem := prep.pad_coefficients_mem (q := q) (fun j => (hheight j).2.1)
    let stageCountConstant := AllocatedExternalCandidateSampler.degreeSourceCountConstants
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
    let native : K → ℝ := fun k =>
      (preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
        (degree k + 1) (Pmaster k) Plate).nativeBudget
    let Econditional := preparedNestedFrontProjectionEnvelope A stageCountConstant innerDepth
      (fun k : K => k.1.val) (fun k : K => k.2.1.val) native
      Bstruct gainLog stageLog endpoint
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
    let _Rreq := preparedFiniteNestedSourceRequired A stageCountConstant innerDepth outerDepth cutoff Bstruct
      anchorRequired conditionalRequired detectorRequired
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
          N (fun j => (prep.pad (max m cutoff) j).poly) hmem τ (Real.exp (-Plate)) stride cells)
        (hξone : Real.exp (-Plate) ≤ 1),
      PreparedCenteredProductiveGoodCenterEnhancedConclusion (m := (max m cutoff)) (nX := nX) (M := M)
        (prep.pad (max m cutoff)) U b S bW hb o hR (fun _ => hσ) μ (fun j => (prep.pad (max m cutoff) j).poly) hmem stride
        (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock (prep.pad (max m cutoff)) (modularInitialBlockCount (max m cutoff) (nX + (max m cutoff) * M))) U b S N τ (Real.exp (-Plate))) (Acandidate 0).bases
        gainLog gain Qgood (preparedSpatialKernelBlocks (max m cutoff) M nX) Acandidate.law N (relativePatchSourceTest N f a oldPatch)
        (fun center =>
          let _ : DecidableEq (Fin nX) := Classical.decEq _
          ((∀ k : K, (Acandidate center).NativeDetection (degree k) (sliceLog k)
            (Pdetect.eval₂ (Nat.castRingHom ℝ) (pDetect k))
            (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants (max m cutoff) (degree k))
              (degree k + 1) (Pmaster k) Plate).nativeBudget (α k)) ∧
          letI : Nonempty (Acandidate center).Site := (Acandidate center).site_nonempty
          (FiniteProbabilityWeights.uniformFinset (integerBox N) (Acandidate center).integerBox_nonempty).excessMass
            ((Acandidate center).law.siteLaw ((Acandidate center).physicalBox hξone hmargin))
            (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous (prep.pad (max m cutoff))) j)) ((preparedSamplerTransverse (prep.pad (max m cutoff))) j) (R j) (Vtail j)) ≤
              6 * positiveProjectionAccuracy Econditional) ∧
          ∀ (outerFront outerInner : Fin (outerDepth + 1)) (d : ℕ),
            ∀ (hd : d ≤ cutoff), d ≤ innerDepth → ∀ (pInput : ℝ),
            pInput ∈ Set.Icc 0 (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) →
            pInput ≤ candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct →
            ∃ profile : (Acandidate center).DegreeSourceProfile d pInput e,
              profile.inner.x = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.inner.gainLog = candidateNestedForwardSeed A stageCountConstant innerDepth outerInner.val Bstruct ∧
              profile.front.u = preparedFiniteForwardModelPrecision A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) gainLog stageLog ∧
              profile.front.pModel = preparedFiniteForwardWork A stageCountConstant 0
                (candidateNestedForwardSeed A stageCountConstant innerDepth outerFront.val Bstruct) ∧
              profile.front.nativeBudget = native (outerFront, 0, ⟨d, Nat.lt_succ_of_le hd⟩, false) ∧
              profile.inner.Cprimitive = Cprimitive ∧
              profile.inner.scheduleExponent = A ∧
              profile.inner.Csource = preparedFiniteNestedSourceNativeExponent (max m cutoff) cutoff Cdirect)
        (fun center centerLift productive =>
          AllocatedNormalizedCandidateConclusion (E := Q) (A := Acandidate center)
            s (fun k => H ≤ (Acandidate center).sides k) centerLift productive
            (childCost pchild) initialCost (d₀ + s * Erest) f
            ((1 - discount) ^ (stage + 1) * Λ))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

theorem preparedCanonicalRelative_initializerInputs
    {nX s D E m n₀ d₀ : ℕ}
    (oldPatch : PolynomialPatch (Fin nX) s (D + E))
    (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    {p pRelative precisionBudget a Λ : ℝ}
    (hsize : prep.Sized D (m * D)) (hms : m ≤ s) (hp : 2 ≤ p)
    (hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (hcomplexity : relativePatchComplexity oldPatch ≤ p)
    (ha : Real.exp (-p) ≤ a)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀) :
    let M := preparationCoordinateCap (max m s) D (s * D)
    PreparedRelativeInitializerScalarInputs oldPatch
      (fun j => Fintype.card (prep.pad (max m s) j).Coord)
      (preparedRelativeInitializerVariableCount prep s M)
      p pRelative precisionBudget (allocatedUniformChartLog (M : ℝ)) a Λ n₀ d₀ := by
  intro M
  have hcoord : ∀ j, Fintype.card (prep j).Coord ≤ preparationCoordinateCap m D (m * D) :=
    fun j => (preparationCoordinateCap_bounds hsize le_rfl j).1
  have hM : M = preparationCoordinateCap s D (s * D) := by
    dsimp only [M]
    rw [max_eq_right hms]
  rw [hM]
  exact preparedRelativeInitializer_scalarInputs oldPatch prep hp hms hcoord
    hstructure hprecision hcomplexity ha habsolute

noncomputable def preparedCanonicalRelativeLiteralRequired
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
  preparedFiniteNestedSourceLiteralRequired q s
    (preparedFiniteNestedSourceExponent q s e Cprimitive Cdirect extra) Cdirect outerDepth innerDepth
    AllocatedExternalCandidateSampler.degreeSourceCountConstants G M count nX Bstruct
    (enlargedPreparedCommonSamplerDimension q M Jalloc) 0 p 0 knob knob knob knob knob

theorem preparedCanonicalRelativeLiteralRequired_eq
    {nX D m : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (s outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    (Bstruct p knob : ℝ) :
    preparedCanonicalRelativeLiteralRequired prep s outerDepth innerDepth e Cprimitive Cdirect extra
      Bstruct p knob =
    preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth e Cprimitive Cdirect extra
      Bstruct p knob := by
  exact preparedFiniteNestedSourceLiteralRequired_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem preparedCanonicalRelativeLiteralRequired_floors
    {nX D m : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (s outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    (Bstruct p knob : ℝ) (N : Fin nX → ℕ) (rankThreshold : ℝ)
    (hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ rankThreshold) :
    (∀ i, Real.exp (preparedCanonicalRelativeLiteralRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ)) ∧
    Real.exp (preparedCanonicalRelativeLiteralRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ rankThreshold := by
  rw [preparedCanonicalRelativeLiteralRequired_eq]
  exact ⟨hN, hrank⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection integerBox
  RankPreparationFamily.PreparedHeights.canonicalPaddedSamplerData
  preparedFiniteNestedSourceRequiredLog

set_option maxHeartbeats 950000 in
theorem preparedCanonicalInitializedRelativeSourceCore
    {nX m s D Erest : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (oldPatch : PolynomialPatch (Fin nX) s (D + Erest)) (F : oldPatch.LowestLayerModel m)
    (outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {p pRelative Bstruct knob pPrep pLate precisionBudget : ℝ} {Rrank : ℕ}
    (hheight : prep.PreparedHeights pPrep Rrank) (hsize : prep.Sized D (m * D))
    (hms : m ≤ s) (hs : 1 ≤ s) (hnX : 0 < nX)
    (hp : 2 ≤ p) (hpPrep : 0 ≤ pPrep) (hRank : 1 ≤ Rrank)
    (hPrepLate : pPrep ≤ pLate) (hRankLate : (Rrank : ℝ) ≤ Real.exp pLate)
    (hCapLate : (preparationCoordinateCap (max m s) D (s * D) : ℝ) ≤ pLate)
    (hprimitive : 1 ≤ Cprimitive) (hknob : 0 ≤ knob)
    (hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (hBrelative : 6 * pRelative + 35 ≤ Bstruct)
    (hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (hnXp : (nX : ℝ) ≤ p)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (N : Fin nX → ℕ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
      (Rrank : ℝ) (prep j).space (prep j).poly)
    (hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (hSourceRank : Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (Rrank : ℝ))
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      prep.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (herr : ∀ x ∈ integerBox N, ∀ i,
      |eval (fun z => (x z : ℝ)) err i| ≤ Real.exp (-precisionBudget))
    {n₀ stage d₀ : ℕ} {discount : ℝ} {childCutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount childCutoff childCost)
    {a Λ initialCost : ℝ}
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hOldComplexity : relativePatchComplexity oldPatch ≤ p)
    (hDpos : 0 < D) (hrest : ∀ i : Fin Erest, m < oldPatch.weight (i.natAdd D))
    (hOldStage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a oldPatch)
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hchildCost : 0 ≤ childCost (pRelative + 2))
    (hCost : childCost (pRelative + 2) ≤ initialCost)
    (H Lmin Qgood : ℕ) (hHLmin : H ≤ Lmin)
    (hHcut : Real.exp (childCutoff (pRelative + 2)) ≤ (H : ℝ))
    (hHcost : (H : ℝ) ≤ Real.exp initialCost)
    (hLmin : (Lmin : ℝ) ≤ Real.exp knob)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp knob)
    (data :
      let q := max m s
      let M := preparationCoordinateCap q D (s * D)
      let Jalloc := modularInitialBlockCount q (nX + q * M)
      let G := EnlargedPreparedCommonKernel q Jalloc
      let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
        (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
      (prep.pad q).CanonicalSamplerData Vars M pLate)
    (hScalar : PreparedCanonicalRelativeScalarInputs prep s p pRelative Bstruct)
    (hInputs :
      let q := max m s
      let M := preparationCoordinateCap q D (s * D)
      let Jalloc := modularInitialBlockCount q (nX + q * M)
      let G := EnlargedPreparedCommonKernel q Jalloc
      let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
        (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
      PreparedRelativeInitializerScalarInputs oldPatch
        (fun j => Fintype.card (prep.pad q j).Coord) (Fintype.card Vars)
        p pRelative precisionBudget (allocatedUniformChartLog (M : ℝ)) a Λ n₀ d₀)
    (hPhysicalSize : ∀ i, 4 ≤ Real.exp (-(p + nX + 8)) * (N i : ℝ))

    (hNliteral : ∀ i, Real.exp (preparedCanonicalRelativeLiteralRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (hRankLiteral : Real.exp (preparedCanonicalRelativeLiteralRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (Rrank : ℝ)) :
    preparedCanonicalInitializedRelativeSourceDataConclusion
      (nX := nX) (m := m) (s := s) (D := D)
      (Erest := Erest) (prep := prep) (oldPatch := oldPatch) (F := F)
      (outerDepth := outerDepth) (innerDepth := innerDepth) (e := e) (Cprimitive := Cprimitive)
      (Cdirect := Cdirect) (extra := extra) (p := p) (pRelative := pRelative)
      (Bstruct := Bstruct) (knob := knob) (pPrep := pPrep) (pLate := pLate)
      (precisionBudget := precisionBudget) (Rrank := Rrank) (hheight := hheight) (_hsize := hsize)
      (_hms := hms) (_hs := hs) (_hnX := hnX) (_hp := hp)
      (_hpPrep := hpPrep) (_hRank := hRank) (_hPrepLate := hPrepLate) (_hRankLate := hRankLate)
      (_hCapLate := hCapLate) (_hprimitive := hprimitive) (_hknob := hknob) (_hstructure := hstructure)
      (_hBrelative := hBrelative) (_hprecision := hprecision) (_hnXp := hnXp) (_hprofile := hprofile)
      (_hcutoff := hcutoff) (N := N) (_hrank := hrank) (_hN := hN)
      (_hSourceRank := hSourceRank) (ip := ip) (_hip := hip) (c₀ := c₀)
      (err := err) (_hprepare := hprepare) (_herr := herr) (n₀ := n₀)
      (stage := stage) (d₀ := d₀) (discount := discount) (childCutoff := childCutoff)
      (childCost := childCost) (_ih := ih) (a := a) (Λ := Λ)
      (initialCost := initialCost) (_ha := ha) (_haΛ := haΛ) (_hΛ := hΛ)
      (_habsolute := habsolute) (_hOldComplexity := hOldComplexity) (_hDpos := hDpos) (_hrest := hrest)
      (_hOldStage := hOldStage) (f := f) (_hf := hf) (_hfree := hfree)
      (_hscore := hscore) (_hdiscount := hdiscount) (_hchildCost := hchildCost) (_hCost := hCost)
      (H := H) (Lmin := Lmin) (Qgood := Qgood) (_hHLmin := hHLmin)
      (_hHcut := hHcut) (_hHcost := hHcost) (_hLmin := hLmin) (_hQgood := hQgood)
      (_hQexp := hQexp)
      (data := data) := by
  let q := max m s
  let M := preparationCoordinateCap q D (s * D)
  let Jalloc := modularInitialBlockCount q (nX + q * M)
  let G := EnlargedPreparedCommonKernel q Jalloc
  let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
    (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
  let chartLog := allocatedUniformChartLog (M : ℝ)
  let C : Fin q → ℝ := fun _ => Real.exp chartLog
  let Vtail : Fin q → ℝ≥0 := fun _ => ⟨Real.exp chartLog, (Real.exp_pos _).le⟩
  let stride : Fin nX → ℕ := fun _ => 1
  let cells : Finset (ColumnResiduePattern (Option Vars) (Fin nX) stride) := {0}
  let U := fun j => (prep.pad q j).space
  let : ∀ j, DecidableEq (prep.pad q j).Coord := fun _ => Classical.decEq _
  let := data.measures.lattice
  let := data.measures.coefficientCompact
  let := data.measures.coefficientBorel
  let := data.measures.rowCompact
  let := data.measures.rowBorel
  let := data.measures.siteBorel
  let := data.measures.layerInvariant
  let := data.measures.layerProbability
  let := data.measures.coefficientInvariant
  let := data.measures.coefficientProbability
  let := data.measures.rowInvariant
  let := data.measures.rowProbability
  exact exists_preparedFiniteNestedInitializedRelativeSource_fullScalars
    (M := M) (δ := Real.exp (-precisionBudget)) (pInit := pRelative)
    (Pearly := 6 * pRelative + 35) (pchild := pRelative + 2)
    prep outerDepth innerDepth s oldPatch F U data.b stride N Vtail
    (PreparedSamplerContinuous (prep.pad q)) data.span_eq data.o data.bW
    data.measures.layer data.measures.coefficient data.measures.row
    e Cprimitive Cdirect extra hprimitive Bstruct 0 0 knob chartLog
    hknob hScalar.hchartBudget knob knob knob p (Real.exp (-p)) knob Lmin Qgood
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (hs.trans (Nat.le_max_right m s))) hnX hScalar.hCoord hScalar.hB ⟨le_rfl, hScalar.hB⟩ ⟨le_rfl, hScalar.hB⟩
    hknob hknob hLmin hScalar.hp0 hknob hQgood hQexp le_rfl (hnXp.trans hScalar.hpSource) hScalar.hpSource
    (fun _ => Nat.zero_lt_one) (fun _ => by simp only [stride, Nat.cast_one, Real.exp_zero]; exact le_rfl)
    C (fun _ => (Real.exp_pos _).le) (fun _ => le_rfl) data.inverse_chart_bound
    Vtail data.chart_bound (fun _ => hScalar.hChartExp) (fun _ => hScalar.hChartExp) data.covolume_bound
    hprofile hcutoff cells (Finset.singleton_nonempty _) (prep.pad_degreeLE (fun j => (hheight j).1))
    (prep.pad_coefficients_mem (fun j => (hheight j).2.1))
    (Rrank : ℝ) (prep.pad_samplingRank _ _ hrank) ip hip c₀ err hprepare
    hInputs.hδ hInputs.hgain1 herr hInputs.hpInit hInputs.hDlog hInputs.hqlog hInputs.hLlog
    hInputs.hNlog hInputs.hClog hInputs.hgainlog hInputs.hδearly le_rfl hScalar.hEarlyRadius hPhysicalSize
    ih hInputs.hpchild hInputs.ha haΛ hΛ hInputs.habsolute hInputs.hDim H hHLmin hHcut
    hDpos hrest hInputs.hOldComplexity hOldStage f hf hfree hscore hdiscount hchildCost
    initialCost hCost hHcost hScalar.hnum hNliteral hRankLiteral

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection integerBox
  RankPreparationFamily.PreparedHeights.canonicalPaddedSamplerData
  preparedFiniteNestedSourceRequiredLog

set_option maxHeartbeats 950000 in
theorem preparedCanonicalInitializedRelativeSourceDataProof
    {nX m s D Erest : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (oldPatch : PolynomialPatch (Fin nX) s (D + Erest)) (F : oldPatch.LowestLayerModel m)
    (outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {p pRelative Bstruct knob pPrep pLate precisionBudget : ℝ} {Rrank : ℕ}
    (hheight : prep.PreparedHeights pPrep Rrank) (hsize : prep.Sized D (m * D))
    (hms : m ≤ s) (hs : 1 ≤ s) (hnX : 0 < nX)
    (hp : 2 ≤ p) (hpPrep : 0 ≤ pPrep) (hRank : 1 ≤ Rrank)
    (hPrepLate : pPrep ≤ pLate) (hRankLate : (Rrank : ℝ) ≤ Real.exp pLate)
    (hCapLate : (preparationCoordinateCap (max m s) D (s * D) : ℝ) ≤ pLate)
    (hprimitive : 1 ≤ Cprimitive) (hknob : 0 ≤ knob)
    (hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (hBrelative : 6 * pRelative + 35 ≤ Bstruct)
    (hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (hnXp : (nX : ℝ) ≤ p)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (N : Fin nX → ℕ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
      (Rrank : ℝ) (prep j).space (prep j).poly)
    (hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (hSourceRank : Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (Rrank : ℝ))
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      prep.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (herr : ∀ x ∈ integerBox N, ∀ i,
      |eval (fun z => (x z : ℝ)) err i| ≤ Real.exp (-precisionBudget))
    {n₀ stage d₀ : ℕ} {discount : ℝ} {childCutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount childCutoff childCost)
    {a Λ initialCost : ℝ}
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hOldComplexity : relativePatchComplexity oldPatch ≤ p)
    (hDpos : 0 < D) (hrest : ∀ i : Fin Erest, m < oldPatch.weight (i.natAdd D))
    (hOldStage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a oldPatch)
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hchildCost : 0 ≤ childCost (pRelative + 2))
    (hCost : childCost (pRelative + 2) ≤ initialCost)
    (H Lmin Qgood : ℕ) (hHLmin : H ≤ Lmin)
    (hHcut : Real.exp (childCutoff (pRelative + 2)) ≤ (H : ℝ))
    (hHcost : (H : ℝ) ≤ Real.exp initialCost)
    (hLmin : (Lmin : ℝ) ≤ Real.exp knob)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp knob)
    (data :
      let q := max m s
      let M := preparationCoordinateCap q D (s * D)
      let Jalloc := modularInitialBlockCount q (nX + q * M)
      let G := EnlargedPreparedCommonKernel q Jalloc
      let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
        (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
      (prep.pad q).CanonicalSamplerData Vars M pLate) :
    preparedCanonicalInitializedRelativeSourceDataConclusion
      (nX := nX) (m := m) (s := s) (D := D)
      (Erest := Erest) (prep := prep) (oldPatch := oldPatch) (F := F)
      (outerDepth := outerDepth) (innerDepth := innerDepth) (e := e) (Cprimitive := Cprimitive)
      (Cdirect := Cdirect) (extra := extra) (p := p) (pRelative := pRelative)
      (Bstruct := Bstruct) (knob := knob) (pPrep := pPrep) (pLate := pLate)
      (precisionBudget := precisionBudget) (Rrank := Rrank) (hheight := hheight) (_hsize := hsize)
      (_hms := hms) (_hs := hs) (_hnX := hnX) (_hp := hp)
      (_hpPrep := hpPrep) (_hRank := hRank) (_hPrepLate := hPrepLate) (_hRankLate := hRankLate)
      (_hCapLate := hCapLate) (_hprimitive := hprimitive) (_hknob := hknob) (_hstructure := hstructure)
      (_hBrelative := hBrelative) (_hprecision := hprecision) (_hnXp := hnXp) (_hprofile := hprofile)
      (_hcutoff := hcutoff) (N := N) (_hrank := hrank) (_hN := hN)
      (_hSourceRank := hSourceRank) (ip := ip) (_hip := hip) (c₀ := c₀)
      (err := err) (_hprepare := hprepare) (_herr := herr) (n₀ := n₀)
      (stage := stage) (d₀ := d₀) (discount := discount) (childCutoff := childCutoff)
      (childCost := childCost) (_ih := ih) (a := a) (Λ := Λ)
      (initialCost := initialCost) (_ha := ha) (_haΛ := haΛ) (_hΛ := hΛ)
      (_habsolute := habsolute) (_hOldComplexity := hOldComplexity) (_hDpos := hDpos) (_hrest := hrest)
      (_hOldStage := hOldStage) (f := f) (_hf := hf) (_hfree := hfree)
      (_hscore := hscore) (_hdiscount := hdiscount) (_hchildCost := hchildCost) (_hCost := hCost)
      (H := H) (Lmin := Lmin) (Qgood := Qgood) (_hHLmin := hHLmin)
      (_hHcut := hHcut) (_hHcost := hHcost) (_hLmin := hLmin) (_hQgood := hQgood)
      (_hQexp := hQexp)
      (data := data) :=
  have hScalar := preparedCanonicalRelative_scalarInputs prep hsize hms hp hstructure hBrelative
  have hInputs := preparedCanonicalRelative_initializerInputs oldPatch prep hsize hms hp
    hstructure hprecision hOldComplexity ha habsolute
  have hPhysicalSize := preparedCanonicalRelativeSourceRequired_physicalSize
    prep s outerDepth innerDepth e Cprimitive Cdirect extra N hs hScalar.hB hScalar.hp0
    hScalar.hpSource hnXp hN
  have hFloors := preparedCanonicalRelativeLiteralRequired_floors prep s outerDepth innerDepth
    e Cprimitive Cdirect extra Bstruct p knob N (Rrank : ℝ) hN hSourceRank
  preparedCanonicalInitializedRelativeSourceCore
      (nX := nX) (m := m) (s := s) (D := D)
      (Erest := Erest) (prep := prep) (oldPatch := oldPatch) (F := F)
      (outerDepth := outerDepth) (innerDepth := innerDepth) (e := e) (Cprimitive := Cprimitive)
      (Cdirect := Cdirect) (extra := extra) (p := p) (pRelative := pRelative)
      (Bstruct := Bstruct) (knob := knob) (pPrep := pPrep) (pLate := pLate)
      (precisionBudget := precisionBudget) (Rrank := Rrank) (hheight := hheight) (hsize := hsize)
      (hms := hms) (hs := hs) (hnX := hnX) (hp := hp)
      (hpPrep := hpPrep) (hRank := hRank) (hPrepLate := hPrepLate) (hRankLate := hRankLate)
      (hCapLate := hCapLate) (hprimitive := hprimitive) (hknob := hknob) (hstructure := hstructure)
      (hBrelative := hBrelative) (hprecision := hprecision) (hnXp := hnXp) (hprofile := hprofile)
      (hcutoff := hcutoff) (N := N) (hrank := hrank) (hN := hN)
      (hSourceRank := hSourceRank) (ip := ip) (hip := hip) (c₀ := c₀)
      (err := err) (hprepare := hprepare) (herr := herr) (n₀ := n₀)
      (stage := stage) (d₀ := d₀) (discount := discount) (childCutoff := childCutoff)
      (childCost := childCost) (ih := ih) (a := a) (Λ := Λ)
      (initialCost := initialCost) (ha := ha) (haΛ := haΛ) (hΛ := hΛ)
      (habsolute := habsolute) (hOldComplexity := hOldComplexity) (hDpos := hDpos) (hrest := hrest)
      (hOldStage := hOldStage) (f := f) (hf := hf) (hfree := hfree)
      (hscore := hscore) (hdiscount := hdiscount) (hchildCost := hchildCost) (hCost := hCost)
      (H := H) (Lmin := Lmin) (Qgood := Qgood) (hHLmin := hHLmin)
      (hHcut := hHcut) (hHcost := hHcost) (hLmin := hLmin) (hQgood := hQgood)
      (hQexp := hQexp)
      (data := data)
      (hScalar := hScalar) (hInputs := hInputs) (hPhysicalSize := hPhysicalSize)
      (hNliteral := hFloors.1) (hRankLiteral := hFloors.2)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection integerBox
  RankPreparationFamily.PreparedHeights.canonicalPaddedSamplerData
  preparedFiniteNestedSourceRequiredLog

theorem exists_preparedCanonicalInitializedRelativeSource_of_data
    {nX m s D Erest : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (oldPatch : PolynomialPatch (Fin nX) s (D + Erest)) (F : oldPatch.LowestLayerModel m)
    (outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {p pRelative Bstruct knob pPrep pLate precisionBudget : ℝ} {Rrank : ℕ}
    (hheight : prep.PreparedHeights pPrep Rrank) (hsize : prep.Sized D (m * D))
    (hms : m ≤ s) (hs : 1 ≤ s) (hnX : 0 < nX)
    (hp : 2 ≤ p) (hpPrep : 0 ≤ pPrep) (hRank : 1 ≤ Rrank)
    (hPrepLate : pPrep ≤ pLate) (hRankLate : (Rrank : ℝ) ≤ Real.exp pLate)
    (hCapLate : (preparationCoordinateCap (max m s) D (s * D) : ℝ) ≤ pLate)
    (hprimitive : 1 ≤ Cprimitive) (hknob : 0 ≤ knob)
    (hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (hBrelative : 6 * pRelative + 35 ≤ Bstruct)
    (hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (hnXp : (nX : ℝ) ≤ p)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (N : Fin nX → ℕ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
      (Rrank : ℝ) (prep j).space (prep j).poly)
    (hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (hSourceRank : Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (Rrank : ℝ))
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      prep.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (herr : ∀ x ∈ integerBox N, ∀ i,
      |eval (fun z => (x z : ℝ)) err i| ≤ Real.exp (-precisionBudget))
    {n₀ stage d₀ : ℕ} {discount : ℝ} {childCutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount childCutoff childCost)
    {a Λ initialCost : ℝ}
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hOldComplexity : relativePatchComplexity oldPatch ≤ p)
    (hDpos : 0 < D) (hrest : ∀ i : Fin Erest, m < oldPatch.weight (i.natAdd D))
    (hOldStage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a oldPatch)
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hchildCost : 0 ≤ childCost (pRelative + 2))
    (hCost : childCost (pRelative + 2) ≤ initialCost)
    (H Lmin Qgood : ℕ) (hHLmin : H ≤ Lmin)
    (hHcut : Real.exp (childCutoff (pRelative + 2)) ≤ (H : ℝ))
    (hHcost : (H : ℝ) ≤ Real.exp initialCost)
    (hLmin : (Lmin : ℝ) ≤ Real.exp knob)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp knob)
    (data :
      let q := max m s
      let M := preparationCoordinateCap q D (s * D)
      let Jalloc := modularInitialBlockCount q (nX + q * M)
      let G := EnlargedPreparedCommonKernel q Jalloc
      let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
        (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
      (prep.pad q).CanonicalSamplerData Vars M pLate) :
    preparedCanonicalInitializedRelativeSourceDataConclusion
      (nX := nX) (m := m) (s := s) (D := D)
      (Erest := Erest) (prep := prep) (oldPatch := oldPatch) (F := F)
      (outerDepth := outerDepth) (innerDepth := innerDepth) (e := e) (Cprimitive := Cprimitive)
      (Cdirect := Cdirect) (extra := extra) (p := p) (pRelative := pRelative)
      (Bstruct := Bstruct) (knob := knob) (pPrep := pPrep) (pLate := pLate)
      (precisionBudget := precisionBudget) (Rrank := Rrank) (hheight := hheight) (_hsize := hsize)
      (_hms := hms) (_hs := hs) (_hnX := hnX) (_hp := hp)
      (_hpPrep := hpPrep) (_hRank := hRank) (_hPrepLate := hPrepLate) (_hRankLate := hRankLate)
      (_hCapLate := hCapLate) (_hprimitive := hprimitive) (_hknob := hknob) (_hstructure := hstructure)
      (_hBrelative := hBrelative) (_hprecision := hprecision) (_hnXp := hnXp) (_hprofile := hprofile)
      (_hcutoff := hcutoff) (N := N) (_hrank := hrank) (_hN := hN)
      (_hSourceRank := hSourceRank) (ip := ip) (_hip := hip) (c₀ := c₀)
      (err := err) (_hprepare := hprepare) (_herr := herr) (n₀ := n₀)
      (stage := stage) (d₀ := d₀) (discount := discount) (childCutoff := childCutoff)
      (childCost := childCost) (_ih := ih) (a := a) (Λ := Λ)
      (initialCost := initialCost) (_ha := ha) (_haΛ := haΛ) (_hΛ := hΛ)
      (_habsolute := habsolute) (_hOldComplexity := hOldComplexity) (_hDpos := hDpos) (_hrest := hrest)
      (_hOldStage := hOldStage) (f := f) (_hf := hf) (_hfree := hfree)
      (_hscore := hscore) (_hdiscount := hdiscount) (_hchildCost := hchildCost) (_hCost := hCost)
      (H := H) (Lmin := Lmin) (Qgood := Qgood) (_hHLmin := hHLmin)
      (_hHcut := hHcut) (_hHcost := hHcost) (_hLmin := hLmin) (_hQgood := hQgood)
      (_hQexp := hQexp)
      (data := data) :=
  preparedCanonicalInitializedRelativeSourceDataProof
      (nX := nX) (m := m) (s := s) (D := D)
      (Erest := Erest) (prep := prep) (oldPatch := oldPatch) (F := F)
      (outerDepth := outerDepth) (innerDepth := innerDepth) (e := e) (Cprimitive := Cprimitive)
      (Cdirect := Cdirect) (extra := extra) (p := p) (pRelative := pRelative)
      (Bstruct := Bstruct) (knob := knob) (pPrep := pPrep) (pLate := pLate)
      (precisionBudget := precisionBudget) (Rrank := Rrank) (hheight := hheight) (hsize := hsize)
      (hms := hms) (hs := hs) (hnX := hnX) (hp := hp)
      (hpPrep := hpPrep) (hRank := hRank) (hPrepLate := hPrepLate) (hRankLate := hRankLate)
      (hCapLate := hCapLate) (hprimitive := hprimitive) (hknob := hknob) (hstructure := hstructure)
      (hBrelative := hBrelative) (hprecision := hprecision) (hnXp := hnXp) (hprofile := hprofile)
      (hcutoff := hcutoff) (N := N) (hrank := hrank) (hN := hN)
      (hSourceRank := hSourceRank) (ip := ip) (hip := hip) (c₀ := c₀)
      (err := err) (hprepare := hprepare) (herr := herr) (n₀ := n₀)
      (stage := stage) (d₀ := d₀) (discount := discount) (childCutoff := childCutoff)
      (childCost := childCost) (ih := ih) (a := a) (Λ := Λ)
      (initialCost := initialCost) (ha := ha) (haΛ := haΛ) (hΛ := hΛ)
      (habsolute := habsolute) (hOldComplexity := hOldComplexity) (hDpos := hDpos) (hrest := hrest)
      (hOldStage := hOldStage) (f := f) (hf := hf) (hfree := hfree)
      (hscore := hscore) (hdiscount := hdiscount) (hchildCost := hchildCost) (hCost := hCost)
      (H := H) (Lmin := Lmin) (Qgood := Qgood) (hHLmin := hHLmin)
      (hHcut := hHcut) (hHcost := hHcost) (hLmin := hLmin) (hQgood := hQgood)
      (hQexp := hQexp)
      (data := data)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection integerBox
  RankPreparationFamily.PreparedHeights.canonicalPaddedSamplerData

set_option maxHeartbeats 950000 in
theorem exists_preparedCanonicalInitializedRelativeSource
    {nX m s D Erest : ℕ} (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    (oldPatch : PolynomialPatch (Fin nX) s (D + Erest)) (F : oldPatch.LowestLayerModel m)
    (outerDepth innerDepth e Cprimitive Cdirect extra : ℕ)
    {p pRelative Bstruct knob pPrep pLate precisionBudget : ℝ} {Rrank : ℕ}
    (hheight : prep.PreparedHeights pPrep Rrank) (hsize : prep.Sized D (m * D))
    (hms : m ≤ s) (hs : 1 ≤ s) (hnX : 0 < nX)
    (hp : 2 ≤ p) (hpPrep : 0 ≤ pPrep) (hRank : 1 ≤ Rrank)
    (hPrepLate : pPrep ≤ pLate) (hRankLate : (Rrank : ℝ) ≤ Real.exp pLate)
    (hCapLate : (preparationCoordinateCap (max m s) D (s * D) : ℝ) ≤ pLate)
    (hprimitive : 1 ≤ Cprimitive) (hknob : 0 ≤ knob)
    (hstructure :
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative)
    (hBrelative : 6 * pRelative + 35 ≤ Bstruct)
    (hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (hnXp : (nX : ℝ) ≤ p)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Bstruct)
    (hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Bstruct)
    (N : Fin nX → ℕ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
      (Rrank : ℝ) (prep j).space (prep j).poly)
    (hN : ∀ i, Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (N i : ℝ))
    (hSourceRank : Real.exp (preparedCanonicalRelativeSourceRequired prep s outerDepth innerDepth
      e Cprimitive Cdirect extra Bstruct p knob) ≤ (Rrank : ℝ))
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      prep.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (herr : ∀ x ∈ integerBox N, ∀ i,
      |eval (fun z => (x z : ℝ)) err i| ≤ Real.exp (-precisionBudget))
    {n₀ stage d₀ : ℕ} {discount : ℝ} {childCutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount childCutoff childCost)
    {a Λ initialCost : ℝ}
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hOldComplexity : relativePatchComplexity oldPatch ≤ p)
    (hDpos : 0 < D) (hrest : ∀ i : Fin Erest, m < oldPatch.weight (i.natAdd D))
    (hOldStage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore N f a oldPatch)
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hchildCost : 0 ≤ childCost (pRelative + 2))
    (hCost : childCost (pRelative + 2) ≤ initialCost)
    (H Lmin Qgood : ℕ) (hHLmin : H ≤ Lmin)
    (hHcut : Real.exp (childCutoff (pRelative + 2)) ≤ (H : ℝ))
    (hHcost : (H : ℝ) ≤ Real.exp initialCost)
    (hLmin : (Lmin : ℝ) ≤ Real.exp knob)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp knob) :
    preparedCanonicalInitializedRelativeSourceConclusion
      (nX := nX) (m := m) (s := s) (D := D)
      (Erest := Erest) (prep := prep) (oldPatch := oldPatch) (F := F)
      (outerDepth := outerDepth) (innerDepth := innerDepth) (e := e) (Cprimitive := Cprimitive)
      (Cdirect := Cdirect) (extra := extra) (p := p) (pRelative := pRelative)
      (Bstruct := Bstruct) (knob := knob) (pPrep := pPrep) (pLate := pLate)
      (precisionBudget := precisionBudget) (Rrank := Rrank) (hheight := hheight) (hsize := hsize)
      (hms := hms) (_hs := hs) (_hnX := hnX) (_hp := hp)
      (hpPrep := hpPrep) (hRank := hRank) (hPrepLate := hPrepLate) (hRankLate := hRankLate)
      (hCapLate := hCapLate) (_hprimitive := hprimitive) (_hknob := hknob) (_hstructure := hstructure)
      (_hBrelative := hBrelative) (_hprecision := hprecision) (_hnXp := hnXp) (_hprofile := hprofile)
      (_hcutoff := hcutoff) (N := N) (_hrank := hrank) (_hN := hN)
      (_hSourceRank := hSourceRank) (ip := ip) (_hip := hip) (c₀ := c₀)
      (err := err) (_hprepare := hprepare) (_herr := herr) (n₀ := n₀)
      (stage := stage) (d₀ := d₀) (discount := discount) (childCutoff := childCutoff)
      (childCost := childCost) (_ih := ih) (a := a) (Λ := Λ)
      (initialCost := initialCost) (_ha := ha) (_haΛ := haΛ) (_hΛ := hΛ)
      (_habsolute := habsolute) (_hOldComplexity := hOldComplexity) (_hDpos := hDpos) (_hrest := hrest)
      (_hOldStage := hOldStage) (f := f) (_hf := hf) (_hfree := hfree)
      (_hscore := hscore) (_hdiscount := hdiscount) (_hchildCost := hchildCost) (_hCost := hCost)
      (H := H) (Lmin := Lmin) (Qgood := Qgood) (_hHLmin := hHLmin)
      (_hHcut := hHcut) (_hHcost := hHcost) (_hLmin := hLmin) (_hQgood := hQgood)
      (_hQexp := hQexp) := by
  let q := max m s
  let M := preparationCoordinateCap q D (s * D)
  let Jalloc := modularInitialBlockCount q (nX + q * M)
  let G := EnlargedPreparedCommonKernel q Jalloc
  let Vars := LayerSamplerVariables G (PreparedSamplerContinuous (prep.pad q))
    (preparedSamplerTransverse (prep.pad q)) (EnlargedPreparedCommonSamplerBlock (prep.pad q) Jalloc)
  let data := hheight.canonicalPaddedSamplerData prep Vars (Nat.le_max_left m s)
    hpPrep hRank hPrepLate hRankLate hsize (Nat.mul_le_mul_right D hms) hCapLate
  exact exists_preparedCanonicalInitializedRelativeSource_of_data
      (nX := nX) (m := m) (s := s) (D := D)
      (Erest := Erest) (prep := prep) (oldPatch := oldPatch) (F := F)
      (outerDepth := outerDepth) (innerDepth := innerDepth) (e := e) (Cprimitive := Cprimitive)
      (Cdirect := Cdirect) (extra := extra) (p := p) (pRelative := pRelative)
      (Bstruct := Bstruct) (knob := knob) (pPrep := pPrep) (pLate := pLate)
      (precisionBudget := precisionBudget) (Rrank := Rrank) (hheight := hheight) (hsize := hsize)
      (hms := hms) (hs := hs) (hnX := hnX) (hp := hp)
      (hpPrep := hpPrep) (hRank := hRank) (hPrepLate := hPrepLate) (hRankLate := hRankLate)
      (hCapLate := hCapLate) (hprimitive := hprimitive) (hknob := hknob) (hstructure := hstructure)
      (hBrelative := hBrelative) (hprecision := hprecision) (hnXp := hnXp) (hprofile := hprofile)
      (hcutoff := hcutoff) (N := N) (hrank := hrank) (hN := hN)
      (hSourceRank := hSourceRank) (ip := ip) (hip := hip) (c₀ := c₀)
      (err := err) (hprepare := hprepare) (herr := herr) (n₀ := n₀)
      (stage := stage) (d₀ := d₀) (discount := discount) (childCutoff := childCutoff)
      (childCost := childCost) (ih := ih) (a := a) (Λ := Λ)
      (initialCost := initialCost) (ha := ha) (haΛ := haΛ) (hΛ := hΛ)
      (habsolute := habsolute) (hOldComplexity := hOldComplexity) (hDpos := hDpos) (hrest := hrest)
      (hOldStage := hOldStage) (f := f) (hf := hf) (hfree := hfree)
      (hscore := hscore) (hdiscount := hdiscount) (hchildCost := hchildCost) (hCost := hCost)
      (H := H) (Lmin := Lmin) (Qgood := Qgood) (hHLmin := hHLmin)
      (hHcut := hHcut) (hHcost := hHcost) (hLmin := hLmin) (hQgood := hQgood)
      (hQexp := hQexp)
      (data := data)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ScalarNestedSourceDegreeGlobalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin 0 → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance zeroLayerNestedDegreeSiteNonempty : Nonempty A.Site := A.site_nonempty
local notation "countConstants" => degreeSourceCountConstants

variable (q outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect : ℕ)
    (Bstruct gainLog stageLog Qstride Plate : ℝ)
local notation "Slots" => PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
local notation "count" => Fintype.card (LayerSamplerVariables G I n B)
local notation "pnum" => (Fintype.card G : ℝ)
local notation "seed" => candidateNestedForwardSeed exponent countConstants innerDepth
local notation "native" => preparedFiniteNestedSourceNative q G count (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants
    Bstruct pnum Qstride gainLog stageLog Plate
local notation "slotSeed" => preparedFiniteNestedForwardAllDegreeSeed exponent countConstants Bstruct
local notation "slotStage" => preparedFiniteNestedForwardAllDegreeStage
local notation "slotDegree" => preparedFiniteNestedForwardAllDegreeDegree
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

noncomputable def zeroLayerNestedDegreeSourceProfile
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ q) (hdepth : degree ≤ innerDepth)
    (hFrontExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hInnerExponent : allocatedCandidateForwardScheduleExponent degree 0 Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent q
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hInnerSlice : allocatedCandidateStageSliceExponent degree 0 Cprimitive ≤ Cslice)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (hX : (Fintype.card X : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1)
    {surplus L : ℝ} (hsurplus : 0 < surplus) (hsurplus1 : surplus ≤ 1)
    (htrim : τ = unconditionedSpatialTrimFraction (Fintype.card X) surplus)
    (hN : ∀ i, unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B U b S) τ L ≤ (N i : ℝ))
    (hNative : ∀ k : Slots, A.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (preparedFiniteNestedForwardFixedCenterThreshold exponent countConstants Bstruct gainLog stageLog k))
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ)) :
    A.DegreeSourceProfile degree p e := by
  have hA : 2 ≤ exponent :=
    (preparedFiniteForwardFrontProfileExponent_two_le e).trans hFrontExponent
  have hseed0 (o : ℕ) : 0 ≤ seed o Bstruct :=
    candidateNestedForwardSeed_nonneg exponent countConstants innerDepth o hBstruct
  have hseed (o : ℕ) : Bstruct ≤ seed o Bstruct :=
    le_candidateNestedForwardSeed exponent countConstants innerDepth o hA hBstruct
  have hvariables : (count : ℝ) ≤ Bstruct := by
    simpa only [zeroLayerVariables_card] using hG
  have htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ Bstruct := by
    simpa using hX
  let kFront : Slots := (outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false)
  have hfrontDetection := hNative kFront
  simp only [kFront, preparedFiniteNestedForwardAllDegreeStage_slot,
    preparedFiniteNestedForwardAllDegreeDegree_slot,
    preparedFiniteNestedForwardAllDegreeIsDirect_slot, Fin.val_zero,
    preparedFiniteForwardParameter_zero, preparedFiniteForwardPairedSourcePrecision_model,
    preparedFiniteNestedSourceNative, preparedFiniteNestedSourceMaster_front,
    preparedFiniteNestedForwardFixedCenterThreshold, preparedFiniteNestedForwardAllDegreeSeed] at hfrontDetection
  let front := A.zeroLayerForwardFrontSourceProfile q cutoff exponent Cslice Cdirect
    countConstants hFrontExponent hCslice hSliceExponent (hdegree.trans hcutoff)
    (hseed0 _) hpFront ⟨hg.1, hg.2.trans (hseed _)⟩ ⟨hs.1, hs.2.trans (hseed _)⟩
    ⟨hBstruct, hseed _⟩ ⟨Nat.cast_nonneg _, hG.trans (hseed _)⟩
    ⟨hBstruct, hseed _⟩ ⟨hQstride.1, hQstride.2.trans (hseed _)⟩
    (hvariables.trans (hseed _)) (hX.trans (hseed _)) (hG.trans (hseed _))
    hξ hsurplus hsurplus1 htrim hN hfrontDetection
  have hinnerDetection : ∀ r < degree, A.NativeDetection r
      ((preparedFiniteForwardParameter exponent countConstants r (seed outerInner.val Bstruct) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true
            (seed outerInner.val Bstruct) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants r (seed outerInner.val Bstruct))))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q r) (r + 1)
        (preparedFiniteForwardActualLocalMaster q G count (Fintype.card X)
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
      preparedFiniteNestedSourceMaster_direct, preparedFiniteNestedForwardFixedCenterThreshold,
      preparedFiniteNestedForwardAllDegreeSeed] using
        hNative (outerInner, ⟨r, hi⟩, ⟨r, hd⟩, true)
  let rankThreshold := Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
    (seed outerInner.val Bstruct))
  let inner := preparedFiniteForwardActualResourceLayerInnerSourceProfile A q degree cutoff exponent
    Cprimitive Cslice Cdirect (seed outerInner.val Bstruct) gainLog stageLog Bstruct pnum
    Bstruct Qstride Plate rankThreshold (hseed0 _)
    ⟨hg.1, hg.2.trans (hseed _)⟩ ⟨hs.1, hs.2.trans (hseed _)⟩ hprimitive hdegree hcutoff
    ⟨hBstruct, hseed _⟩ ⟨Nat.cast_nonneg _, hG.trans (hseed _)⟩
    ⟨hBstruct, hseed _⟩ ⟨hQstride.1, hQstride.2.trans (hseed _)⟩
    (hG.trans (hseed _)) hInnerExponent hInnerSlice hinnerDetection
    (htags.trans (hseed _)) (by simpa using hseed0 outerInner.val)
    (hvariables.trans (hseed _)) hsize le_rfl (fun j => Fin.elim0 j)
  have hstrong : ∀ r < degree, A.NativeDetection r
      (allocatedCandidateStageSlice degree 0 inner.Cprimitive
        (preparedFiniteForwardParameter inner.scheduleExponent countConstants r inner.x))
      (inner.pTest r) (inner.sourceNative r) (Real.exp (-(seed outerInner.val Bstruct)) / 2) := by
    intro r hr
    have hb0 : 0 ≤ preparedFiniteForwardParameter exponent countConstants r
        (seed outerInner.val Bstruct) :=
      preparedFiniteForwardParameter_nonneg exponent countConstants r (hseed0 _)
    have hCtwo : 2 ≤ Cslice :=
      (allocatedCandidateStageSlice_bounds degree 0 Cprimitive hb0).1.trans hInnerSlice
    have hslice : allocatedCandidateStageSlice degree 0 Cprimitive
        (preparedFiniteForwardParameter exponent countConstants r (seed outerInner.val Bstruct)) ≤
        (preparedFiniteForwardParameter exponent countConstants r (seed outerInner.val Bstruct) + Cslice) ^ Cslice := by
      unfold allocatedCandidateStageSlice
      apply (pow_le_pow_left₀ (add_nonneg hb0 (Nat.cast_nonneg _))
        (add_le_add le_rfl (Nat.cast_le.mpr hInnerSlice)) _).trans
      exact pow_le_pow_right₀ (by
        have hCtwoReal : (2 : ℝ) ≤ Cslice := Nat.cast_le.mpr hCtwo
        linarith only [hb0, hCtwoReal]) hInnerSlice
    exact AllocatedExternalCandidateSampler.NativeDetection.mono_tests A
      (hinnerDetection r hr) hslice le_rfl
      (preparedFiniteForwardFixedCenterThreshold_le_seed_half exponent countConstants r
        hA (hseed0 _) hg.1 hs.1)
  let innerStrong := inner.with_gain_detection (seed outerInner.val Bstruct)
    (hg.2.trans (hseed _)) le_rfl (fun _ => Real.exp (-(seed outerInner.val Bstruct)) / 2)
    (fun _ _ => div_nonneg (Real.exp_nonneg _) (by norm_num)) (fun _ _ => le_rfl) hstrong
  have hτ : τ ≤ 1 := by
    rw [htrim]
    exact (unconditionedSpatialTrimFraction_bounds (Fintype.card X) hsurplus hsurplus1).2.1.trans (by norm_num)
  exact A.zeroLayerDegreeSourceProfile front innerStrong hpInner hτ

noncomputable def zeroLayerNestedDegreeSourceProfile_of_exponent
    (extra : ℕ) (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ q) (hdepth : degree ≤ innerDepth)
    (hExponent : preparedFiniteNestedResourceLayerSourceExponent 0 q cutoff e
      Cprimitive Cdirect extra ≤ exponent) :=
  let he := preparedFiniteNestedResourceLayerSourceExponent_bounds 0 q cutoff e
    Cprimitive Cdirect extra exponent hExponent
  let hc := preparedFiniteNestedResourceLayerSourceSliceExponent_bounds 0 cutoff Cprimitive
  A.zeroLayerNestedDegreeSourceProfile q outerDepth innerDepth cutoff exponent Cprimitive
    (preparedFiniteNestedSourceSliceExponent 0 cutoff Cprimitive) Cdirect
    Bstruct gainLog stageLog Qstride Plate outerFront outerInner
    (p := p) hdegree hcutoff hdepth he.2.2.1 (he.2.2.2.2 degree hdegree)
    hc.1 he.2.2.2.1 (hc.2 degree hdegree)

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin 0 → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance zeroLayerNestedDegreeScalarsSiteNonempty : Nonempty A.Site := A.site_nonempty
local notation "countConstants" => degreeSourceCountConstants

variable (q outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect : ℕ)
    (Bstruct gainLog stageLog Qstride Plate : ℝ)
local notation "Slots" => PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
local notation "count" => Fintype.card (LayerSamplerVariables G I n B)
local notation "pnum" => (Fintype.card G : ℝ)
local notation "seed" => candidateNestedForwardSeed exponent countConstants innerDepth
local notation "native" => preparedFiniteNestedSourceNative q G count (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants
    Bstruct pnum Qstride gainLog stageLog Plate
local notation "slotSeed" => preparedFiniteNestedForwardAllDegreeSeed exponent countConstants Bstruct
local notation "slotStage" => preparedFiniteNestedForwardAllDegreeStage
local notation "slotDegree" => preparedFiniteNestedForwardAllDegreeDegree
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

theorem exists_zeroLayerNestedDegreeSourceProfile_scalars
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ q) (hdepth : degree ≤ innerDepth)
    (hFrontExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hInnerExponent : allocatedCandidateForwardScheduleExponent degree 0 Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent q
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hInnerSlice : allocatedCandidateStageSliceExponent degree 0 Cprimitive ≤ Cslice)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (hX : (Fintype.card X : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1)
    {surplus L : ℝ} (hsurplus : 0 < surplus) (hsurplus1 : surplus ≤ 1)
    (htrim : τ = unconditionedSpatialTrimFraction (Fintype.card X) surplus)
    (hN : ∀ i, unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B U b S) τ L ≤ (N i : ℝ))
    (hNative : ∀ k : Slots, A.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (preparedFiniteNestedForwardFixedCenterThreshold exponent countConstants Bstruct gainLog stageLog k))
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ)) :
    ∃ P : A.DegreeSourceProfile degree p e,
      P.inner.x = seed outerInner.val Bstruct ∧
      P.inner.gainLog = seed outerInner.val Bstruct ∧
      P.front.u = preparedFiniteForwardModelPrecision exponent countConstants 0
        (seed outerFront.val Bstruct) gainLog stageLog ∧
      P.front.pModel = preparedFiniteForwardWork exponent countConstants 0
        (seed outerFront.val Bstruct) ∧
      P.front.nativeBudget = native
        ((outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false) : Slots) := by
  let P := A.zeroLayerNestedDegreeSourceProfile q outerDepth innerDepth cutoff exponent Cprimitive
    Cslice Cdirect Bstruct gainLog stageLog Qstride Plate outerFront outerInner
    hdegree hcutoff hdepth hFrontExponent hInnerExponent hCslice hSliceExponent hInnerSlice
    hprimitive hBstruct hg hs hQstride hG hX hpFront hpInner hξ hsurplus hsurplus1 htrim hN
    hNative hsize
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [P, zeroLayerNestedDegreeSourceProfile, zeroLayerDegreeSourceProfile,
    zeroLayerForwardFrontSourceProfile, preparedFiniteForwardFrontSourceProfile,
    preparedFixedCenterFrontSourceProfile, InnerSourceProfile.with_gain_detection,
    InnerSourceProfile.raise_gain, preparedFiniteForwardActualResourceLayerInnerSourceProfile,
    preparedFiniteForwardResourceLayerInnerSourceProfile,
    preparedFiniteNestedSourceNative, preparedFiniteNestedForwardAllDegreeDegree_slot,
    preparedFiniteNestedSourceMaster_front]

theorem exists_zeroLayerNestedDegreeSourceProfile_of_exponent_scalars
    (extra : ℕ) (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ q) (hdepth : degree ≤ innerDepth)
    (hExponent : preparedFiniteNestedResourceLayerSourceExponent 0 q cutoff e
      Cprimitive Cdirect extra ≤ exponent)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (hX : (Fintype.card X : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1)
    {surplus L : ℝ} (hsurplus : 0 < surplus) (hsurplus1 : surplus ≤ 1)
    (htrim : τ = unconditionedSpatialTrimFraction (Fintype.card X) surplus)
    (hN : ∀ i, unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B U b S) τ L ≤ (N i : ℝ))
    (hNative : ∀ k : Slots, A.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + (preparedFiniteNestedSourceSliceExponent 0 cutoff Cprimitive)) ^
        (preparedFiniteNestedSourceSliceExponent 0 cutoff Cprimitive))
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (preparedFiniteNestedForwardFixedCenterThreshold exponent countConstants Bstruct gainLog stageLog k))
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ)) :
    ∃ P : A.DegreeSourceProfile degree p e,
      P.inner.x = seed outerInner.val Bstruct ∧
      P.inner.gainLog = seed outerInner.val Bstruct ∧
      P.front.u = preparedFiniteForwardModelPrecision exponent countConstants 0
        (seed outerFront.val Bstruct) gainLog stageLog ∧
      P.front.pModel = preparedFiniteForwardWork exponent countConstants 0
        (seed outerFront.val Bstruct) ∧
      P.front.nativeBudget = native
        ((outerFront, 0, ⟨degree, Nat.lt_succ_of_le hdegree⟩, false) : Slots) := by
  have he := preparedFiniteNestedResourceLayerSourceExponent_bounds 0 q cutoff e
    Cprimitive Cdirect extra exponent hExponent
  have hc := preparedFiniteNestedResourceLayerSourceSliceExponent_bounds 0 cutoff Cprimitive
  exact A.exists_zeroLayerNestedDegreeSourceProfile_scalars q outerDepth innerDepth cutoff exponent
    Cprimitive (preparedFiniteNestedSourceSliceExponent 0 cutoff Cprimitive) Cdirect
    Bstruct gainLog stageLog Qstride Plate outerFront outerInner
    hdegree hcutoff hdepth he.2.2.1 (he.2.2.2.2 degree hdegree)
    hc.1 he.2.2.2.1 (hc.2 degree hdegree)
    hprimitive hBstruct hg hs hQstride hG hX hpFront hpInner hξ hsurplus hsurplus1 htrim hN
    hNative hsize

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin 0 → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance zeroLayerNestedDegreeFullScalarsSiteNonempty : Nonempty A.Site := A.site_nonempty
local notation "countConstants" => degreeSourceCountConstants

variable (q outerDepth innerDepth cutoff exponent Cprimitive Cslice Cdirect : ℕ)
    (Bstruct gainLog stageLog Qstride Plate : ℝ)
local notation "Slots" => PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
local notation "count" => Fintype.card (LayerSamplerVariables G I n B)
local notation "pnum" => (Fintype.card G : ℝ)
local notation "seed" => candidateNestedForwardSeed exponent countConstants innerDepth
local notation "native" => preparedFiniteNestedSourceNative q G count (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants
    Bstruct pnum Qstride gainLog stageLog Plate
local notation "slotSeed" => preparedFiniteNestedForwardAllDegreeSeed exponent countConstants Bstruct
local notation "slotStage" => preparedFiniteNestedForwardAllDegreeStage
local notation "slotDegree" => preparedFiniteNestedForwardAllDegreeDegree
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

theorem exists_zeroLayerNestedDegreeSourceProfile_full_scalars
    (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ q) (hdepth : degree ≤ innerDepth)
    (hFrontExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hInnerExponent : allocatedCandidateForwardScheduleExponent degree 0 Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent q
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hInnerSlice : allocatedCandidateStageSliceExponent degree 0 Cprimitive ≤ Cslice)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (hX : (Fintype.card X : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1)
    {surplus L : ℝ} (hsurplus : 0 < surplus) (hsurplus1 : surplus ≤ 1)
    (htrim : τ = unconditionedSpatialTrimFraction (Fintype.card X) surplus)
    (hN : ∀ i, unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B U b S) τ L ≤ (N i : ℝ))
    (hNative : ∀ k : Slots, A.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (preparedFiniteNestedForwardFixedCenterThreshold exponent countConstants Bstruct gainLog stageLog k))
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ)) :
    ∃ P : A.DegreeSourceProfile degree p e,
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
      P.inner.Csource = preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent q
          (preparedFiniteForwardDetectorPolynomial cutoff)) := by
  let P := A.zeroLayerNestedDegreeSourceProfile q outerDepth innerDepth cutoff exponent Cprimitive
    Cslice Cdirect Bstruct gainLog stageLog Qstride Plate outerFront outerInner
    hdegree hcutoff hdepth hFrontExponent hInnerExponent hCslice hSliceExponent hInnerSlice
    hprimitive hBstruct hg hs hQstride hG hX hpFront hpInner hξ hsurplus hsurplus1 htrim hN
    hNative hsize
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [P, zeroLayerNestedDegreeSourceProfile, zeroLayerDegreeSourceProfile,
    zeroLayerForwardFrontSourceProfile, preparedFiniteForwardFrontSourceProfile,
    preparedFixedCenterFrontSourceProfile, InnerSourceProfile.with_gain_detection,
    InnerSourceProfile.raise_gain, preparedFiniteForwardActualResourceLayerInnerSourceProfile,
    preparedFiniteForwardResourceLayerInnerSourceProfile,
    preparedFiniteNestedSourceNative, preparedFiniteNestedForwardAllDegreeDegree_slot,
    preparedFiniteNestedSourceMaster_front]

theorem exists_zeroLayerNestedDegreeSourceProfile_of_exponent_full_scalars
    (extra : ℕ) (outerFront outerInner : Fin (outerDepth + 1)) {degree e : ℕ} {p : ℝ}
    (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ q) (hdepth : degree ≤ innerDepth)
    (hExponent : preparedFiniteNestedResourceLayerSourceExponent 0 q cutoff e
      Cprimitive Cdirect extra ≤ exponent)
    (hprimitive : 1 ≤ Cprimitive)
    (hBstruct : 0 ≤ Bstruct) (hg : gainLog ∈ Set.Icc 0 Bstruct)
    (hs : stageLog ∈ Set.Icc 0 Bstruct) (hQstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (hX : (Fintype.card X : ℝ) ≤ Bstruct)
    (hpFront : p ∈ Set.Icc 0 (seed outerFront.val Bstruct))
    (hpInner : p ≤ seed outerInner.val Bstruct)
    (hξ : ξ ≤ 1)
    {surplus L : ℝ} (hsurplus : 0 < surplus) (hsurplus1 : surplus ≤ 1)
    (htrim : τ = unconditionedSpatialTrimFraction (Fintype.card X) surplus)
    (hN : ∀ i, unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B U b S) τ L ≤ (N i : ℝ))
    (hNative : ∀ k : Slots, A.NativeDetection (slotDegree k)
      ((preparedFiniteForwardParameter exponent countConstants (slotStage k).val (slotSeed k) + (preparedFiniteNestedSourceSliceExponent 0 cutoff Cprimitive)) ^
        (preparedFiniteNestedSourceSliceExponent 0 cutoff Cprimitive))
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants
            (slotStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
            (slotSeed k) gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants (slotStage k).val (slotSeed k))))
      (native k)
      (preparedFiniteNestedForwardFixedCenterThreshold exponent countConstants Bstruct gainLog stageLog k))
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree
      (seed outerInner.val Bstruct)) ≤ (N i : ℝ)) :
    ∃ P : A.DegreeSourceProfile degree p e,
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
      P.inner.Csource = preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent q
          (preparedFiniteForwardDetectorPolynomial cutoff)) := by
  have he := preparedFiniteNestedResourceLayerSourceExponent_bounds 0 q cutoff e
    Cprimitive Cdirect extra exponent hExponent
  have hc := preparedFiniteNestedResourceLayerSourceSliceExponent_bounds 0 cutoff Cprimitive
  exact A.exists_zeroLayerNestedDegreeSourceProfile_full_scalars q outerDepth innerDepth cutoff exponent
    Cprimitive (preparedFiniteNestedSourceSliceExponent 0 cutoff Cprimitive) Cdirect
    Bstruct gainLog stageLog Qstride Plate outerFront outerInner
    hdegree hcutoff hdepth he.2.2.1 (he.2.2.2.2 degree hdegree)
    hc.1 he.2.2.2.1 (hc.2 degree hdegree)
    hprimitive hBstruct hg hs hQstride hG hX hpFront hpInner hξ hsurplus hsurplus1 htrim hN
    hNative hsize

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel AllocatedExternalCandidateSampler
open scoped Classical BigOperators NNReal TensorProduct

def PreparedScalarNestedPowerDegreeProfiles
    (s outerDepth innerDepth exponent Cprimitive Cdirect : ℕ)
    (entropies : Fin (s + 1) → ℕ)
    (basePower earlyExponent latePower sizeExponent : ℕ) : Prop :=
  ∀ {nX : ℕ} {p : ℝ}, 2 ≤ p → (nX : ℝ) ≤ p →
    ∀ {I₀ J₀ : Fin 0 → Type} [∀ j, Fintype (I₀ j)] [∀ j, Fintype (J₀ j)]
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
      {center₀ : CoefficientTorus
        (K := LayerSamplerVariables (Fin (scalarNativeDimension s)) I₀ n₀ B₀) U₀}
      [∀ j, IsZLattice ℝ
        (latticeSection (standardEuclideanLattice (J₀ j)) (euclideanSubspace (U₀ j)))]
      (A₀ : AllocatedExternalCandidateSampler B₀ U₀ b₀ S₀ hb₀ o₀ hR₀ hσ₀
        N poly₀ hmem₀ τ ξ₀ (fun _ : Fin nX => 1) {0} center₀),
      ξ₀ ≤ 1 →
      τ = unconditionedSpatialTrimFraction nX (Real.exp (-p)) →
      Real.exp ((p + 2) ^ earlyExponent) ≤ S₀.value →
      (S₀.value : ℝ) ≤ Real.exp ((p + 2) ^ latePower) →
      (∀ i, Real.exp ((p + 2) ^ sizeExponent) ≤ (N i : ℝ)) →
      let Bstruct := (p + 2) ^ basePower
      let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth s
      let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
      let stage : K → ℕ := fun k => (preparedFiniteNestedForwardAllDegreeStage k).val
      let seed : K → ℝ := preparedFiniteNestedForwardAllDegreeSeed exponent degreeSourceCountConstants Bstruct
      let sourceU := fun k : K => preparedFiniteForwardPairedSourcePrecision exponent Cdirect
        degreeSourceCountConstants (stage k) (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (seed k) Bstruct Bstruct
      let modelLog := fun k : K => preparedFiniteForwardWork exponent degreeSourceCountConstants
        (stage k) (seed k)
      let Cslice := preparedFiniteNestedSourceSliceExponent 0 s Cprimitive
      let sliceLog := fun k : K =>
        (preparedFiniteForwardParameter exponent degreeSourceCountConstants (stage k) (seed k) + Cslice) ^ Cslice
      let α := preparedFiniteNestedForwardFixedCenterThreshold exponent degreeSourceCountConstants
        Bstruct Bstruct Bstruct
      let Pdetect := preparedFiniteForwardDetectorPolynomial s
      let outerSeed := candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth
      ∃ Plate : ℝ, 0 ≤ Plate ∧
        (∀ k : K, A₀.NativeDetection (degree k) (sliceLog k)
          (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
          (preparedFiniteNestedSourceNative (max s 1) (Fin (scalarNativeDimension s))
            (scalarNativeDimension s) nX Pdetect exponent Cdirect degreeSourceCountConstants
            Bstruct (scalarNativeDimension s) 0 Bstruct Bstruct Plate k) (α k)) ∧
        (∀ (outer : Fin (outerDepth + 1)) (degree : Fin (s + 1)) (i : Fin nX),
          Real.exp (preparedFiniteForwardCumulative exponent degreeSourceCountConstants degree.val
            (outerSeed outer.val Bstruct)) ≤ (N i : ℝ)) ∧
        ∀ (entropySlot : Fin (s + 1)) (outerFront outerInner : Fin (outerDepth + 1)),
          outerFront ≤ outerInner → ∀ (d : ℕ) (hd : d ≤ s) (pNorm : ℝ),
          pNorm ∈ Set.Icc 0 (outerSeed outerFront.val Bstruct) →
          ∃ P : A₀.DegreeSourceProfile d pNorm (entropies entropySlot),
            P.inner.x = outerSeed outerInner.val Bstruct ∧
            P.inner.gainLog = outerSeed outerInner.val Bstruct ∧
            P.front.u = preparedFiniteForwardModelPrecision exponent degreeSourceCountConstants 0
              (outerSeed outerFront.val Bstruct) Bstruct Bstruct ∧
            P.front.pModel = preparedFiniteForwardWork exponent degreeSourceCountConstants 0
              (outerSeed outerFront.val Bstruct) ∧
            P.front.nativeBudget = preparedFiniteNestedSourceNative (max s 1)
              (Fin (scalarNativeDimension s)) (scalarNativeDimension s) nX Pdetect
              exponent Cdirect degreeSourceCountConstants Bstruct (scalarNativeDimension s) 0
              Bstruct Bstruct Plate
              ((outerFront, 0, ⟨d, Nat.lt_succ_of_le hd⟩, false) : K)

theorem exists_preparedScalarNestedPowerDegreeProfiles_of_exponent
    (s outerDepth innerDepth exponent Cprimitive Cdirect extra baseFloor : ℕ)
    (entropies : Fin (s + 1) → ℕ)
    (hA : 3 ≤ exponent) (hprimitive : 1 ≤ Cprimitive) (hdepth : s ≤ innerDepth)
    (hExponent : ∀ j, preparedFiniteNestedResourceLayerSourceExponent 0 (max s 1) s
      (entropies j) Cprimitive Cdirect extra ≤ exponent) :
    ∃ baseMin : ℕ, baseFloor ≤ baseMin ∧ 1 ≤ baseMin ∧
      ∀ basePower : ℕ, baseMin ≤ basePower →
      ∃ earlyExponent : ℕ, 2 ≤ earlyExponent ∧ ∀ latePower : ℕ,
        ∃ sizeExponent : ℕ, 2 ≤ sizeExponent ∧
          PreparedScalarNestedPowerDegreeProfiles s outerDepth innerDepth exponent Cprimitive Cdirect
            entropies basePower earlyExponent latePower sizeExponent := by
  let Cslice := preparedFiniteNestedSourceSliceExponent 0 s Cprimitive
  have he := preparedFiniteNestedResourceLayerSourceExponent_bounds
    0 (max s 1) s (entropies 0) Cprimitive Cdirect extra exponent (hExponent 0)
  obtain ⟨baseMin, hBaseMin, hPower⟩ := exists_preparedScalarNestedSchedule_power_detection
    s outerDepth innerDepth exponent Cslice Cdirect degreeSourceCountConstants hA he.2.2.2.1 hdepth
  obtain ⟨structMin, hStructMin, hstruct⟩ := exists_preparedScalarStructuralBasePower s
  let fullMin := max baseFloor (max baseMin structMin)
  refine ⟨fullMin, le_max_left _ _, hBaseMin.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro basePower hBasePower
  have hBase : baseMin ≤ basePower :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hBasePower
  have hStruct : structMin ≤ basePower :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hBasePower
  obtain ⟨earlyExponent, hEarly, hLate⟩ := hPower basePower hBase
  refine ⟨earlyExponent, hEarly, ?_⟩
  intro latePower
  obtain ⟨detectSize, hDetectSize, hDetection⟩ := hLate latePower
  obtain ⟨widthSize, _, hWidth⟩ := exists_preparedScalarSpatialWidthPower s latePower
  let sizeExponent := max detectSize widthSize
  refine ⟨sizeExponent, hDetectSize.trans (le_max_left _ _), ?_⟩
  intro nX p hp hX I₀ J₀ _ _ n₀ B₀ _ U₀ b₀ R₀ σ₀ S₀ hb₀ o₀ hR₀ hσ₀
    N poly₀ hmem₀ τ ξ₀ center₀ _ A₀ hξ htrim hscale hSupper hsize
  let Bstruct : ℝ := (p + 2) ^ basePower
  have hp0 : 0 ≤ p := by linarith
  have hB : 0 ≤ Bstruct := by dsimp [Bstruct]; positivity
  have hbase : 1 ≤ p + 2 := by linarith
  have hsizeDetect (i : Fin nX) : Real.exp ((p + 2) ^ detectSize) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (le_max_left _ _))).trans (hsize i)
  obtain ⟨Plate, hPlate, hNative, hCumulative⟩ :=
    hDetection hp hX A₀ htrim hscale hSupper hsizeDetect
  have hN (i : Fin nX) : unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B₀ U₀ b₀ S₀) τ 1 ≤ (N i : ℝ) := by
    rw [allocatedExternalCandidateRootBudget_zero_layers, Fintype.card_fin, htrim]
    exact (hWidth p hp nX hX S₀.value hSupper).trans
      ((Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (le_max_right _ _))).trans (hsize i))
  have hstructData := hstruct basePower hStruct p hp
  refine ⟨Plate, hPlate, hNative, hCumulative, ?_⟩
  intro entropySlot outerFront outerInner horder d hd pNorm hpNorm
  have hA2 : 2 ≤ exponent := by omega
  have hpInner : pNorm ≤ candidateNestedForwardSeed exponent degreeSourceCountConstants
      innerDepth outerInner.val Bstruct :=
    hpNorm.2.trans (candidateNestedForwardSeed_monotone exponent degreeSourceCountConstants
      innerDepth hA2 hB horder)
  have hG : (Fintype.card (Fin (scalarNativeDimension s)) : ℝ) ≤ Bstruct := by
    simpa only [Fintype.card_fin] using hstructData.1
  have hXstruct : (Fintype.card (Fin nX) : ℝ) ≤ Bstruct := by
    simpa only [Fintype.card_fin] using hX.trans hstructData.2.2.2
  have hsurplus1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htrim' : τ = unconditionedSpatialTrimFraction (Fintype.card (Fin nX)) (Real.exp (-p)) := by
    simpa only [Fintype.card_fin] using htrim
  have hdec : instDecidableEqFin nX = (fun a b : Fin nX => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hdec] at hNative
  have hprofile := A₀.exists_zeroLayerNestedDegreeSourceProfile_of_exponent_scalars
    (max s 1) outerDepth innerDepth s exponent Cprimitive Cdirect Bstruct Bstruct Bstruct 0 Plate
    extra outerFront outerInner hd (le_max_left s 1) (hd.trans hdepth) (hExponent entropySlot)
    hprimitive hB ⟨hB, le_rfl⟩ ⟨hB, le_rfl⟩ ⟨le_rfl, hB⟩ hG hXstruct hpNorm hpInner
    hξ (Real.exp_pos (-p)) hsurplus1 htrim' hN
    (by simpa only [zeroLayerVariables_card, Fintype.card_fin] using hNative)
    (hCumulative outerInner ⟨d, Nat.lt_succ_of_le hd⟩)
  simpa only [zeroLayerVariables_card, Fintype.card_fin] using hprofile

noncomputable def preparedScalarNestedFamilyProfileExponent
    (s Cprimitive Cdirect extra : ℕ) (entropies : Fin (s + 1) → ℕ) : ℕ :=
  3 + extra + ∑ j, preparedFiniteNestedResourceLayerSourceExponent 0 (max s 1) s
    (entropies j) Cprimitive Cdirect extra

theorem preparedScalarNestedFamilyProfileExponent_bounds
    (s Cprimitive Cdirect extra : ℕ) (entropies : Fin (s + 1) → ℕ) :
    3 ≤ preparedScalarNestedFamilyProfileExponent s Cprimitive Cdirect extra entropies ∧
    extra ≤ preparedScalarNestedFamilyProfileExponent s Cprimitive Cdirect extra entropies ∧
    ∀ j, preparedFiniteNestedResourceLayerSourceExponent 0 (max s 1) s
      (entropies j) Cprimitive Cdirect extra ≤
        preparedScalarNestedFamilyProfileExponent s Cprimitive Cdirect extra entropies := by
  unfold preparedScalarNestedFamilyProfileExponent
  refine ⟨by omega, by omega, ?_⟩
  intro j
  have h := Finset.single_le_sum
    (f := fun j : Fin (s + 1) => preparedFiniteNestedResourceLayerSourceExponent 0 (max s 1) s
      (entropies j) Cprimitive Cdirect extra)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

theorem exists_preparedScalarNestedPowerDegreeProfiles
    (s outerDepth innerDepth Cprimitive Cdirect extra baseFloor : ℕ)
    (entropies : Fin (s + 1) → ℕ) (hprimitive : 1 ≤ Cprimitive) (hdepth : s ≤ innerDepth) :
    let exponent := preparedScalarNestedFamilyProfileExponent s Cprimitive Cdirect extra entropies
    ∃ baseMin : ℕ, baseFloor ≤ baseMin ∧ 1 ≤ baseMin ∧
      ∀ basePower : ℕ, baseMin ≤ basePower →
      ∃ earlyExponent : ℕ, 2 ≤ earlyExponent ∧ ∀ latePower : ℕ,
        ∃ sizeExponent : ℕ, 2 ≤ sizeExponent ∧
          PreparedScalarNestedPowerDegreeProfiles s outerDepth innerDepth exponent Cprimitive Cdirect
            entropies basePower earlyExponent latePower sizeExponent := by
  intro exponent
  have h := preparedScalarNestedFamilyProfileExponent_bounds s Cprimitive Cdirect extra entropies
  exact exists_preparedScalarNestedPowerDegreeProfiles_of_exponent s outerDepth innerDepth exponent
    Cprimitive Cdirect extra baseFloor entropies h.1 hprimitive hdepth h.2.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel AllocatedExternalCandidateSampler
open scoped Classical BigOperators NNReal TensorProduct

def PreparedScalarNestedPowerDegreeProfilesFull
    (s outerDepth innerDepth exponent Cprimitive Cdirect : ℕ)
    (entropies : Fin (s + 1) → ℕ)
    (basePower earlyExponent latePower sizeExponent : ℕ) : Prop :=
  ∀ {nX : ℕ} {p : ℝ}, 2 ≤ p → (nX : ℝ) ≤ p →
    ∀ {I₀ J₀ : Fin 0 → Type} [∀ j, Fintype (I₀ j)] [∀ j, Fintype (J₀ j)]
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
      {center₀ : CoefficientTorus
        (K := LayerSamplerVariables (Fin (scalarNativeDimension s)) I₀ n₀ B₀) U₀}
      [∀ j, IsZLattice ℝ
        (latticeSection (standardEuclideanLattice (J₀ j)) (euclideanSubspace (U₀ j)))]
      (A₀ : AllocatedExternalCandidateSampler B₀ U₀ b₀ S₀ hb₀ o₀ hR₀ hσ₀
        N poly₀ hmem₀ τ ξ₀ (fun _ : Fin nX => 1) {0} center₀),
      ξ₀ ≤ 1 →
      τ = unconditionedSpatialTrimFraction nX (Real.exp (-p)) →
      Real.exp ((p + 2) ^ earlyExponent) ≤ S₀.value →
      (S₀.value : ℝ) ≤ Real.exp ((p + 2) ^ latePower) →
      (∀ i, Real.exp ((p + 2) ^ sizeExponent) ≤ (N i : ℝ)) →
      let Bstruct := (p + 2) ^ basePower
      let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth s
      let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
      let stage : K → ℕ := fun k => (preparedFiniteNestedForwardAllDegreeStage k).val
      let seed : K → ℝ := preparedFiniteNestedForwardAllDegreeSeed exponent degreeSourceCountConstants Bstruct
      let sourceU := fun k : K => preparedFiniteForwardPairedSourcePrecision exponent Cdirect
        degreeSourceCountConstants (stage k) (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (seed k) Bstruct Bstruct
      let modelLog := fun k : K => preparedFiniteForwardWork exponent degreeSourceCountConstants
        (stage k) (seed k)
      let Cslice := preparedFiniteNestedSourceSliceExponent 0 s Cprimitive
      let sliceLog := fun k : K =>
        (preparedFiniteForwardParameter exponent degreeSourceCountConstants (stage k) (seed k) + Cslice) ^ Cslice
      let α := preparedFiniteNestedForwardFixedCenterThreshold exponent degreeSourceCountConstants
        Bstruct Bstruct Bstruct
      let Pdetect := preparedFiniteForwardDetectorPolynomial s
      let outerSeed := candidateNestedForwardSeed exponent degreeSourceCountConstants innerDepth
      ∃ Plate : ℝ, 0 ≤ Plate ∧
        (∀ k : K, A₀.NativeDetection (degree k) (sliceLog k)
          (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
          (preparedFiniteNestedSourceNative (max s 1) (Fin (scalarNativeDimension s))
            (scalarNativeDimension s) nX Pdetect exponent Cdirect degreeSourceCountConstants
            Bstruct (scalarNativeDimension s) 0 Bstruct Bstruct Plate k) (α k)) ∧
        (∀ (outer : Fin (outerDepth + 1)) (degree : Fin (s + 1)) (i : Fin nX),
          Real.exp (preparedFiniteForwardCumulative exponent degreeSourceCountConstants degree.val
            (outerSeed outer.val Bstruct)) ≤ (N i : ℝ)) ∧
        ∀ (entropySlot : Fin (s + 1)) (outerFront outerInner : Fin (outerDepth + 1)),
          outerFront ≤ outerInner → ∀ (d : ℕ) (hd : d ≤ s) (pNorm : ℝ),
          pNorm ∈ Set.Icc 0 (outerSeed outerFront.val Bstruct) →
          ∃ P : A₀.DegreeSourceProfile d pNorm (entropies entropySlot),
            P.inner.x = outerSeed outerInner.val Bstruct ∧
            P.inner.gainLog = outerSeed outerInner.val Bstruct ∧
            P.front.u = preparedFiniteForwardModelPrecision exponent degreeSourceCountConstants 0
              (outerSeed outerFront.val Bstruct) Bstruct Bstruct ∧
            P.front.pModel = preparedFiniteForwardWork exponent degreeSourceCountConstants 0
              (outerSeed outerFront.val Bstruct) ∧
            P.front.nativeBudget = preparedFiniteNestedSourceNative (max s 1)
              (Fin (scalarNativeDimension s)) (scalarNativeDimension s) nX Pdetect
              exponent Cdirect degreeSourceCountConstants Bstruct (scalarNativeDimension s) 0
              Bstruct Bstruct Plate
              ((outerFront, 0, ⟨d, Nat.lt_succ_of_le hd⟩, false) : K) ∧
            P.inner.Cprimitive = Cprimitive ∧
            P.inner.scheduleExponent = exponent ∧
            P.inner.Csource = preparedFiniteForwardInnerSourceExponent Cdirect
              (preparedFiniteForwardActualNativeBudgetExponent (max s 1) Pdetect)

theorem exists_preparedScalarNestedPowerDegreeProfiles_full_of_exponent
    (s outerDepth innerDepth exponent Cprimitive Cdirect extra baseFloor : ℕ)
    (entropies : Fin (s + 1) → ℕ)
    (hA : 3 ≤ exponent) (hprimitive : 1 ≤ Cprimitive) (hdepth : s ≤ innerDepth)
    (hExponent : ∀ j, preparedFiniteNestedResourceLayerSourceExponent 0 (max s 1) s
      (entropies j) Cprimitive Cdirect extra ≤ exponent) :
    ∃ baseMin : ℕ, baseFloor ≤ baseMin ∧ 1 ≤ baseMin ∧
      ∀ basePower : ℕ, baseMin ≤ basePower →
      ∃ earlyExponent : ℕ, 2 ≤ earlyExponent ∧ ∀ latePower : ℕ,
        ∃ sizeExponent : ℕ, 2 ≤ sizeExponent ∧
          PreparedScalarNestedPowerDegreeProfilesFull s outerDepth innerDepth exponent Cprimitive Cdirect
            entropies basePower earlyExponent latePower sizeExponent := by
  obtain ⟨baseMin, _, hBaseMin, hPower⟩ := exists_preparedScalarNestedPowerDegreeProfiles_of_exponent
    s outerDepth innerDepth exponent Cprimitive Cdirect extra baseFloor entropies
    hA hprimitive hdepth hExponent
  obtain ⟨structMin, hStructMin, hstruct⟩ := exists_preparedScalarStructuralBasePower s
  let fullMin := max baseFloor (max baseMin structMin)
  refine ⟨fullMin, le_max_left _ _, hBaseMin.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro basePower hBasePower
  have hBase : baseMin ≤ basePower :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hBasePower
  have hStruct : structMin ≤ basePower :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hBasePower
  obtain ⟨earlyExponent, hEarly, hLate⟩ := hPower basePower hBase
  refine ⟨earlyExponent, hEarly, ?_⟩
  intro latePower
  obtain ⟨detectSize, hDetectSize, hDetection⟩ := hLate latePower
  obtain ⟨widthSize, _, hWidth⟩ := exists_preparedScalarSpatialWidthPower s latePower
  let sizeExponent := max detectSize widthSize
  refine ⟨sizeExponent, hDetectSize.trans (le_max_left _ _), ?_⟩
  intro nX p hp hX I₀ J₀ _ _ n₀ B₀ _ U₀ b₀ R₀ σ₀ S₀ hb₀ o₀ hR₀ hσ₀
    N poly₀ hmem₀ τ ξ₀ center₀ _ A₀ hξ htrim hscale hSupper hsize
  let Bstruct : ℝ := (p + 2) ^ basePower
  have hp0 : 0 ≤ p := by linarith
  have hB : 0 ≤ Bstruct := by dsimp [Bstruct]; positivity
  have hbase : 1 ≤ p + 2 := by linarith
  have hsizeDetect (i : Fin nX) : Real.exp ((p + 2) ^ detectSize) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (le_max_left _ _))).trans (hsize i)
  obtain ⟨Plate, hPlate, hNative, hCumulative, _⟩ :=
    hDetection hp hX A₀ hξ htrim hscale hSupper hsizeDetect
  have hN (i : Fin nX) : unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B₀ U₀ b₀ S₀) τ 1 ≤ (N i : ℝ) := by
    rw [allocatedExternalCandidateRootBudget_zero_layers, Fintype.card_fin, htrim]
    exact (hWidth p hp nX hX S₀.value hSupper).trans
      ((Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (le_max_right _ _))).trans (hsize i))
  have hstructData := hstruct basePower hStruct p hp
  refine ⟨Plate, hPlate, hNative, hCumulative, ?_⟩
  intro entropySlot outerFront outerInner horder d hd pNorm hpNorm
  have hA2 : 2 ≤ exponent := by omega
  have hpInner : pNorm ≤ candidateNestedForwardSeed exponent degreeSourceCountConstants
      innerDepth outerInner.val Bstruct :=
    hpNorm.2.trans (candidateNestedForwardSeed_monotone exponent degreeSourceCountConstants
      innerDepth hA2 hB horder)
  have hG : (Fintype.card (Fin (scalarNativeDimension s)) : ℝ) ≤ Bstruct := by
    simpa only [Fintype.card_fin] using hstructData.1
  have hXstruct : (Fintype.card (Fin nX) : ℝ) ≤ Bstruct := by
    simpa only [Fintype.card_fin] using hX.trans hstructData.2.2.2
  have hsurplus1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htrim' : τ = unconditionedSpatialTrimFraction (Fintype.card (Fin nX)) (Real.exp (-p)) := by
    simpa only [Fintype.card_fin] using htrim
  have hdec : instDecidableEqFin nX = (fun a b : Fin nX => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hdec] at hNative
  have hprofile := A₀.exists_zeroLayerNestedDegreeSourceProfile_of_exponent_full_scalars
    (max s 1) outerDepth innerDepth s exponent Cprimitive Cdirect Bstruct Bstruct Bstruct 0 Plate
    extra outerFront outerInner hd (le_max_left s 1) (hd.trans hdepth) (hExponent entropySlot)
    hprimitive hB ⟨hB, le_rfl⟩ ⟨hB, le_rfl⟩ ⟨le_rfl, hB⟩ hG hXstruct hpNorm hpInner
    hξ (Real.exp_pos (-p)) hsurplus1 htrim' hN
    (by simpa only [zeroLayerVariables_card, Fintype.card_fin] using hNative)
    (hCumulative outerInner ⟨d, Nat.lt_succ_of_le hd⟩)
  simpa only [zeroLayerVariables_card, Fintype.card_fin] using hprofile

theorem exists_preparedScalarNestedPowerDegreeProfiles_full
    (s outerDepth innerDepth Cprimitive Cdirect extra baseFloor : ℕ)
    (entropies : Fin (s + 1) → ℕ) (hprimitive : 1 ≤ Cprimitive) (hdepth : s ≤ innerDepth) :
    let exponent := preparedScalarNestedFamilyProfileExponent s Cprimitive Cdirect extra entropies
    ∃ baseMin : ℕ, baseFloor ≤ baseMin ∧ 1 ≤ baseMin ∧
      ∀ basePower : ℕ, baseMin ≤ basePower →
      ∃ earlyExponent : ℕ, 2 ≤ earlyExponent ∧ ∀ latePower : ℕ,
        ∃ sizeExponent : ℕ, 2 ≤ sizeExponent ∧
          PreparedScalarNestedPowerDegreeProfilesFull s outerDepth innerDepth exponent Cprimitive Cdirect
            entropies basePower earlyExponent latePower sizeExponent := by
  intro exponent
  have h := preparedScalarNestedFamilyProfileExponent_bounds s Cprimitive Cdirect extra entropies
  exact exists_preparedScalarNestedPowerDegreeProfiles_full_of_exponent s outerDepth innerDepth exponent
    Cprimitive Cdirect extra baseFloor entropies h.1 hprimitive hdepth h.2.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel AllocatedExternalCandidateSampler
open scoped Classical BigOperators NNReal TensorProduct
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

def ScalarNestedSourceDegreeGlobalization
    (s initial exponent basePower earlyExponent latePower sizeExponent : ℕ) : Prop :=
  ∀ {nX : ℕ} {p : ℝ}, 2 ≤ p → (nX : ℝ) ≤ p →
    ∀ {I₀ E₀ J₀ : Fin 0 → Type} [∀ j, Fintype (I₀ j)] [∀ j, Fintype (J₀ j)]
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
      {center₀ : CoefficientTorus
        (K := LayerSamplerVariables (Fin (scalarNativeDimension s)) I₀ n₀ B₀) U₀}
      [∀ j, IsZLattice ℝ
        (latticeSection (standardEuclideanLattice (J₀ j)) (euclideanSubspace (U₀ j)))]
      (A₀ : AllocatedExternalCandidateSampler B₀ U₀ b₀ S₀ hb₀ o₀ hR₀ hσ₀
        N poly₀ hmem₀ τ ξ₀ (fun _ : Fin nX => 1) {0} center₀),
      ξ₀ ≤ 1 →
      τ = unconditionedSpatialTrimFraction nX (Real.exp (-p)) →
      Real.exp ((p + 2) ^ earlyExponent) ≤ S₀.value →
      (S₀.value : ℝ) ≤ Real.exp ((p + 2) ^ latePower) →
      (∀ i, Real.exp ((p + 2) ^ sizeExponent) ≤ (N i : ℝ)) →
      let Bstruct := (p + 2) ^ basePower
      let finalSeed := candidateNestedForwardSeed exponent degreeSourceCountConstants (s + 1)
        (2 * s) Bstruct
      Real.exp finalSeed ≤ (S₀.value : ℝ) →
      ∀ weight : (Fin nX → ℤ) → ℂ,
        A₀.DegreeGlobalizationAt (E := E₀) weight s initial Bstruct
          (candidateDegreeReturnBudget s finalSeed)

theorem exists_scalarNestedSourceDegreeGlobalization
    (s initial extra baseFloor : ℕ) :
    ∃ exponent : ℕ, 3 ≤ exponent ∧
      ∃ baseMin : ℕ, baseFloor ≤ baseMin ∧ 1 ≤ baseMin ∧
        ∀ basePower : ℕ, baseMin ≤ basePower →
        ∃ earlyExponent : ℕ, 2 ≤ earlyExponent ∧ ∀ latePower : ℕ,
          ∃ sizeExponent : ℕ, 2 ≤ sizeExponent ∧
            ScalarNestedSourceDegreeGlobalization s initial exponent basePower
              earlyExponent latePower sizeExponent := by
  classical
  obtain ⟨Cstep, hCstep, hglobal⟩ := exists_degreeGlobalizationAt_of_nested_source_profiles s
  let eMax := candidateNestedDegreeNetBound s initial
  let Pdetect := preparedFiniteForwardDetectorPolynomial s
  let Csource := preparedFiniteNestedResourceLayerSourceExponent 0 (max s 1) s eMax 1 1 extra
  let Cfront := preparedFiniteNestedFrontFitExponent (max s 1) Pdetect Cstep
  let Crec := candidateSourceRecursiveUniformExponent s 1
  let exponent := 3 + Csource + Cfront + Crec
  have hA : 3 ≤ exponent := by dsimp [exponent]; omega
  have hsource : Csource ≤ exponent := by dsimp [exponent]; omega
  have hfront : Cfront ≤ exponent := by dsimp [exponent]; omega
  have hrec : Crec ≤ exponent := by dsimp [exponent]; omega
  obtain ⟨sourceMin, hSourceFloor, hSourceMin, hSources⟩ :=
    exists_preparedScalarNestedPowerDegreeProfiles_full_of_exponent
      s (2 * s) (s + 1) exponent 1 1 extra baseFloor (fun _ => eMax)
      hA (by omega) (by omega) (fun _ => hsource)
  obtain ⟨structMin, hStructMin, hstruct⟩ := exists_preparedScalarStructuralBasePower s
  refine ⟨exponent, hA, max sourceMin structMin,
    hSourceFloor.trans (le_max_left _ _), hSourceMin.trans (le_max_left _ _), ?_⟩
  intro basePower hBase
  have hBaseSource := (le_max_left sourceMin structMin).trans hBase
  have hBaseStruct := (le_max_right sourceMin structMin).trans hBase
  obtain ⟨earlyExponent, hEarly, hLate⟩ := hSources basePower hBaseSource
  refine ⟨earlyExponent, hEarly, ?_⟩
  intro latePower
  obtain ⟨sizeExponent, hSize, hFull⟩ := hLate latePower
  refine ⟨sizeExponent, hSize, ?_⟩
  intro nX p hp hnX I₀ E₀ J₀ _ _ n₀ B₀ _ U₀ b₀ R₀ σ₀ S₀ hb₀ o₀ hR₀ hσ₀
    N poly₀ hmem₀ τ ξ₀ center₀ _ A₀ hξ htrim hS hSupper hN Bstruct finalSeed hFinal weight
  let : Nonempty (Fin (scalarNativeDimension s)) :=
    ⟨⟨0, scalarNativeDimension_pos s⟩⟩
  have hB : 0 ≤ Bstruct := by dsimp [Bstruct]; positivity
  have hA2 : 2 ≤ exponent := by omega
  have hstructData := hstruct basePower hBaseStruct p hp
  have hG : (Fintype.card (Fin (scalarNativeDimension s)) : ℝ) ≤ Bstruct := by
    simpa only [Fintype.card_fin] using hstructData.1
  have hX : (Fintype.card (Fin nX) : ℝ) ≤ Bstruct := by
    simpa only [Fintype.card_fin] using hnX.trans hstructData.2.2.2
  have hVars : (Fintype.card (LayerSamplerVariables
      (Fin (scalarNativeDimension s)) I₀ n₀ B₀) : ℝ) ≤ Bstruct := by
    simpa only [zeroLayerVariables_card] using hG
  obtain ⟨Plate, hPlate, hNative, hCumulative, hProfiles⟩ :=
    hFull hp hnX A₀ hξ htrim hS hSupper hN
  let seed := candidateNestedForwardSeed exponent degreeSourceCountConstants (s + 1)
  have hSeed (r : ℕ) : 0 ≤ seed r Bstruct :=
    candidateNestedForwardSeed_nonneg exponent degreeSourceCountConstants (s + 1) r hB
  have profiles (j : Fin s) := hProfiles (0 : Fin (s + 1))
    ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ (by simp only [Fin.le_def]; omega)
    (s - (j.val + 1) + 1) (by omega) (seed (2 * j.val) Bstruct) ⟨hSeed _, le_rfl⟩
  choose P hP using profiles
  let source (j : Fin s) := (P j).mono_netExponent (hSeed _)
    (candidateNestedDegreeNetExponent_le_bound s initial (Nat.le_of_lt j.isLt))
  have hinner (j : Fin s) : (source j).inner.x = seed (2 * j.val + 1) Bstruct :=
    (hP j).1
  have hgain (j : Fin s) : (source j).inner.x ≤ (source j).inner.gainLog := by
    change (P j).inner.x ≤ (P j).inner.gainLog
    rw [(hP j).1, (hP j).2.1]
  have hfit (j : Fin s) : ((source j).front.familyParameter + 2) ^ Cstep ≤
      (source j).inner.x := by
    rw [hinner j]
    exact (source j).front.familyParameter_pow_le_next_seed (max s 1) Pdetect Cstep
      exponent 1 degreeSourceCountConstants (2 * s) (s + 1) s
      ⟨2 * j.val, by omega⟩ Bstruct (scalarNativeDimension s) 0 Bstruct Bstruct Plate
      hfront (by omega) hB (by omega) (by omega)
      ⟨Nat.cast_nonneg _, by simpa only [Fintype.card_fin] using hG⟩
      ⟨le_rfl, hB⟩ ⟨hB, le_rfl⟩ ⟨hB, le_rfl⟩ (by simpa only [Nat.cast_zero] using hB)
      hVars hX hG ⟨hSeed _, le_rfl⟩ (hP j).2.2.1 (hP j).2.2.2.1
      (by simpa only [zeroLayerVariables_card, Fintype.card_fin, source,
        DegreeSourceProfile.mono_netExponent, FrontSourceProfile.mono_netExponent,
        Pdetect, Bstruct] using (hP j).2.2.2.2.1)
  have hrecursive (j : Fin s) : (source j).inner.recursiveParameter ≤
      seed (2 * (j.val + 1)) Bstruct :=
    (source j).inner.recursiveParameter_le_next_degree_seed_of_uniform
      1 exponent (s + 1) s j.val (by omega) hrec le_rfl hB
      (hP j).2.2.2.2.2.1 (hP j).2.2.2.2.2.2.1 (hinner j)
  exact hglobal (E := E₀) A₀ weight initial exponent (s + 1) Bstruct source
    hA2 hB hVars hinner hfit hgain hFinal hrecursive

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativePatchScalarBaseFin
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open AllocatedExternalCandidateSampler
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

set_option maxHeartbeats 950000 in
theorem exists_relativePatch_scalarBase_fin_power (s : ℕ)
    {discount : ℝ} (hdiscount : 0 < discount) (hdiscountHalf : discount ≤ 1 / 2) :
    ∃ U : ℕ, 2 ≤ U ∧
      RelativePatchFinInductionRule s (scalarNativeDimension s) 0 discount
        (fun p => (p + 2) ^ U) (fun p => (p + 2) ^ U) := by
  let n₀ := scalarNativeDimension s
  let ratio := unconditionedCommonSideScalarRatio n₀
  have hn₀ : 2 ≤ n₀ := by dsimp [n₀, scalarNativeDimension]; nlinarith
  have hratio : 2 ≤ ratio := unconditionedCommonSideScalarRatio_two_le (by omega)
  obtain ⟨Cshape, Cinput, hCshape, hShapeInput, hinit⟩ :=
    exists_canonicalZeroLayer_budgeted_initialization s n₀
  obtain ⟨observableC, nativeC, scalarE, scalarC, scalarF,
    _, _, hScalarE, hScalarC, hScalarF, hpassage⟩ :=
    exists_allocatedZeroLayer_degree_scalar_conclusion s n₀ ratio hn₀ hratio hdiscount hdiscountHalf
  let baseFloor := Cinput + (Cshape + 2) * observableC + n₀ + 1
  obtain ⟨exponent, hExponent, basePower, hFloor, hBasePower, hSources⟩ :=
    exists_scalarNestedSourceDegreeGlobalization s 2 0 baseFloor
  obtain ⟨earlyExponent, hEarly, hLate⟩ := hSources basePower le_rfl
  obtain ⟨inputPower, hInputPower, hBaseInput, _, hEarlyInput, hAllowance⟩ :=
    exists_scalarBaseAllowance_power s exponent (s + 1) basePower Cshape nativeC earlyExponent
  obtain ⟨latePower, _, primeSize, hPrimeSize, hPrimes⟩ :=
    exists_scalarEndpoint_late_prime_common_side n₀ scalarE scalarC scalarF inputPower earlyExponent
      hn₀ hScalarE hScalarC hScalarF (max_le hInputPower hEarlyInput)
  obtain ⟨sourceSize, _, hGlobal⟩ := hLate latePower
  let U := max primeSize sourceSize
  refine ⟨U, hPrimeSize.trans (le_max_left _ _), ?_⟩
  intro p a Λ d₀ hp ha haΛ hΛ habsolute nX hnXpos hnX N hN f hf hfree
    dOld oldPatch _hOldComplexity hOldWeights hOldScore
  have hp0 : 0 ≤ p := by linarith
  have hbase : 1 ≤ p + 2 := by linarith
  have hNpos (i : Fin nX) : 0 < N i := by
    exact_mod_cast (Real.exp_pos ((p + 2) ^ U)).trans_le (hN i)
  obtain ⟨hdOld, hmean⟩ := relativePatch_zeroStage_mean_lower_bound N hNpos f oldPatch
    (Real.exp_pos (-p)) hOldWeights hOldScore
  let f₀ := relativeBoxInput N f
  have hf₀ : ∀ x, f₀ x ∈ Set.Icc (0 : ℝ) 1 := relativeBoxInput_unitInterval N f (by simpa using hf)
  have hfree₀ : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f₀ x ≠ 0} (s + 2) := by
    simpa [f₀] using relativeBoxInput_progressionFree N f (by simpa using hfree)
  have ha0 : 0 ≤ a := (Real.exp_pos (-p)).le.trans ha
  have hΛrange : Λ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans haΛ, hΛ⟩
  let shape := (p + 2) ^ Cshape
  let input := (p + 2) ^ Cinput
  let Bstruct := (p + 2) ^ basePower
  let b := (p + 2) ^ inputPower
  let scalarInput := (b + 2) ^ scalarE
  let target := 8 * ((ratio * n₀ : ℕ) + 1 : ℝ) * (scalarInput + 1)
  let t := (target + 2) ^ scalarC
  have hB0 : 0 ≤ Bstruct := by dsimp [Bstruct]; positivity
  have hpB : p ≤ Bstruct := le_power_budget hp0 hBasePower
  have hpb : p ≤ b := le_power_budget hp0 hInputPower
  have hb2 : 2 ≤ b := hp.trans hpb
  have hshape0 : 0 ≤ shape := by dsimp [shape]; positivity
  have hInputBaseExponent : Cinput ≤ basePower := by dsimp [baseFloor] at hFloor; omega
  have hObsExponent : (Cshape + 2) * observableC ≤ basePower := by dsimp [baseFloor] at hFloor; omega
  have hinputB : input ≤ Bstruct := pow_le_pow_right₀ hbase hInputBaseExponent
  have hobs : (shape + 2) ^ observableC ≤ Bstruct :=
    (shifted_power_budget_le hp0 Cshape observableC).trans (pow_le_pow_right₀ hbase hObsExponent)
  have hbudget := hAllowance hp
  have hnative : (shape + 2) ^ nativeC ≤ b := hbudget.1
  let finalSeed := candidateNestedForwardSeed exponent degreeSourceCountConstants (s + 1) (2 * s) Bstruct
  let outputCost := candidateDegreeReturnBudget s finalSeed
  have hSeed0 : 0 ≤ finalSeed := candidateNestedForwardSeed_nonneg exponent _ _ _ hB0
  have hOutput0 : 0 ≤ outputCost := candidateDegreeReturnBudget_nonneg s hSeed0
  have hOutputB : outputCost ≤ b := hbudget.2
  have hSeedB : finalSeed ≤ b := (le_candidateDegreeReturnBudget s hSeed0).trans hOutputB
  obtain ⟨_hpt, hEarlyT, hscalarSize, primes, hprime, side, hSideEq, hSidePos,
    hDistinct, hCompare, hPrimeEarly, _hPrimeRange, hRatio, hSideLo, hSideHi, hSideUpper, hWidth⟩ :=
    hPrimes hp
  let : ∀ j, NeZero (primes j) := fun j => ⟨(hprime j).ne_zero⟩
  have hNprime (i : Fin nX) : Real.exp ((p + 2) ^ primeSize) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (le_max_left _ _))).trans (hN i)
  have hNsource (i : Fin nX) : Real.exp ((p + 2) ^ sourceSize) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (le_max_right _ _))).trans (hN i)
  have hwidth (i : Fin nX) : unconditionedSpatialWidthCutoff ((n₀ : ℝ) * side)
      (unconditionedSpatialTrimFraction nX (Real.exp (-p)))
      (unconditionedCollisionWidth primes (Real.exp (-p))) ≤ (N i : ℝ) :=
    (hWidth nX hnX).trans (hNprime i)
  have hratioMul (j : Fin n₀) : (side : ℝ) ≤
      Real.exp (unconditionedCommonSideExtra n₀) * (primes j : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (hprime j).pos)).mp (hRatio j)
  obtain ⟨A, d, patch, hd, hrank, hLip, hcenter, hProblem⟩ :=
    hinit nX side hSidePos primes ⟨0, hnXpos⟩ hp ha0 hΛrange
      (fun j => (hPrimeEarly j).2) hratioMul d₀ habsolute hprime hDistinct hCompare
      (fun j => (hPrimeEarly j).1) N hwidth f₀ (fun x _ => hf₀ x) hfree₀ hmean
  let := polynomialShearIndexFintype patch.weight patch.weight_pos
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)
  let := realification_moduleTopology_t2 (polynomialShearOrderedBasis patch.weight)
  obtain ⟨_M, _hregularity, P, _hCenterLift, hkeep⟩ := hProblem
  have hSearly : Real.exp ((p + 2) ^ earlyExponent) ≤ (side : ℝ) :=
    (Real.exp_le_exp.mpr hEarlyT).trans hSideLo
  have hbT : b ≤ t := by
    have hbScalar : b ≤ scalarInput := le_power_budget (by dsimp [b]; positivity) (by omega)
    have hcoef : (1 : ℝ) ≤ 8 * ((ratio * n₀ : ℕ) + 1 : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (ratio * n₀)
      linarith
    have hscalar0 : 0 ≤ scalarInput := by dsimp [scalarInput, b]; positivity
    have hTarget : scalarInput ≤ target := by dsimp only [target]; nlinarith
    exact hbScalar.trans (hTarget.trans (le_power_budget (by dsimp [target]; positivity) (by omega)))
  have hSfinal : Real.exp finalSeed ≤ (side : ℝ) :=
    (Real.exp_le_exp.mpr (hSeedB.trans hbT)).trans hSideLo
  have hRule := hGlobal hp hnX (E₀ := CanonicalEmptyLayerGeometry.I 0) A
    (by norm_num) (by simp only [Fintype.card_fin]) hSearly hSideUpper hNsource hSfinal
    (fun x => ((f₀ x - Λ : ℝ) : ℂ))
  have hvars : Fintype.card (LayerSamplerVariables (Fin n₀)
      (CanonicalEmptyLayerGeometry.I 0) (CanonicalEmptyLayerGeometry.n 0)
      (CanonicalEmptyLayerGeometry.B 0)) = n₀ := by
    simp only [zeroLayerVariables_card, Fintype.card_fin]
  have hsurplus1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsurplusInv : (Real.exp (-p))⁻¹ ≤ Real.exp b := by
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr hpb
  have hmass : Real.exp (-Bstruct) ≤ Real.exp (-input) := Real.exp_le_exp.mpr (neg_le_neg hinputB)
  have hLamLower : Real.exp (-b) ≤ Λ :=
    (Real.exp_le_exp.mpr (neg_le_neg hpb)).trans (ha.trans haΛ)
  have hSide (i) : A.sides i = side := by
    simp only [AllocatedExternalCandidateSampler.sides, allocatedExternalCandidateSides_empty_layers,
      CanonicalEmptyLayerGeometry.zeroLayerScale_value]
  have hconclusion := hpassage A hvars patch P hkeep shape Bstruct outputCost b 2
    hshape0 hrank hcenter hLip hobs hnative hB0 hinputB hmass hmass hb2
    (by simpa only [Fintype.card_fin] using hnX.trans hpb)
    (Real.exp_pos _) hsurplus1 hsurplusInv hΛrange hLamLower hOutput0 hOutputB hf₀ hRule
    (fun i => by simpa only [hSide i] using hSideLo)
    (fun i => by simpa only [hSide i] using hSideHi)
    (fun i => (Real.exp_le_exp.mpr hscalarSize).trans (hNprime i))
  have hOriginal := hconclusion.congr_input (fun x hx => relativeBoxInput_eq N f (by simpa using hx))
  have hCost : (scalarInput + scalarF) ^ scalarF ≤ (p + 2) ^ U :=
    hscalarSize.trans (pow_le_pow_right₀ hbase (le_max_left _ _))
  simpa only [Nat.zero_add, pow_one, hdOld, Nat.mul_zero, Nat.add_zero] using
    hOriginal.mono hd hCost

end Erdos3.VectorPolynomial

end

end OAI
end

