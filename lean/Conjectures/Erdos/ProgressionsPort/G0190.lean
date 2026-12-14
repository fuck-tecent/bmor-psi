import Conjectures.Erdos.ProgressionsPort.G0101
import Conjectures.Erdos.ProgressionsPort.G0129
import Conjectures.Erdos.ProgressionsPort.G0188
import Conjectures.Erdos.ProgressionsPort.G0189

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PreparedUniformDegreeProductiveSourceModel
noncomputable section
namespace OAI


namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap

variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

include ν in

theorem preparedUniformDegreeModelChain
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hDirect : PreparedModularGeneralDirectDetectionFreeTrimPreparedSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) («α» := α / 2) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget)
    {D : ℝ} (hMaster : 0 ≤ Pmaster) (hLate : Pmaster ≤ Plate)
    (hd : AllocatedComparisonDimensions (G := G) B (Fin (0 + 1)) selectedRows D)
    (hD : D ≤ Pmaster) (hnX : (nX : ℝ) ≤ Pmaster)
    (hChartMaster : Pchart ≤ Pmaster) (hStrideMaster : Qstride ≤ Pmaster)
    (hPhysicalMaster : Pphysical ≤ Pmaster)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp Pmaster)
    (hσLate : ∀ j, (σ j)⁻¹ ≤ Real.exp Plate)
    (hLLate : (S.value : ℝ) ≤ Real.exp Plate) (hσone : ∀ j, σ j ≤ 1)
    (hsmall : ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) →
      (∀ j, C j ≤ Real.exp Pchart) →
      ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hCtail : Ctail ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p) :
    SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  have hProjection := sharedWidthPreparedCenteredModelMarginalProjectionData_of_direct
    B U basis hR hσ S selection stride N Pdetect uSource pModel pSlice Vtail α τ hb o ν μ
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hDirect hMaster hLate
    hd hD hnX hChartMaster hStrideMaster hPhysicalMaster hRP hσLate hLLate hσone
  have hRadius := sharedWidthPreparedCenteredModelMarginalRadiusInterface_of_projection
    B U basis hR hσ S selection stride N Pdetect uSource pModel pSlice Vtail α τ hb o μ
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hProjection hsmall
  exact sharedWidthPreparedCenteredForecastModelInterface_of_radius
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (μ := μ)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hMaster hLate
    hu hp hSliceLog hCtail hForecastCap hForecastCapP hRadius

end Erdos3.VectorPolynomial

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (u p : ℝ)
local notation "uSource" => u + 2 * p + 1
variable (Pdetect : Polynomial ℕ) (pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap

variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
variable [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
variable [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
variable [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

include ν bW μrows in

theorem preparedUniformDegreeGeometryModel
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m 0 nX
      (Fintype.card (LayerSamplerVariables G I n B))
      (sampledSupportedSlicedDetectionConstant 0 Pdetect)
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius uSource pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S 0
      (sampledSupportedSlicedDetectionConstant 0 Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * uSource + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσone : ∀ j, σ j ≤ 1)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card
      ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card
      ((j.val + 1) * (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hcapacity : (0 + 1) * (0 + 3) ≤ Fintype.card G)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hCtail : Ctail ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p) :
    SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) («uSource» := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget ∧
    (normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect pDetect pDetect (α / 2)) Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate := by
  have hKp : Kslice ≤ Real.exp p := Real.exp_le_exp.mpr hSliceLog
  have hCap := marginalCap_max_one_exp_bound hp hCtail
  have hC : 0 ≤ max 1 Ctail := zero_le_one.trans hCap.1
  have hαlower := (forecastAugmented_separate_source_precision hu hp scalar.model_master.1
    (Real.exp_nonneg _) hC hKp hCap.2 hForecastCapP).2
  have hαone : α / 2 ≤ 1 := by
    have h := (forecastAugmentedUnitThreshold_bounds hu hp
      (Real.exp_nonneg _) hC hKp hCap.2 hForecastCapP).2.1
    linarith only [h]
  have hDirect := preparedUniformDegreeDirectSource_of_geometry
    (B := B) (U := U) (basis := basis) (hR := hR) (hσ := hσ) (S := S)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) («α» := α / 2) (τ := τ)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := μrows)
    (Nat.zero_le m) Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain
    Pphysical coarseTarget pRadius scalar geometryAt hRone hRinv hσone hSLate
    hBa hBi hcapacity hαlower hαone
  obtain ⟨⟨geometry⟩, hgainKernel⟩ := geometryAt
  constructor
  · exact preparedUniformDegreeModelChain
      (B := B) (U := U) (basis := basis) (hR := hR) (hσ := hσ) (S := S)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) («uSource» := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (ν := ν) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hDirect
      scalar.master_nonneg scalar.late geometry.hdimensions scalar.dimension_master
      scalar.ambient_master scalar.chart_master scalar.stride_master.2 scalar.physical_master.2
      (fun j => (hRinv j).trans (Real.exp_le_exp.mpr scalar.radius_master))
      (fun j => (geometry.hσi j).trans (Real.exp_le_exp.mpr scalar.scale_late))
      hSLate hσone (fun C hC hBound => (geometry.hbudgets C hC hBound).1)
      hu hp hSliceLog hCtail hForecastCap hForecastCapP
  · have hMk := (hgainKernel (α / 2) hαlower).2.1
    have hCoarse : 0 ≤ coarseTarget := by
      linarith only [scalar.gain_master.1, scalar.coarse_lower]
    have hwidth := preparedModularDetector_narrow_width B selection scalar.physical_master.1
      hCoarse (hMk.trans (Real.exp_le_exp.mpr scalar.kernel_physical))
      scalar.detector_physical scalar.variables_physical scalar.ambient_physical
    exact hwidth.2.trans (Real.exp_le_exp.mpr scalar.xi_late)

end Erdos3.VectorPolynomial

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m nX : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
variable (Jalloc : ℕ)
local notation "G" => EnlargedPreparedCommonKernel m Jalloc
local notation "I" => PreparedSamplerContinuous prep
local notation "n" => preparedSamplerTransverse prep
local notation "B" => EnlargedPreparedCommonSamplerBlock prep Jalloc
local notation "selection" => enlargedPreparedCommonCanonicalSelection m Jalloc 0 (Nat.zero_le m)
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ
  (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock prep Jalloc) U b R σ)
variable (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable (pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
local notation "uSource" => u + 2 * p + 1
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ
  (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables
  (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep)
  (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
  (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep)
  (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables
  (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep)
  (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
  (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep)
  (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
variable [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
variable [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
variable [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

include prep Jalloc hR hσ S stride N Pdetect pModel pSlice Vtail τ u p forecastCap hb o μ in
def PreparedUniformDegreeProductiveSourceModelConclusion
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ) : Prop :=
    SharedWidthPreparedCenteredForecastModelInterface
      (m := m) (nX := nX) («G» := G) («I» := I) («n» := n) (J := J)
      («B» := B) (U := U) (basis := b) (R := R) (σ := σ)
      (S := S) (hR := hR) (hσ := hσ)
      («selection» := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) («uSource» := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget ∧
    (normalizedTupleNarrowWidth (Fin nX) (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection (allocatedDetectedKernelCutoff 0 G
        (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect pDetect (α / 2))
      Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate

include prep Jalloc hR hσ hb o μ bW ν μrows in

theorem preparedUniformDegreeProductiveSourceModel
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m 0 nX
      (Fintype.card (LayerSamplerVariables G I n B))
      (sampledSupportedSlicedDetectionConstant 0 Pdetect)
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius uSource pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt (m := m) («G» := G)
      («I» := I) («n» := n) (J := J) B U b S 0
      (sampledSupportedSlicedDetectionConstant 0 Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * uSource + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσone : ∀ j, σ j ≤ 1)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hCtail : Ctail ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p) :
    PreparedUniformDegreeProductiveSourceModelConclusion
      (prep := prep) (Jalloc := Jalloc) (U := U) (b := b) (R := R) (σ := σ)
      (hR := hR) (hσ := hσ)
      (S := S) (stride := stride) (N := N) (Pdetect := Pdetect)
      (pModel := pModel) (pSlice := pSlice) (Vtail := Vtail)
      (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  exact preparedUniformDegreeGeometryModel
    (m := m) (nX := nX) («G» := G) («I» := I) («n» := n) (J := J)
      («B» := B) (U := U) (basis := b) (R := R) (σ := σ)
      (S := S) (hR := hR) (hσ := hσ)
    («selection» := selection) (stride := stride) (N := N) (Pdetect := Pdetect)
    (pModel := pModel) (pSlice := pSlice) (Vtail := Vtail)
    (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν)
    (μ := μ) (μrows := μrows)
    Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius
    scalar geometryAt hRone hRinv hσone hSLate
    (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep Jalloc 0
      (Nat.zero_le m) ⟨j, Sum.inr i⟩)
    (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep Jalloc 0
      (Nat.zero_le m) ⟨j, Sum.inr i⟩)
    (enlargedPreparedCommonKernel_analytic_capacity m Jalloc 0 (Nat.zero_le m))
    hu hp hSliceLog hCtail hForecastCap hForecastCapP

end Erdos3.VectorPolynomial

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnconditionedArbitraryFixedPatchFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem exists_relative_finite_returned_slice_normalization (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {Ω J : Type*}
      [Fintype Ω] [Nonempty Ω] [Fintype J] [DecidableEq J]
      (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω),
      0 < outer.mass productive →
      ∀ (P : J → ℕ), (∀ i, 0 < P i) →
      ∀ (p : ℝ), 0 ≤ p → ∀ (Λ : ℝ), Λ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (d₀ : ℕ) (f : Ω → (J → ℤ) → ℝ),
      (∀ h x, x ∈ integerBox P → f h x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ h ∈ productive, RelativePatchSliceConclusion s P (f h) Λ d₀ p) →
      let q := p + (Fintype.card J : ℝ) + 2
      let D := min d₀ ⌊p⌋₊
      ∃ (localLaw : Ω → FiniteProbabilityWeights (integerBox P))
        (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots J d w) (localForm : Ω → PolynomialSlots J d w)
        (retained : Finset Ω),
        d ≤ D ∧ d ≤ d₀ ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((q + 2) ^ E) ∧
        (∀ i, realPolynomialMass (B.center i) ≤ (q + 2) ^ E) ∧
        retained ⊆ productive ∧
        (outer.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ outer.mass retained ∧
        (∀ h ∈ retained, ∃ r, 0 < r ∧ ∃ (S : ResidueBoxSlice P r)
          (hlen : ∀ i, 0 < S.length i),
          (∀ i, Real.exp (-p) * (P i : ℝ) ≤ (S.length i : ℝ)) ∧
            localLaw h = S.fullSliceLaw hlen) ∧
        ∀ h ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw h).mean
          (fun x => (f h x.val - Λ) * (B.shearTransformedSlots hw
            ((localForm h).loweringAt (fun i => (x.val i : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hfixed⟩ := exists_varying_rank_fixed_patch_function s
  refine ⟨E, hE, ?_⟩
  intro Ω J _ _ _ _ outer productive hmass P hP p hp Λ hΛ d₀ f hf hreturn
  let q := p + (Fintype.card J : ℝ) + 2
  let D := min d₀ ⌊p⌋₊
  have hne : productive.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmass
    linarith)
  obtain ⟨h₀, hh₀⟩ := hne
  obtain ⟨ddefault, Qdefault, lawdefault, hddefault, _, hlipdefault, _, _⟩ :=
    (hreturn h₀ hh₀).tighten_rank.exists_full_law hP
  have hall (h : Ω) : ∃ (d : ℕ) (Q : PolynomialPatch J s d)
      (localLaw : FiniteProbabilityWeights (integerBox P)),
      d ≤ D ∧ (Q.kernel.lip : ℝ) ≤ Real.exp p ∧
      (h ∈ productive → Real.exp (-p) ≤ localLaw.mean
        (fun x => (f h x.val - Λ) * Q.value (fun i => (x.val i : ℝ)))) ∧
      (h ∈ productive → ∃ r, 0 < r ∧ ∃ (S : ResidueBoxSlice P r)
        (hlen : ∀ i, 0 < S.length i),
        (∀ i, Real.exp (-p) * (P i : ℝ) ≤ (S.length i : ℝ)) ∧
          localLaw = S.fullSliceLaw hlen) := by
    by_cases hh : h ∈ productive
    · obtain ⟨d, Q, localLaw, hd, _, hlip, hscore, hslice⟩ :=
        (hreturn h hh).tighten_rank.exists_full_law hP
      exact ⟨d, Q, localLaw, hd, hlip, fun _ => hscore, fun _ => hslice⟩
    · exact ⟨ddefault, Qdefault, lawdefault, hddefault, hlipdefault,
        fun hmem => (hh hmem).elim, fun hmem => (hh hmem).elim⟩
  choose d patch localLaw hd hlip hpositive hslice using hall
  have hpq : p ≤ q := by
    dsimp only [q]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  have hq : 0 ≤ q := hp.trans hpq
  have hD : (D : ℝ) ≤ q :=
    (Nat.cast_le.mpr (Nat.min_le_right d₀ ⌊p⌋₊)).trans ((Nat.floor_le hp).trans hpq)
  have hJ : (Fintype.card J : ℝ) ≤ q := by dsimp only [q]; linarith
  have hLip (h) : ((patch h).kernel.lip : ℝ) ≤ Real.exp q :=
    (hlip h).trans (Real.exp_le_exp.mpr hpq)
  let point := fun (_ : Ω) (x : integerBox P) => x.val
  let score := fun h (x : integerBox P) => f h x.val - Λ
  have hscore (h) (x : integerBox P) : |score h x| ≤ 1 := by
    dsimp only [score]
    obtain ⟨hf0, hf1⟩ := hf h x.val x.property
    exact abs_le.mpr ⟨by linarith [hΛ.2], by linarith [hΛ.1]⟩
  have hpositive' (h) (hh : h ∈ productive) : Real.exp (-q) ≤ (localLaw h).mean
      (fun x => score h x * (patch h).value (fun i => (point h x i : ℝ))) :=
    (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans (hpositive h hh)
  obtain ⟨d', w, hw, Ψ, B, localForm, retained, hd', hpos, hws, hΨ, hB,
      hsub, hmass', hlocal⟩ :=
    hfixed outer productive d patch D q hd hmass hq hD hJ hLip
      localLaw point score hscore hpositive'
  exact ⟨localLaw, d', w, hw, Ψ, B, localForm, retained, hd',
    hd'.trans (Nat.min_le_left _ _), hpos, hws, hΨ, hB, hsub, hmass',
    fun h hh => hslice h (hsub hh), hlocal⟩

end Erdos3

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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

structure AllocatedReturnedPatchSource (keep : LayerSamplerVariables G I n B → Prop)
    (centerLift : ∀ j, U j) (z : A.Path) where
  supported : 0 < A.law.weight z
  sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
  read : AllocatedActualCoefficientIndex G X I E n B → ℤ
  recovered : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
    centerLift z.1.val z.2.val sample read
  fixed : {i // ¬keep i} → ℤ
  fixed_in_box : ∀ i, 0 ≤ fixed i ∧ fixed i < A.sides i.val

namespace AllocatedReturnedPatchSource

variable {keep : LayerSamplerVariables G I n B → Prop} {centerLift : ∀ j, U j}
    {z : A.Path} (source : AllocatedReturnedPatchSource (E := E) (A := A) keep centerLift z)

noncomputable def physical (u : {i // keep i} → ℤ) : X → ℤ :=
  jointIntegerPhysicalSite (finiteSplitPoint keep u source.fixed) (z.1.val, z.2.val)

noncomputable def chart {cost : ℝ}
    (hcenter : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun a => centerLift a.1))))
    {q : ℕ} (slice : ResidueBoxSlice (fun i : {i // keep i} => A.sides i.val) q)
    (hq : 0 < q) (hlen : ∀ i, 0 < slice.length i)
    (hlength : ∀ i, Real.exp (-cost) * (A.sides i.val : ℝ) ≤ slice.length i) :
    AllocatedExternalLocalChart (E := E) A cost where
  path := z
  path_supported := source.supported
  centerLift := centerLift
  center_eq := hcenter
  sample := source.sample
  read := source.read
  recovered := source.recovered
  keep := keep
  fixed := source.fixed
  fixed_in_box := source.fixed_in_box
  step := q
  step_pos := hq
  slice := slice
  dense := ⟨_, _, _, hq, hlen, slice.progression_inside, hlength,
    slice.integerPoints_eq_commonStrideBox⟩

@[simp] theorem chart_physical {cost : ℝ}
    (hcenter : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun a => centerLift a.1))))
    {q : ℕ} (slice : ResidueBoxSlice (fun i : {i // keep i} => A.sides i.val) q)
    (hq : 0 < q) (hlen : ∀ i, 0 < slice.length i)
    (hlength : ∀ i, Real.exp (-cost) * (A.sides i.val : ℝ) ≤ slice.length i)
    (u : {i // keep i} → ℤ) :
    (source.chart hcenter slice hq hlen hlength).physical u = source.physical u := rfl

end AllocatedReturnedPatchSource

noncomputable def allocatedNormalizedShearProblem
    {Y : Type*} {s d : ℕ} (keep : LayerSamplerVariables G I n B → Prop)
    (centerLift : ∀ j, U j)
    (hcenter : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun a => centerLift a.1))))
    (productive : Finset A.Path) {massThreshold cost scoreThreshold : ℝ}
    (hmass : massThreshold ≤ A.law.mass productive)
    (source : ∀ z : productive,
      AllocatedReturnedPatchSource (E := E) (A := A) keep centerLift z.val)
    (hshort : ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (patch : PolynomialPatch Y s d)
    [Fintype (PolynomialShearIndex patch.weight)]
    (localForm : productive → PolynomialSlots {i // keep i} d patch.weight)
    (q : productive → ℕ) (hq : ∀ z, 0 < q z)
    (slice : ∀ z, ResidueBoxSlice (fun i : {i // keep i} => A.sides i.val) (q z))
    (hlen : ∀ z i, 0 < (slice z).length i)
    (hlength : ∀ z i, Real.exp (-cost) * (A.sides i.val : ℝ) ≤ (slice z).length i)
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    (hscore : ∀ z, scoreThreshold ≤ ((slice z).fullSliceLaw (hlen z)).mean
      (fun u => (f ((source z).physical u.val) - lam) *
        (patch.form.shearTransformedSlots patch.weight_mono
          ((localForm z).loweringAt (fun i => (u.val i : ℝ)))).patchValue patch.kernel)) :
    AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le)
      (RationalTorus.trivialFiltration s) 0 1
      (fun _ y => (patch.shearObservable y : ℂ))
      (fun x => ((f x - lam : ℝ) : ℂ)) cost massThreshold scoreThreshold where
  productive := productive
  mass := hmass
  chart z := (source z).chart hcenter (slice z) (hq z) (hlen z) (hlength z)
  chart_path _ := rfl
  centerLift := centerLift
  chart_centerLift _ := rfl
  frozen_side _ := hshort
  candidate z := {
    orbit := (localForm z).shearPolynomialOrbit s patch.weight_le
    mark_on_slice := by
      intro u hu
      apply NilpotentLieBCHGroup.ext
      exact Subsingleton.elim _ _ }
  score z := by
    have hs := hscore z
    rw [patch.fullSliceLaw_shearObservable_score (localForm z) (slice z)
      (hq z) (hlen z) (fun u => f ((source z).physical u)) lam] at hs
    exact hs

theorem exists_allocatedNormalizedShearProblem_of_returned_laws
    {Y : Type*} {s d : ℕ} (keep : LayerSamplerVariables G I n B → Prop)
    (centerLift : ∀ j, U j)
    (hcenter : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun a => centerLift a.1))))
    (productive : Finset A.Path) {massThreshold cost scoreThreshold : ℝ}
    (hmass : massThreshold ≤ A.law.mass productive)
    (source : ∀ z : productive,
      AllocatedReturnedPatchSource (E := E) (A := A) keep centerLift z.val)
    (hshort : ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (patch : PolynomialPatch Y s d)
    [Fintype (PolynomialShearIndex patch.weight)]
    (localForm : productive → PolynomialSlots {i // keep i} d patch.weight)
    (law : ∀ _ : productive,
      FiniteProbabilityWeights (integerBox (fun i : {i // keep i} => A.sides i.val)))
    (hslice : ∀ z, ∃ q, 0 < q ∧
      ∃ slice : ResidueBoxSlice (fun i : {i // keep i} => A.sides i.val) q,
      ∃ hlen : ∀ i, 0 < slice.length i,
        (∀ i, Real.exp (-cost) * (A.sides i.val : ℝ) ≤ slice.length i) ∧
          law z = slice.fullSliceLaw hlen)
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    (hscore : ∀ z, scoreThreshold ≤ (law z).mean
      (fun u => (f ((source z).physical u.val) - lam) *
        (patch.form.shearTransformedSlots patch.weight_mono
          ((localForm z).loweringAt (fun i => (u.val i : ℝ)))).patchValue patch.kernel)) :
    Nonempty (AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le)
      (RationalTorus.trivialFiltration s) 0 1
      (fun _ y => (patch.shearObservable y : ℂ))
      (fun x => ((f x - lam : ℝ) : ℂ)) cost massThreshold scoreThreshold) := by
  choose q hq slice hlen hlength hlaw using hslice
  refine ⟨allocatedNormalizedShearProblem keep centerLift hcenter productive hmass
    source hshort patch localForm q hq slice hlen hlength f lam ?_⟩
  intro z
  simpa only [← hlaw z] using hscore z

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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

theorem exists_allocatedNormalizedShearProblem_of_returned_fiber_laws
    {V : Type*} {s d : ℕ} (keep : LayerSamplerVariables G I n B → Prop)
    (centerLift : ∀ j, U j)
    (hcenter : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun a => centerLift a.1))))
    (productive : Finset A.Path) {massThreshold cost scoreThreshold : ℝ}
    (hmass : massThreshold ≤ A.law.mass productive)
    (hsupported : ∀ z : productive, 0 < A.law.weight z.val)
    (sample : productive → CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : productive → AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ z : productive,
      AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
        centerLift z.val.1.val z.val.2.val (sample z) (read z))
    (hshort : ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (patch : PolynomialPatch V s d)
    [Fintype (PolynomialShearIndex patch.weight)]
    (localForm : productive → PolynomialSlots (LayerSamplerVariables G I n B) d patch.weight)
    (law : productive → FiniteProbabilityWeights A.Site)
    (hslice : ∀ z, RelativeReturnedFiberLaw keep A.sides cost (law z))
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    (hscore : ∀ z, scoreThreshold ≤ (law z).mean
      (fun u => (f (A.physical z.val u) - lam) *
        (patch.form.shearTransformedSlots patch.weight_mono
          ((localForm z).loweringAt (fun i => (u.val i : ℝ)))).patchValue patch.kernel)) :
    ∃ P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le)
      (RationalTorus.trivialFiltration s) 0 1
      (fun _ y => (patch.shearObservable y : ℂ))
      (fun x => ((f x - lam : ℝ) : ℂ)) cost massThreshold scoreThreshold,
      P.productive = productive ∧ P.centerLift = centerLift ∧
        ∀ z, (P.chart z).keep = keep := by
  have hcert := hslice
  unfold RelativeReturnedFiberLaw at hcert
  choose fixed hfixed q hq slice hlen hlength hlaw using hcert
  let source : ∀ z : productive,
      AllocatedReturnedPatchSource (E := E) (A := A) keep centerLift z.val := fun z =>
    ⟨hsupported z, sample z, read z, hread z, fixed z, hfixed z⟩
  let keptForm := fun z => (localForm z).coordinateFiberForm keep (fixed z)
  have hkeptScore (z : productive) : scoreThreshold ≤
      ((slice z).fullSliceLaw (hlen z)).mean (fun u =>
        (f ((source z).physical u.val) - lam) *
          (patch.form.shearTransformedSlots patch.weight_mono
            ((keptForm z).loweringAt (fun i => (u.val i : ℝ)))).patchValue patch.kernel) := by
    have hs := hscore z
    rw [hlaw z] at hs
    dsimp only [AllocatedExternalCandidateSampler.physical] at hs
    rw [patch.fiberSliceLaw_shear_score_eq_fullSliceLaw (localForm z) keep
      (slice z) (hlen z) (fixed z) (hfixed z)
      (fun u => f (jointIntegerPhysicalSite u (z.val.1.val, z.val.2.val))) lam] at hs
    have hdec :
        (fun a b : {i // keep i} => Classical.propDecidable (a = b)) =
        (fun a b => @Subtype.instDecidableEq _ keep
          (inferInstance : DecidableEq (LayerSamplerVariables G I n B)) a b) :=
      Subsingleton.elim _ _
    rw [← hdec] at hs
    simpa only [keptForm, AllocatedReturnedPatchSource.physical, source] using hs
  let P := allocatedNormalizedShearProblem keep centerLift hcenter productive hmass
    source hshort patch keptForm q hq slice hlen hlength f lam hkeptScore
  exact ⟨P, rfl, rfl, fun _ => rfl⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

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

theorem exists_allocatedFixedCenterNormalizedShearProblem
    (s : ℕ) (keep : LayerSamplerVariables G I n B → Prop)
    (centerLift : ∀ j, U j)
    (hcenter : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun a => centerLift a.1))))
    (productive : Finset A.Path) (hmass : 0 < A.law.mass productive)
    (hsupported : ∀ z : productive, 0 < A.law.weight z.val)
    (sample : productive → CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : productive → AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ z : productive,
      AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
        centerLift z.val.1.val z.val.2.val (sample z) (read z))
    (p cost : ℝ) (hp : 0 ≤ p) (hpcost : p ≤ cost)
    (hshort : ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (rankBound : ℕ) (f : (X → ℤ) → ℝ) (target : ℝ)
    (htarget : target ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) (hξ1 : ξ ≤ 1)
    (hreturned : ∀ z ∈ productive, ∃ (fixed : {i // ¬keep i} → ℤ),
      (∀ i, 0 ≤ fixed i ∧ fixed i < (A.sides i.val : ℤ)) ∧
      RelativePatchSliceConclusion s (fun i : {i // keep i} => A.sides i.val)
        (fun u => f (jointIntegerPhysicalSite (finiteSplitPoint keep u fixed)
          (z.1.val, z.2.val))) target rankBound p) :
    let normalizationPower := (exists_relative_finite_returned_fiber_normalization.{0,0} s).choose
    let q := p + (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2
    let D := min rankBound ⌊p⌋₊
    let normalizedBudget := (q + 2) ^ normalizationPower
    let retainedMass := (A.law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
      Real.exp (-normalizedBudget)
    ∃ (d : ℕ) (patch : PolynomialPatch (LayerSamplerVariables G I n B) s d),
      d ≤ D ∧ d ≤ rankBound ∧
      (patch.kernel.lip : ℝ) ≤ Real.exp normalizedBudget ∧
      (∀ i, realPolynomialMass (patch.form.center i) ≤ normalizedBudget) ∧
      let := polynomialShearIndexFintype patch.weight (fun i => patch.weight_pos i)
      ∃ P : AllocatedExternalCandidateProblem (E := E) A
        (polynomialShearNilmanifold patch.weight s patch.weight_le)
        (RationalTorus.trivialFiltration s) 0 1
        (fun _ y => (patch.shearObservable y : ℂ))
        (fun x => ((f x - target : ℝ) : ℂ)) cost retainedMass (Real.exp (-normalizedBudget)),
        P.productive ⊆ productive ∧ P.centerLift = centerLift ∧
          ∀ z, (P.chart z).keep = keep := by
  intro normalizationPower q D normalizedBudget retainedMass
  have hne : productive.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmass
    linarith)
  let : Nonempty A.Path := hne.to_subtype.map Subtype.val
  let pathInput := fun (z : A.Path) (u : LayerSamplerVariables G I n B → ℤ) =>
    f (jointIntegerPhysicalSite u (z.1.val, z.2.val))
  have hinput : ∀ z u, u ∈ integerBox A.sides → pathInput z u ∈ Set.Icc (0 : ℝ) 1 := by
    intro z u hu
    exact hf _ (A.physical_mem_integerBox hξ1 z ⟨u, hu⟩)
  obtain ⟨localLaw, d, w, hw, Ψ, slots, localForm, retained,
      hd, hdrank, hwpos, hwle, hLip, hslots, hsub, hretained, hslice, hscore⟩ :=
    (exists_relative_finite_returned_fiber_normalization.{0,0} s).choose_spec.2
      A.law productive hmass A.sides keep A.sides_pos p hp target htarget rankBound
      pathInput hinput hreturned
  let patch : PolynomialPatch (LayerSamplerVariables G I n B) s d :=
    ⟨w, hwpos, hwle, hw, slots, Ψ⟩
  let := polynomialShearIndexFintype patch.weight (fun i => patch.weight_pos i)
  obtain ⟨P, hP, hcenterP, hkeep⟩ :=
    exists_allocatedNormalizedShearProblem_of_returned_fiber_laws
      (E := E) (A := A) keep centerLift hcenter retained hretained
      (fun z => hsupported ⟨z.val, hsub z.property⟩)
      (fun z => sample ⟨z.val, hsub z.property⟩)
      (fun z => read ⟨z.val, hsub z.property⟩)
      (fun z => hread ⟨z.val, hsub z.property⟩)
      hshort patch (fun z => localForm z.val) (fun z => localLaw z.val)
      (fun z => (hslice z.val z.property).mono hpcost) f target
      (fun z => hscore z.val z.property)
  exact ⟨d, patch, hd, hdrank, hLip, hslots, P, hP ▸ hsub, hcenterP, hkeep⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin 0 → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

theorem exists_allocatedZeroLayerNormalizedShearProblem
    {V : Type*} {s d : ℕ} (keep : LayerSamplerVariables G I n B → Prop)
    (productive : Finset A.Path) {massThreshold cost scoreThreshold : ℝ}
    (hmass : massThreshold ≤ A.law.mass productive)
    (hshort : ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (patch : PolynomialPatch V s d)
    [Fintype (PolynomialShearIndex patch.weight)]
    (localForm : A.Path → PolynomialSlots (LayerSamplerVariables G I n B) d patch.weight)
    (law : A.Path → FiniteProbabilityWeights A.Site)
    (hslice : ∀ z ∈ productive, RelativeReturnedFiberLaw keep A.sides cost (law z))
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    (hscore : ∀ z ∈ productive, scoreThreshold ≤ (law z).mean
      (fun u => (f (A.physical z u) - lam) *
        (patch.form.shearTransformedSlots patch.weight_mono
          ((localForm z).loweringAt (fun i => (u.val i : ℝ)))).patchValue patch.kernel)) :
    ∃ P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le)
      (RationalTorus.trivialFiltration s) 0 1
      (fun _ y => (patch.shearObservable y : ℂ))
      (fun x => ((f x - lam : ℝ) : ℂ)) cost massThreshold scoreThreshold,
      P.productive ⊆ productive ∧ A.law.mass P.productive = A.law.mass productive ∧
        P.centerLift = allocatedZeroLayerCenterLift U ∧
        ∀ z, (P.chart z).keep = keep := by
  let supported := productive.filter (fun z => 0 < A.law.weight z)
  have hsub : supported ⊆ productive := Finset.filter_subset _ _
  have hsame : A.law.mass supported = A.law.mass productive := by
    unfold FiniteProbabilityWeights.mass
    dsimp only [supported]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : 0 < A.law.weight z
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]
      exact (le_antisymm (le_of_not_gt hz) (A.law.nonneg z)).symm
  obtain ⟨P, hP, hcenter, hkeep⟩ :=
    exists_allocatedNormalizedShearProblem_of_returned_fiber_laws
      (E := E) (A := A) keep (allocatedZeroLayerCenterLift U)
      (allocatedZeroLayerCenterLift_spec B U center) supported
      (hmass.trans_eq hsame.symm)
      (fun z => (Finset.mem_filter.mp z.property).2)
      (fun _ => allocatedZeroLayerSample B)
      (fun z => allocatedZeroLayerFramedRead (E := E) B z.val.1.val z.val.2.val)
      (fun z => allocatedZeroLayer_recovered B U b hb o S hR hσ poly hm
        z.val.1.val z.val.2.val)
      hshort patch (fun z => localForm z.val) (fun z => law z.val)
      (fun z => hslice z.val (hsub z.property)) f lam
      (fun z => hscore z.val (hsub z.property))
  exact ⟨P, hP ▸ hsub, hP ▸ hsame, hcenter, hkeep⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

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

def AllocatedNormalizedCandidateConclusion
    (s : ℕ) (keep : LayerSamplerVariables G I n B → Prop)
    (centerLift : ∀ j, U j) (productive : Finset A.Path)
    (childCost cost : ℝ) (rankBound : ℕ) (f : (X → ℤ) → ℝ) (target : ℝ) : Prop :=
    let normalizationPower := (exists_relative_finite_returned_fiber_normalization.{0,0} s).choose
    let q := childCost + (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2
    let D := min rankBound ⌊childCost⌋₊
    let normalizedBudget := (q + 2) ^ normalizationPower
    let retainedMass := (A.law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
      Real.exp (-normalizedBudget)
    ∃ (d : ℕ) (patch : PolynomialPatch (LayerSamplerVariables G I n B) s d),
      d ≤ D ∧ d ≤ rankBound ∧
      (patch.kernel.lip : ℝ) ≤ Real.exp normalizedBudget ∧
      (∀ i, realPolynomialMass (patch.form.center i) ≤ normalizedBudget) ∧
      let := polynomialShearIndexFintype patch.weight (fun i => patch.weight_pos i)
      ∃ P : AllocatedExternalCandidateProblem (E := E) A
        (polynomialShearNilmanifold patch.weight s patch.weight_le)
        (RationalTorus.trivialFiltration s) 0 1
        (fun _ y => (patch.shearObservable y : ℂ))
        (fun x => ((f x - target : ℝ) : ℂ)) cost retainedMass (Real.exp (-normalizedBudget)),
        P.productive ⊆ productive ∧ P.centerLift = centerLift ∧
          ∀ z, (P.chart z).keep = keep

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

namespace BooleanCubeKernel

theorem exists_unconditioned_arbitrary_fixed_patch_family (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (n₀ : ℕ) {X : Type*} [Fintype X] [DecidableEq X]
      (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)] (_i : X)
      {p a Λ σ : ℝ}, 0 ≤ p → 0 ≤ a → Λ ∈ Set.Icc (0 : ℝ) 1 → 0 < σ → σ ≤ 1 →
      ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
      (∀ k, (P k).Prime) → Function.Injective P →
      (∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j) →
      (∀ k, Real.exp p ≤ (P k : ℝ)) →
      ∀ (N : X → ℕ),
        (∀ j, unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
          (unconditionedSpatialTrimFraction (Fintype.card X) σ)
          (unconditionedCollisionWidth P σ) ≤ (N j : ℝ)) →
      ∀ (f : (X → ℤ) → ℝ), (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
        a + σ ≤ (𝔼 x ∈ integerBox N, f x) →
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
      let W := trimmedSpatialWidths (K := Fin n₀) (unconditionedResidueSiteBound P) τ N
      let R := spatialTrimMargin τ N
      let q := p + (n₀ : ℝ) + 2
      let D := min d₀ ⌊p⌋₊
      ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
        (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
      let law := selectedJointReference (trimmedIntegerBox N R)
        (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
      ∃ (productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)),
        σ / 4 ≤ law.mass productive ∧
        (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
        (∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ u : ∀ k, ZMod (P k),
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N) ∧
      ∃ (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots (Fin n₀) d w)
        (localForm : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          PolynomialSlots (Fin n₀) d w)
        (localLaw : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          FiniteProbabilityWeights (integerBox P))
        (retained : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)),
        d ≤ d₀ ∧ d ≤ D ∧ (∀ j, 1 ≤ w j) ∧ (∀ j, w j ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((q + 2) ^ E) ∧
        (∀ j, realPolynomialMass (B.center j) ≤ (q + 2) ^ E) ∧
        retained ⊆ productive ∧
        (law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        ((σ / 4) / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        (∀ z ∈ retained, ∃ m, 0 < m ∧ ∃ (S : ResidueBoxSlice P m)
          (hlen : ∀ j, 0 < S.length j),
          (∀ j, Real.exp (-p) * (P j : ℝ) ≤ (S.length j : ℝ)) ∧
          localLaw z = S.fullSliceLaw hlen) ∧
        ∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
          (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
            (B.shearTransformedSlots hw
              ((localForm z).loweringAt (fun j => (x.val j : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hfixed⟩ := exists_relative_finite_returned_slice_normalization s
  refine ⟨E, hE, ?_⟩
  intro n₀ X _ _ P _ i p a Λ σ hp ha hΛ hσ hσ1 d₀ habsolute hprime hdistinct
    hcomparable hcutoff N hN f hf hfree hmean
  let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
  let W := trimmedSpatialWidths (K := Fin n₀) (unconditionedResidueSiteBound P) τ N
  let R := spatialTrimMargin τ N
  let q := p + (n₀ : ℝ) + 2
  let D := min d₀ ⌊p⌋₊
  obtain ⟨hW, hR, hZ, productive, hmass, hinj, hreturn, hinside⟩ :=
    exists_unconditioned_arbitrary_absolute_family s n₀ P i ha hσ hσ1 d₀ habsolute
      hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
  let law := selectedJointReference (trimmedIntegerBox N R)
    (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
  have hprod : 0 < law.mass productive := (div_pos hσ (by norm_num)).trans_le hmass
  have hnonempty : productive.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hprod
  obtain ⟨z₀, _⟩ := hnonempty
  let : Nonempty (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) := ⟨z₀⟩
  have hbound (z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)
      (x : Fin n₀ → ℤ) (hx : x ∈ integerBox P) :
      f (jointIntegerPhysicalSite x (z.1.val,z.2.val)) ∈ Set.Icc (0 : ℝ) 1 := by
    have hrep : residueBoxIntegerPoint P (fun j => (x j : ZMod (P j))) = x := by
      funext j
      have hxj := (mem_integerBox P x).mp hx j
      dsimp only [residueBoxIntegerPoint]
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hxj.1 hxj.2]
    have hi := hinside z (fun j => (x j : ZMod (P j)))
    rw [hrep] at hi
    exact hf _ hi
  obtain ⟨localLaw, d, w, hw, Ψ, B, localForm, retained, hd, hd₀, hpos, hws, hΨ, hB,
      hsub, hretained, hcertificate, hlocal⟩ :=
    hfixed law productive hprod P (fun j => (hprime j).pos) p hp Λ hΛ d₀
      (fun z x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) hbound hreturn
  refine ⟨hW, hR, hZ, productive, hmass, hinj, hinside, d, w, hw, Ψ, B,
    localForm, localLaw, retained, hd₀, hd, hpos, hws,
    ?_, ?_, hsub, ?_, ?_, hcertificate, ?_⟩
  · simpa only [Fintype.card_fin] using hΨ
  · simpa only [Fintype.card_fin] using hB
  · simpa only [Fintype.card_fin] using hretained
  · have hle := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmass (by positivity : (0 : ℝ) ≤ ((D + 1) * (s + 1) ^ D : ℕ)))
      (Real.exp_nonneg (-((q + 2) ^ E)))
    exact hle.trans (by simpa only [Fintype.card_fin] using hretained)
  · simpa only [Fintype.card_fin] using hlocal

end BooleanCubeKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteScheduleCandidateDetection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

section General

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (sourceU pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
variable (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

def PreparedScheduledDirectSourceAvailability
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ) : Prop :=
  ∀ α : ℝ, Real.exp (-(2 * sourceU + 4 * pModel + 7)) ≤ α → α ≤ 1 →
    PreparedModularGeneralDirectDetectionFreeTrimPreparedSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := sourceU) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (α := α) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

include ν bW μ in

theorem preparedFiniteScheduleGeometryDirectSource
    (Cdetect : ℕ) (hCdetect : Cdetect = sampledSupportedSlicedDetectionConstant s Pdetect)
    (hsm : s ≤ m)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B)) Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s Cdetect nX
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog sourceU pModel) pRadius
      (2 * sourceU + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσone : ∀ j, σ j ≤ 1)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((j.val + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hcapacity : (s + 1) * (s + 3) ≤ Fintype.card G) :
    PreparedScheduledDirectSourceAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  let : CompactSpace (CoefficientTorus (K := Fin (s + 1)) U) :=
    coefficientTorus_compact_of_lattice U
  let : MeasurableSpace (CoefficientTorus (K := Fin (s + 1)) U) := borel _
  let : BorelSpace (CoefficientTorus (K := Fin (s + 1)) U) := ⟨rfl⟩
  let : MeasurableSpace (SiteTorus (Finset (Fin (s + 1))) U) := borel _
  let : BorelSpace (SiteTorus (Finset (Fin (s + 1))) U) := ⟨rfl⟩
  intro α hαlower hαone
  rw [hCdetect] at scalar geometryAt
  exact preparedUniformDegreeDirectSource_of_geometry
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := sourceU) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (α := α) (τ := τ)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ)
    (μrows := probabilityAddHaar (CoefficientTorus (K := Fin (s + 1)) U))
    hsm Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius
    scalar geometryAt hRone hRinv hσone hSLate hBa hBi hcapacity hαlower hαone

end General

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

private def AllocatedNativeSliceDetection
    {m degree : ℕ} {X K Ω : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype Ω]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sides : K → ℕ) (law : FiniteProbabilityWeights Ω)
    (physical : Ω → integerBox sides → X → ℤ) (pSlice pTest pNative α : ℝ) : Prop :=
  ∀ {Tests : Ω → Type} [∀ z, Nonempty (Tests z)]
    {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)]
    [∀ z j, LieAlgebra ℚ (Ldetect z j)] {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
    (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) degree (dims z j))
    (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : K => 1))
    (slices : ∀ z, Tests z → Finset (integerBox sides))
    (origin : ∀ z, Tests z → K → ℤ) (step : ∀ z, Tests z → ℕ)
    (length : ∀ z, Tests z → K → ℕ),
    (∀ z j, 0 < step z j) →
    (∀ z j, (slices z j).image Subtype.val = commonStrideBox (origin z j) (step z j) (length z j)) →
    (∀ z j, IsDenseCommonStrideBox sides pSlice ((slices z j).image Subtype.val)) →
    (∀ z j, (Vdetect z j).ComplexityLE pTest) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    SampledSliceNativeDetection J N hbox poly law physical slices
      (fun z j t => star ((Vdetect z j).eval (commonStrideIndex (origin z j) (step z j) t.val)))
      degree pNative α

variable {m s nX : ℕ} {G : Type} [Fintype G] [decG : DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ)
    (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
    (Pdetect : Polynomial ℕ) (u pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
    (α τ : ℝ)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

local notation "pTest" => Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog u pModel)

set_option maxHeartbeats 950000 in
theorem exists_allocatedExternalCandidateSamplerFamily_nativeDetection
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hPrepared : PreparedModularGeneralConditionalDetectionFreeTrimSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := u) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (α := α) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget)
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
    (hτ : 0 < τ) (hτInv : τ⁻¹ ≤ Real.exp Pphysical)
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog u pModel) (allocatedModelTestLog u pModel) (α / 2))
      Pphysical coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m s)
        (s + 1) Pmaster Plate).required ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m s)
        (s + 1) Pmaster Plate).required ≤ Rrank)
    (hCells : cells.Nonempty) (hα : 0 < α)
    (hdimension : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pTest) :
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m s)
      (s + 1) Pmaster Plate
    ∃ A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hmem τ ξ stride cells,
      (∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
        let Zc := selectedJointDensityMass
          (trimmedIntegerBox N (spatialTrimMargin τ N)) stride cells
          (allocatedExternalCandidateWidths B U basis S N τ ξ)
          (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
        |Zc - 1| ≤ Real.exp (-r.E) ∧ Zc ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
          0 < Zc ∧ Zc⁻¹ ≤ 2) ∧
      ∀ center, (A center).NativeDetection s pSlice pTest r.nativeBudget α := by
  intro r
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hcenter, hweight, hdetect⟩ :=
    hPrepared hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff hτ hτInv hτHalf hτDim hξ hξSmall hξLate
      cells poly hp hmem hsize hrank hRank hCells
  have hV := narrowTrimmedSpatialWidths_pos (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)) hτ hξ N hN
  have hD : ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      AllocatedNativeSliceDetection (degree := s) J N hbox poly
        (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S))
        (selectedJointFiniteLaw (trimmedIntegerBox N (spatialTrimMargin τ N)) hbases stride cells
          (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
            (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) τ ξ N)
          hV hmass
          (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
          (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center)
          (hcenter center).2.2.1)
        (fun z t => jointIntegerPhysicalSite t.val (z.1.val, z.2.val))
        pSlice pTest r.nativeBudget α := by
    intro center Tests _ Ldetect _ _ dims _ _ _ _ Ddetect Vdetect slices origin step length
      hstep hshape hdense hcomplex hnorm signal hsignal hsupp hlarge
    exact hdetect center Ddetect Vdetect slices origin step length hstep hshape hdense
      hdimension hcomplex hnorm signal hα hsignal hsupp hlarge
  clear hdetect hweight hnormalizer
  have hwidth : allocatedExternalCandidateWidths B U basis S N τ ξ =
      narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
        (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) τ ξ N := by
    exact allocatedExternalCandidateWidths_eq B U basis S N τ ξ
  have hdec : (fun a b : Fin nX => Classical.propDecidable (a = b)) =
      instDecidableEqFin nX := Subsingleton.elim _ _
  have hdecG : (fun a b : G => Classical.propDecidable (a = b)) = decG :=
    Subsingleton.elim _ _
  revert hV hbases hbox hmass hcenter hD
  rw [← hdec, ← hdecG, ← hwidth]
  intro hbases hbox hmass hcenter hV hD
  let A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hmem τ ξ stride cells :=
    fun center => ⟨hN, hτ, hξ, hstride, hbases, hmass, (hcenter center).2.2.1⟩
  refine ⟨A, hcenter, ?_⟩
  exact hD

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ} (selection : Fin (s + 1) ↪ G) (Pdetect : Polynomial ℕ)

theorem preparedFiniteScheduleDirectWidth_inv
    (Cdetect : ℕ)
    (hCdetect : Cdetect = sampledSupportedSlicedDetectionConstant s Pdetect)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice α : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B)) Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s Cdetect nX
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog sourceU pModel) pRadius
      (2 * sourceU + 4 * pModel + 7) pGain)
    (hα : Real.exp (-(2 * sourceU + 4 * pModel + 7)) ≤ α) :
    (normalizedTupleNarrowWidth (Fin nX) (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog sourceU pModel) (allocatedModelTestLog sourceU pModel) α)
      Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate := by
  rw [hCdetect] at scalar geometryAt
  have hMk := (geometryAt.2 α hα).2.1
  have hCoarse : 0 ≤ coarseTarget := by
    linarith only [scalar.gain_master.1, scalar.coarse_lower]
  have hwidth := preparedModularDetector_narrow_width B selection scalar.physical_master.1
    hCoarse (hMk.trans (Real.exp_le_exp.mpr scalar.kernel_physical))
    scalar.detector_physical scalar.variables_physical scalar.ambient_physical
  exact hwidth.2.trans (Real.exp_le_exp.mpr scalar.xi_late)

theorem preparedFiniteScheduleDirectWidth
    (Cdetect : ℕ)
    (hCdetect : Cdetect = sampledSupportedSlicedDetectionConstant s Pdetect)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice α : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B)) Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s Cdetect nX
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog sourceU pModel) pRadius
      (2 * sourceU + 4 * pModel + 7) pGain)
    (hα : Real.exp (-(2 * sourceU + 4 * pModel + 7)) ≤ α) :
    Real.exp (-Plate) ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog sourceU pModel) (allocatedModelTestLog sourceU pModel) α)
      Pphysical coarseTarget := by
  have h := preparedFiniteScheduleDirectWidth_inv B U basis S selection Pdetect Cdetect
    hCdetect Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical
    coarseTarget pRadius sourceU pModel pSlice α scalar geometryAt hα
  have hchoice := sharedWidthNormalizedTuplePreparedChoice (fun _ : Unit => s + 1)
    (fun _ => allocatedDetectedKernelCutoff s G
      (Fintype.card (LayerSamplerVariables G I n B)) Pdetect
      (allocatedModelTestLog sourceU pModel) (allocatedModelTestLog sourceU pModel) α)
    (fun _ => selection) (fun _ => Pphysical) (fun _ => coarseTarget) Plate (fun _ => h)
  exact hchoice.2.2 ()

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

theorem preparedFiniteScheduleCandidateDetection
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget : ℝ) (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDirectSourceAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget)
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
    (hτ : 0 < τ) (hτInv : τ⁻¹ ≤ Real.exp Pphysical)
    (hτHalf : τ ≤ 1 / 2) (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hξSmall : ∀ k, ξ ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
      (allocatedDetectedKernelCutoff (degree k) G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (sourceU k) (modelLog k))
        (allocatedModelTestLog (sourceU k) (modelLog k)) (α k / 2))
      Pphysical coarseTarget)
    (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
    {Rrank : ℝ}
    (hsize : ∀ k i, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) Pmaster Plate).required ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRank : ∀ k, Real.exp
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) Pmaster Plate).required ≤ Rrank)
    (hCells : cells.Nonempty)
    (hdimension : ∀ k, (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
    (A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hmem τ ξ stride cells) :
    ∀ k center, (A center).NativeDetection (degree k) (sliceLog k)
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (allocatedModelTestLog (sourceU k) (modelLog k)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) Pmaster Plate).nativeBudget (α k) := by
  intro k
  have hDirect := hAvailable k (α k / 2) (hαLower k) (hαHalfOne k)
  have hconditional := preparedModularGeneralConditionalDetectionFreeTrimSharedWidth_of_direct
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection k) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
    (Vtail := Vtail) (α := α k) (τ := τ) (hb := hb) (o := o)
    Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget hDirect
  have hα : 0 < α k := by
    have hhalf := (Real.exp_pos _).trans_le (hαLower k)
    linarith only [hhalf]
  obtain ⟨Ak, _hcenter, hdetect⟩ :=
    exists_allocatedExternalCandidateSamplerFamily_nativeDetection
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
      (Vtail := Vtail) (α := α k) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget hconditional
      hstride hstrideBound C hC hCbound hchart Cforward hforward hForward hVtail hVactual
      hprofile hcutoff hτ hτInv hτHalf hτDim hξ (hξSmall k) hξLate
      cells poly hp hmem (hsize k) hrank (hRank k) hCells hα (hdimension k)
  have hsame : Ak = A := Subsingleton.elim _ _
  rw [hsame] at hdetect
  exact hdetect

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCandidateStageScalarBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open NilpotentLieFiltration

def allocatedCandidateStageResetInput (s m : ℕ) (v : ℝ) : ℝ :=
  v + (v + 2) ^ 4 + ((s : ℝ) + 1) + s * (v + 1) +
    s * (((m : ℝ) + 1) + m * (v + 1))

noncomputable def allocatedCandidateStageResetLog (s m : ℕ) (v : ℝ) : ℝ :=
  (allocatedCandidateStageResetInput s m v + allocatedFrozenCurrentGradeResetConstant s 1) ^
    allocatedFrozenCurrentGradeResetConstant s 1

noncomputable def allocatedCandidateStageLocalInput (s m : ℕ) (v : ℝ) : ℝ :=
  allocatedCandidateStageResetLog s m v + v ^ 2 + 2 * v + 2

noncomputable def allocatedCandidateStageSliceLog (s m : ℕ) (v : ℝ) : ℝ :=
  (allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ)) ^ (s + 401) +
    2 * (v + 2) ^ 9 + v + s + 4

attribute [local irreducible] allocatedFrozenCurrentGradeResetConstant
  allocatedCandidateStageResetLog allocatedCandidateStageLocalInput allocatedCandidateStageSliceLog

theorem allocatedCandidateStage_reset_lower (s m : ℕ) {v : ℝ} (hv : 2 ≤ v) :
    v + (v + 2) ^ 4 ≤ allocatedCandidateStageResetInput s m v := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hrest : 0 ≤ ((s : ℝ) + 1) + s * (v + 1) +
      s * (((m : ℝ) + 1) + m * (v + 1)) := by positivity
  unfold allocatedCandidateStageResetInput
  linarith only [hrest]

theorem allocatedCandidateStage_reset_bounds (s m : ℕ) {v : ℝ} (hv : 2 ≤ v) :
    v ≤ allocatedCandidateStageResetInput s m v ∧
    0 ≤ allocatedCandidateStageResetInput s m v := by
  have h := allocatedCandidateStage_reset_lower s m hv
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hpow : 0 ≤ (v + 2) ^ 4 := by positivity
  exact ⟨by linarith only [h, hpow], by linarith only [h, hpow, hv0]⟩

theorem allocatedCandidateStage_allowance (s m dtags dsampler : ℕ)
    {v budget : ℝ} (hv : 2 ≤ v) (htags : (dtags : ℝ) ≤ v)
    (hsampler : (dsampler : ℝ) ≤ v) (hbudget : budget ≤ v) :
    ((s : ℝ) + 1) * ((dtags : ℝ) + 1) ^ s * Real.exp budget *
      ((((m : ℝ) + 1) * ((dsampler : ℝ) + 1) ^ m) ^ s) ≤
        Real.exp (allocatedCandidateStageResetInput s m v + 2) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have htagsExp : (dtags : ℝ) + 1 ≤ Real.exp (v + 1) := by
    linarith only [htags, Real.add_one_le_exp (v + 1)]
  have hsamplerExp : (dsampler : ℝ) + 1 ≤ Real.exp (v + 1) := by
    linarith only [hsampler, Real.add_one_le_exp (v + 1)]
  have hsExp : (s : ℝ) + 1 ≤ Real.exp ((s : ℝ) + 1) := by
    linarith only [Real.add_one_le_exp ((s : ℝ) + 1)]
  have hmExp : (m : ℝ) + 1 ≤ Real.exp ((m : ℝ) + 1) := by
    linarith only [Real.add_one_le_exp ((m : ℝ) + 1)]
  have htagsPow : ((dtags : ℝ) + 1) ^ s ≤ Real.exp ((s : ℝ) * (v + 1)) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) htagsExp s
  have hsamplerPow : ((dsampler : ℝ) + 1) ^ m ≤ Real.exp ((m : ℝ) * (v + 1)) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) hsamplerExp m
  have hinner : ((m : ℝ) + 1) * ((dsampler : ℝ) + 1) ^ m ≤
      Real.exp (((m : ℝ) + 1) + m * (v + 1)) := by
    rw [Real.exp_add]
    exact mul_le_mul hmExp hsamplerPow (by positivity) (Real.exp_nonneg _)
  have hinnerPow : (((m : ℝ) + 1) * ((dsampler : ℝ) + 1) ^ m) ^ s ≤
      Real.exp ((s : ℝ) * (((m : ℝ) + 1) + m * (v + 1))) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) hinner s
  calc
    _ ≤ Real.exp ((s : ℝ) + 1) * Real.exp ((s : ℝ) * (v + 1)) * Real.exp budget *
        Real.exp ((s : ℝ) * (((m : ℝ) + 1) + m * (v + 1))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hsExp htagsPow (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _))
        hinnerPow (by positivity) (by positivity)
    _ = Real.exp (((s : ℝ) + 1) + s * (v + 1) + budget +
        s * (((m : ℝ) + 1) + m * (v + 1))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hpow : 0 ≤ (v + 2) ^ 4 := by positivity
      unfold allocatedCandidateStageResetInput
      linarith only [hbudget, hpow]

theorem allocatedCandidateStage_common_bound (s m : ℕ) {v budget : ℝ}
    (hv : 2 ≤ v) (hbudget : budget ≤ v) :
    Real.exp budget * Real.exp ((v + 2) ^ 4) ≤
      Real.exp (allocatedCandidateStageResetInput s m v) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr
    ((add_le_add hbudget le_rfl).trans (allocatedCandidateStage_reset_lower s m hv))

theorem allocatedCandidateStage_mapSlow_bound (s m : ℕ) {v qNative : ℝ}
    (hv : 2 ≤ v) (hqNative : qNative ≤ v) :
    Real.exp ((v + 2) ^ 3 + qNative) ≤
      Real.exp (allocatedCandidateStageResetInput s m v + 2) := by
  have hpow : (v + 2) ^ 3 ≤ (v + 2) ^ 4 :=
    pow_le_pow_right₀ (by linarith only [hv]) (by norm_num)
  have h := allocatedCandidateStage_reset_lower s m hv
  exact Real.exp_le_exp.mpr (by linarith only [hpow, hqNative, h])

theorem allocatedCandidateStage_resetLog_nonneg (s m : ℕ) {v : ℝ} (hv : 2 ≤ v) :
    0 ≤ allocatedCandidateStageResetLog s m v := by
  unfold allocatedCandidateStageResetLog
  exact pow_nonneg (add_nonneg (allocatedCandidateStage_reset_bounds s m hv).2
    (Nat.cast_nonneg _)) _

theorem allocatedCandidateStage_local_bounds (s m : ℕ) {v : ℝ} (hv : 2 ≤ v) :
    1 ≤ allocatedCandidateStageLocalInput s m v ∧
    v ≤ allocatedCandidateStageLocalInput s m v ∧
    allocatedCandidateStageResetLog s m v ≤ allocatedCandidateStageLocalInput s m v := by
  have hR := allocatedCandidateStage_resetLog_nonneg s m hv
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  unfold allocatedCandidateStageLocalInput
  exact ⟨by linarith only [hR, hv, hv2], by linarith only [hR, hv, hv2],
    by linarith only [hv, hv2]⟩

theorem allocatedCandidateStage_localSize_bound (s m d Hθ : ℕ) {v : ℝ}
    (_hv : 2 ≤ v) (hd : (d : ℝ) ≤ v) (hθ : (Hθ : ℝ) ≤ Real.exp v) :
    (d : ℝ) * Hθ * Real.exp (allocatedCandidateStageResetLog s m v) ≤
      Real.exp (allocatedCandidateStageLocalInput s m v) := by
  have hdExp : (d : ℝ) ≤ Real.exp v := by
    linarith only [hd, Real.add_one_le_exp v]
  calc
    _ ≤ Real.exp v * Real.exp v * Real.exp (allocatedCandidateStageResetLog s m v) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hdExp hθ (Nat.cast_nonneg Hθ) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (v + v + allocatedCandidateStageResetLog s m v) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold allocatedCandidateStageLocalInput
      nlinarith only [sq_nonneg v]

theorem allocatedCandidateStage_localDen_bound (s m d Hθ : ℕ) {v : ℝ}
    (hv : 2 ≤ v) (hd : (d : ℝ) ≤ v) (hθ : (Hθ : ℝ) ≤ Real.exp v) :
    (Hθ : ℝ) ^ d * Real.exp (allocatedCandidateStageResetLog s m v) ≤
      Real.exp (allocatedCandidateStageLocalInput s m v) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hpow : (Hθ : ℝ) ^ d ≤ Real.exp ((d : ℝ) * v) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (Nat.cast_nonneg Hθ) hθ d
  calc
    _ ≤ Real.exp ((d : ℝ) * v) * Real.exp (allocatedCandidateStageResetLog s m v) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = Real.exp ((d : ℝ) * v + allocatedCandidateStageResetLog s m v) :=
      (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hdv := mul_le_mul_of_nonneg_right hd hv0
      unfold allocatedCandidateStageLocalInput
      nlinarith only [hdv, hv]

theorem allocatedCandidateStage_localCost_le_slice (s m r : ℕ) {v : ℝ}
    (hv : 2 ≤ v) (hrs : r ≤ s) :
    (allocatedCandidateStageLocalInput s m v + (r + 401 : ℕ)) ^ (r + 401) ≤
      allocatedCandidateStageSliceLog s m v := by
  have hL := (allocatedCandidateStage_local_bounds s m hv).1
  have hL0 : 0 ≤ allocatedCandidateStageLocalInput s m v := le_trans (by norm_num) hL
  have hshift : allocatedCandidateStageLocalInput s m v + (r + 401 : ℕ) ≤
      allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ) :=
    add_le_add le_rfl (Nat.cast_le.mpr (Nat.add_le_add_right hrs 401))
  have hbase : 1 ≤ allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ) := by
    linarith only [hL, Nat.cast_nonneg (α := ℝ) (s + 401)]
  have hpower :
      (allocatedCandidateStageLocalInput s m v + (r + 401 : ℕ)) ^ (r + 401) ≤
      (allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ)) ^ (s + 401) := by
    exact (pow_le_pow_left₀ (by positivity) hshift (r + 401)).trans
      (pow_le_pow_right₀ hbase (Nat.add_le_add_right hrs 401))
  have hrest : 0 ≤ 2 * (v + 2) ^ 9 + v + s + 4 := by positivity
  unfold allocatedCandidateStageSliceLog
  linarith only [hpower, hrest]

private theorem stageSlice_addition_bounds (s : ℕ) {v P R : ℝ}
    (hv : 2 ≤ v) (hP : 0 ≤ P) (hRP : R ≤ P) :
    0 ≤ P + 2 * (v + 2) ^ 9 + v + s + 4 ∧
    R ≤ P + 2 * (v + 2) ^ 9 + v + s + 4 ∧
    v + s + 1 ≤ P + 2 * (v + 2) ^ 9 + v + s + 4 ∧
    2 * (v + 2) ^ 9 < P + 2 * (v + 2) ^ 9 + v + s + 4 := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hvpow : 0 ≤ 2 * (v + 2) ^ 9 := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  exact ⟨by linarith only [hP, hvpow, hv, hs0],
    by linarith only [hRP, hvpow, hv, hs0],
    by linarith only [hP, hvpow],
    by linarith only [hP, hv, hs0]⟩

theorem allocatedCandidateStage_slice_bounds (s m : ℕ) {v : ℝ} (hv : 2 ≤ v) :
    0 ≤ allocatedCandidateStageSliceLog s m v ∧
    allocatedCandidateStageResetLog s m v ≤ allocatedCandidateStageSliceLog s m v ∧
    v + s + 1 ≤ allocatedCandidateStageSliceLog s m v ∧
    2 * (v + 2) ^ 9 < allocatedCandidateStageSliceLog s m v := by
  have hL := allocatedCandidateStage_local_bounds s m hv
  have hL0 : 0 ≤ allocatedCandidateStageLocalInput s m v := le_trans (by norm_num) hL.1
  have hbase : 1 ≤ allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ) := by
    linarith only [hL.1, Nat.cast_nonneg (α := ℝ) (s + 401)]
  have hLPow : allocatedCandidateStageLocalInput s m v ≤
      (allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ)) ^ (s + 401) := by
    calc
      _ ≤ allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ) :=
        le_add_of_nonneg_right (Nat.cast_nonneg (s + 401))
      _ = (allocatedCandidateStageLocalInput s m v + (s + 401 : ℕ)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega : 1 ≤ s + 401)
  unfold allocatedCandidateStageSliceLog
  exact stageSlice_addition_bounds s hv (hL0.trans hLPow) (hL.2.2.trans hLPow)

theorem exists_allocatedCandidateStageSliceLog_budget (s m Cbase : ℕ) :
    ∃ Cslice : ℕ, 2 ≤ Cslice ∧ ∀ b : ℝ, 0 ≤ b →
      allocatedCandidateStageSliceLog s m ((b + Cbase) ^ Cbase) ≤ (b + Cslice) ^ Cslice := by
  let V : Polynomial ℕ := (Polynomial.X + Polynomial.C Cbase) ^ Cbase
  let P : Polynomial ℕ := V + (V + 2) ^ 4 + Polynomial.C (s + 1) +
    Polynomial.C s * (V + 1) + Polynomial.C s *
      (Polynomial.C (m + 1) + Polynomial.C m * (V + 1))
  let Creset := allocatedFrozenCurrentGradeResetConstant s 1
  let R : Polynomial ℕ := (P + Polynomial.C Creset) ^ Creset
  let L : Polynomial ℕ := R + V ^ 2 + 2 * V + 2
  let Q : Polynomial ℕ := (L + Polynomial.C (s + 401)) ^ (s + 401) +
    2 * (V + 2) ^ 9 + V + Polynomial.C s + 4
  obtain ⟨Cslice, hCslice, hbound⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨Cslice, hCslice, ?_⟩
  intro b hb
  simpa [Q, L, R, P, V, Creset, allocatedCandidateStageSliceLog,
    allocatedCandidateStageLocalInput, allocatedCandidateStageResetLog,
    allocatedCandidateStageResetInput, Polynomial.eval₂_pow, Nat.cast_add]
    using hbound b hb

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AllocatedCandidateHistoryLocalNiltests
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // keep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => P.withKeep keep hkeep

set_option maxHeartbeats 950000 in
theorem exists_history_current_grade_local_niltests
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (r a : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bhistory Bstage budget : ℝ)
    (history : CertifiedFullChartFiniteHistory Fmark bF ν hF J (fast).toSubmodule
      (eQ.baseChange ℝ) lift Z Set.univ U poly N Bhistory r)
    (hcontrol : FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2 budget)
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ history.K Bstage
      (r * (Fintype.card η * m)))
    (HMap l : ℕ) (pMap : ℝ) (hHMap : 1 ≤ HMap) (hl : 0 < l) (hpMap : 0 ≤ pMap)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ pMap)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ pMap)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp pMap) (hlExp : (l : ℝ) ≤ Real.exp pMap)
    (H : ℕ) (p qNative : ℝ) (hH : 1 ≤ H) (hp : 0 ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hVars : (Fintype.card Vars : ℝ) ≤ p)
    (hχ : (Fintype.card χ : ℝ) ≤ p) (hHExp : (H : ℝ) ≤ Real.exp p)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (hcommon : Real.exp budget * Real.exp ((pMap + 2) ^ 4) ≤ Real.exp p)
    (hmapSlow : Real.exp ((pMap + 2) ^ 3 + qNative) ≤ Real.exp ((p + 2) ^ a))
    (hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s * Real.exp budget *
        (((m + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) ^ s)
        ≤ Real.exp ((p + 2) ^ a))
    (hNreset : ∀ i : Vars, Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
      allocatedFrozenCurrentGradeResetConstant s a) ≤ (A.sides i.val : ℝ))
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) = (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pK Mbound LongSide : ℝ) (hpK : 0 ≤ pK) (hBstage : Bstage ≤ pK)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pK) (hM : 0 ≤ Mbound)
    (hcap : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ Mbound)
    (hLong : 1 ≤ LongSide) (hlong : ∀ i, keep i → LongSide ≤ layerSamplerBox B U btag S i)
    (hthreshold : Real.exp ((pK + 2) ^ 9) ^ 2 * Mbound < LongSide)
    (hlength : ∀ z : P.productive, ∀ i, s < ((Q).chart z).slice.length i)
    (hfactor : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : Vars => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates _ ((Q).candidate z).orbit))
    (Hθ : ℕ) (pLocal : ℝ)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hpLocal : 1 ≤ pLocal) (hLocalDim : (Fintype.card Vars : ℝ) ≤ pLocal)
    (hLocalSize : (Fintype.card κ : ℝ) * Hθ * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal)
    (hLocalDen : ((Hθ ^ Fintype.card κ : ℕ) : ℝ) * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal)
    (hNLocal : ∀ i : Vars, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (A.sides i.val : ℝ)) :
    ∃ reset : ℕ, 0 < reset ∧
      (reset : ℝ) ≤ Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ∧
      ∀ (j : η) (z : P.productive) (score : (Vars → ℤ) → ℝ),
      ∃ q : ℕ, 0 < q ∧ q ≤ Hθ ^ Fintype.card κ * reset ∧
      ∃ slice : ResidueBoxSlice (fun i : Vars => A.sides i.val) q,
        IsDenseCommonStrideBox (fun i : Vars => A.sides i.val)
          ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) slice.integerPoints ∧
        (𝔼 x : (∀ i : Vars, Fin (A.sides i.val)), score (fun i => ((x i).val : ℤ))) ≤
          (𝔼 x ∈ slice.integerPoints, score x) ∧
      ∃ T : (OrdinaryPolynomialPhase.nilmanifold r).Niltest (fun _ : Vars => 1),
        T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget r) ∧
        (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ slice.integerPoints,
          majorPhasePlateauSignal J (r + 1) poly
            (fun i => (P.centerLift (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
            (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
              (lowTaggedVectorRestrict J (r + 1) (Fmark.realSymbolGradeQuotientPolynomial bF ν hF
                (fullTaggedVariableWeight J) (fast).toSubmodule (r + 1)
                (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord)))
            (jointIntegerPhysicalSite (finiteSplitPoint keep x ((Q).chart z).fixed)
              (z.val.1.val, z.val.2.val)) *
              star (T.eval (commonStrideIndex (fun i => (slice.start i : ℤ)) q x))‖ := by
  obtain ⟨lLocal, hlLocal, hlLocalBound, _, hmarkedFactors⟩ :=
    P.exists_withKeep_marked_frozen_symbol_factors keep hkeep bD ω hD bF ν hF hφ
      hHMap hl hentries hpMap hsource htarget hHMapExp hlExp
  have hcommon' : Real.exp budget * (lLocal : ℝ) ≤ Real.exp p :=
    (mul_le_mul_of_nonneg_left hlLocalBound (Real.exp_nonneg _)).trans hcommon
  obtain ⟨qCurrent, _, _, reset, hreset, hresetBound, _, hlocal⟩ :=
    exists_allocated_controlled_frozen_current_grade_local_niltest (Deck := Deck) B U btag hb o S hRad hσ poly hm
      s a keep Fmark bF ν hF H lLocal p hH hlLocal hp hκ hVars hχ hHExp hbracket
      history.outer.1 history.outer.2 N A.size_pos hcontrol hcommon' hallowance hNreset
  refine ⟨reset, hreset, hresetBound, ?_⟩
  intro j z score
  obtain ⟨El, Pl, Rl, hprod, hPl, hEl, hRl⟩ :=
    hmarkedFactors z qNative W (hlength z) (hfactor z)
  have hsidePos : ∀ i : Vars, (0 : ℝ) < A.sides i.val :=
    fun i => (Real.exp_pos _).trans_le (hNreset i)
  have hEl' := Fmark.symbolSlowBound_mono bF ν hF (fun _ : Vars => 1)
    (fun i => (A.sides i.val : ℝ)) hsidePos hmapSlow El hEl
  have hden : ((Hθ ^ Fintype.card κ * reset : ℕ) : ℝ) ≤ Real.exp pLocal := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hresetBound (Nat.cast_nonneg _)).trans hLocalDen
  have hrecover := P.withKeep_chart_recovered z
  have hspatial := P.currentGrade_spatial_support z
  have hfixed := ((Q).chart z).fixed_in_box
  exact hlocal hr fast vg hspan hvg eQ j P.centerLift z.val.1.val z.val.2.val
    (P.chart z).sample (P.chart z).read hrecover A.trim_pos hτ hξ hspatial
    ((Q).chart z).fixed hfixed hσone Cgeo hCgeo hchart hsmall hpoly
    history.K Bstage pK Mbound LongSide (r * (Fintype.card η * m)) hcertificate
    (fun point hpoint => history.retained point (Set.mem_univ _) hpoint)
    hpK hBstage hJ hM hcap hLong hlong hthreshold gmark
    (fun point hpoint d hd => history.invariant_outer point hpoint d (by omega))
    El Pl Rl hprod hPl hEl' hRl Hθ pLocal (hθ j) hpLocal hLocalDim hLocalSize hden score hNLocal

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComparableScalarPhysicalFamilyPatch
noncomputable section
namespace OAI

section

namespace Erdos3

theorem comparableScalarSlice_early_room (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    {p P0 : ℝ} (hp : 2 ≤ p)
    (hP0 : 3 * (8 * (((r * d : ℕ) : ℝ) + 1) * (p + 1)) + 10 ≤ P0) :
    p + 4 * (r : ℝ) + 4 ≤ P0 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrd : (r : ℝ) ≤ ((r * d : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith
  have hm : 0 ≤ (((r * d : ℕ) : ℝ) - r) * (p + 1) :=
    mul_nonneg (sub_nonneg.mpr hrd) (by linarith)
  nlinarith

theorem comparableScalarSlice_extra_caps (r : ℕ)
    {p P0 density : ℝ} (hp : 0 ≤ p) (hdensity : 0 < density)
    (hinv : density⁻¹ ≤ Real.exp p) (hroom : p + 4 * (r : ℝ) + 4 ≤ P0) :
    2 * (r : ℝ) ≤ Real.exp P0 ∧
    (density / 2)⁻¹ ≤ Real.exp P0 ∧
    4 * (r : ℝ) / density ≤ Real.exp P0 ∧
    (⌈2 / density⌉₊ : ℝ) ≤ Real.exp P0 := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hone : (1 : ℝ) ≤ Real.exp p := Real.one_le_exp_iff.mpr hp
  have hcap : 4 * Real.exp p ≤ Real.exp P0 := by
    calc
      _ ≤ Real.exp 4 * Real.exp p := mul_le_mul_of_nonneg_right h4 (Real.exp_pos p).le
      _ = Real.exp (4 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (show 2 * (r : ℝ) ≤ Real.exp (2 * r) by
      linarith [Real.add_one_le_exp (2 * (r : ℝ))]).trans
    exact Real.exp_le_exp.mpr (by linarith)
  · have he : (density / 2)⁻¹ = 2 * density⁻¹ := by field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left hinv (by norm_num)).trans
      ((by nlinarith [Real.exp_pos p] : 2 * Real.exp p ≤ 4 * Real.exp p).trans hcap)
  · rw [div_eq_mul_inv]
    calc
      _ ≤ (4 * (r : ℝ)) * Real.exp p := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ Real.exp (4 * r) * Real.exp p := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (4 * (r : ℝ))]) (Real.exp_pos p).le
      _ = Real.exp (4 * r + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 2 / density by positivity)).le
    rw [div_eq_mul_inv] at hceil
    have hx := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
    exact (show (⌈2 / density⌉₊ : ℝ) ≤ 4 * Real.exp p by
      simpa only [div_eq_mul_inv] using (show (⌈2 * density⁻¹⌉₊ : ℝ) ≤ 4 * Real.exp p by
        linarith)).trans hcap

theorem comparableScalarSlice_long_scale {p budget density : ℝ}
    (hdensity : Real.exp (-p) ≤ density) (hbudget : p + 4 ≤ budget) :
    4 ≤ density * Real.exp budget := by
  have hpos : 0 < density := (Real.exp_pos (-p)).trans_le hdensity
  calc
    4 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    _ = Real.exp (-p) * Real.exp (p + 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ density * Real.exp budget := mul_le_mul hdensity (Real.exp_le_exp.mpr hbudget)
      (Real.exp_nonneg _) hpos.le

end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v w
noncomputable section
attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox

theorem exists_indexed_comparableScalarSliceGeometryTransfer (s d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ∃ E : ℕ, 2 ≤ E ∧
    ∀ {K : Type w} [Fintype K] [DecidableEq K] (_hK : Fintype.card K = d),
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget σ density : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p →
    ((r*d : ℕ) : ℝ) ≤ Real.exp P0 → 2 * (r : ℝ) ≤ Real.exp P0 → (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    0 < density → (density / 2)⁻¹ ≤ Real.exp P0 →
    4 * (r : ℝ) / density ≤ Real.exp P0 →
    0 < σ → σ ≤ 1 →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    τ⁻¹ ≤ Real.exp P0 → canonicalJointFrameWindowConstant (r*d) τ ≤ Real.exp P0 →
    4 * ((Fintype.card (K × I) : ℝ) + 1) ≤ p →
    0 ≤ budget →
    scalarInitialThreshold E (Fintype.card (Option K × I))
      (Fintype.card I) d epsilon p P0 ≤ budget →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let L := Real.exp budget
    ∀ (parameters : K → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ (q : ℕ) (S : ResidueBoxSlice parameters q),
      0 < q → (q : ℝ) ≤ Real.exp P0 → 4 ≤ density * L →
      (∀ j, density * L / 2 ≤ (S.length j : ℝ)) →
    ∀ (N : I → ℕ), (∀ i, Real.exp ((((r*d : ℕ) : ℝ) + 4) * (budget + P0 + 20)) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := K) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ j : K, (0 : ℤ) < S.length j),
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-p) <
          (integerBoxUniformWeights (fun _ : K => (0 : ℤ)) (fun j => (S.length j : ℤ)) hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  let E := Classical.choose (exists_unconditioned_trimmed_threshold_transfer.{u,v,w} s)
  have hE : 2 ≤ E := (Classical.choose_spec
    (exists_unconditioned_trimmed_threshold_transfer.{u,v,w} s)).1
  refine ⟨E, hE, ?_⟩
  intro K _ _ hK I V _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget σ density
    hp hepsilon hepsilon1 hP0 htargetP0 hepsP0 hlevel hlevel2 hnTarget hDP0 hratioP0 hprofile
    hdensity hdensityP0 hwidthP0 hσ hσ1 τ hτP0 hKP0 hframeDim hbudget0 hbudget
    g hg L parameters hlo hhi q S hq hqP0 hlong hlength N hN hunit Wsite width margin
  have data := indexedComparableScalarGeometryData d r hd hr hK hP0 hbudget0 hDP0 hprofile hσ hσ1 hτP0
    parameters hlo hhi N hN
  let : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  have hratio : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  obtain ⟨hparam, hparMin, hparSide, hparWidth, hwidthRatio, hrelative, hleft, hright⟩ :=
    S.comparableScalarSliceParameterBox_bounds hq data.hL hdensity hratio hlong hhi hlength
  refine ⟨data.hwidth, data.hmargin, data.hZ, hparam, ?_⟩
  intro h hh hupper
  have hPone : (1 : ℝ) ≤ Real.exp P0 := Real.one_le_exp_iff.mpr hP0
  have hdD : d ≤ r*d := by have hh := Nat.mul_le_mul_right d hr; omega
  have hdP0 : (d : ℝ) ≤ Real.exp P0 :=
    (show (d : ℝ) ≤ ((r*d : ℕ) : ℝ) by exact_mod_cast hdD).trans hDP0
  have hK0 : 0 ≤ canonicalJointFrameWindowConstant (r*d) τ :=
    (by norm_num : (0 : ℝ) ≤ 2).trans
      (canonicalJointFrameWindowConstant_two_le (r*d) data.hτ data.hτ1)
  have htail := (Classical.choose_spec
    (exists_unconditioned_trimmed_threshold_transfer.{u,v,w} s)).2 nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htargetP0 hepsP0 hlevel hlevel2
    hnTarget (by simpa only [hK] using hd) (by simpa only [hK] using hdP0) hprofile
    g hg (Classical.choice (inferInstance : Nonempty K)) q (fun j => (S.start j : ℤ)) 0
    (fun j => (S.length j : ℤ)) hparam hq hqP0
    L (2 * (r : ℝ)) 1 1 (canonicalJointFrameWindowConstant (r*d) τ)
    (density / 2) (4 * (r : ℝ) / density)
    (by linarith) (by norm_num) (by norm_num) hK0 (by positivity) (by positivity)
    hratioP0 hPone hPone hKP0 hdensityP0 hwidthP0
    0 N (fun i => 2 * (N i : ℝ)) (fun _ => le_rfl)
    (fun i => by nlinarith only [Nat.cast_nonneg (α := ℝ) (N i)]) hunit h hh hupper
    ⌈(r : ℝ) * L⌉₊ (density * L / 2) hparMin hparSide hparWidth hwidthRatio hrelative
    hleft hright width data.hwidth data.hZ margin data.hmargin data.hloss data.hroot
    (fun z => by simpa only [residueProfileWidth, Nat.cast_one, div_one]
      using data.hscale (some z.1,z.2)) hframeDim 0
    data.sourceGeometry.1
    (by simpa only [Fintype.mem_piFinset, Pi.zero_apply, width, Wsite, τ, L]
      using data.sourceGeometry.2.1)
    (fun j i => by simpa only [one_mul] using data.sourceGeometry.2.2.1 j i)
    (fun j i => by simpa only [one_mul] using data.sourceGeometry.2.2.2 j i)
    (by simpa only [hK] using hbudget) le_rfl
    (by simpa only [hK] using data.physicalSize)
  have hdec : (fun a b : K => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq K) := Subsingleton.elim _ _
  rw [hdec] at htail
  exact htail

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section

local instance comparableUnconditionedScalarSliceFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card

def ComparableUnconditionedScalarSliceTransferStatement (s d r : ℕ) (epsilon : ℝ) : Prop :=
    ∃ A C F : ℕ, 3 ≤ A ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      {p σ level density : ℝ}, 2 ≤ p → (Fintype.card I : ℝ) ≤ p →
      0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp p → Real.exp (-p) ≤ level → level ≤ 2 →
    0 < density → density⁻¹ ≤ Real.exp p →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ r * L) →
    ∀ (q : ℕ) (S : ResidueBoxSlice parameters q),
      0 < q → q ≤ ⌈2 / density⌉₊ →
      (∀ j, density * L / 2 ≤ (S.length j : ℝ)) →
    ∀ (N : I → ℕ), (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ j : Fin d, (0 : ℤ) < S.length j),
    budget ≤ (p + F) ^ F ∧
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-target) <
          (integerBoxUniformWeights (fun _ : Fin d => (0 : ℤ)) (fun j => (S.length j : ℤ)) hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-target)

theorem exists_comparable_unconditioned_scalar_slice_transfer (s d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    ComparableUnconditionedScalarSliceTransferStatement.{u,v} s d r epsilon := by
  unfold ComparableUnconditionedScalarSliceTransferStatement
  obtain ⟨E, hE, hgeom⟩ := exists_comparableScalarSliceGeometryTransfer.{u,v} s d r hd hr
  obtain ⟨A, C, F, hA, hC, hF, hselect⟩ :=
    exists_comparableScalarSelectedBudget E d r hE hd hr hepsilon hepsilon1
  refine ⟨A, C, F, hA, hC, hF, ?_⟩
  intro I V _ _ _ _ _ _ _ d0 nilmanifold p σ level density hp hn hσ hσ1 hσinv hlevel hlevel2 hdensity hdensityInv
    g hg target budget L parameters hlo hhi q S hq hqCap hlength N hN hunit τ Wsite width margin
  let P0 := (A : ℝ) * (target + 1)
  have hsel := hselect (Fintype.card I) hp hn hσ hσinv
  have hpTarget := hsel.1
  have htarget := hsel.2.1
  have hnTarget := hsel.2.2.1
  have hframeDim := hsel.2.2.2.1
  have hP0 := hsel.2.2.2.2.1
  have htargetP0 := hsel.2.2.2.2.2.1
  have hepsP0 := hsel.2.2.2.2.2.2.1
  have hprofile := hsel.2.2.2.2.2.2.2.1
  have hDP0 := hsel.2.2.2.2.2.2.2.2.1
  have hdP0 := hsel.2.2.2.2.2.2.2.2.2.1
  have hrPlusOneP0 := hsel.2.2.2.2.2.2.2.2.2.2.1
  have htwoP0 := hsel.2.2.2.2.2.2.2.2.2.2.2.1
  have hτP0 := hsel.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKP0 := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbudget0 := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hthreshold := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNlog := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbudgetFinal := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hframeDim' : 4 * ((Fintype.card (Fin d × I) : ℝ) + 1) ≤ target := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, target] using hframeDim
  have hthreshold' : scalarInitialThreshold E (Fintype.card (Option (Fin d) × I))
      (Fintype.card I) d epsilon target P0 ≤ budget := by
    have hc : Fintype.card (Option (Fin d) × I) = (d + 1) * Fintype.card I := by simp
    rw [hc]
    exact hthreshold
  have hNphysical (i) : Real.exp (((r * d : ℕ) + 4 : ℝ) * (budget + P0 + 20)) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hNlog).trans (hN i)
  have hroom := comparableScalarSlice_early_room d r hd hr hp htargetP0
  obtain ⟨hratioP0, hdensityP0, hwidthP0, hqP0⟩ :=
    comparableScalarSlice_extra_caps r (by linarith : 0 ≤ p) hdensity hdensityInv hroom
  have hdensityLower : Real.exp (-p) ≤ density := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ hdensity (Real.exp_pos p)).mp hdensityInv
  have htBig : p + 4 ≤ target := by
    have hrd : (0 : ℝ) ≤ ((r*d : ℕ) : ℝ) := Nat.cast_nonneg _
    change p + 4 ≤ 8 * (((r*d : ℕ) : ℝ) + 1) * (p + 1)
    nlinarith
  have hpow : target + 2 ≤ budget := by
    change target + 2 ≤ (target + 2) ^ C
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ target + 2) (by omega : 1 ≤ C))
  have hlong : 4 ≤ density * L :=
    comparableScalarSlice_long_scale hdensityLower (htBig.trans (by linarith))
  obtain ⟨hwidth, hmargin, hZ, hparam, htail⟩ :=
    hgeom (I := I) (V := V) nilmanifold target epsilon P0 level budget σ density
      htarget hepsilon hepsilon1 hP0 htargetP0 hepsP0
      ((Real.exp_le_exp.mpr (neg_le_neg hpTarget)).trans hlevel)
      hlevel2 hnTarget hDP0 hratioP0 hprofile hdensity hdensityP0 hwidthP0
      hσ hσ1 hτP0 hKP0 hframeDim' hbudget0 hthreshold'
      g (hg.mono hpTarget) parameters hlo hhi q S hq
      ((Nat.cast_le.mpr hqCap).trans hqP0) hlong hlength N hNphysical hunit
  exact ⟨hwidth, hmargin, hZ, hparam, hbudgetFinal, htail⟩

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v w
noncomputable section

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card

def IndexedComparableUnconditionedScalarSliceTransferStatement (s d r : ℕ) (epsilon : ℝ) : Prop :=
    ∃ A C F : ℕ, 3 ≤ A ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {K : Type w} [Fintype K] [DecidableEq K] (_hK : Fintype.card K = d),
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      {p σ level density : ℝ}, 2 ≤ p → (Fintype.card I : ℝ) ≤ p →
      0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp p → Real.exp (-p) ≤ level → level ≤ 2 →
    0 < density → density⁻¹ ≤ Real.exp p →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ (parameters : K → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ r * L) →
    ∀ (q : ℕ) (S : ResidueBoxSlice parameters q),
      0 < q → q ≤ ⌈2 / density⌉₊ →
      (∀ j, density * L / 2 ≤ (S.length j : ℝ)) →
    ∀ (N : I → ℕ), (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := K) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ j : K, (0 : ℤ) < S.length j),
    budget ≤ (p + F) ^ F ∧
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-target) <
          (integerBoxUniformWeights (fun _ : K => (0 : ℤ)) (fun j => (S.length j : ℤ)) hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-target)

theorem exists_indexed_comparable_unconditioned_scalar_slice_transfer (s d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    IndexedComparableUnconditionedScalarSliceTransferStatement.{u,v,w} s d r epsilon := by
  unfold IndexedComparableUnconditionedScalarSliceTransferStatement
  obtain ⟨E, hE, hgeom⟩ := exists_indexed_comparableScalarSliceGeometryTransfer.{u,v,w} s d r hd hr
  obtain ⟨A, C, F, hA, hC, hF, hselect⟩ :=
    exists_comparableScalarSelectedBudget E d r hE hd hr hepsilon hepsilon1
  refine ⟨A, C, F, hA, hC, hF, ?_⟩
  intro K _ _ hK I V _ _ _ _ _ _ _ d0 nilmanifold p σ level density hp hn hσ hσ1 hσinv hlevel hlevel2 hdensity hdensityInv
    g hg target budget L parameters hlo hhi q S hq hqCap hlength N hN hunit τ Wsite width margin
  let P0 := (A : ℝ) * (target + 1)
  have hsel := hselect (Fintype.card I) hp hn hσ hσinv
  have hpTarget := hsel.1
  have htarget := hsel.2.1
  have hnTarget := hsel.2.2.1
  have hframeDim := hsel.2.2.2.1
  have hP0 := hsel.2.2.2.2.1
  have htargetP0 := hsel.2.2.2.2.2.1
  have hepsP0 := hsel.2.2.2.2.2.2.1
  have hprofile := hsel.2.2.2.2.2.2.2.1
  have hDP0 := hsel.2.2.2.2.2.2.2.2.1
  have hdP0 := hsel.2.2.2.2.2.2.2.2.2.1
  have hrPlusOneP0 := hsel.2.2.2.2.2.2.2.2.2.2.1
  have htwoP0 := hsel.2.2.2.2.2.2.2.2.2.2.2.1
  have hτP0 := hsel.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKP0 := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbudget0 := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hthreshold := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNlog := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbudgetFinal := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hframeDim' : 4 * ((Fintype.card (K × I) : ℝ) + 1) ≤ target := by
    simpa only [Fintype.card_prod, hK, Nat.cast_mul, target] using hframeDim
  have hthreshold' : scalarInitialThreshold E (Fintype.card (Option K × I))
      (Fintype.card I) d epsilon target P0 ≤ budget := by
    have hc : Fintype.card (Option K × I) = (d + 1) * Fintype.card I := by simp [hK]
    rw [hc]
    exact hthreshold
  have hNphysical (i) : Real.exp (((r * d : ℕ) + 4 : ℝ) * (budget + P0 + 20)) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hNlog).trans (hN i)
  have hroom := comparableScalarSlice_early_room d r hd hr hp htargetP0
  obtain ⟨hratioP0, hdensityP0, hwidthP0, hqP0⟩ :=
    comparableScalarSlice_extra_caps r (by linarith : 0 ≤ p) hdensity hdensityInv hroom
  have hdensityLower : Real.exp (-p) ≤ density := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ hdensity (Real.exp_pos p)).mp hdensityInv
  have htBig : p + 4 ≤ target := by
    have hrd : (0 : ℝ) ≤ ((r*d : ℕ) : ℝ) := Nat.cast_nonneg _
    change p + 4 ≤ 8 * (((r*d : ℕ) : ℝ) + 1) * (p + 1)
    nlinarith
  have hpow : target + 2 ≤ budget := by
    change target + 2 ≤ (target + 2) ^ C
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ target + 2) (by omega : 1 ≤ C))
  have hlong : 4 ≤ density * L :=
    comparableScalarSlice_long_scale hdensityLower (htBig.trans (by linarith))
  obtain ⟨hwidth, hmargin, hZ, hparam, htail⟩ :=
    hgeom hK (I := I) (V := V) nilmanifold target epsilon P0 level budget σ density
      htarget hepsilon hepsilon1 hP0 htargetP0 hepsP0
      ((Real.exp_le_exp.mpr (neg_le_neg hpTarget)).trans hlevel)
      hlevel2 hnTarget hDP0 hratioP0 hprofile hdensity hdensityP0 hwidthP0
      hσ hσ1 hτP0 hKP0 hframeDim' hbudget0 hthreshold'
      g (hg.mono hpTarget) parameters hlo hhi q S hq
      ((Nat.cast_le.mpr hqCap).trans hqP0) hlong hlength N hNphysical hunit
  exact ⟨hwidth, hmargin, hZ, hparam, hbudgetFinal, htail⟩

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v w
noncomputable section

local instance comparableScalarSharedSliceFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card

def ComparableScalarSharedSliceTailStatement (s d r : ℕ) (epsilon : ℝ) : Prop :=
    ∃ A C F : ℕ, 3 ≤ A ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      {p σ level density : ℝ}, 2 ≤ p → (Fintype.card I : ℝ) ≤ p →
      0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp p → Real.exp (-p) ≤ level → level ≤ 2 →
    0 < density → density⁻¹ ≤ Real.exp p →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ r * L) →
    ∀ {κ : Type w} [Fintype κ] [Nonempty κ]
      (stride : κ → ℕ) (S : ∀ c, ResidueBoxSlice parameters (stride c)),
      (∀ c, 0 < stride c) → (∀ c, stride c ≤ ⌈2 / density⌉₊) →
      (∀ c j, density * L / 2 ≤ ((S c).length j : ℝ)) →
    ∀ (N : I → ℕ), (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ c j, (0 : ℤ) < (S c).length j),
    budget ≤ (p + F) ^ F ∧
    ∀ (c : κ) (h : (I → ℤ) → ℂ),
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-target) <
          (integerBoxUniformWeights (fun _ : Fin d => (0 : ℤ)) (fun j => ((S c).length j : ℤ)) (hparam c)).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => ((S c).start j : ℤ) + (stride c : ℤ) * (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => ((S c).start j : ℤ) + (stride c : ℤ) * (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-target)

theorem exists_comparable_scalar_shared_slice_tail (s d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    ComparableScalarSharedSliceTailStatement.{u,v,w} s d r epsilon := by
  obtain ⟨A, C, F, hA, hC, hF, htransfer⟩ :=
    exists_comparable_unconditioned_scalar_slice_transfer.{u,v} s d r hd hr hepsilon hepsilon1
  refine ⟨A, C, F, hA, hC, hF, ?_⟩
  intro I V _ _ _ _ _ _ _ d0 nilmanifold p σ level density hp hn hσ hσ1 hσinv
    hlevel hlevel2 hdensity hdensityInv g hg target budget L parameters hlo hhi
    κ _ _ stride S hq hqCap hlength N hN hunit τ Wsite width margin
  have hfamily (c : κ) := htransfer nilmanifold hp hn hσ hσ1 hσinv hlevel hlevel2
    hdensity hdensityInv g hg parameters hlo hhi (stride c) (S c) (hq c) (hqCap c)
    (hlength c) N hN hunit
  choose hwidth hmargin hZ hparam hbudget htail using hfamily
  let c0 : κ := Classical.choice inferInstance
  refine ⟨hwidth c0, hmargin c0, hZ c0, hparam, hbudget c0, ?_⟩
  intro c h hh hnoincrement
  exact htail c h hh hnoincrement

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section
local instance comparableRetainedFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card

theorem exists_comparable_scalar_retained_slice_patch (s d r : ℕ)
    (hd : 2 ≤ d) (hr : 2 ≤ r) {τ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) :
    ∃ C F : ℕ, 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d₀ rank : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d₀)
      {p σ Λ density accuracy gain : ℝ},
    2 ≤ p → (Fintype.card I : ℝ) ≤ p →
    0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp p →
    Λ ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-p) ≤ (1 - τ) * Λ →
    0 < density → density ≤ 1 → density⁻¹ ≤ Real.exp p →
    0 < accuracy → accuracy ≤ 1 →
    ∀ (P : PolynomialPatch I s rank) (g : nilmanifold.Niltest (fun _ : I => 1)),
      g.ComplexityLE p → relativePatchComplexity P ≤ p →
      (∀ x, g.eval x = (P.value (fun i => (x i : ℝ)) : ℂ)) →
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    let Q := ⌈2 / density⌉₊
    let K := denseResidueMeshCap d density accuracy (r : ℝ)
    Real.exp (-target) < gain - accuracy / 2 →
    16 * ((d : ℝ) + 1) / (accuracy * density) ≤ L →
    ∀ parameters : Fin d → ℕ,
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ N : I → ℕ, (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
    ∀ f : (I → ℤ) → ℝ,
      (∀ x ∈ translatedIntegerBox (0 : I → ℤ) N, f x ∈ Set.Icc (0 : ℝ) 1) →
    let trim := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite trim N
    let margin := spatialTrimMargin trim N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z),
    let outer := selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ
    ∀ retained : (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) → Prop,
      (Fintype.card (DenseResidueSliceNetCode (Fin d) Q K) : ℝ) * Real.exp (-target) <
        outer.eventProbability retained →
      (∀ z, retained z → ∀ u : integerBox parameters,
        smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2) ∈
          translatedIntegerBox (0 : I → ℤ) N) →
      (∀ z, retained z → ∃ q, 0 < q ∧ ∃ S : ResidueBoxSlice parameters q,
        ∃ hlen : ∀ j, 0 < S.length j,
        (∀ j, density * (parameters j : ℝ) ≤ (S.length j : ℝ)) ∧
        gain ≤ (S.fullSliceLaw hlen).mean (fun u =>
          (f (smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) - Λ) *
            P.value (fun i => (smoothAffineSample u.val
              (fun k => jointIntegerFrame (z.1.val,z.2.val) k.1 k.2) i : ℝ)))) →
      RelativePatchSliceConclusion s N f ((1 - τ) * Λ) rank ((p + F) ^ F) := by
  obtain ⟨heps, heps1⟩ := relativeScalarPassageSlack_bounds hτ hτhalf
  obtain ⟨_, C, F, _, hC, hF, hscalar⟩ :=
    exists_comparable_scalar_shared_slice_tail.{u,v,0} s d r hd hr heps heps1
  refine ⟨C, F, hC, hF, ?_⟩
  intro I V _ _ _ _ _ _ _ d₀ rank nilmanifold p σ Λ density accuracy gain hp hn
    hσ hσ1 hσinv hΛ hlevel hdensity hdensity1 hdensityInv haccuracy haccuracy1
    P g hg hP hgval target budget L Q K hgap hmesh parameters hlo hhi N hN f hf
    trim Wsite width margin
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨stride, slices, hlen, hstride, hlength, hnet⟩ :=
    exists_denseResidueScalarScore_net (Fin d) hdensity hdensity1 haccuracy haccuracy1
      (show (1 : ℝ) ≤ r by exact_mod_cast (show 1 ≤ r by omega))
      L (by simpa only [Fintype.card_fin] using hmesh) parameters (fun j => ⟨hlo j, hhi j⟩)
  have hlevel2 : (1 - τ) * Λ ≤ 2 := by nlinarith [hΛ.1, hΛ.2]
  have hunit (x : I → ℤ) (_hx : x ∈ translatedIntegerBox (0 : I → ℤ) N) :
      (g.eval x).im = 0 ∧ 0 ≤ (g.eval x).re ∧ (g.eval x).re ≤ 1 := by
    rw [hgval]
    exact ⟨Complex.ofReal_im _, by simpa only [Complex.ofReal_re, Set.mem_Icc] using P.value_mem_Icc _⟩
  obtain ⟨hwidth, hmargin, hZ, hparam, hbudgetFinal, htail⟩ :=
    hscalar nilmanifold hp hn hσ hσ1 hσinv hlevel hlevel2 hdensity hdensityInv g hg
      parameters hlo hhi stride slices (fun c => (hstride c).1) (fun c => (hstride c).2)
      hlength N hN hunit
  refine ⟨hwidth, hmargin, hZ, ?_⟩
  intro outer retained hmass hinside hretained
  let h : (I → ℤ) → ℂ := fun x => ((f x * P.value (fun i => (x i : ℝ)) : ℝ) : ℂ)
  have hgf : g.eval = fun x => (P.value (fun i => (x i : ℝ)) : ℂ) := funext hgval
  have hh (x : I → ℤ) (hx : x ∈ translatedIntegerBox (0 : I → ℤ) N) :
      0 ≤ (h x).re ∧ (h x).re ≤ 1 := by
    change 0 ≤ f x * P.value _ ∧ f x * P.value _ ≤ 1
    refine ⟨mul_nonneg (hf x hx).1 (P.value_mem_Icc _).1, ?_⟩
    calc
      f x * P.value _ ≤ 1 * P.value _ :=
        mul_le_mul_of_nonneg_right (hf x hx).2 (P.value_mem_Icc _).1
      _ ≤ 1 := by simpa only [one_mul] using (P.value_mem_Icc _).2
  obtain ⟨c, lo, H, M, a, hM, hbox, hcost, hne, _, hscore⟩ :=
    exists_residue_slice_of_rectangular_scalar_family outer
      (fun z i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2) 0 N
      (fun _ => h) (fun _ => g.eval) (fun _ => relativeScalarPassageSlack τ)
      (fun _ => (1 - τ) * Λ) (fun _ => budget) stride
      (fun c j => ((slices c).start j : ℤ)) (fun _ => 0)
      (fun c j => ((slices c).length j : ℤ)) hparam target
      (fun c hupper => by
        simpa only [rectangularScalarDiscrepancy, outer, margin, width, Wsite, trim, target, Pi.zero_def]
          using htail c h hh hupper)
      retained (by simpa only [Fintype.card_fin] using hmass) (by
        intro z hz
        obtain ⟨q, hq, S, hS, hdense, hscore⟩ := hretained z hz
        obtain ⟨c, hc⟩ := hnet P f 0 N
          (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)
          (hinside z hz) hf hτ hτhalf hΛ q hq S hS hdense hscore
        refine ⟨c, hgap.trans_le ?_⟩
        simpa only [h, hgf] using hc)
  have hpTarget : p ≤ target := by
    dsimp [target]
    nlinarith [Nat.cast_nonneg (α := ℝ) (r * d)]
  have htargetBudget : target ≤ budget := by
    have hbase : 1 ≤ target + 2 := by linarith
    have hpow := le_self_pow₀ hbase (by omega : C ≠ 0)
    change target ≤ (target + 2) ^ C
    linarith
  have hresult := relativePatchSliceConclusion_of_scalarNiltest nilmanifold N f P g h hgval
    (fun x => by simp only [h, hgval, Complex.ofReal_mul])
    lo H M a ((1 - τ) * Λ) budget hM hbox hne hcost
    (hP.trans (hpTarget.trans htargetBudget)) hscore
  exact hresult.mono le_rfl hbudgetFinal

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section
local instance comparableEarlyRetainedFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card
  trimmedSpatialWidths spatialTrimMargin rectangularWeightIndices unconditionedSpatialTrimFraction
  selectedResidueSmoothWeight RelativePatchSliceConclusion
  FiniteProbabilityWeights.eventProbability

theorem exists_comparable_scalar_early_retained_slice_patch (s d r : ℕ)
    (hd : 2 ≤ d) (hr : 2 ≤ r) {τ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) :
    ∃ E C F : ℕ, 2 ≤ E ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d₀ rank : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d₀)
      {b σ Λ density : ℝ},
    2 ≤ b → (Fintype.card I : ℝ) ≤ b →
    0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp b →
    Λ ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-b) ≤ Λ →
    Real.exp (-b) ≤ density → density ≤ 1 →
    ∀ (P : PolynomialPatch I s rank) (g : nilmanifold.Niltest (fun _ : I => 1)),
      g.ComplexityLE b → relativePatchComplexity P ≤ b →
      (∀ x, g.eval x = (P.value (fun i => (x i : ℝ)) : ℂ)) →
    let p := (b + 2) ^ E
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ parameters : Fin d → ℕ,
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ N : I → ℕ, (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
    ∀ f : (I → ℤ) → ℝ,
      (∀ x ∈ translatedIntegerBox (0 : I → ℤ) N, f x ∈ Set.Icc (0 : ℝ) 1) →
    let trim := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite trim N
    let margin := spatialTrimMargin trim N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z),
    let outer := selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ
    ∀ retained : (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) → Prop,
      Real.exp (-b) ≤ outer.eventProbability retained →
      (∀ z, retained z → ∀ u : integerBox parameters,
        smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2) ∈
          translatedIntegerBox (0 : I → ℤ) N) →
      (∀ z, retained z → ∃ q, 0 < q ∧ ∃ S : ResidueBoxSlice parameters q,
        ∃ hlen : ∀ j, 0 < S.length j,
        (∀ j, density * (parameters j : ℝ) ≤ (S.length j : ℝ)) ∧
        Real.exp (-b) ≤ (S.fullSliceLaw hlen).mean (fun u =>
          (f (smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) - Λ) *
            P.value (fun i => (smoothAffineSample u.val
              (fun k => jointIntegerFrame (z.1.val,z.2.val) k.1 k.2) i : ℝ)))) →
      RelativePatchSliceConclusion s N f ((1 - τ) * Λ) rank ((p + F) ^ F) := by
  obtain ⟨E, hE, hnumeric⟩ := exists_relativeScalarNetPassage_power_budget d r (by omega)
  obtain ⟨C, F, hC, hF, hscalar⟩ :=
    exists_comparable_scalar_retained_slice_patch.{u,v} s d r hd hr hτ hτhalf
  refine ⟨E, C, F, hE, hC, hF, ?_⟩
  intro I V _ _ _ _ _ _ _ d₀ rank nilmanifold b σ Λ density hb hn
    hσ hσ1 hσinv hΛ hΛlower hdensity hdensity1 P g hg hP hgeval
    p target budget L parameters hlo hhi N hN f hf trim Wsite width margin
  obtain ⟨hp, hbp, _hcard, hmass, hgap, hlevel, hdensityInv, _hQ,
      _hhalf, _hratio, _hwidth, hmesh, _hlong⟩ := hnumeric b density hb hdensity hdensity1
  have hbp' : b ≤ p := by linarith
  have hn' : (Fintype.card I : ℝ) ≤ p := hn.trans hbp'
  have hσinv' : σ⁻¹ ≤ Real.exp p := hσinv.trans (Real.exp_le_exp.mpr hbp')
  have hdensity0 : 0 < density := (Real.exp_pos (-b)).trans_le hdensity
  have haccuracy1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpTarget : p ≤ target := by
    dsimp only [target]
    nlinarith [Nat.cast_nonneg (α := ℝ) (r*d)]
  have htargetBudget : target ≤ budget := by
    have hbase : 1 ≤ target + 2 := by linarith
    have hh := le_self_pow₀ hbase (by omega : C ≠ 0)
    change target ≤ (target + 2)^C
    linarith
  obtain ⟨hwidth, hmargin, hZ, hpassage⟩ :=
    hscalar nilmanifold hp hn' hσ hσ1 hσinv' hΛ (hlevel Λ τ hΛlower hτhalf)
      hdensity0 hdensity1 hdensityInv (Real.exp_pos (-b)) haccuracy1
      P g (hg.mono hbp') (hP.trans hbp') hgeval hgap
      (hmesh budget (hpTarget.trans htargetBudget)) parameters hlo hhi N hN f hf
  refine ⟨hwidth, hmargin, hZ, ?_⟩
  intro outer retained hretained hinside hscore
  apply hpassage retained
  · simpa only [DenseResidueSliceNetCode.card, Fintype.card_fin,
      outer, margin, width, Wsite, trim] using hmass.trans_le hretained
  · exact hinside
  · exact hscore

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section
local instance comparablePhysicalFamilyFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card trimmedSpatialWidths spatialTrimMargin
  rectangularWeightIndices unconditionedSpatialTrimFraction selectedResidueSmoothWeight
  RelativePatchSliceConclusion FiniteProbabilityWeights.eventProbability

theorem exists_comparable_scalar_physical_family_patch (s d r : ℕ)
    (hd : 2 ≤ d) (hr : 2 ≤ r) {τ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) :
    ∃ E C F : ℕ, 2 ≤ E ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [_decI : DecidableEq I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d₀ rank : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d₀)
      {b σ Λ density : ℝ},
    2 ≤ b → (Fintype.card I : ℝ) ≤ b →
    0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp b →
    Λ ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-b) ≤ Λ →
    Real.exp (-b) ≤ density → density ≤ 1 →
    ∀ (P : PolynomialPatch I s rank) (g : nilmanifold.Niltest (fun _ : I => 1)),
      g.ComplexityLE b → relativePatchComplexity P ≤ b →
      (∀ x, g.eval x = (P.value (fun i => (x i : ℝ)) : ℂ)) →
    let p := (b + 2) ^ E
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ) [∀ j, NeZero (parameters j)],
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ N : I → ℕ, (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
    ∀ f : (I → ℤ) → ℝ,
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
    let trim := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := unconditionedResidueSiteBound parameters
    let width := trimmedSpatialWidths (K := Fin d) Wsite trim N
    let margin := spatialTrimMargin trim N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z),
    let outer := selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ
    ∀ (retained : Finset (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1))
      (localLaw : (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) →
        FiniteProbabilityWeights (integerBox parameters)),
      Real.exp (-b) ≤ outer.mass retained →
      (∀ z ∈ retained, ∀ u : ∀ j, ZMod (parameters j),
        jointIntegerPhysicalSite (residueBoxIntegerPoint parameters u) (z.1.val,z.2.val) ∈
          integerBox N) →
      (∀ z ∈ retained, ∃ q, 0 < q ∧ ∃ S : ResidueBoxSlice parameters q,
        ∃ hlen : ∀ j, 0 < S.length j,
        (∀ j, density * (parameters j : ℝ) ≤ (S.length j : ℝ)) ∧
        localLaw z = S.fullSliceLaw hlen) →
      (∀ z ∈ retained, Real.exp (-b) ≤ (localLaw z).mean (fun u =>
        (f (jointIntegerPhysicalSite u.val (z.1.val,z.2.val)) - Λ) *
          P.value (fun i => (jointIntegerPhysicalSite u.val (z.1.val,z.2.val) i : ℝ)))) →
      RelativePatchSliceConclusion s N f ((1 - τ) * Λ) rank ((p + F) ^ F) := by
  obtain ⟨E, C, F, hE, hC, hF, hscalar⟩ :=
    exists_comparable_scalar_early_retained_slice_patch.{u,v} s d r hd hr hτ hτhalf
  refine ⟨E, C, F, hE, hC, hF, ?_⟩
  intro I V _ decI _ _ _ _ _ _ d₀ rank nilmanifold b σ Λ density hb hn
    hσ hσ1 hσinv hΛ hΛlower hdensity hdensity1 P g hg hP hgeval
    p target budget L parameters _ hlo hhi N hN f hf trim Wsite width margin
  have hdec : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  have hzero : translatedIntegerBox (0 : I → ℤ) N = integerBox N := by
    ext x
    simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
  have hf' : ∀ x ∈ translatedIntegerBox (0 : I → ℤ) N, f x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [hzero] using hf
  obtain ⟨hwidth, hmargin, hZ, hpassage⟩ :=
    hscalar nilmanifold hb hn hσ hσ1 hσinv hΛ hΛlower hdensity hdensity1 P g hg hP hgeval
      parameters hlo hhi N hN f hf'
  refine ⟨hwidth, hmargin, hZ, ?_⟩
  intro outer retained localLaw hmass hinside hslice hscore
  apply hpassage (fun z => z ∈ retained)
  · change Real.exp (-b) ≤ outer.eventProbability (fun z => z ∈ retained)
    rw [FiniteProbabilityWeights.eventProbability_mem]
    exact hmass
  · intro z hz u
    rw [hzero]
    exact smoothAffineSample_inside_of_residue_sites parameters N (z.1.val,z.2.val)
      (hinside z hz) u
  · intro z hz
    obtain ⟨q, hq, S, hlen, hdense, hlaw⟩ := hslice z hz
    refine ⟨q, hq, S, hlen, hdense, ?_⟩
    have h := hscore z hz
    rw [hlaw] at h
    simpa only [smoothAffineSample_jointIntegerFrame] using h

end
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SharedWidthPreparedShortForecastProductiveModelAttachment
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX M : ℕ} {X₀ J₀ : Type}
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite

def SharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface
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
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (Pprod : ℝ) : Prop :=
  SharedWidthPreparedCenteredForecastModelExtensionInterface
    (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (μ := μ)
    (Good := fun (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      (V : Option (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
      (bases : Finset (Fin nX → ℤ))
      (law : CoefficientTorus (K := LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U →
        FiniteProbabilityWeights (bases × rectangularWeightIndices 0 V 1)) =>
      PreparedCenteredShortForecastGoodConclusion (m := m) (nX := nX) (M := M) prep U b S bW hb o hR hσ μ poly hmem
        stride V bases gainLog gain Qgood spatialEmbedding law ∧
      PreparedCenteredForecastProductiveConclusion (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S hb o hR hσ μ poly hmem
        N V bases gainLog law)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
      ((Pprod + preparedModularGeneralProductivityExponent m) ^ preparedModularGeneralProductivityExponent m))

set_option maxHeartbeats 950000 in
theorem sharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface_of_goodModel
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
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)] [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [μ.IsAddLeftInvariant]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (B0 gainLog gain Pgood : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (Pprod : ℝ)
    {D : ℝ}
    (hBounds : PreparedCenteredForecastProductiveBounds (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S) (selection := selection)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      Pchart Qstride Pmaster Plate Pphysical coarseTarget gainLog Pprod D)
    (hModel : SharedWidthPreparedCenteredShortForecastGoodModelInterface (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) (Q := Q)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding) :
    SharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) (Q := Q)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding Pprod := by
  rcases hBounds with ⟨hnX, hσ1, hsmall, hMaster, hLate, hd, hD, hnMaster, hRi, hσi,
    hS, hchartMaster, hstrideMaster, hProd, hg, hGainMaster, hτeq, _hξCanonical⟩
  subst τ
  apply sharedWidthPreparedCenteredForecastModelExtension_and
    (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := Real.exp (-(gainLog + (nX : ℝ) + 8))) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (μ := μ)
    (Good := fun (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      (V : Option (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
      (bases : Finset (Fin nX → ℤ))
      (law : CoefficientTorus (K := LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U →
        FiniteProbabilityWeights (bases × rectangularWeightIndices 0 V 1)) =>
      PreparedCenteredShortForecastGoodConclusion (m := m) (nX := nX) (M := M) prep U b S bW hb o hR hσ μ poly hmem
        stride V bases gainLog gain Qgood spatialEmbedding law)
    (Extra := fun (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      (V : Option (LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
      (bases : Finset (Fin nX → ℤ))
      (law : CoefficientTorus (K := LayerSamplerVariables
        (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U →
        FiniteProbabilityWeights (bases × rectangularWeightIndices 0 V 1)) =>
      PreparedCenteredForecastProductiveConclusion (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S hb o hR hσ μ poly hmem
        N V bases gainLog law)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    (preparedCenteredShortForecastGoodRequired m B0 Pgood)
    ((Pprod + preparedModularGeneralProductivityExponent m) ^ preparedModularGeneralProductivityExponent m)
    hModel
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff Eforecast hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone Pmarginal modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z hN hbases hbox hmass hnormalizer hmargin
    Path Zcenter hnormalizerCenter centeredLaw
  have hsizeProd (i) : Real.exp ((Pprod + preparedModularGeneralProductivityExponent m) ^
      preparedModularGeneralProductivityExponent m) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans (hsize i)
  have hRankProd : Real.exp ((Pprod + preparedModularGeneralProductivityExponent m) ^
      preparedModularGeneralProductivityExponent m) ≤ Rrank :=
    (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans hRank
  obtain ⟨hN', hwidths', hmargin', hmass', hD', hnormal', hshift', hproductive⟩ :=
    preparedModularGeneral_productivity_early_spatial_bounds (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S hb o μ ν
      hR hσ hσ1 Cforward Vtail hforward hVactual C hC hchart (hsmall C hC hCbound)
      hMaster hLate hProd hd hD hnX hnMaster hRi hσi hS
      (fun j => (hForward j).trans (Real.exp_le_exp.mpr hchartMaster))
      (fun j => (hVtail j).trans (Real.exp_le_exp.mpr hchartMaster))
      poly hpoly hmem stride hstride
      (fun i => (hstrideBound i).trans (Real.exp_le_exp.mpr hstrideMaster))
      hg hGainMaster hξn hξone hξLate N hrank cells hCells hsizeProd hRankProd
  exact hproductive

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem sharedWidthPreparedShortForecastProductiveModelAttachment
    {m nX M : ℕ} {X₀ J₀ : Type}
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
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (baseB0 Vlog gainLog gain Pwidth : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))))
    {D : ℝ}
    (H : PreparedShortForecastSourceRawBounds (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S)
      (selection := selection) (Pdetect := Pdetect) (uSource := uSource)
      (pModel := pModel) (pSlice := pSlice) (Vtail := Vtail)
      (u := u) (p := p) (forecastCap := forecastCap)
      Pchart Qstride Pmaster Plate Pphysical coarseTarget
      baseB0 Vlog gainLog gain Pwidth Qgood D)
    (hLateWidth : Plate ≤ Pwidth)
    (hchartMaster : Pchart ≤ Pmaster) (hstrideMaster : Qstride ≤ Pmaster)
    (hGainMaster : gainLog + (nX : ℝ) + 8 ≤ Pmaster)
    (hτeq : τ = Real.exp (-(gainLog + (nX : ℝ) + 8)))
    (hξLate : (normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (layerSamplerDegree (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))) selection
      (allocatedDetectedKernelCutoff 0 (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        Pdetect (allocatedModelTestLog uSource pModel) (allocatedModelTestLog uSource pModel) ((forecastAugmentedUnitThreshold u p (Real.exp (pSlice * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))) (max 1 (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j))) forecastCap) / 2)) Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate)
    (hModel : SharedWidthPreparedCenteredForecastModelInterface
      (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    let Bcert := preparedForecastGoodCertificateBudget baseB0 Pchart Pwidth gainLog Vlog
    let Pgood := preparedForecastGoodAnalyticBudget
      (preparedCenteredShortForecastSpatialExponent m) baseB0 Pchart Pwidth gainLog Vlog
    SharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      Bcert gainLog gain Pgood Qgood spatialEmbedding (4 * (Plate + 8) ^ 2) := by
  intro Bcert Pgood
  have hGood := sharedWidthPreparedShortForecastSourceModelAttachment
    (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀)
    (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (bW := bW) (μ := μ) (ν := ν)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    baseB0 Vlog gainLog gain Pwidth Qgood spatialEmbedding (D := D) H hLateWidth hModel
  have hBounds : PreparedCenteredForecastProductiveBounds
      prep U b S selection Pdetect uSource pModel pSlice Vtail τ u p forecastCap
      Pchart Qstride Pmaster Plate Pphysical coarseTarget gainLog (4 * (Plate + 8) ^ 2) D := {
    hnX := H.hnX
    hσ1 := H.hσ1
    hsmall := H.hsmall
    hMaster := H.hMaster
    hLate := H.hLate
    hd := H.hd
    hD := H.hD
    hnMaster := H.hnMaster
    hRi := H.hRi
    hσi := H.hσi
    hS := H.hS
    hchartMaster := hchartMaster
    hstrideMaster := hstrideMaster
    hProd := le_rfl
    hg := H.hg
    hGainMaster := hGainMaster
    hτeq := hτeq
    hξLate := hξLate }
  exact sharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface_of_goodModel
    (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀)
    (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (bW := bW) (μ := μ) (ν := ν)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    Bcert gainLog gain Pgood Qgood spatialEmbedding (4 * (Plate + 8) ^ 2)
    (D := D) hBounds hGood

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteScheduleModelAttachment
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (sourceU : ℝ)
variable (Pdetect : Polynomial ℕ) (pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog sourceU pModel
local notation "qDetect" => allocatedModelTestLog sourceU pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ : ℝ)

variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
variable (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
variable [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
variable [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
variable [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

def PreparedScheduledModelAvailability
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ) : Prop :=
  ∀ (u p forecastCap : ℝ), sourceU = u + 2 * p + 1 →
    0 ≤ u → 0 ≤ p →
    pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p →
    Ctail ≤ Real.exp p → 0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := sourceU) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget ∧
    (normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect pDetect pDetect
        (forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap / 2))
      Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate

include ν bW μrows in

theorem preparedFiniteScheduleGeometryModel
    (degree Cdetect : ℕ) (hdegree : degree = 0)
    (hCdetect : Cdetect = sampledSupportedSlicedDetectionConstant 0 Pdetect)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m degree nX
      (Fintype.card (LayerSamplerVariables G I n B)) Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S degree Cdetect nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * sourceU + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσone : ∀ j, σ j ≤ 1)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card
      ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card
      ((j.val + 1) * (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hcapacity : (0 + 1) * (0 + 3) ≤ Fintype.card G) :
    PreparedScheduledModelAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  intro u p forecastCap hsource hu hp hslice htail hcap hcapP
  rw [hdegree, hCdetect, hsource] at scalar geometryAt
  rw [hsource]
  exact preparedUniformDegreeGeometryModel
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := μrows)
    Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius
    scalar geometryAt hRone hRinv hσone hSLate hBa hBi hcapacity
    hu hp hslice htail hcap hcapP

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
variable (Pdetect : Polynomial ℕ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))

def PreparedFiniteScheduleModelsAtLaw
    {Path : Type} [Fintype Path] [MeasurableSpace Path] [MeasurableSingletonClass Path]
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hbox : (integerBox N).Nonempty)
    (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U → FiniteProbabilityWeights Path)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Path → integerBox (Sum.elim (fun _ : G => S.value)
      (allocatedPrincipalSides B U basis S)) → integerBox N)
    (uModel pInput cap sliceLog testLog budget E : ℝ) : Prop :=
    let pathLaw := centeredFiniteMarginal μ law hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    ∀ {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
      {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)] [∀ z j, LieAlgebra ℚ (Ldetect z j)]
      {dims : ∀ z, Tests z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
      (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) 0 (dims z j))
      (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
      (slices : ∀ z, Tests z → Finset Sites)
      (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
      (stepdetect : ∀ z, Tests z → ℕ)
      (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ),
    (∀ z j, 0 < stepdetect z j) →
    (∀ z j, (slices z j).image e = commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j)) →
    (∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)) sliceLog ((slices z j).image e)) →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) testLog →
    (∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) testLog)) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    let tests := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))
    ∀ {Forecast : Type} [Nonempty Forecast]
      (forecast : Forecast → integerBox N → ℂ)
      {PforecastNative massLog : ℝ},
      0 ≤ PforecastNative → 0 ≤ massLog →
      uModel + 2 * pInput + max (max budget (3 * PforecastNative + 3))
        (2 * uModel + 4 * pInput + massLog + 20) + 32 ≤ E →
    ∀ (Term : Forecast → Type) [∀ f, Fintype (Term f)]
      (coefficient : ∀ f, Term f → ℂ)
      (centerConstant : Forecast → ∀ j, J j → ℝ)
      (twists : ∀ f, Term f → NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp (3 * PforecastNative + 3)) (Real.exp (3 * PforecastNative + 3))
        ⟨Real.exp (3 * PforecastNative + 3), Real.exp_nonneg _⟩),
      (∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog) →
      (∀ f v, ‖forecast f v - ∑ i, coefficient f i *
        (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
          Real.exp (-(2 * uModel + 4 * pInput + 12))) →
      (∀ f v, ‖forecast f v‖ ≤ cap) →
    ∀ {Branch : Type} [Fintype Branch]
      (input : Branch → integerBox N → ℂ), (∀ branch v, ‖input branch v‖ ≤ Real.exp pInput) →
    let commonBudget := max budget (3 * PforecastNative + 3)
    let Qmodel := max commonBudget (2 * uModel + 4 * pInput + massLog + 20)
    let native := twistedNativeSampleFunctions (1 : Fin nX → ℕ) 0 commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm := sampledSliceSeminorm pathLaw physical slices tests
    let selectedLocal := fun (err : integerBox N → ℂ)
      (errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) =>
      ∀ center z, ∃ j, errLocal (center, z) =
        𝔼 t ∈ slices z j, err (physical z t) * tests z j t
    ∃ models : Branch → CenteredForecastModel (integerBox N),
      ∀ branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        native (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) forecast
        localSeminorm selectedLocal (input branch) (Real.exp (Qmodel + 2))
        (Real.exp (-uModel)) (Real.exp (2 * Qmodel + 2 * uModel + 4 * pInput + 34))
        (models branch)

variable {Stage : Type} (kModel : Stage)
variable (uSource modelLog sliceLog uModel pInput forecastCap : Stage → ℝ)
variable (Good : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

def PreparedFiniteScheduleModelExtensionInterface
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ {E : ℝ},
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn)
      (hξle : ∀ k, ξn ≤ normalizedTupleNarrowWidth (Fin nX)
        (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
        (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect (allocatedModelTestLog (uSource k) (modelLog k))
          (allocatedModelTestLog (uSource k) (modelLog k))
          (forecastAugmentedUnitThreshold (uModel k) (pInput k)
            (Real.exp (sliceLog k * Fintype.card (LayerSamplerVariables G I n B)))
            (max 1 Ctail) (forecastCap k) / 2))
        Pphysical coarseTarget),
    ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    let hξone : ξn ≤ 1 := (hξle kModel).trans (min_le_left _ _)
    let Pmarginal := r.Pproj
    let modelRequired := max r.required ((max Pmarginal E + preparedCenteredMarginalExponent m) ^
      preparedCenteredMarginalExponent m)
    let required := max modelRequired extraRequired
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    let Zcenter := fun center => selectedJointDensityMass bases stride cells V
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
    ∃ hnormalizerCenter : ∀ center,
      |Zcenter center - 1| ≤ Real.exp (-E) ∧
      Zcenter center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Zcenter center ∧ (Zcenter center)⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hnormalizerCenter center).2.2.1
    ∃ hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    Good poly hmem V bases centeredLaw ∧
    let pathLaw := centeredFiniteMarginal μ centeredLaw hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    letI : Nonempty Sites := by
      have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
        cases k with
        | inl g => exact S.positive
        | inr j => exact allocatedPrincipalSides_pos B U basis S j
      let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
      exact (integerBox_nonempty sides).to_subtype
    let hrootSum := fun t : Sites => allocatedParameterBox_root_bound B U basis S t
    let physical := narrowPhysicalSiteMap (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτSpatial hξone N hN
      _hmargin e hrootSum
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
      (pathLaw.siteLaw physical) Ctail ≤ 6 * positiveProjectionAccuracy E ∧
    ∀ k, PreparedFiniteScheduleModelsAtLaw B U basis S N Pdetect μ poly hbox
      centeredLaw hweight physical (uModel k) (pInput k) (forecastCap k) (sliceLog k)
      (allocatedModelTestLog (uSource k) (modelLog k)) r.nativeBudget E

theorem preparedFiniteScheduleModelAttachment
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired : ℝ)
    (pGain : Stage → ℝ)
    (hModels : ∀ k, SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource k) (pModel := modelLog k)
      (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
      (u := uModel k) (p := pInput k) (forecastCap := forecastCap k)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget)
    (hGoodModel : SharedWidthPreparedCenteredForecastModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource kModel) (pModel := modelLog kModel)
      (pSlice := sliceLog kModel) (Vtail := Vtail) (τ := τ)
      (u := uModel kModel) (p := pInput kModel) (forecastCap := forecastCap kModel)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate (pGain kModel) Pphysical coarseTarget extraRequired) :
    PreparedFiniteScheduleModelExtensionInterface
      B U basis hR hσ S selection stride N Pdetect Vtail τ hb o μ
      kModel uSource modelLog sliceLog uModel pInput forecastCap Good
      Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff E hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone Pmarginal modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hnormalizerCenter,
      hweight, hgood, hexcess, _hbaseModel⟩ :=
    hGoodModel hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn (hξle kModel) hξLate cells poly hpoly hmem hsize hrank hRank hCells
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path Zcenter
  refine ⟨hnormalizerCenter, ?_⟩
  intro centeredLaw
  refine ⟨hweight, hgood, ?_⟩
  intro pathLaw sides Sites e hrootSum physical
  let : Nonempty Sites := by
    have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
      cases k with
      | inl g => exact S.positive
      | inr j => exact allocatedPrincipalSides_pos B U basis S j
    let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
    exact (integerBox_nonempty sides).to_subtype
  refine ⟨hexcess, ?_⟩
  intro k
  have hsizeStage (i) : Real.exp modelRequired ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans (hsize i)
  have hRankStage : Real.exp modelRequired ≤ Rrank :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans hRank
  obtain ⟨_hNk, _hbasesk, _hboxk, _hmassk, _hnormk, _hmargink,
      _hnormCenterk, _hweightk, _hexcessk, hstage⟩ :=
    hModels k hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn (hξle k) hξLate cells poly hpoly hmem hsizeStage hrank hRankStage hCells
  unfold PreparedFiniteScheduleModelsAtLaw
  intro pathLaw' sides' Sites' e' Tests instTests Ldetect instLie instAlg dims
    instTopo instAdd instSmul instT2 Ddetect Vdetect slices cdetect stepdetect Hdetect
    hstep hSlices hDense hnum hcomplex hcap tests Forecast instForecast forecast
    PforecastNative massLog hForecastNative hMassLog hModelPrecision
    Term instTerm coefficient centerConstant twists hCoeffMass hApprox hForecast
    Branch instBranch input hinput commonBudget Qmodel native localSeminorm selectedLocal
  have hsingle := hstage Ddetect Vdetect slices cdetect stepdetect Hdetect
    hstep hSlices hDense hnum hcomplex hcap forecast hForecastNative hMassLog
    hModelPrecision Term coefficient centerConstant twists hCoeffMass hApprox hForecast
  have hsingleModel : ∀ f : integerBox N → ℂ, (∀ v, ‖f v‖ ≤ Real.exp (pInput k)) →
      ∃ model : CenteredForecastModel (integerBox N),
        CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ centeredLaw)
          native (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) forecast
          localSeminorm selectedLocal f (Real.exp (Qmodel + 2)) (Real.exp (-uModel k))
          (Real.exp (2 * Qmodel + 2 * uModel k + 4 * pInput k + 34)) model := by
    intro f hf
    obtain ⟨nterms, hpos, models, coeff, err, hspec⟩ := hsingle f hf
    exact ⟨⟨nterms, hpos, models, coeff, err⟩, hspec⟩
  exact exists_centeredFiniteForecastModels
    (centeredFiniteProbabilityMeasure μ centeredLaw) native
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) forecast
    localSeminorm selectedLocal input (Real.exp (pInput k)) (Real.exp (Qmodel + 2))
    (Real.exp (-uModel k)) (Real.exp (2 * Qmodel + 2 * uModel k + 4 * pInput k + 34))
    hinput hsingleModel

theorem preparedFiniteScheduleModelAttachment_of_availability
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired : ℝ)
    (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledModelAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := uSource k) (pModel := modelLog k)
      (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget)
    (hsource : ∀ k, uSource k = uModel k + 2 * pInput k + 1)
    (hu : ∀ k, 0 ≤ uModel k) (hp : ∀ k, 0 ≤ pInput k)
    (hslice : ∀ k, sliceLog k * Fintype.card (LayerSamplerVariables G I n B) ≤ pInput k)
    (htail : ∀ k, Ctail ≤ Real.exp (pInput k))
    (hcap : ∀ k, 0 ≤ forecastCap k) (hcapP : ∀ k, forecastCap k ≤ Real.exp (pInput k))
    (hGoodModel : SharedWidthPreparedCenteredForecastModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource kModel) (pModel := modelLog kModel)
      (pSlice := sliceLog kModel) (Vtail := Vtail) (τ := τ)
      (u := uModel kModel) (p := pInput kModel) (forecastCap := forecastCap kModel)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate (pGain kModel) Pphysical coarseTarget extraRequired) :
    PreparedFiniteScheduleModelExtensionInterface
      B U basis hR hσ S selection stride N Pdetect Vtail τ hb o μ
      kModel uSource modelLog sliceLog uModel pInput forecastCap Good
      Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired ∧
    0 < Real.exp (-Plate) ∧ (Real.exp (-Plate))⁻¹ = Real.exp Plate ∧
    ∀ k, Real.exp (-Plate) ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (uSource k) (modelLog k))
        (allocatedModelTestLog (uSource k) (modelLog k))
        (forecastAugmentedUnitThreshold (uModel k) (pInput k)
          (Real.exp (sliceLog k * Fintype.card (LayerSamplerVariables G I n B)))
          (max 1 Ctail) (forecastCap k) / 2)) Pphysical coarseTarget := by
  have hstage (k) := hAvailable k (uModel k) (pInput k) (forecastCap k)
    (hsource k) (hu k) (hp k) (hslice k) (htail k) (hcap k) (hcapP k)
  refine ⟨?_, ?_⟩
  · exact preparedFiniteScheduleModelAttachment B U basis hR hσ S selection stride N Pdetect
      Vtail τ hb o μ kModel uSource modelLog sliceLog uModel pInput forecastCap Good
      Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired pGain
      (fun k => (hstage k).1) hGoodModel
  · exact sharedWidthNormalizedTuplePreparedChoice (fun _ : Stage => 0 + 1)
      (fun k => allocatedDetectedKernelCutoff 0 G
        (Fintype.card (LayerSamplerVariables G I n B)) Pdetect
        (allocatedModelTestLog (uSource k) (modelLog k))
        (allocatedModelTestLog (uSource k) (modelLog k))
        (forecastAugmentedUnitThreshold (uModel k) (pInput k)
          (Real.exp (sliceLog k * Fintype.card (LayerSamplerVariables G I n B)))
          (max 1 Ctail) (forecastCap k) / 2))
      (fun _ => selection) (fun _ => Pphysical) (fun _ => coarseTarget) Plate
      (fun k => (hstage k).2)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedZeroLayerPhysicalPatchScore
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin 0 → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {V : Type*} {s d : ℕ} (patch : PolynomialPatch V s d)
    [Fintype (PolynomialShearIndex patch.weight)]
    {f : (X → ℤ) → ℝ} {lam cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le)
      (RationalTorus.trivialFiltration s) 0 1
      (fun _ y => (patch.shearObservable y : ℂ))
      (fun x => ((f x - lam : ℝ) : ℂ)) cost massThreshold scoreThreshold)

namespace AllocatedExternalCandidateProblem

theorem ambientScore_zeroLayer_patch
    (ambient : (polynomialShearFiltration patch.weight s patch.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) (points : Finset ((P.chart z).Variables → ℤ))
    (hpoints : points ⊆ (P.chart z).slice.integerPoints) :
    P.ambientScore ambient z points =
      𝔼 u ∈ points, (f ((P.chart z).physical u) - lam) *
        (patch.ofZeroLayerShearOrbit ambient).value
          (fun i => ((P.chart z).physical u i : ℝ)) := by
  rw [P.ambientScore_eq_physical
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ambient z points hpoints]
  simp only [ambientPhysicalValue, physicalIntegerPoint,
    fullTaggedPhysicalIntegerPoint_zero_layers,
    Complex.re_expect, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  apply Finset.expect_congr rfl
  intro u _
  congr 1
  exact (patch.ofZeroLayerShearOrbit_value_integer ambient ((P.chart z).physical u)).symm

theorem Conclusion.zeroLayer_patch_score
    {outputCost outputMass outputScore : ℝ}
    (out : P.Conclusion outputCost outputMass outputScore) (z : out.retained) :
    outputScore ≤ 𝔼 u ∈ (out.slice z).integerPoints,
      (f ((P.chart ⟨z.val, out.subset z.property⟩).physical u) - lam) *
        (patch.ofZeroLayerShearOrbit out.ambient).value
          (fun i => ((P.chart ⟨z.val, out.subset z.property⟩).physical u i : ℝ)) := by
  rw [← P.ambientScore_zeroLayer_patch patch out.ambient
    ⟨z.val, out.subset z.property⟩ (out.slice z).integerPoints (out.inside z)]
  exact out.score z

theorem Conclusion.zeroLayer_siteLaw_score
    {outputCost outputMass outputScore : ℝ}
    (out : P.Conclusion outputCost outputMass outputScore) (z : out.retained) :
    outputScore ≤ (out.siteLaw z).mean (fun site =>
      (f (A.physical z.val site) - lam) *
        (patch.ofZeroLayerShearOrbit out.ambient).value
          (fun i => (A.physical z.val site i : ℝ))) := by
  have he := congrArg Complex.re (out.siteLaw_complexMean_physical z (fun x =>
    (((f x - lam) * (patch.ofZeroLayerShearOrbit out.ambient).value
      (fun i => (x i : ℝ)) : ℝ) : ℂ)))
  simp only [FiniteProbabilityWeights.complexMean_re, Complex.re_expect,
    Complex.ofReal_re] at he
  rw [he]
  exact Conclusion.zeroLayer_patch_score patch P out z

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteScheduleLocalScalarConstruction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

def PreparedFiniteScheduleGeometryPrescribedScaleStatement (m : ℕ) {K : Type} [Fintype K] (degree Cdetect : K → ℕ)
    {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {Bstruct pnum Qstride : ℝ} (nX : ℕ)
    (pDetect aDetect target : K → ℝ)
 : Prop :=
    let Aradius := Classical.choose (exists_preparedUniformEarlyRadius.{0,0,0,0} m)
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let gainLog := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables G I n B)) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K =>
      scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) G (gainLog s + pDetect s + 4)
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    pRadius ∈ Set.Icc 0 ((Bstruct + Bstruct + Aradius) ^ Aradius) ∧
    (∀ j, 0 < R j ∧ R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧ 0 ≤ D ∧
    (∀ s, 0 ≤ gainLog s ∧ 0 ≤ Pk s ∧ 0 ≤ Prho s ∧ 0 ≤ Ptail s) ∧
    ∃ t : K → ℝ,
      (∀ s, 0 < t s ∧ t s ≤ 1 ∧ (t s)⁻¹ ≤ Real.exp (Ptail s)) ∧
    ∀ {Qσ : ℝ}, 0 ≤ Qσ →
      let σ := preparedUniformDegreeTolerance t Qσ
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
        (target s) (pDetect s + 2) (Tmod s)
      0 < σ ∧ σ ≤ 1 ∧ (∀ s, σ ≤ t s) ∧ σ ≤ Real.exp (-Qσ) ∧
      σ⁻¹ ≤ Real.exp Pscale ∧ 0 ≤ Pscale ∧ D ≤ Pscale ∧
      (∀ s, Pk s ≤ Pscale) ∧
      ∀ {J : Fin m → Type} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ),
      ∀ (S : LayerSamplerScale (G := G) B U basis R (fun _ => σ)),
        (∀ s : K, Real.exp (lengthLogs s) ≤ S.value) →
        ∀ s : K, PreparedUniformDegreeGeometryAt B U basis S (degree s) (Cdetect s) nX
          Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (gainLog s)

theorem exists_preparedFiniteScheduleGeometryPrescribedScale (m : ℕ) {K : Type} [Fintype K] (degree Cdetect : K → ℕ)
    {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {Bstruct pnum Qstride : ℝ} (nX : ℕ)
    (pDetect aDetect target : K → ℝ)
    (hm : 0 < m) (hdegree : ∀ s, degree s ≤ m) (hB : 0 ≤ Bstruct) (hnum : pnum ∈ Set.Icc 0 Bstruct)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) (hn : ∀ j, (n j : ℝ) ≤ pnum)
    (hblocks : ∀ s : K, ∀ b : LayerSamplerAxis I n,
      (boundedBooleanJetRows (Fin ((degree s) + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b))
    (hp : ∀ s, 0 ≤ pDetect s) (ha : ∀ s, 0 ≤ aDetect s) (hQstride : 0 ≤ Qstride)
    (htarget : ∀ s, 0 ≤ target s) :
    PreparedFiniteScheduleGeometryPrescribedScaleStatement (G := G) m degree Cdetect B
      (Bstruct := Bstruct) (pnum := pnum) (Qstride := Qstride) nX pDetect aDetect target := by
  delta PreparedFiniteScheduleGeometryPrescribedScaleStatement
  intro Aradius pRadius R D gainLog Pk E Prho Ptail Tmod
  obtain ⟨hRadius, hR, hgeometry⟩ :=
    (Classical.choose_spec (exists_preparedUniformEarlyRadius.{0,0,0,0} m)).2 hB hB
  have hD : 0 ≤ D := (allocatedComparisonDimension_bounds m hnum.1).1
  have hD1 : 1 ≤ D := by
    have hd := (allocatedComparisonDimension_bounds m hnum.1).2.1
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    exact hm1.trans hd
  have hgain (s) : 0 ≤ gainLog s :=
    slicedDetectionGainLog_nonneg (degree s) (Cdetect s) _ (hp s) (hp s) (ha s)
  have hPk (s) : 0 ≤ Pk s := by
    change 0 ≤ scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) G (gainLog s + pDetect s + 4)
    rw [scalarKernelLogarithmicBudget_eq]
    have := hgain s
    have := hp s
    positivity
  have hcompare (s : K) : 0 ≤ Prho s ∧ 0 ≤ Ptail s ∧
      Nonempty (PreparedUniformDegreeComparison (G := G) B (degree s) D (target s)
        (Pk s) (Prho s) (Ptail s) (pDetect s)) :=
    exists_preparedUniformDegreeComparison B hm (hdegree s) hnum.1
      hvars hI hn (hblocks s) (hp s) (ha s) (htarget s) hQstride (Cdetect s) nX
  let data := fun s => Classical.choice (hcompare s).2.2
  let t := fun s => (data s).t
  have hTail (s) : 0 ≤ Ptail s := (hcompare s).2.1
  refine ⟨hRadius, hR, hD, fun s => ⟨hgain s, hPk s, (hcompare s).1, hTail s⟩,
    t, fun s => ⟨(data s).ht, (data s).htone, (data s).htinv⟩, ?_⟩
  intro Qσ hQσ σ Pscale lengthLogs
  obtain ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hTailScale⟩ :=
    preparedUniformDegreeTolerance_bounds t Ptail (fun s => (data s).ht)
      (fun s => (data s).htone) hTail (fun s => (data s).htinv)
      hQσ (add_nonneg hD hRadius.1)
  have hsum : 0 ≤ ∑ s, Ptail s := Finset.sum_nonneg (fun s _ => hTail s)
  have hDscale : D ≤ Pscale := by
    change D ≤ D + pRadius + ∑ s, Ptail s + Qσ
    linarith only [hRadius.1, hsum, hQσ]
  have hRadiusScale : pRadius ≤ Pscale := by
    change pRadius ≤ D + pRadius + ∑ s, Ptail s + Qσ
    linarith only [hD, hsum, hQσ]
  have hPkScale (s) : Pk s ≤ Pscale :=
    (prepared_affineProfileToleranceEnvelope_kernel_bound hm canonicalSublevelCutoffLip
      canonicalTransitionLip hD1 (hPk s) (htarget s) (hp s)).trans (hTailScale s)
  refine ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hDscale, hPkScale, ?_⟩
  intro J _ U basis S hlengths s
  exact preparedUniformDegreeGeometryAt_of_prescribedScale B U basis (Cdetect s) nX
    hm (hdegree s) hB hnum hvars hI hn (hp s) (ha s) hQstride (htarget s)
    (hcompare s).1 hPscale hDscale hRadiusScale (data s) S
    (fun _ => hσt s) (fun _ => hσinv) (hlengths s)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

noncomputable def preparedFiniteScheduleDirectMaster {K : Type*} [Fintype K]
    (Pchart D pRadius Qstride Pphysical : ℝ)
    (u pModel Prho target gainLog : K → ℝ) : ℝ :=
  Pchart + D + pRadius + Qstride + Pphysical +
    ∑ k, (u k + pModel k + allocatedModelTestLog (u k) (pModel k) +
      Prho k + target k + gainLog k + 32)

noncomputable def preparedFiniteScheduleDirectCoarse {K : Type*} [Fintype K]
    (gainLog : K → ℝ) (requestedCoarse : ℝ) : ℝ :=
  max (∑ k, (gainLog k + 32)) requestedCoarse

theorem preparedFiniteScheduleDirectScalarBounds_explicit
    (m : ℕ) {K : Type*} [Fintype K] (degree Cdetect : K → ℕ)
    (hdegree : ∀ k, degree k ≤ m) (G : Type) [Fintype G]
    (nX count : ℕ) (Pchart D pRadius Qstride Pscale requestedCoarse extraLate : ℝ)
    (u pModel pSlice Prho : K → ℝ)
    (hchart : 0 ≤ Pchart) (hD : 0 ≤ D) (hradius : 0 ≤ pRadius)
    (hu : ∀ k, 0 ≤ u k) (hmodel : ∀ k, 0 ≤ pModel k) (hstride : 0 ≤ Qstride)
    (hrho : ∀ k, 0 ≤ Prho k) (hslice : ∀ k, pSlice k ≤ pModel k)
    (hcount : ∀ k, (count : ℝ) ≤ Real.exp (pModel k)) :
    let pDetect := fun k => allocatedModelTestLog (u k) (pModel k)
    let gainLog := fun k => slicedDetectionGainLog (degree k) (Cdetect k) count
      (pDetect k) (pDetect k) (2 * u k + 4 * pModel k + 7)
    let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
      (gainLog k + pDetect k + 4)
    let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + ∑ k, Pk k
    let target := fun k => gainLog k + 40 + coefficientErrorSpatialLog Pphysical
    let Pmaster := preparedFiniteScheduleDirectMaster Pchart D pRadius Qstride
      Pphysical u pModel Prho target gainLog
    let coarseTarget := preparedFiniteScheduleDirectCoarse gainLog requestedCoarse
    let Plate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget extraLate
    (∀ k, Pk k ≤ Pscale) → ∀ k,
      PreparedUniformDegreeDirectScalarBounds m (degree k) nX count (Cdetect k)
        Pchart Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
        (gainLog k) Pphysical coarseTarget pRadius (u k) (pModel k) (pSlice k) := by
  intro pDetect gainLog Pk Pphysical target Pmaster coarseTarget Plate hkernelScale
  have hp (k) : 0 ≤ pDetect k := by
    dsimp only [pDetect, allocatedModelTestLog]
    have := hu k
    have := hmodel k
    positivity
  have ha (k) : 0 ≤ 2 * u k + 4 * pModel k + 7 := by
    have := hu k
    have := hmodel k
    positivity
  have hg (k) : 0 ≤ gainLog k :=
    slicedDetectionGainLog_nonneg (degree k) (Cdetect k) count (hp k) (hp k) (ha k)
  have hk (k) : 0 ≤ Pk k := by
    dsimp only [Pk]
    rw [scalarKernelLogarithmicBudget_eq]
    have := hg k
    have := hp k
    positivity
  have hkSum0 : 0 ≤ ∑ k, Pk k := Finset.sum_nonneg (fun k _ => hk k)
  have hkSum (k) : Pk k ≤ ∑ t, Pk t :=
    Finset.single_le_sum (fun t _ => hk t) (Finset.mem_univ k)
  have hphysEq : Pphysical = (m : ℝ) + 2 + nX + count + Qstride + ∑ k, Pk k := by
    simp only [Pphysical, Nat.cast_add, Nat.cast_ofNat]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnX0 : (0 : ℝ) ≤ nX := Nat.cast_nonneg nX
  have hcount0 : (0 : ℝ) ≤ count := Nat.cast_nonneg count
  have hphysical0 : 0 ≤ Pphysical := by
    linarith only [hphysEq, hm0, hnX0, hcount0, hstride, hkSum0]
  have hkernelPhysical (k) : Pk k ≤ Pphysical := by
    linarith only [hphysEq, hm0, hnX0, hcount0, hstride, hkSum k]
  have herror0 := coefficientErrorSpatialLog_nonneg hphysical0
  have ht (k) : 0 ≤ target k := by
    dsimp only [target]
    have := hg k
    positivity
  let total := ∑ k, (u k + pModel k + pDetect k + Prho k + target k + gainLog k + 32)
  have hentry (k) : 0 ≤ u k + pModel k + pDetect k + Prho k + target k + gainLog k + 32 := by
    have := hu k
    have := hmodel k
    have := hp k
    have := hrho k
    have := ht k
    have := hg k
    positivity
  have htotal0 : 0 ≤ total := Finset.sum_nonneg (fun k _ => hentry k)
  have htotal (k) : u k + pModel k + pDetect k + Prho k + target k + gainLog k + 32 ≤ total :=
    Finset.single_le_sum (fun k _ => hentry k) (Finset.mem_univ k)
  have hmasterEq : Pmaster = Pchart + D + pRadius + Qstride + Pphysical + total := rfl
  have hmaster0 : 0 ≤ Pmaster := by
    linarith only [hmasterEq, hchart, hD, hradius, hstride, hphysical0, htotal0]
  have hphysicalMaster : Pphysical ≤ Pmaster := by
    linarith only [hmasterEq, hchart, hD, hradius, hstride, htotal0]
  have htotalMaster : total ≤ Pmaster := by
    linarith only [hmasterEq, hchart, hD, hradius, hstride, hphysical0]
  have hlate : Pmaster ≤ Plate := le_max_left _ _
  have hscaleLate : Pscale ≤ Plate := (le_max_left _ _).trans (le_max_right _ _)
  have hcoarseLate : coarseTarget ≤ Plate :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hxiLate : 2 * (spatialPrimitiveEnvelope Pphysical coarseTarget 0 +
      spatialTupleToleranceLog (spatialPrimitiveEnvelope Pphysical coarseTarget 0)) + 4
      ≤ Plate :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  intro k
  have hsmReal : (degree k : ℝ) ≤ m := by exact_mod_cast hdegree k
  have hlocalMaster := (htotal k).trans htotalMaster
  have hgainEntry (t : K) : (0 : ℝ) ≤ gainLog t + 32 := by
    have := hg t
    positivity
  have hcoarseSum : gainLog k + 32 ≤ ∑ t, (gainLog t + 32) :=
    Finset.single_le_sum (fun t _ => hgainEntry t) (Finset.mem_univ k)
  refine {
    master_nonneg := hmaster0
    late := hlate
    chart_master := ?_
    dimension_master := ?_
    radius_master := ?_
    scale_late := hscaleLate
    kernel_scale := hkernelScale k
    kernel_master := ⟨hk k, (hkernelPhysical k).trans hphysicalMaster⟩
    stride_master := ⟨hstride, ?_⟩
    detect_master := ⟨hp k, ?_⟩
    ambient_master := le_trans ?_ hphysicalMaster
    u_master := ⟨hu k, ?_⟩
    model_master := ⟨hmodel k, ?_⟩
    slice_model := hslice k
    count_model := hcount k
    rho_master := ⟨hrho k, ?_⟩
    target_master := ⟨ht k, ?_⟩
    gain_master := ⟨hg k, ?_⟩
    coarse_master := ?_
    coarse_lower := hcoarseSum.trans (le_max_left _ _)
    coarse_late := hcoarseLate
    physical_master := ⟨hphysical0, hphysicalMaster⟩
    degree_physical := ?_
    detector_physical := ?_
    variables_physical := ?_
    ambient_physical := ?_
    kernel_physical := hkernelPhysical k
    stride_physical := ?_
    gain_log := le_rfl
    precision := ?_
    xi_late := hxiLate }
  · linarith only [hmasterEq, hD, hradius, hstride, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hradius, hstride, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hD, hstride, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hD, hradius, hphysical0, htotal0]
  · linarith only [hlocalMaster, hu k, hmodel k, hrho k, ht k, hg k]
  · linarith only [hphysEq, hm0, hcount0, hstride, hkSum0]
  · linarith only [hlocalMaster, hmodel k, hp k, hrho k, ht k, hg k]
  · linarith only [hlocalMaster, hu k, hp k, hrho k, ht k, hg k]
  · linarith only [hlocalMaster, hu k, hmodel k, hp k, ht k, hg k]
  · linarith only [hlocalMaster, hu k, hmodel k, hp k, hrho k, hg k]
  · linarith only [hlocalMaster, hu k, hmodel k, hp k, hrho k, ht k]
  · linarith only [hlocalMaster, hu k, hmodel k, hp k, hrho k, ht k]
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hphysEq, hnX0, hcount0, hstride, hkSum0]
  · simp only [Nat.cast_add, Nat.cast_ofNat]
    linarith only [hphysEq, hsmReal, hnX0, hcount0, hstride, hkSum0]
  · linarith only [hphysEq, hm0, hnX0, hstride, hkSum0]
  · linarith only [hphysEq, hm0, hcount0, hstride, hkSum0]
  · linarith only [hphysEq, hm0, hnX0, hcount0, hkSum0]
  · dsimp only [target]
    linarith only

theorem preparedFiniteScheduleDirectCoarse_requested {K : Type*} [Fintype K]
    (gainLog : K → ℝ) (requestedCoarse : ℝ) :
    requestedCoarse ≤ preparedFiniteScheduleDirectCoarse gainLog requestedCoarse :=
  le_max_right _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem exists_preparedEmptyLayerFiniteScheduleDirectSource
    {m s nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (J j)]
    {n : Fin m → ℕ} [∀ j, IsEmpty (Fin (n j))]
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0) (τ : ℝ)
    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {K : Type} [Fintype K] (degree : K → ℕ)
    (selection : ∀ k, Fin (degree k + 1) ↪ G)
    (hm : 0 < m) (hsm : s ≤ m) (hdegree : ∀ k, degree k ≤ s)
    (hcapacity : (s + 1) * (s + 3) ≤ Fintype.card G)
    (Bstruct Qstride Qσ requestedCoarse extraLate : ℝ)
    (sourceU modelLog sliceLog : K → ℝ)
    (hB : 0 ≤ Bstruct) (hnum : (Fintype.card G : ℝ) ≤ Bstruct)
    (hsourceU : ∀ k, 0 ≤ sourceU k) (hmodelLog : ∀ k, 0 ≤ modelLog k)
    (hsliceModel : ∀ k, sliceLog k ≤ modelLog k)
    (hcountModel : ∀ k, (Fintype.card G : ℝ) ≤ Real.exp (modelLog k))
    (hQstride : 0 ≤ Qstride) (hQσ : 0 ≤ Qσ) :
    let count := Fintype.card (LayerSamplerVariables G I n B)
    let pnum : ℝ := Fintype.card G
    let Cdetect := fun k => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun k => slicedDetectionGainLog (degree k) (Cdetect k)
      count (pDetect k) (pDetect k) (aDetect k)
    let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
      (detectionGain k + pDetect k + 4)
    let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + ∑ k, Pk k
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog Pphysical
    let E := fun k => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
    let Prho := fun k => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2) + 2
    let Ptail := fun k => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun k => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
    let lengthLogs := fun k => allocatedAffineLengthLog m D Pscale (Prho k) (Pk k)
      (target k) (pDetect k + 2) (Tmod k)
    let Pmaster := preparedFiniteScheduleDirectMaster Bstruct D pRadius Qstride
      Pphysical sourceU modelLog Prho target detectionGain
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget extraLate
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      ∀ S : LayerSamplerScale (G := G) B U b R (fun _ => σ),
        (∀ k, Real.exp (lengthLogs k) ≤ S.value) →
        (S.value : ℝ) ≤ Real.exp extraLate →
        (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX count (Cdetect k)
          Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
          (detectionGain k) Pphysical coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
        (∀ k, PreparedScheduledDirectSourceAvailability
          (B := B) (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := selection k) (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride Pmaster Plate (detectionGain k) Pphysical coarseTarget) := by
  intro count pnum Cdetect R pRadius D pDetect aDetect detectionGain Pk Pphysical target E
    Prho Ptail Pscale Tmod lengthLogs Pmaster coarseTarget Plate
  let : ∀ j, CompactSpace (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun j => latticeQuotient_compact _
  let ν := fun j => probabilityAddHaar (euclideanSubspace (U j) ⧸
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup)
  let : ∀ j, (ν j).IsAddLeftInvariant := fun j => probabilityAddHaar_invariant _
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => probabilityAddHaar_probability _
  let : CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) :=
    coefficientTorus_compact_of_lattice U
  let : MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) := borel _
  let : BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) := ⟨rfl⟩
  let μ := probabilityAddHaar (CoefficientTorus (K := LayerSamplerVariables G I n B) U)
  let : μ.IsAddLeftInvariant := probabilityAddHaar_invariant _
  let : IsProbabilityMeasure μ := probabilityAddHaar_probability _
  have hcount : count = Fintype.card G := emptyLayerVariables_card B
  have hpnum : 0 ≤ pnum := Nat.cast_nonneg _
  have hvars : (count : ℝ) ≤ pnum := by simp only [hcount, pnum, le_refl]
  have hI (j) : (Fintype.card (I j) : ℝ) ≤ pnum := by
    simpa only [Fintype.card_eq_zero, Nat.cast_zero] using hpnum
  have hn (j) : (n j : ℝ) ≤ pnum := by
    have hnzero : n j = 0 := by
      have := Fintype.card_eq_zero (α := Fin (n j))
      simpa only [Fintype.card_fin] using this
    simpa only [hnzero, Nat.cast_zero] using hpnum
  have hblocks (k : K) (a : LayerSamplerAxis I n) :
      (boundedBooleanJetRows (Fin (degree k + 1)) (a.1.val + 1)).card ≤ Fintype.card (B a) := by
    exact Sum.elim isEmptyElim isEmptyElim a.2
  have hpDetect (k) : 0 ≤ pDetect k := by
    dsimp only [pDetect, allocatedModelTestLog]
    linarith only [hsourceU k, hmodelLog k]
  have haDetect (k) : 0 ≤ aDetect k := by
    dsimp only [aDetect]
    linarith only [hsourceU k, hmodelLog k]
  have hgain (k) : 0 ≤ detectionGain k :=
    slicedDetectionGainLog_nonneg (degree k) (Cdetect k) count
      (hpDetect k) (hpDetect k) (haDetect k)
  have hkernel (k) : 0 ≤ Pk k := by
    dsimp only [Pk]
    rw [scalarKernelLogarithmicBudget_eq]
    have := hgain k
    have := hpDetect k
    positivity
  have hkernelSum : 0 ≤ ∑ k, Pk k := Finset.sum_nonneg (fun k _ => hkernel k)
  have hphysical : 0 ≤ Pphysical := by
    dsimp only [Pphysical]
    positivity
  have htarget (k) : 0 ≤ target k := by
    have he := coefficientErrorSpatialLog_nonneg hphysical
    dsimp only [target]
    linarith only [hgain k, he]
  have hgeometry := exists_preparedFiniteScheduleGeometryPrescribedScale m degree Cdetect B
    nX pDetect aDetect target hm (fun k => (hdegree k).trans hsm)
    hB ⟨hpnum, hnum⟩ hvars hI hn hblocks hpDetect haDetect hQstride htarget
  obtain ⟨hpRadius, hR, hD, hlogs, t, ht, hsamplers⟩ := hgeometry
  obtain ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hDscale, hPkScale, hscales⟩ := hsamplers hQσ
  let σ := preparedUniformDegreeTolerance t Qσ
  refine ⟨(fun j => (hR j).1), σ, hσ, hpRadius.1, (fun j => (hR j).2),
    hσone, hσexp, hσinv, ?_⟩
  intro S hlength hS
  have hGeometryAll := hscales U b S hlength
  have scalarAll := preparedFiniteScheduleDirectScalarBounds_explicit m degree Cdetect
    (fun k => (hdegree k).trans hsm) G nX count Bstruct D pRadius Qstride Pscale
    requestedCoarse extraLate sourceU modelLog sliceLog Prho hB hD hpRadius.1
    hsourceU hmodelLog hQstride (fun k => (hlogs k).2.2.1) hsliceModel
    (fun k => by simpa only [hcount] using hcountModel k) hPkScale
  refine ⟨scalarAll, ?_⟩
  intro k
  exact preparedFiniteScheduleGeometryDirectSource
    (B := B) (U := U) (basis := b) (S := S)
    (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
    (selection := selection k) (stride := stride) (N := N) (Pdetect := Pdetect)
    (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
    (Vtail := Vtail) (τ := τ) (Q := Q) (hb := hb) (o := o)
    (bW := bW) (ν := ν) (μ := μ)
    (Cdetect k) rfl ((hdegree k).trans hsm)
    Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride Pmaster Plate
    (detectionGain k) Pphysical coarseTarget pRadius (scalarAll k) (hGeometryAll k)
    (fun j => (hR j).2.1) (fun j => (hR j).2.2) (fun _ => hσone)
    (hS.trans (Real.exp_le_exp.mpr
      (preparedUniformDegreeDirectLate_extra Pmaster Pscale Pphysical coarseTarget extraLate)))
    (fun j i => isEmptyElim i) (fun j i => isEmptyElim i)
    ((Nat.mul_le_mul (Nat.add_le_add_right (hdegree k) 1)
      (Nat.add_le_add_right (hdegree k) 3)).trans hcapacity)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators

abbrev PreparedFiniteForwardSlot (depth : ℕ) := Fin (depth + 1) × Bool

def preparedFiniteForwardSlotDegree {depth : ℕ} (k : PreparedFiniteForwardSlot depth) : ℕ :=
  if k.2 then k.1.val else 0

def preparedFiniteForwardModelSlot {depth : ℕ} (n : Fin (depth + 1)) :
    PreparedFiniteForwardSlot depth := (n, false)

def preparedFiniteForwardDetectionSlot {depth : ℕ} (n : Fin (depth + 1)) :
    PreparedFiniteForwardSlot depth := (n, true)

@[simp] theorem preparedFiniteForwardModelSlot_degree {depth : ℕ} (n : Fin (depth + 1)) :
    preparedFiniteForwardSlotDegree (preparedFiniteForwardModelSlot n) = 0 := rfl

@[simp] theorem preparedFiniteForwardDetectionSlot_degree {depth : ℕ} (n : Fin (depth + 1)) :
    preparedFiniteForwardSlotDegree (preparedFiniteForwardDetectionSlot n) = n.val := rfl

theorem preparedFiniteForwardSlot_degree_le {depth m : ℕ} (hdepth : depth ≤ m)
    (k : PreparedFiniteForwardSlot depth) : preparedFiniteForwardSlotDegree k ≤ m := by
  unfold preparedFiniteForwardSlotDegree
  split
  · exact (Nat.le_of_lt_succ k.1.isLt).trans hdepth
  · exact Nat.zero_le _

@[simp] theorem preparedFiniteForwardSlot_card (depth : ℕ) :
    Fintype.card (PreparedFiniteForwardSlot depth) = 2 * (depth + 1) := by
  simp [PreparedFiniteForwardSlot, Nat.mul_comm]

theorem preparedFiniteForwardSourceSlots_inputs
    (depth m A count : ℕ) (stageCountConstant : ℕ → ℕ)
    {x gainLog stageLog : ℝ} (hdepth : depth ≤ m) (hA : 2 ≤ A)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (hcount : (count : ℝ) ≤ x) :
    let sourceU := fun k : PreparedFiniteForwardSlot depth =>
      preparedFiniteForwardSourcePrecision A stageCountConstant k.1.val x gainLog stageLog
    let modelLog := fun k : PreparedFiniteForwardSlot depth =>
      preparedFiniteForwardWork A stageCountConstant k.1.val x
    let sliceLog := fun k : PreparedFiniteForwardSlot depth =>
      preparedFiniteForwardParameter A stageCountConstant k.1.val x
    (∀ k : PreparedFiniteForwardSlot depth, preparedFiniteForwardSlotDegree k ≤ m) ∧
    (∀ k, 0 ≤ sourceU k) ∧ (∀ k, 0 ≤ modelLog k) ∧
    (∀ k, sliceLog k ≤ modelLog k) ∧
    (∀ k, (count : ℝ) ≤ Real.exp (modelLog k)) ∧
    ∀ n : Fin (depth + 1),
      let k := preparedFiniteForwardModelSlot n
      sourceU k = preparedFiniteForwardModelPrecision A stageCountConstant n.val x gainLog stageLog +
        2 * modelLog k + 1 ∧ sliceLog k * count ≤ modelLog k := by
  intro sourceU modelLog sliceLog
  have hscalar (k : PreparedFiniteForwardSlot depth) :=
    preparedFiniteForward_model_scalar_bounds A stageCountConstant k.1.val count hA hx hcount
  have hprecision (k : PreparedFiniteForwardSlot depth) :=
    preparedFiniteForward_model_precision_bounds A stageCountConstant k.1.val hx hgain hstage
  exact ⟨preparedFiniteForwardSlot_degree_le hdepth,
    fun k => (hprecision k).2.1, fun k => (hscalar k).1,
    fun k => (hscalar k).2.1, fun k => (hscalar k).2.2.1,
    fun n => ⟨rfl, (hscalar (preparedFiniteForwardModelSlot n)).2.2.2⟩⟩

theorem exists_preparedFiniteForwardSourceSlots_budget
    (depth A : ℕ) (stageCountConstant : ℕ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (x gainLog stageLog : ℝ),
      0 ≤ x → gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      ∀ k : PreparedFiniteForwardSlot depth,
        preparedFiniteForwardSourcePrecision A stageCountConstant k.1.val x gainLog stageLog ∈
          Set.Icc 0 ((x + C) ^ C) ∧
        preparedFiniteForwardWork A stageCountConstant k.1.val x ∈ Set.Icc 0 ((x + C) ^ C) ∧
        preparedFiniteForwardParameter A stageCountConstant k.1.val x ∈ Set.Icc 0 ((x + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedFiniteForwardStage_budget depth A stageCountConstant
  refine ⟨C, hC, ?_⟩
  intro x gainLog stageLog hx hg hs k
  obtain ⟨hp, hw, _hcap, _hcount, _hbranch, _hcum, _hprefix, _hu, hsource⟩ :=
    hbound x gainLog stageLog hx hg hs k.1.val (Nat.le_of_lt_succ k.1.isLt)
  exact ⟨hsource, hw, hp⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

noncomputable def preparedFiniteScheduleLocalPhysical
    (m nX count : ℕ) (Qstride Pk : ℝ) : ℝ :=
  ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + Pk

noncomputable def preparedFiniteScheduleLocalMaster
    (Pchart D pRadius Qstride Pphysical u pModel Prho target gainLog : ℝ) : ℝ :=
  Pchart + D + pRadius + Qstride + Pphysical +
    (u + pModel + allocatedModelTestLog u pModel + Prho + target + gainLog + 32)

theorem PreparedUniformDegreeDirectScalarBounds.late_mono
    {m s nX nVars Cdetect : ℕ}
    {Pchart Pscale D target Pk Prho Qstride Pmaster Plate Plate' pGain Pphysical
      coarseTarget pRadius u pModel pSlice : ℝ}
    (h : PreparedUniformDegreeDirectScalarBounds m s nX nVars Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical
      coarseTarget pRadius u pModel pSlice)
    (hLate : Plate ≤ Plate') :
    PreparedUniformDegreeDirectScalarBounds m s nX nVars Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate' pGain Pphysical
      coarseTarget pRadius u pModel pSlice := by
  exact { h with
    late := h.late.trans hLate
    scale_late := h.scale_late.trans hLate
    coarse_late := h.coarse_late.trans hLate
    xi_late := h.xi_late.trans hLate }

theorem preparedFiniteScheduleLocalScalarBounds_explicit
    (m degree Cdetect : ℕ) (hdegree : degree ≤ m) (G : Type) [Fintype G]
    (nX count : ℕ) (Pchart D pRadius Qstride Pscale coarseTarget extraLate : ℝ)
    (u pModel pSlice Prho : ℝ)
    (hchart : 0 ≤ Pchart) (hD : 0 ≤ D) (hradius : 0 ≤ pRadius)
    (hu : 0 ≤ u) (hmodel : 0 ≤ pModel) (hstride : 0 ≤ Qstride)
    (hrho : 0 ≤ Prho) (hslice : pSlice ≤ pModel)
    (hcount : (count : ℝ) ≤ Real.exp pModel) :
    let pDetect := allocatedModelTestLog u pModel
    let gainLog := slicedDetectionGainLog degree Cdetect count
      pDetect pDetect (2 * u + 4 * pModel + 7)
    let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G
      (gainLog + pDetect + 4)
    let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
    let target := gainLog + 40 + coefficientErrorSpatialLog Pphysical
    let Pmaster := preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride
      Pphysical u pModel Prho target gainLog
    let localLate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical
      coarseTarget extraLate
    Pk ≤ Pscale → gainLog + 32 ≤ coarseTarget →
    ∀ {Plate : ℝ}, localLate ≤ Plate →
      PreparedUniformDegreeDirectScalarBounds m degree nX count Cdetect
        Pchart Pscale D target Pk Prho Qstride Pmaster Plate gainLog
        Pphysical coarseTarget pRadius u pModel pSlice := by
  intro pDetect gainLog Pk Pphysical target Pmaster localLate hkernel hcoarse Plate hLate
  have h := preparedFiniteScheduleDirectScalarBounds_explicit
    m (fun _ : Unit => degree) (fun _ : Unit => Cdetect) (fun _ => hdegree) G
    nX count Pchart D pRadius Qstride Pscale coarseTarget extraLate
    (fun _ => u) (fun _ => pModel) (fun _ => pSlice) (fun _ => Prho)
    hchart hD hradius (fun _ => hu) (fun _ => hmodel) hstride
    (fun _ => hrho) (fun _ => hslice) (fun _ => hcount)
    (fun _ => hkernel) ()
  have hlocal : PreparedUniformDegreeDirectScalarBounds m degree nX count Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster localLate gainLog
      Pphysical coarseTarget pRadius u pModel pSlice := by
    simpa only [preparedFiniteScheduleDirectMaster, preparedFiniteScheduleDirectCoarse,
      Finset.univ_unique, Finset.sum_singleton, max_eq_right hcoarse,
      Pmaster, Pphysical, target, localLate, gainLog, pDetect, Pk,
      preparedFiniteScheduleLocalPhysical, preparedFiniteScheduleLocalMaster] using h
  exact hlocal.late_mono hLate

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCandidateStageDataConstruction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // keep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => P.withKeep keep hkeep

set_option maxHeartbeats 950000 in
theorem exists_history_full_chart_major_correlation_witness
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (r a : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bhistory Bstage budget : ℝ)
    (history : CertifiedFullChartFiniteHistory Fmark bF ν hF J (fast).toSubmodule
      (eQ.baseChange ℝ) lift Z Set.univ U poly N Bhistory r)
    (hcontrol : FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2 budget)
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ history.K Bstage
      (r * (Fintype.card η * m)))
    (HMap l : ℕ) (pMap : ℝ) (hHMap : 1 ≤ HMap) (hl : 0 < l) (hpMap : 0 ≤ pMap)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ pMap)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ pMap)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp pMap) (hlExp : (l : ℝ) ≤ Real.exp pMap)
    (H : ℕ) (p qNative : ℝ) (hH : 1 ≤ H) (hp : 0 ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hVars : (Fintype.card Vars : ℝ) ≤ p)
    (hχ : (Fintype.card χ : ℝ) ≤ p) (hHExp : (H : ℝ) ≤ Real.exp p)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (hcommon : Real.exp budget * Real.exp ((pMap + 2) ^ 4) ≤ Real.exp p)
    (hmapSlow : Real.exp ((pMap + 2) ^ 3 + qNative) ≤ Real.exp ((p + 2) ^ a))
    (hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s * Real.exp budget *
        (((m + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) ^ s)
        ≤ Real.exp ((p + 2) ^ a))
    (hNreset : ∀ i : Vars, Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
      allocatedFrozenCurrentGradeResetConstant s a) ≤ (A.sides i.val : ℝ))
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) = (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pK Mbound LongSide : ℝ) (hpK : 0 ≤ pK) (hBstage : Bstage ≤ pK)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pK) (hM : 0 ≤ Mbound)
    (hcap : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ Mbound)
    (hLong : 1 ≤ LongSide) (hlong : ∀ i, keep i → LongSide ≤ layerSamplerBox B U btag S i)
    (hthreshold : Real.exp ((pK + 2) ^ 9) ^ 2 * Mbound < LongSide)
    (hNinterpolate : ∀ i : Vars, Real.exp (cost + (s : ℝ) + 1) ≤ (A.sides i.val : ℝ))
    (hfactor : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : Vars => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates _ ((Q).candidate z).orbit))
    (Hθ : ℕ) (pLocal : ℝ)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hpLocal : 1 ≤ pLocal) (hLocalDim : (Fintype.card Vars : ℝ) ≤ pLocal)
    (hLocalSize : (Fintype.card κ : ℝ) * Hθ * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal)
    (hLocalDen : ((Hθ ^ Fintype.card κ : ℕ) : ℝ) * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal)
    (hNLocal : ∀ i : Vars, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (A.sides i.val : ℝ))
    (pSlice pTest pNative pMajor Rrank : ℝ) (C : ℕ)
    (hpNative : 2 ≤ pNative) (hη : (Fintype.card η : ℝ) ≤ pNative)
    (hNativeMajor : pNative ≤ pMajor) (hproduct : productNiltestBudget pNative ≤ pMajor)
    (hdim : ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ pMajor)
    (hNmajor : ∀ i, Real.exp ((pMajor + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp ((pMajor + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (Bshort : ℝ) (hBshort : 1 ≤ Bshort)
    (hshort : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Bshort)
    (α : ℝ) (hα : α ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : A.NativeDetection r pSlice pTest pNative α)
    (hslice : max ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) (Real.log Bshort) ≤ pSlice)
    (htest : OrdinaryPolynomialPhase.budget r ≤ pTest) :
    Nonempty (FullChartMajorCorrelationWitness Fmark bF ν hF J (r + 1)
      (fast).toSubmodule (eQ.baseChange ℝ) Z history.outer.1 history.outer.2
      N poly U pMajor Rrank C) := by
  have hlength : ∀ z : P.productive, ∀ i, s < ((Q).chart z).slice.length i :=
    fun z => ((Q).chart z).degree_lt_slice_length s hNinterpolate
  obtain ⟨reset, _, _, hlocal⟩ :=
    P.exists_history_current_grade_local_niltests keep hkeep bD ω hD bF ν hF hφ W
      eQ lift r a hr Bhistory Bstage budget history hcontrol hcertificate
      HMap l pMap hHMap hl hpMap hentries hsource htarget hHMapExp hlExp
      H p qNative hH hp hκ hVars hχ hHExp hbracket hcommon hmapSlow hallowance
      hNreset vg hspan hvg hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
      pK Mbound LongSide hpK hBstage hJ hM hcap hLong hlong hthreshold hlength hfactor
      Hθ pLocal hθ hpLocal hLocalDim hLocalSize hLocalDen hNLocal
  have hpLocal0 : 0 ≤ pLocal := le_trans (by norm_num) hpLocal
  apply exists_allocated_full_chart_major_correlation_witness_of_frozen_local_niltests
    A Fmark bF ν hF (fast).toSubmodule (eQ.baseChange ℝ) Z history.outer.1 history.outer.2
    (by omega) hpoly
    (fun i => (P.centerLift (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
    pSlice pTest pNative pMajor Rrank C hpNative hη hNativeMajor hproduct hdim
    hNmajor hRrank hrank (fun _ => P.productive) keep
    ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) Bshort (by positivity) hBshort hshort hξ
    α (fun _ => hα.trans (mul_le_mul_of_nonneg_left P.mass (by norm_num)))
    hdirect hslice htest (fun _ _ => Hθ ^ Fintype.card κ * reset) (fun _ _ _ => 0)
  intro j z hz
  let zz : P.productive := ⟨z, hz⟩
  exact ⟨((Q).chart zz).fixed, ((Q).chart zz).fixed_in_box, hlocal j zz (fun _ => 0)⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // keep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => P.withKeep keep hkeep

set_option maxHeartbeats 950000 in
theorem exists_history_full_chart_major_correlation_witness_of_lengths
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (r a : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bhistory Bstage budget : ℝ)
    (history : CertifiedFullChartFiniteHistory Fmark bF ν hF J (fast).toSubmodule
      (eQ.baseChange ℝ) lift Z Set.univ U poly N Bhistory r)
    (hcontrol : FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2 budget)
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ history.K Bstage
      (r * (Fintype.card η * m)))
    (HMap l : ℕ) (pMap : ℝ) (hHMap : 1 ≤ HMap) (hl : 0 < l) (hpMap : 0 ≤ pMap)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ pMap)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ pMap)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp pMap) (hlExp : (l : ℝ) ≤ Real.exp pMap)
    (H : ℕ) (p qNative : ℝ) (hH : 1 ≤ H) (hp : 0 ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hVars : (Fintype.card Vars : ℝ) ≤ p)
    (hχ : (Fintype.card χ : ℝ) ≤ p) (hHExp : (H : ℝ) ≤ Real.exp p)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (hcommon : Real.exp budget * Real.exp ((pMap + 2) ^ 4) ≤ Real.exp p)
    (hmapSlow : Real.exp ((pMap + 2) ^ 3 + qNative) ≤ Real.exp ((p + 2) ^ a))
    (hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s * Real.exp budget *
        (((m + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) ^ s)
        ≤ Real.exp ((p + 2) ^ a))
    (hNreset : ∀ i : Vars, Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
      allocatedFrozenCurrentGradeResetConstant s a) ≤ (A.sides i.val : ℝ))
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) = (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pK Mbound LongSide : ℝ) (hpK : 0 ≤ pK) (hBstage : Bstage ≤ pK)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pK) (hM : 0 ≤ Mbound)
    (hcap : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ Mbound)
    (hLong : 1 ≤ LongSide) (hlong : ∀ i, keep i → LongSide ≤ layerSamplerBox B U btag S i)
    (hthreshold : Real.exp ((pK + 2) ^ 9) ^ 2 * Mbound < LongSide)
    (hlength : ∀ z : P.productive, ∀ i, s < ((Q).chart z).slice.length i)
    (hfactor : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : Vars => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates _ ((Q).candidate z).orbit))
    (Hθ : ℕ) (pLocal : ℝ)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hpLocal : 1 ≤ pLocal) (hLocalDim : (Fintype.card Vars : ℝ) ≤ pLocal)
    (hLocalSize : (Fintype.card κ : ℝ) * Hθ * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal)
    (hLocalDen : ((Hθ ^ Fintype.card κ : ℕ) : ℝ) * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal)
    (hNLocal : ∀ i : Vars, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (A.sides i.val : ℝ))
    (pSlice pTest pNative pMajor Rrank : ℝ) (C : ℕ)
    (hpNative : 2 ≤ pNative) (hη : (Fintype.card η : ℝ) ≤ pNative)
    (hNativeMajor : pNative ≤ pMajor) (hproduct : productNiltestBudget pNative ≤ pMajor)
    (hdim : ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ pMajor)
    (hNmajor : ∀ i, Real.exp ((pMajor + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp ((pMajor + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (Bshort : ℝ) (hBshort : 1 ≤ Bshort)
    (hshort : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Bshort)
    (α : ℝ) (hα : α ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : A.NativeDetection r pSlice pTest pNative α)
    (hslice : max ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) (Real.log Bshort) ≤ pSlice)
    (htest : OrdinaryPolynomialPhase.budget r ≤ pTest) :
    Nonempty (FullChartMajorCorrelationWitness Fmark bF ν hF J (r + 1)
      (fast).toSubmodule (eQ.baseChange ℝ) Z history.outer.1 history.outer.2
      N poly U pMajor Rrank C) := by
  obtain ⟨reset, _, _, hlocal⟩ :=
    P.exists_history_current_grade_local_niltests keep hkeep bD ω hD bF ν hF hφ W
      eQ lift r a hr Bhistory Bstage budget history hcontrol hcertificate
      HMap l pMap hHMap hl hpMap hentries hsource htarget hHMapExp hlExp
      H p qNative hH hp hκ hVars hχ hHExp hbracket hcommon hmapSlow hallowance
      hNreset vg hspan hvg hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
      pK Mbound LongSide hpK hBstage hJ hM hcap hLong hlong hthreshold hlength hfactor
      Hθ pLocal hθ hpLocal hLocalDim hLocalSize hLocalDen hNLocal
  have hpLocal0 : 0 ≤ pLocal := le_trans (by norm_num) hpLocal
  apply exists_allocated_full_chart_major_correlation_witness_of_frozen_local_niltests
    A Fmark bF ν hF (fast).toSubmodule (eQ.baseChange ℝ) Z history.outer.1 history.outer.2
    (by omega) hpoly
    (fun i => (P.centerLift (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
    pSlice pTest pNative pMajor Rrank C hpNative hη hNativeMajor hproduct hdim
    hNmajor hRrank hrank (fun _ => P.productive) keep
    ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) Bshort (by positivity) hBshort hshort hξ
    α (fun _ => hα.trans (mul_le_mul_of_nonneg_left P.mass (by norm_num)))
    hdirect hslice htest (fun _ _ => Hθ ^ Fintype.card κ * reset) (fun _ _ _ => 0)
  intro j z hz
  let zz : P.productive := ⟨z, hz⟩
  exact ⟨((Q).chart zz).fixed, ((Q).chart zz).fixed_in_box, hlocal j zz (fun _ => 0)⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // keep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => P.withKeep keep hkeep

structure HistoryStageData
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r a : ℕ)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bstage budget pMajor Rrank : ℝ) (C : ℕ) : Type where
  hr : r ≤ s
  HMap : ℕ
  l : ℕ
  pMap : ℝ
  hHMap : 1 ≤ HMap
  hl : 0 < l
  hpMap : 0 ≤ pMap
  hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap
  hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ pMap
  htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ pMap
  hHMapExp : (HMap : ℝ) ≤ Real.exp pMap
  hlExp : (l : ℝ) ≤ Real.exp pMap
  H : ℕ
  p : ℝ
  qNative : ℝ
  hH : 1 ≤ H
  hp : 0 ≤ p
  hκ : (Fintype.card κ : ℝ) ≤ p
  hVars : (Fintype.card Vars : ℝ) ≤ p
  hχ : (Fintype.card χ : ℝ) ≤ p
  hHExp : (H : ℝ) ≤ Real.exp p
  hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H
  hcommon : Real.exp budget * Real.exp ((pMap + 2) ^ 4) ≤ Real.exp p
  hmapSlow : Real.exp ((pMap + 2) ^ 3 + qNative) ≤ Real.exp ((p + 2) ^ a)
  hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s * Real.exp budget *
        (((m + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) ^ s)
        ≤ Real.exp ((p + 2) ^ a)
  hNreset : ∀ i : Vars, Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
      allocatedFrozenCurrentGradeResetConstant s a) ≤ (A.sides i.val : ℝ)
  vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1)
  hspan : span ℚ (Set.range vg) = (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule
  hvg : ∀ i z, RationalHeightLE ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H
  hτ : τ ≤ 1
  hξ : ξ ≤ 1
  hσone : ∀ j, σ j ≤ 1
  Cgeo : Fin m → ℝ
  hCgeo : ∀ j, 0 ≤ Cgeo j
  hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖
  hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8
  hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)
  pK : ℝ
  Mbound : ℝ
  LongSide : ℝ
  hpK : 0 ≤ pK
  hBstage : Bstage ≤ pK
  hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ pK
  hM : 0 ≤ Mbound
  hcap : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ Mbound
  hLong : 1 ≤ LongSide
  hlong : ∀ i, keep i → LongSide ≤ layerSamplerBox B U btag S i
  hthreshold : Real.exp ((pK + 2) ^ 9) ^ 2 * Mbound < LongSide
  hlength : ∀ z : P.productive, ∀ i, s < ((Q).chart z).slice.length i
  hfactor : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : Vars => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates _ ((Q).candidate z).orbit)
  Hθ : ℕ
  pLocal : ℝ
  hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ
  hpLocal : 1 ≤ pLocal
  hLocalDim : (Fintype.card Vars : ℝ) ≤ pLocal
  hLocalSize : (Fintype.card κ : ℝ) * Hθ * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal
  hLocalDen : ((Hθ ^ Fintype.card κ : ℕ) : ℝ) * Real.exp
      ((p + allocatedFrozenCurrentGradeResetConstant s a) ^ allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal
  hNLocal : ∀ i : Vars, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (A.sides i.val : ℝ)
  pSlice : ℝ
  pTest : ℝ
  pNative : ℝ
  hpNative : 2 ≤ pNative
  hη : (Fintype.card η : ℝ) ≤ pNative
  hNativeMajor : pNative ≤ pMajor
  hproduct : productNiltestBudget pNative ≤ pMajor
  hdim : ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ pMajor
  hNmajor : ∀ i, Real.exp ((pMajor + C) ^ C) ≤ (N i : ℝ)
  hRrank : Real.exp ((pMajor + C) ^ C) ≤ Rrank
  hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)
  Bshort : ℝ
  hBshort : 1 ≤ Bshort
  hshort : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Bshort
  α : ℝ
  hα : α ≤ (9 / 10 : ℝ) * massThreshold
  hdirect : A.NativeDetection r pSlice pTest pNative α
  hslice : max ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) (Real.log Bshort) ≤ pSlice
  htest : OrdinaryPolynomialPhase.budget r ≤ pTest

theorem historyStageData_majorWitness
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r a : ℕ)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bstage budget pMajor Rrank : ℝ) (C : ℕ)
    (data : HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF) (P := P) (keep := keep) (hkeep := hkeep)
      (bD := bD) (ω := ω) (hD := hD) (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r a Bstage budget pMajor Rrank C)
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (Bhistory : ℝ)
    (history : CertifiedFullChartFiniteHistory Fmark bF ν hF J (fast).toSubmodule
      (eQ.baseChange ℝ) lift Z Set.univ U poly N Bhistory r)
    (hcontrol : FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2 budget)
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ history.K Bstage
      (r * (Fintype.card η * m))) :
    Nonempty (FullChartMajorCorrelationWitness Fmark bF ν hF J (r + 1)
      (fast).toSubmodule (eQ.baseChange ℝ) Z history.outer.1 history.outer.2
      N poly U pMajor Rrank C) :=
  P.exists_history_full_chart_major_correlation_witness_of_lengths keep hkeep bD ω hD bF ν hF hφ W
    eQ lift r a data.hr Bhistory Bstage budget history hcontrol hcertificate
    data.HMap data.l data.pMap data.hHMap data.hl data.hpMap data.hentries data.hsource
    data.htarget data.hHMapExp data.hlExp data.H data.p data.qNative data.hH data.hp
    data.hκ data.hVars data.hχ data.hHExp data.hbracket data.hcommon data.hmapSlow
    data.hallowance data.hNreset data.vg data.hspan data.hvg data.hτ data.hξ data.hσone
    data.Cgeo data.hCgeo data.hchart data.hsmall data.hpoly data.pK data.Mbound data.LongSide
    data.hpK data.hBstage data.hJ data.hM data.hcap data.hLong data.hlong data.hthreshold
    data.hlength data.hfactor data.Hθ data.pLocal data.hθ data.hpLocal data.hLocalDim
    data.hLocalSize data.hLocalDen data.hNLocal data.pSlice data.pTest data.pNative pMajor
    Rrank C data.hpNative data.hη data.hNativeMajor data.hproduct data.hdim data.hNmajor
    data.hRrank data.hrank data.Bshort data.hBshort data.hshort data.α data.hα data.hdirect
    data.hslice data.htest

def historyStageData_lowerControlBudget
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r a : ℕ)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bstage budget pMajor Rrank : ℝ) (C : ℕ)
    (data : HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF) (P := P) (keep := keep) (hkeep := hkeep)
      (bD := bD) (ω := ω) (hD := hD) (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r a Bstage budget pMajor Rrank C)
    {budget' : ℝ} (hbudget : budget' ≤ budget) :
    HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF)
      (P := P) (keep := keep) (hkeep := hkeep) (bD := bD) (ω := ω) (hD := hD)
      (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r a Bstage budget' pMajor Rrank C := by
  exact { data with
    hcommon := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbudget)
      (Real.exp_nonneg _)).trans data.hcommon
    hallowance := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbudget) (by positivity))
      (by positivity)).trans data.hallowance }

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer allocatedFrozenCurrentGradeResetConstant

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // keep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => P.withKeep keep hkeep

set_option maxRecDepth 6500 in
noncomputable def historyStageData_of_base_bound
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bstage budget pMajor Rrank : ℝ) (C : ℕ)
    (v : ℝ) (hv : 2 ≤ v) (hbudget : budget ≤ v) (hBstage : Bstage ≤ v)
    (sliceCost : ℝ) (hSliceCost : sliceCost ≤ v)
    (hdense : ∀ z : P.productive, IsDenseCommonStrideBox (fun i : Vars => A.sides i.val)
      sliceCost ((Q).chart z).slice.integerPoints)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp v) (hlExp : (l : ℝ) ≤ Real.exp v)
    (hHExp : (H : ℝ) ≤ Real.exp v) (hHθExp : (Hθ : ℝ) ≤ Real.exp v)
    (hqNative : qNative ≤ v)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ v)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ v)
    (hκ : (Fintype.card κ : ℝ) ≤ v) (hχ : (Fintype.card χ : ℝ) ≤ v)
    (hη : (Fintype.card η : ℝ) ≤ v)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ v)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ v)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ v)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hfactor : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : Vars => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates _ ((Q).candidate z).orbit))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pSlice pTest pNative α : ℝ)
    (hSlice : allocatedCandidateStageSliceLog s m v ≤ pSlice)
    (hkept : ∀ i, keep i → Real.exp pSlice ≤ (A.sides i : ℝ))
    (hfrozen : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Real.exp pSlice)
    (hNative : v ≤ pNative)
    (hTest : OrdinaryPolynomialPhase.budget r ≤ pTest)
    (hMajor : productNiltestBudget pNative + pNative + v + 2 ≤ pMajor)
    (hα : α ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : A.NativeDetection r pSlice pTest pNative α)
    (hNmajor : ∀ i, Real.exp ((pMajor + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp ((pMajor + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF)
      (P := P) (keep := keep) (hkeep := hkeep) (bD := bD) (ω := ω) (hD := hD)
      (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r 1 Bstage budget pMajor Rrank C := by
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv
  obtain ⟨hresetInput, hresetInput0⟩ := allocatedCandidateStage_reset_bounds s m hv
  obtain ⟨hlocalInput, hlocalV, _⟩ := allocatedCandidateStage_local_bounds s m hv
  obtain ⟨hSlice0, hresetSlice, hinterpolate, hthreshold⟩ :=
    allocatedCandidateStage_slice_bounds s m hv
  have hpSlice0 : 0 ≤ pSlice := hSlice0.trans hSlice
  have hlocalCost := allocatedCandidateStage_localCost_le_slice s m r hv hr
  have hVars : (Fintype.card Vars : ℝ) ≤ v :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le keep)).trans hsampler
  have hpNative0 : 0 ≤ pNative := hv0.trans hNative
  have hproduct0 : 0 ≤ productNiltestBudget pNative :=
    (sq_nonneg _).trans (productNiltestBudget_geometry hpNative0)
  have hNativeMajor : pNative ≤ pMajor := by linarith only [hproduct0, hv0, hMajor]
  have hproduct : productNiltestBudget pNative ≤ pMajor := by
    linarith only [hpNative0, hv0, hMajor]
  have hvMajor : v ≤ pMajor := by linarith only [hproduct0, hpNative0, hMajor]
  refine {
    hr := hr
    HMap := HMap
    l := l
    pMap := v
    hHMap := hHMap
    hl := hl
    hpMap := hv0
    hentries := hentries
    hsource := hsource
    htarget := htarget
    hHMapExp := hHMapExp
    hlExp := hlExp
    H := H
    p := allocatedCandidateStageResetInput s m v
    qNative := qNative
    hH := hH
    hp := hresetInput0
    hκ := hκ.trans hresetInput
    hVars := hVars.trans hresetInput
    hχ := hχ.trans hresetInput
    hHExp := hHExp.trans (Real.exp_le_exp.mpr hresetInput)
    hbracket := hbracket
    hcommon := allocatedCandidateStage_common_bound s m hv hbudget
    hmapSlow := ?_
    hallowance := ?_
    hNreset := ?_
    vg := vg
    hspan := hspan
    hvg := hvg
    hτ := hτ
    hξ := hξ
    hσone := hσone
    Cgeo := Cgeo
    hCgeo := hCgeo
    hchart := hchart
    hsmall := hsmall
    hpoly := hpoly
    pK := v
    Mbound := 1
    LongSide := Real.exp pSlice
    hpK := hv0
    hBstage := hBstage
    hJ := hJ
    hM := by norm_num
    hcap := fun j => (hsmall j).trans (by norm_num)
    hLong := Real.one_le_exp_iff.mpr hpSlice0
    hlong := ?_
    hthreshold := ?_
    hlength := ?_
    hfactor := hfactor
    Hθ := Hθ
    pLocal := allocatedCandidateStageLocalInput s m v
    hθ := hθ
    hpLocal := hlocalInput
    hLocalDim := hVars.trans hlocalV
    hLocalSize := ?_
    hLocalDen := ?_
    hNLocal := ?_
    pSlice := pSlice
    pTest := pTest
    pNative := pNative
    hpNative := hv.trans hNative
    hη := hη.trans hNative
    hNativeMajor := hNativeMajor
    hproduct := hproduct
    hdim := ?_
    hNmajor := hNmajor
    hRrank := hRrank
    hrank := hrank
    Bshort := Real.exp pSlice
    hBshort := Real.one_le_exp_iff.mpr hpSlice0
    hshort := hfrozen
    α := α
    hα := hα
    hdirect := hdirect
    hslice := ?_
    htest := hTest }
  · simpa only [pow_one] using allocatedCandidateStage_mapSlow_bound s m hv hqNative
  · simpa only [pow_one, Nat.cast_add, Nat.cast_one] using
      allocatedCandidateStage_allowance s m (Fintype.card (X ⊕ (Σ j, J j)))
        (Fintype.card (LayerSamplerVariables G I n B)) hv htags hsampler hbudget
  · intro i
    change Real.exp (allocatedCandidateStageResetLog s m v) ≤ (A.sides i.val : ℝ)
    exact (Real.exp_le_exp.mpr (hresetSlice.trans hSlice)).trans (hkept i.val i.property)
  · intro i hi
    have he : layerSamplerBox B U btag S i = (A.sides i : ℝ) := by cases i <;> rfl
    rw [he]
    exact hkept i hi
  · rw [mul_one, ← Real.exp_nat_mul]
    exact Real.exp_lt_exp.mpr (hthreshold.trans_le hSlice)
  · intro z
    apply ((Q).chart z).degree_lt_slice_length_of_dense s (hdense z)
    intro i
    apply (Real.exp_le_exp.mpr ?_).trans (hkept i.val i.property)
    have hi : sliceCost + (s : ℝ) + 1 ≤ v + (s : ℝ) + 1 := by
      linarith only [hSliceCost]
    exact hi.trans (hinterpolate.trans hSlice)
  · exact allocatedCandidateStage_localSize_bound s m (Fintype.card κ) Hθ hv hκ hHθExp
  · simpa only [Nat.cast_pow, allocatedCandidateStageResetLog] using
      allocatedCandidateStage_localDen_bound s m (Fintype.card κ) Hθ hv hκ hHθExp
  · intro i
    exact (Real.exp_le_exp.mpr (hlocalCost.trans hSlice)).trans (hkept i.val i.property)
  · simpa only [Fintype.card_sum] using htags.trans hvMajor
  · rw [Real.log_exp]
    exact max_le (hlocalCost.trans hSlice) le_rfl

noncomputable def historyStageData_of_native_source
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Bstage budget Rrank : ℝ) (C : ℕ)
    (v : ℝ) (hv : 2 ≤ v) (hbudget : budget ≤ v) (hBstage : Bstage ≤ v)
    (sliceCost : ℝ) (hSliceCost : sliceCost ≤ v)
    (hdense : ∀ z : P.productive, IsDenseCommonStrideBox (fun i : Vars => A.sides i.val)
      sliceCost ((Q).chart z).slice.integerPoints)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp v) (hlExp : (l : ℝ) ≤ Real.exp v)
    (hHExp : (H : ℝ) ≤ Real.exp v) (hHθExp : (Hθ : ℝ) ≤ Real.exp v)
    (hqNative : qNative ≤ v)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ v)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ v)
    (hκ : (Fintype.card κ : ℝ) ≤ v) (hχ : (Fintype.card χ : ℝ) ≤ v)
    (hη : (Fintype.card η : ℝ) ≤ v)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ v)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ v)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ v)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hfactor : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : Vars => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates _ ((Q).candidate z).orbit))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pSlice pTest sourceNative α : ℝ)
    (hSlice : allocatedCandidateStageSliceLog s m v ≤ pSlice)
    (hkept : ∀ i, keep i → Real.exp pSlice ≤ (A.sides i : ℝ))
    (hfrozen : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Real.exp pSlice)
    (hsourceNative : 0 ≤ sourceNative)
    (hTest : OrdinaryPolynomialPhase.budget r ≤ pTest)
    (hα : α ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : A.NativeDetection r pSlice pTest sourceNative α)
    (hNmajor : ∀ i, Real.exp (((allocatedCandidateNativeMajorBudget (sourceNative + v + 2) v) + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp (((allocatedCandidateNativeMajorBudget (sourceNative + v + 2) v) + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF)
      (P := P) (keep := keep) (hkeep := hkeep) (bD := bD) (ω := ω) (hD := hD)
      (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r 1 Bstage budget
      (allocatedCandidateNativeMajorBudget (sourceNative + v + 2) v) Rrank C := by
  exact P.historyStageData_of_base_bound keep hkeep bD ω hD bF ν hF hφ W
    eQ r hr Bstage budget (allocatedCandidateNativeMajorBudget (sourceNative + v + 2) v)
    Rrank C v hv hbudget hBstage sliceCost hSliceCost hdense
    HMap l H Hθ qNative hHMap hl hH hHMapExp hlExp hHExp hHθExp hqNative
    hentries hsource htarget hκ hχ hη htags hsampler hJ hbracket vg hspan hvg hθ hfactor
    hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
    pSlice pTest (sourceNative + v + 2) α hSlice hkept hfrozen
    (by linarith only [hsourceNative]) hTest (by rfl) hα
    (hdirect.mono_native (by linarith only [hv])) hNmajor hRrank hrank

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCandidateBudgetedTreeTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

noncomputable def allocatedCandidateTerminalControlConstant (s m a : ℕ) : ℕ :=
  Classical.choose (exists_certified_budgeted_tree_terminal_constants s m a)

noncomputable def allocatedCandidateTerminalPhaseConstant (s m a : ℕ) : ℕ → ℕ :=
  Classical.choose (Classical.choose_spec
    (exists_certified_budgeted_tree_terminal_constants s m a)).2

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // keep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => P.withKeep keep hkeep

theorem exists_budgeted_tree_terminal_of_stage_data
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (aControl aLocal : ℕ)
    (Bphase Bbound pTree Rrank : ℝ) (Hbr qS : ℕ)
    (cap cumulative pControl pPhase : ℕ → ℝ)
    (T : CertifiedFullChartFiniteHistory.BudgetedBranchTree Fmark bF ν hF J
      (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N Bphase cap s pTree)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hpControl : ∀ r ≤ s, 0 ≤ pControl r)
    (hcumulative : ∀ r ≤ s, 0 ≤ cumulative r)
    (hmono : ∀ r < s, cumulative r ≤ cumulative (r + 1))
    (hcap : ∀ r < s, cap r ≤ cumulative (r + 1))
    (hprefix : ∀ r ≤ s, ∀ j < r, cap j ≤ cumulative r)
    (hdetect : ∀ r < s,
      (pPhase r + allocatedCandidateTerminalPhaseConstant s m aControl r) ^
        allocatedCandidateTerminalPhaseConstant s m aControl r ≤ cap r)
    (hκControl : ∀ r ≤ s, (Fintype.card κ : ℝ) ≤ pControl r)
    (hTagsControl : ∀ r ≤ s, (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pControl r)
    (hHbrExp : ∀ r ≤ s, (Hbr : ℝ) ≤ Real.exp (pControl r))
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hden : ∀ r ≤ s, (qS : ℝ) * Real.exp ((s : ℝ) * (Fintype.card η : ℝ) * cumulative r) ≤
      Real.exp (pControl r))
    (hcost : ∀ r ≤ s, (Fintype.card η : ℝ) * Bbound * Real.exp (cumulative r) ≤
      Real.exp ((pControl r + 2) ^ aControl))
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hdata : ∀ r, r < s → Nonempty
      (HistoryStageData (χ := χ) (P := P) (keep := keep) (hkeep := hkeep)
        (bD := bD) (ω := ω) (hD := hD) (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W) eQ r aLocal
        (cumulative r)
        ((pControl r + allocatedCandidateTerminalControlConstant s m aControl) ^
          allocatedCandidateTerminalControlConstant s m aControl)
        (pPhase r) Rrank (allocatedCandidateTerminalPhaseConstant s m aControl r))) :
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        ((pControl s + allocatedCandidateTerminalControlConstant s m aControl) ^
          allocatedCandidateTerminalControlConstant s m aControl) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K (cumulative s)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  have hconstants := Classical.choose_spec (Classical.choose_spec
    (exists_certified_budgeted_tree_terminal_constants s m aControl)).2
  obtain ⟨hcontrolled, hterminal⟩ := hconstants.2
    Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift hfast hsection
    Z U poly N Bphase Bbound pTree Rrank Hbr qS cap cumulative pControl pPhase T
    hHbr hqS hpControl hcumulative hmono hcap hprefix hdetect hκControl hTagsControl
    hHbrExp hstructure hden hcost hentry hgrid
  apply hterminal
  intro r hr history hmem
  obtain ⟨data⟩ := hdata r hr
  exact P.exists_history_full_chart_major_correlation_witness_of_lengths keep hkeep bD ω hD bF ν hF hφ W
    eQ lift r aLocal data.hr Bphase (cumulative r)
    ((pControl r + allocatedCandidateTerminalControlConstant s m aControl) ^
      allocatedCandidateTerminalControlConstant s m aControl)
    history (hcontrolled r (Nat.le_of_lt hr) history hmem)
    (T.stage_bounds hmono hcap r (Nat.le_of_lt hr) history hmem).certificate
    data.HMap data.l data.pMap data.hHMap data.hl data.hpMap data.hentries data.hsource
    data.htarget data.hHMapExp data.hlExp data.H data.p data.qNative data.hH data.hp
    data.hκ data.hVars data.hχ data.hHExp data.hbracket data.hcommon data.hmapSlow
    data.hallowance data.hNreset data.vg data.hspan data.hvg data.hτ data.hξ data.hσone
    data.Cgeo data.hCgeo data.hchart data.hsmall data.hpoly data.pK data.Mbound data.LongSide
    data.hpK data.hBstage data.hJ data.hM data.hcap data.hLong data.hlong data.hthreshold
    data.hlength data.hfactor data.Hθ data.pLocal data.hθ data.hpLocal data.hLocalDim
    data.hLocalSize data.hLocalDen data.hNLocal data.pSlice data.pTest data.pNative (pPhase r)
    Rrank (allocatedCandidateTerminalPhaseConstant s m aControl r) data.hpNative data.hη
    data.hNativeMajor data.hproduct data.hdim data.hNmajor data.hRrank data.hrank
    data.Bshort data.hBshort data.hshort data.α data.hα data.hdirect data.hslice data.htest

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PreparedGeometryConditionalExcess
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m nX s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U basis R σ}
    {hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : Fin nX → ℕ} {poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : Fin nX → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride)}

namespace AllocatedExternalCandidateSamplerFamily

noncomputable local instance preparedConditionalExcessFinDecidableEq : DecidableEq (Fin nX) := Classical.decEq _

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem prepared_conditional_excess
    (A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hm τ ξ stride cells)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {Cdetect : ℕ}
    {Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice E : ℝ}
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B)) Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s Cdetect nX
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog sourceU pModel)
      pRadius (2 * sourceU + 4 * pModel + 7) pGain)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (Cforward Vtail : Fin m → ℝ≥0)
    (hforward : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ Cforward j * ‖z‖)
    (hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ C j * ‖z‖)
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hstrideBound : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride)
    (hτInv : τ⁻¹ ≤ Real.exp Pphysical) (hτHalf : τ ≤ 1 / 2)
    (hτDim : (nX : ℝ) * τ ≤ 1 / 2)
    (hξone : ξ ≤ 1) (hξLate : ξ⁻¹ ≤ Real.exp Plate)
    (hsize : ∀ x, Real.exp ((max (4 * (Plate + 8) ^ 2) E +
      allocatedExternalConditionalExcessExponent m) ^ allocatedExternalConditionalExcessExponent m) ≤ (N x : ℝ))
    {rank : ℝ}
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun x => (N x : ℝ)) rank (U j) (poly j))
    (hRank : Real.exp ((max (4 * (Plate + 8) ^ 2) E +
      allocatedExternalConditionalExcessExponent m) ^ allocatedExternalConditionalExcessExponent m) ≤ rank)
    (hCells : cells.Nonempty) (hbox : (integerBox N).Nonempty)
    (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x) :
    ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      letI : Nonempty (A center).Site := (A center).site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        ((A center).law.siteLaw ((A center).physicalBox hξone hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j)) ≤
          6 * positiveProjectionAccuracy E := by
  classical
  obtain ⟨⟨geometry⟩, _⟩ := geometryAt
  have hRi (j) : (R j)⁻¹ ≤ Real.exp pRadius := by
    have h := geometry.hK j
    simpa only [Real.coe_toNNReal (Real.exp pRadius) (Real.exp_pos pRadius).le] using h
  have hbnd := preparedCenteredMarginalProjectionBounds B U basis S o
    scalar.master_nonneg scalar.late geometry.hdimensions scalar.dimension_master
    scalar.ambient_master
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr scalar.radius_master))
    (fun j => (geometry.hσi j).trans (Real.exp_le_exp.mpr scalar.scale_late)) hSLate
  have hChart := scalar.chart_master.trans hbnd.master_projection
  have hStride := scalar.stride_master.2.trans hbnd.master_projection
  have hPhysical := scalar.physical_master.2.trans hbnd.master_projection
  intro center
  exact (A center).fixedCenter_excess μ ν
    (fun j => (geometry.hσsmall j).trans geometry.htone)
    Cforward Vtail hforward hVactual C hC hchart
    (geometry.hbudgets C hC hCbound).1
    hbnd.Pproj_nonneg hbnd.m_projection hbnd.variables_projection hbnd.X_projection
    hbnd.frame_projection hbnd.Rinv_projection hbnd.σinv_projection
    hbnd.coefficient_projection hbnd.I_projection hbnd.n_projection hbnd.J_projection
    hbnd.profile_projection hbnd.S_projection
    (fun j => (hForward j).trans (Real.exp_le_exp.mpr hChart))
    (fun j => (hVtail j).trans (Real.exp_le_exp.mpr hChart)) hp
    (fun x => (hstrideBound x).trans (Real.exp_le_exp.mpr hStride))
    (by simpa only [allocatedExternalCandidateRootBudget_eq] using hbnd.root_projection)
    (hτInv.trans (Real.exp_le_exp.mpr hPhysical)) hτHalf
    (by simpa only [Fintype.card_fin] using hτDim) hξone
    (hξLate.trans (Real.exp_le_exp.mpr hbnd.late_projection)) hsize hrank hRank
    hCells hbox hmargin

end AllocatedExternalCandidateSamplerFamily
end Erdos3.VectorPolynomial

end

end OAI
end

