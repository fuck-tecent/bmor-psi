import Conjectures.Erdos.ProgressionsPort.G0187

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.PreparedCenteredShortForecastProductiveGoodModel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

def PreparedCenteredForecastProductiveConclusion
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    {nX : ℕ} (p : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N : Fin nX → ℕ)
    (widths : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)) (gainLog : ℝ)
    (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 widths 1)) : Prop :=
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    ∀ (test : (Fin nX → ℝ) → ℝ), (∀ x, |test x| ≤ 1) →
    ∀ gain : ℝ, Real.exp (-gainLog) ≤ gain →
      gain ≤ (𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) →
    let productive := Finset.univ.filter (fun z : bases × rectangularWeightIndices 0 widths 1 =>
      Function.Injective (fun q : Sites => jointIntegerPhysicalSite q.val (z.1.val,z.2.val)) ∧
        gain / 2 ≤ 𝔼 q : Sites, test
          (fun i => (jointIntegerPhysicalSite q.val (z.1.val,z.2.val) i : ℝ)))
    let joint := centeredFiniteProbabilityMeasure μ law
    IsProbabilityMeasure joint ∧
      MeasurableSet {z : CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
        (bases × rectangularWeightIndices 0 widths 1) | z.2 ∈ productive} ∧
      gain / 4 ≤ joint.real {z | z.2 ∈ productive} ∧
      (∀ᵐ z ∂joint, ∃ c : ∀ j, U j,
        coefficientConstantCenter U z.1 =
          -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
            (constantCoefficientArray U (fun s => c s.1))) ∧
        allocatedAffineDensity B U basis hb o hR hσ S p hm c
          (fun k v => (jointIntegerFrame (z.2.1.val,z.2.2.val) k v : ℝ)) ≠ 0) ∧
      ∀ z : bases × rectangularWeightIndices 0 widths 1, ∀ q : Sites,
        jointIntegerPhysicalSite q.val (z.1.val,z.2.val) ∈ integerBox N

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct
attribute [local instance 2000] fullBooleanRowSetFintype

structure PreparedCenteredForecastProductiveBounds
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget gainLog Pprod D : ℝ) : Prop where
  hnX : 0 < nX
  hσ1 : ∀ j, σ j ≤ 1
  hsmall : ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) →
    (∀ j, C j ≤ Real.exp Pchart) →
    ∀ j, C j * ((Fintype.card ((PreparedSamplerContinuous prep) j) : ℝ) + 1) * R j ≤ 1 / 4
  hMaster : 0 ≤ Pmaster
  hLate : Pmaster ≤ Plate
  hd : AllocatedComparisonDimensions (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (Fin (0 + 1)) (fun j : Fin m => (boundedBooleanJetRows (Fin 1) (j.val + 1) : Type)) D
  hD : D ≤ Pmaster
  hnMaster : (nX : ℝ) ≤ Pmaster
  hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pmaster
  hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Plate
  hS : (S.value : ℝ) ≤ Real.exp Plate
  hchartMaster : Pchart ≤ Pmaster
  hstrideMaster : Qstride ≤ Pmaster
  hProd : 4 * (Plate + 8) ^ 2 ≤ Pprod
  hg : 0 ≤ gainLog
  hGainMaster : gainLog + (nX : ℝ) + 8 ≤ Pmaster
  hτeq : τ = Real.exp (-(gainLog + (nX : ℝ) + 8))
  hξLate : (normalizedTupleNarrowWidth (Fin nX)
    (PrincipalTupleIndex (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (layerSamplerDegree (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))) selection
    (allocatedDetectedKernelCutoff 0 (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      Pdetect (allocatedModelTestLog uSource pModel) (allocatedModelTestLog uSource pModel) ((forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))))
        (max 1 (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j))
          ((preparedSamplerTransverse prep) j) (R j) (Vtail j))) forecastCap) / 2)) Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX M : ℕ} {X₀ J₀ : Type}
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite

def PreparedCenteredForecastProductiveGoodModelInterface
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
  PreparedCenteredForecastModelExtensionInterface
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
      PreparedCenteredForecastGoodConclusion (m := m) (nX := nX) (M := M) prep U b S bW hb o hR hσ μ poly hmem
        stride V bases gainLog gain Qgood spatialEmbedding law ∧
      PreparedCenteredForecastProductiveConclusion (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S hb o hR hσ μ poly hmem
        N V bases gainLog law)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    (max (preparedCenteredForecastGoodRequired m B0 Pgood)
      ((Pprod + preparedModularGeneralProductivityExponent m) ^ preparedModularGeneralProductivityExponent m))

set_option maxHeartbeats 950000 in
theorem preparedCenteredForecastProductiveGoodModelInterface_of_goodModel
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
    (hModel : PreparedCenteredForecastGoodModelInterface (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) (Q := Q)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding) :
    PreparedCenteredForecastProductiveGoodModelInterface (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) (Q := Q)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding Pprod := by
  rcases hBounds with ⟨hnX, hσ1, hsmall, hMaster, hLate, hd, hD, hnMaster, hRi, hσi,
    hS, hchartMaster, hstrideMaster, hProd, hg, hGainMaster, hτeq, hξLate⟩
  subst τ
  apply preparedCenteredForecastModelExtension_and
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
      PreparedCenteredForecastGoodConclusion (m := m) (nX := nX) (M := M) prep U b S bW hb o hR hσ μ poly hmem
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
    (preparedCenteredForecastGoodRequired m B0 Pgood)
    ((Pprod + preparedModularGeneralProductivityExponent m) ^ preparedModularGeneralProductivityExponent m)
    hModel
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff Eforecast hτSpatial hτInv hτHalf hτDim
    r W ξn hW hξone Pmarginal modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases hξn Z hN hbases hbox hmass hnormalizer hmargin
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

variable {m nX M : ℕ} {X₀ J₀ : Type}
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite

def PreparedCenteredShortForecastProductiveGoodModelInterface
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
  PreparedCenteredForecastModelExtensionInterface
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

set_option maxHeartbeats 1800000 in
theorem preparedCenteredShortForecastProductiveGoodModelInterface_of_goodModel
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
    (hModel : PreparedCenteredShortForecastGoodModelInterface (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) (Q := Q)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding) :
    PreparedCenteredShortForecastProductiveGoodModelInterface (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) (Q := Q)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding Pprod := by
  rcases hBounds with ⟨hnX, hσ1, hsmall, hMaster, hLate, hd, hD, hnMaster, hRi, hσi,
    hS, hchartMaster, hstrideMaster, hProd, hg, hGainMaster, hτeq, hξLate⟩
  subst τ
  apply preparedCenteredForecastModelExtension_and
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
    r W ξn hW hξone Pmarginal modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases hξn Z hN hbases hbox hmass hnormalizer hmargin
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

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateBoundedTwistComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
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
variable {qnum : ActualFixedSpatialSlicedForecastNumerics s}
variable (qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
variable (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ δbase s.P s.Pbad PpresBase)

namespace AllocatedExternalCandidateProblem.Conclusion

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
variable (ξ : ℝ)

variable {E Ptest : ℝ}
variable (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
  s.D (s.D + (s.slicedComparisonSourceLog Ptest) + 4) (cost + 1) (2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14) m))
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)

variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Rrank : ℝ} (hEprec : 0 ≤ qLate.massLog + E + 8)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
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
  center path.center path.base sampleFn readFn)

variable (hcost : 0 ≤ cost) (hE : 0 ≤ E)
variable (hτ1 : τ ≤ 1)
variable (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) (2 * Ptest) E ≤ S.value)
variable (hξsmall : ξ ≤ Real.exp (-(2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14)))
variable (hEdata : E + 8 ≤ qLate.E)
variable (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
  (Dmod + Fintype.card (Σ j, I j)) (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
  (E + 4) (2 * Ptest) s.Pτ) ≤ (physicalN i : ℝ))

variable {earlyPnative earlyMassLog earlyCapLog earlyEdata : ℝ}
variable (earlyData : ActualForecastData physicalN originalpoly
  earlyPnative earlyMassLog earlyCapLog earlyEdata)
variable (hEarlyCenter : earlyData.centerConstant = fun j => (path.center j).val)

variable (hprimes : path.primes = boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊)
variable (hexponent : path.exponent = fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)

variable {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ physicalN originalpoly hmem
      τ ξ stride cells center)
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {r d t : ℕ} {D : RationalFilteredNilmanifold L r d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {chartCost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := Eout) A D Fmark φ marked observable weight
      chartCost massThreshold scoreThreshold}
    {outputMass outputScore : ℝ}
    (out : P.Conclusion cost outputMass outputScore)
    (z : out.retained)
    (hkeep : ∀ k, (P.chart ⟨z.val, out.subset z.property⟩).keep k ↔
      qnum.Hchild ≤ A.sides k)
    (hkernel : Nonempty G)
    (hcutoff : qnum.Hchild ≤ S.value)
    (hlate : 2 ≤ Real.exp (-cost) * (S.value : ℝ))
    (hdensity : qnum.δ ≤ Real.exp (-cost))
    (hlog : cost + 1 ≤ qnum.v)
    (hprescribed : cost + 1 ≤ s.Ppres)
    (hstride : 2 * Real.exp cost ≤ qnum.Ptail)
    (hbase : path.base = z.val.1.val)
    (hnoise : path.noise = z.val.2.val)
    (hsample : path.sample = sampleFn z.val.2.val)
    (hread : path.read = allocatedReplaceReadNoise B z.val.2.val
      (allocatedJointFrameRead z.val.1.val (readFn z.val.2.val)))

local notation "candidateInput" => out.denseSliceInput s qnum z hkeep path.commonTuple
  hkernel hcutoff hlate hdensity le_rfl hlog hprescribed hstride

include hR hσ hdegree hσbound ν hlattice hcompact hmargin hκ hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hcost hE hτ1 hfloor hξsmall hEdata hNgrid
  hEarlyCenter hδlate hHlate hvlate hTaillate hprimes hexponent
  hbase hnoise hsample hread in

theorem denseSliceInput_ambient_bounded_original_twist_precision :
    let input := candidateInput
    earlyData.target = (path.toDenseSliceMember input).slice.target
      (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb originalpoly hmem s.κ →
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun site => W.eval physicalN originalpoly
          (fun a => path.base a + integerPhysicalSite site.val path.noise a)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) A.integerBox_nonempty).complexMean
        (fun u => W.eval physicalN originalpoly u.val * earlyData.target u)‖ ≤ Real.exp (-E) := by
  intro input hTarget
  have hcost_match : input.cost = cost :=
    out.denseSliceInput_cost s qnum z hkeep path.commonTuple
      hkernel hcutoff hlate hdensity le_rfl hlog hprescribed hstride
  exact forecastFiber_ambient_bounded_original_twist_precision
    (cost := cost) (E := E) (Ptest := Ptest) (Rrank := Rrank)
    (periodCap := periodCap) (coverCap := coverCap) (Lip := Lip)
    (input := input) (hcost_match := hcost_match)
    (s := s) (path := path) (hb := hb) (o := o) (originalpoly := originalpoly) (hmem := hmem) (ξ := ξ) (A := A) (out := out) (z := z)
    (qnum := qnum) (qLate := qLate) (hδlate := hδlate) (hHlate := hHlate)
    (hvlate := hvlate) (hTaillate := hTaillate) (bW := bW) (W := W)
    (hdegree := hdegree) (hσbound := hσbound) (ν := ν) (hmargin := hmargin)
    (hκ := hκ) (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hcost := hcost) (hE := hE) (hτ1 := hτ1)
    (hfloor := hfloor) (hξsmall := hξsmall) (hEdata := hEdata) (hNgrid := hNgrid)
    (earlyData := earlyData) (hEarlyCenter := hEarlyCenter) (hTarget := hTarget)
    (hprimes := hprimes) (hexponent := hexponent)
    (hbase := hbase) (hnoise := hnoise) (hsample := hsample) (hread := hread)

include hR hσ hdegree hσbound ν hlattice hcompact hmargin hκ hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hcost hE hτ1 hfloor hξsmall hEdata hNgrid
  hEarlyCenter hδlate hHlate hvlate hTaillate hprimes hexponent
  hbase hnoise hsample hread in

theorem siteLaw_ambient_bounded_original_twist_precision :
    let input := candidateInput
    earlyData.target = (path.toDenseSliceMember input).slice.target
      (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb originalpoly hmem s.κ →
    ‖(out.siteLaw z).complexMean
        (fun site => W.eval physicalN originalpoly (A.physical z.val site)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) A.integerBox_nonempty).complexMean
        (fun u => W.eval physicalN originalpoly u.val * earlyData.target u)‖ ≤ Real.exp (-E) := by
  intro input hTarget
  have hcost_match : input.cost = cost :=
    out.denseSliceInput_cost s qnum z hkeep path.commonTuple
      hkernel hcutoff hlate hdensity le_rfl hlog hprescribed hstride
  rw [← denseSliceInput_physical_complexMean (s := s) (path := path) (hb := hb) (o := o) (originalpoly := originalpoly) (hmem := hmem) (ξ := ξ) (A := A) (out := out) (z := z) (qnum := qnum) (hkeep := hkeep)
    (hkernel := hkernel) (hcutoff := hcutoff) (hlate := hlate) (hdensity := hdensity)
    (hlog := hlog) (hprescribed := hprescribed) (hstride := hstride)
    (hbase := hbase) (hnoise := hnoise)]
  exact forecastFiber_ambient_bounded_original_twist_precision
    (cost := cost) (E := E) (Ptest := Ptest) (Rrank := Rrank)
    (periodCap := periodCap) (coverCap := coverCap) (Lip := Lip)
    (input := input) (hcost_match := hcost_match)
    (s := s) (path := path) (hb := hb) (o := o) (originalpoly := originalpoly) (hmem := hmem) (ξ := ξ) (A := A) (out := out) (z := z)
    (qnum := qnum) (qLate := qLate) (hδlate := hδlate) (hHlate := hHlate)
    (hvlate := hvlate) (hTaillate := hTaillate) (bW := bW) (W := W)
    (hdegree := hdegree) (hσbound := hσbound) (ν := ν) (hmargin := hmargin)
    (hκ := hκ) (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hcost := hcost) (hE := hE) (hτ1 := hτ1)
    (hfloor := hfloor) (hξsmall := hξsmall) (hEdata := hEdata) (hNgrid := hNgrid)
    (earlyData := earlyData) (hEarlyCenter := hEarlyCenter) (hTarget := hTarget)
    (hprimes := hprimes) (hexponent := hexponent)
    (hbase := hbase) (hnoise := hnoise) (hsample := hsample) (hread := hread)

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedCenteredStagedModelProductiveGood
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

def AllocatedPathProductivity {nX : ℕ}
    (N : Fin nX → ℕ)
    (widths : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)) (test : (Fin nX → ℝ) → ℝ) (gain : ℝ)
    (z : bases × rectangularWeightIndices 0 widths 1) : Prop :=
  let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
  let Sites := integerBox sides
  Function.Injective (fun q : Sites => jointIntegerPhysicalSite q.val (z.1.val, z.2.val)) ∧
    (gain / 2 ≤ 𝔼 q : Sites, test
      (fun i => (jointIntegerPhysicalSite q.val (z.1.val, z.2.val) i : ℝ))) ∧
    ∀ q : Sites, jointIntegerPhysicalSite q.val (z.1.val, z.2.val) ∈ integerBox N

theorem preparedCenteredProductive_event
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    {nX : ℕ} (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (poly j) d ∈ U j)
    (N : Fin nX → ℕ)
    (widths : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)) (gainLog : ℝ)
    (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 widths 1))
    (hproductive : PreparedCenteredForecastProductiveConclusion B U basis S hb o hR hσ
      μ poly hm N widths bases gainLog law)
    (test : (Fin nX → ℝ) → ℝ) (htest : ∀ x, |test x| ≤ 1)
    (gain : ℝ) (hgain : Real.exp (-gainLog) ≤ gain)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) :
    let joint := centeredFiniteProbabilityMeasure μ law
    IsProbabilityMeasure joint ∧
      MeasurableSet {z : CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
        (bases × rectangularWeightIndices 0 widths 1) |
        AllocatedPathProductivity B U basis S N widths bases test gain z.2} ∧
      gain / 4 ≤ joint.real {z | AllocatedPathProductivity B U basis S N widths bases test gain z.2} ∧
      ∀ᵐ z ∂joint, ∃ c : ∀ j, U j,
        coefficientConstantCenter U z.1 =
          -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
            (constantCoefficientArray U (fun a => c a.1))) ∧
        allocatedAffineDensity B U basis hb o hR hσ S poly hm c
          (fun k v => (jointIntegerFrame (z.2.1.val, z.2.2.val) k v : ℝ)) ≠ 0 := by
  intro joint
  obtain ⟨hprob, hmeas, hmass, hnonzero, hphysical⟩ :=
    hproductive test htest gain hgain hmean
  let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
  let Sites := integerBox sides
  let productive := Finset.univ.filter (fun z : bases × rectangularWeightIndices 0 widths 1 =>
    Function.Injective (fun q : Sites => jointIntegerPhysicalSite q.val (z.1.val, z.2.val)) ∧
      gain / 2 ≤ 𝔼 q : Sites, test
        (fun i => (jointIntegerPhysicalSite q.val (z.1.val, z.2.val) i : ℝ)))
  have hevent :
      {z : CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
          (bases × rectangularWeightIndices 0 widths 1) |
        AllocatedPathProductivity B U basis S N widths bases test gain z.2} =
      {z | z.2 ∈ productive} := by
    ext z
    simp only [Set.mem_ofPred_eq, AllocatedPathProductivity, productive,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hinj, hscore, _⟩
      exact ⟨hinj, hscore⟩
    · rintro ⟨hinj, hscore⟩
      exact ⟨hinj, hscore, hphysical z.2⟩
  exact ⟨hprob, hevent.symm ▸ hmeas, hevent.symm ▸ hmass, hnonzero⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def PreparedCenteredFiniteProductiveGoodConclusion
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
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
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ) : Prop :=
    ∃ (c : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → ∀ j, U j), Measurable c ∧
      (∀ center, coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c center s.1)))) ∧
    ∃ (sample : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) →
          CoefficientSamplerArrays (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))
      (read : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) → AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fin nX) (PreparedSamplerContinuous prep) E (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ),
      (∀ center a, AllocatedCenteredRecoveredSampleReadAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U bW b hb o S hR hσ poly hm (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) (modularInitialRankStrength m (nX + m * M) : ℝ) center (c center) a (sample center a) (read center a)) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
        ∀ (residual : Set (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U × (bases × rectangularWeightIndices 0 width 1))),
          MeasurableSet residual → (centeredFiniteProbabilityMeasure μ law).real residual ≤ gain / 32 →
        ∀ (Extra : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U × (bases × rectangularWeightIndices 0 width 1) → Prop),
          (∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, Extra z) →
        ∃ (center : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) (F : Finset (bases × rectangularWeightIndices 0 width 1)),
          gain / 16 < (law center).mass F ∧
          ∀ z ∈ F, 0 < (law center).weight z ∧ (center,z) ∉ residual ∧ Extra (center,z) ∧
            AllocatedPathProductivity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N width bases test gain z ∧
            (∃ c₀ : ∀ j, U j, coefficientConstantCenter U center =
              -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
                (constantCoefficientArray U (fun s => c₀ s.1))) ∧
              allocatedAffineDensity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o hR hσ S poly hm c₀
                (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
            AllocatedCenteredFramedRecoveredSampleAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o S hR hσ poly hm
              (c center) z.1.val z.2.val (sample center z.1.val z.2.val) (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val)) ∧
            (∏ p ∈ primes, p ^ largestTestedBadDepth depth (allocatedActualPrimeBad (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) primes (modularInitialRankStrength m (nX + m * M) : ℝ)) p (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val))) ≤ (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * quantitativeBadPrimeRadius (gainLog + 8)) ∧
            ∀ t : Fin 2, spatialMatrixBlockThreshold nX (jointSpatialError gainLog) / 2 <
              |Matrix.det (fun i j : Fin nX =>
                spatialMatrixNormalizedEntries e width z.2.val (t,j,i))|

theorem preparedCenteredFiniteProductiveGood
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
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
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) :
    PreparedCenteredFiniteProductiveGoodConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test := by
  classical
  unfold PreparedCenteredFiniteProductiveGoodConclusion
  obtain ⟨c, hc, hcenter, sample, read, hread, hbad⟩ := hgood
  refine ⟨c, hc, hcenter, sample, read, hread, ?_⟩
  intro primes hprime depth hdepth residual hResidual hResidualMass Extra hExtra
  obtain ⟨bad, hbadMeas, hbadMass, hgoodAE⟩ := hbad primes hprime depth hdepth
  obtain ⟨hprob, hproductiveMeas, hproductiveMass, hnonzero⟩ :=
    preparedCenteredProductive_event (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S hb o hR hσ
      μ poly hm N width bases gainLog law hproductive test htest gain hgain hmean
  have hgainPos : 0 < gain := (Real.exp_pos _).trans_le hgain
  have hbadMass' : (centeredFiniteProbabilityMeasure μ law).real bad ≤ gain / 16 := by
    linarith only [hbadMass]
  have hAE := hgoodAE.and (hnonzero.and hExtra)
  have hsel := exists_center_finite_productive_good_event_avoiding_residual μ law hweight
  have hsel := hsel _ hproductiveMeas bad hbadMeas residual hResidual
  have hsel := hsel _ hAE hgainPos
  obtain ⟨center, F, hmass, hF⟩ := hsel hproductiveMass hbadMass' hResidualMass
  refine ⟨center, F, hmass, ?_⟩
  intro z hz
  obtain ⟨hzprod, hzbad, hzresidual, hzweight, hzgood, hzdensity, hzextra⟩ := hF z hz
  have hRecovered := hzgood hzbad
  exact ⟨hzweight, hzresidual, hzextra, hzprod, hzdensity, hRecovered⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def PreparedCenteredFiniteModelProductiveGoodConclusion
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (_μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    {Tmodel Xmodel Branch : Type*} [Fintype Tmodel] [Fintype Branch]
    {Tests : (bases × rectangularWeightIndices 0 width 1) → Type*}
    (physicalModel : (bases × rectangularWeightIndices 0 width 1) → Tmodel → Xmodel)
    (slicesModel : ∀ z, Tests z → Finset Tmodel)
    (testsModel : ∀ z, Tests z → Tmodel → ℂ)
    (models : Branch → CenteredForecastModel Xmodel) (Eres : ℝ) : Prop :=
    ∃ (c : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → ∀ j, U j), Measurable c ∧
      (∀ center, coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c center s.1)))) ∧
    ∃ (sample : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) →
          CoefficientSamplerArrays (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))
      (read : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) → AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fin nX) (PreparedSamplerContinuous prep) E (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ),
      (∀ center a, AllocatedCenteredRecoveredSampleReadAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U bW b hb o S hR hσ poly hm (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) (modularInitialRankStrength m (nX + m * M) : ℝ) center (c center) a (sample center a) (read center a)) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
        ∃ (center : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) (F : Finset (bases × rectangularWeightIndices 0 width 1)),
          gain / 16 < (law center).mass F ∧
          ∀ z ∈ F, 0 < (law center).weight z ∧
            (∀ branch j, ‖𝔼 t ∈ slicesModel z j,
              (models branch).residual (physicalModel z t) * testsModel z j t‖ ≤ Real.exp (-Eres)) ∧
            AllocatedPathProductivity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N width bases test gain z ∧
            (∃ c₀ : ∀ j, U j, coefficientConstantCenter U center =
              -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
                (constantCoefficientArray U (fun s => c₀ s.1))) ∧
              allocatedAffineDensity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o hR hσ S poly hm c₀
                (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
            AllocatedCenteredFramedRecoveredSampleAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o S hR hσ poly hm
              (c center) z.1.val z.2.val (sample center z.1.val z.2.val) (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val)) ∧
            (∏ p ∈ primes, p ^ largestTestedBadDepth depth (allocatedActualPrimeBad (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) primes (modularInitialRankStrength m (nX + m * M) : ℝ)) p (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val))) ≤ (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * quantitativeBadPrimeRadius (gainLog + 8)) ∧
            ∀ t : Fin 2, spatialMatrixBlockThreshold nX (jointSpatialError gainLog) / 2 <
              |Matrix.det (fun i j : Fin nX =>
                spatialMatrixNormalizedEntries e width z.2.val (t,j,i))|

theorem preparedCenteredFiniteModelProductiveGood
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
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
    {Tmodel Xmodel Forecast Branch : Type*}
    [Fintype Tmodel] [Nonempty Tmodel] [Fintype Xmodel] [Fintype Branch]
    {Tests : (bases × rectangularWeightIndices 0 width 1) → Type*}
    (physicalModel : (bases × rectangularWeightIndices 0 width 1) → Tmodel → Xmodel)
    (slicesModel : ∀ z, Tests z → Finset Tmodel)
    (testsModel : ∀ z, Tests z → Tmodel → ℂ) {Kmodel : ℝ}
    (hSlices : ∀ z j, (slicesModel z j).Nonempty)
    (hSize : ∀ z j, (Fintype.card Tmodel : ℝ) / (slicesModel z j).card ≤ Kmodel)
    (hTests : ∀ z j t, ‖testsModel z j t‖ ≤ 1)
    (nativeModel : Set (Xmodel → ℂ)) (referenceModel : FiniteProbabilityWeights Xmodel)
    (forecastModel : Forecast → Xmodel → ℂ)
    (selectedLocal : (Xmodel → ℂ) → (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U × (bases × rectangularWeightIndices 0 width 1) → ℂ) → Prop)
    (inputModels : Branch → Xmodel → ℂ) (coefficientBound termBound : ℝ)
    (models : Branch → CenteredForecastModel Xmodel)
    {uModelError Eres Bbranch : ℝ}
    (hmodels : ∀ branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
      nativeModel referenceModel forecastModel
      (sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
        physicalModel slicesModel testsModel)
      selectedLocal (inputModels branch) coefficientBound (Real.exp (-uModelError))
        termBound (models branch))
    (hBranch : (Fintype.card Branch : ℝ) ≤ Real.exp Bbranch)
    (hErrorBudget : Bbranch + gainLog + Eres + 6 ≤ uModelError) :
    PreparedCenteredFiniteModelProductiveGoodConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
      physicalModel slicesModel testsModel models Eres := by
  classical
  obtain ⟨hResidualMeas, hResidualMass, hUniform⟩ :=
    centeredFiniteForecastModels_uniformResidualBadSet μ law hweight
      physicalModel slicesModel testsModel hSlices hSize hTests
      nativeModel referenceModel forecastModel selectedLocal inputModels coefficientBound termBound
      models hmodels hBranch hgain hErrorBudget
  have hselected := preparedCenteredFiniteProductiveGood (m := m) (nX := nX) (M := M)
    prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
    hweight hgood hproductive htest hgain hmean
  unfold PreparedCenteredFiniteModelProductiveGoodConclusion
  obtain ⟨c, hc, hcenter, sample, read, hread, hfinite⟩ := hselected
  refine ⟨c, hc, hcenter, sample, read, hread, ?_⟩
  intro primes hprime depth hdepth
  obtain ⟨center, F, hmass, hF⟩ :=
    hfinite primes hprime depth hdepth _ hResidualMeas hResidualMass
      (fun _ => True) (ae_of_all _ (fun _ => True.intro))
  refine ⟨center, F, hmass, ?_⟩
  intro z hz
  obtain ⟨hpos, havoid, _, hprod, hdensity, hrec, hmod, hdet⟩ := hF z hz
  have herror := hUniform (center,z) havoid
  exact ⟨hpos, herror, hprod, hdensity, hrec, hmod, hdet⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def PreparedCenteredProductiveGoodCenterConclusion
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (_μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ) : Prop :=
    ∃ (c : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → ∀ j, U j), Measurable c ∧
      (∀ center, coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c center s.1)))) ∧
    ∃ (sample : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) →
          CoefficientSamplerArrays (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))
      (read : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) → AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fin nX) (PreparedSamplerContinuous prep) E (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ),
      (∀ center a, AllocatedCenteredRecoveredSampleReadAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U bW b hb o S hR hσ poly hm (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) (modularInitialRankStrength m (nX + m * M) : ℝ) center (c center) a (sample center a) (read center a)) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
        ∃ (center : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) (F : Finset (bases × rectangularWeightIndices 0 width 1)),
          gain / 16 < (law center).mass F ∧
          ∀ z ∈ F, 0 < (law center).weight z ∧
            AllocatedPathProductivity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N width bases test gain z ∧
            (∃ c₀ : ∀ j, U j, coefficientConstantCenter U center =
              -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
                (constantCoefficientArray U (fun s => c₀ s.1))) ∧
              allocatedAffineDensity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o hR hσ S poly hm c₀
                (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
            AllocatedCenteredFramedRecoveredSampleAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o S hR hσ poly hm
              (c center) z.1.val z.2.val (sample center z.1.val z.2.val) (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val)) ∧
            (∏ p ∈ primes, p ^ largestTestedBadDepth depth (allocatedActualPrimeBad (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) primes (modularInitialRankStrength m (nX + m * M) : ℝ)) p (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val))) ≤ (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * quantitativeBadPrimeRadius (gainLog + 8)) ∧
            ∀ t : Fin 2, spatialMatrixBlockThreshold nX (jointSpatialError gainLog) / 2 <
              |Matrix.det (fun i j : Fin nX =>
                spatialMatrixNormalizedEntries e width z.2.val (t,j,i))|

theorem preparedCenteredProductiveGoodCenter
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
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
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) :
    PreparedCenteredProductiveGoodCenterConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test := by
  classical
  have hselected := preparedCenteredFiniteProductiveGood (m := m) (nX := nX) (M := M)
    prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
    hweight hgood hproductive htest hgain hmean
  unfold PreparedCenteredProductiveGoodCenterConclusion
  obtain ⟨c, hc, hcenter, sample, read, hread, hfinite⟩ := hselected
  refine ⟨c, hc, hcenter, sample, read, hread, ?_⟩
  intro primes hprime depth hdepth
  have hgainNonneg : 0 ≤ gain := (Real.exp_nonneg _).trans hgain
  obtain ⟨center, F, hmass, hF⟩ :=
    hfinite primes hprime depth hdepth ∅ MeasurableSet.empty
      (by simpa using (div_nonneg hgainNonneg (by norm_num : (0 : ℝ) ≤ 32)))
      (fun _ => True) (ae_of_all _ (fun _ => True.intro))
  refine ⟨center, F, hmass, ?_⟩
  intro z hz
  obtain ⟨hpos, _, _, hprod, hdensity, hrec, hmod, hdet⟩ := hF z hz
  exact ⟨hpos, hprod, hdensity, hrec, hmod, hdet⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def PreparedCenteredStagedModelProductiveGoodConclusion
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (_μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    {Tmodel Xmodel Stage : Type*} [Fintype Tmodel] [Fintype Stage]
    {Branch : Stage → Type*} [∀ k, Fintype (Branch k)]
    {Tests : Stage → (bases × rectangularWeightIndices 0 width 1) → Type*}
    (physicalModel : (bases × rectangularWeightIndices 0 width 1) → Tmodel → Xmodel)
    (slicesModel : ∀ k z, Tests k z → Finset Tmodel)
    (testsModel : ∀ k z, Tests k z → Tmodel → ℂ)
    (models : ∀ k, Branch k → CenteredForecastModel Xmodel) (Eres : Stage → ℝ) : Prop :=
    ∃ (c : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → ∀ j, U j), Measurable c ∧
      (∀ center, coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c center s.1)))) ∧
    ∃ (sample : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) →
          CoefficientSamplerArrays (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))
      (read : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) → AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fin nX) (PreparedSamplerContinuous prep) E (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ),
      (∀ center a, AllocatedCenteredRecoveredSampleReadAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U bW b hb o S hR hσ poly hm (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) (modularInitialRankStrength m (nX + m * M) : ℝ) center (c center) a (sample center a) (read center a)) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
        ∃ (center : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) (F : Finset (bases × rectangularWeightIndices 0 width 1)),
          gain / 16 < (law center).mass F ∧
          ∀ z ∈ F, 0 < (law center).weight z ∧
            (∀ stage branch j, ‖𝔼 t ∈ slicesModel stage z j,
              (models stage branch).residual (physicalModel z t) * testsModel stage z j t‖ ≤
                Real.exp (-Eres stage)) ∧
            AllocatedPathProductivity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N width bases test gain z ∧
            (∃ c₀ : ∀ j, U j, coefficientConstantCenter U center =
              -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
                (constantCoefficientArray U (fun s => c₀ s.1))) ∧
              allocatedAffineDensity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o hR hσ S poly hm c₀
                (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
            AllocatedCenteredFramedRecoveredSampleAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o S hR hσ poly hm
              (c center) z.1.val z.2.val (sample center z.1.val z.2.val) (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val)) ∧
            (∏ p ∈ primes, p ^ largestTestedBadDepth depth (allocatedActualPrimeBad (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) primes (modularInitialRankStrength m (nX + m * M) : ℝ)) p (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val))) ≤ (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * quantitativeBadPrimeRadius (gainLog + 8)) ∧
            ∀ t : Fin 2, spatialMatrixBlockThreshold nX (jointSpatialError gainLog) / 2 <
              |Matrix.det (fun i j : Fin nX =>
                spatialMatrixNormalizedEntries e width z.2.val (t,j,i))|

theorem preparedCenteredStagedModelProductiveGood
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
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
    {Tmodel Xmodel Stage : Type*}
    [Fintype Tmodel] [Nonempty Tmodel] [Fintype Stage]
    {Branch : Stage → Type*} [∀ k, Fintype (Branch k)]
    {Tests : Stage → (bases × rectangularWeightIndices 0 width 1) → Type*}
    (physicalModel : (bases × rectangularWeightIndices 0 width 1) → Tmodel → Xmodel)
    (slicesModel : ∀ k z, Tests k z → Finset Tmodel)
    (testsModel : ∀ k z, Tests k z → Tmodel → ℂ) {Kmodel : Stage → ℝ}
    (hSlices : ∀ k z j, (slicesModel k z j).Nonempty)
    (hSize : ∀ k z j, (Fintype.card Tmodel : ℝ) / (slicesModel k z j).card ≤ Kmodel k)
    (hTests : ∀ k z j t, ‖testsModel k z j t‖ ≤ 1)
    (models : ∀ k, Branch k → CenteredForecastModel Xmodel)
    (uModelError Bbranch Eres : Stage → ℝ) {stageLog : ℝ}
    (hLocalResidual : ∀ k branch,
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
        physicalModel (slicesModel k) (testsModel k) (models k branch).residual ≤
          Real.exp (-uModelError k))
    (hBranch : ∀ k, (Fintype.card (Branch k) : ℝ) ≤ Real.exp (Bbranch k))
    (hStageCount : (Fintype.card Stage : ℝ) + 1 ≤ Real.exp stageLog)
    (hErrorBudget : ∀ k, Bbranch k + gainLog + Eres k + stageLog + 6 ≤ uModelError k) :
    PreparedCenteredStagedModelProductiveGoodConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
      physicalModel slicesModel testsModel models Eres := by
  classical
  obtain ⟨hResidualMeas, hResidualMass, hUniform⟩ :=
    centeredStagedForecastModels_uniformResidualBadSet μ law hweight
      physicalModel slicesModel testsModel hSlices hSize hTests
      models uModelError Bbranch Eres hLocalResidual hBranch hgain hStageCount hErrorBudget
  have hselected := preparedCenteredFiniteProductiveGood (m := m) (nX := nX) (M := M)
    prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
    hweight hgood hproductive htest hgain hmean
  unfold PreparedCenteredStagedModelProductiveGoodConclusion
  obtain ⟨c, hc, hcenter, sample, read, hread, hfinite⟩ := hselected
  refine ⟨c, hc, hcenter, sample, read, hread, ?_⟩
  intro primes hprime depth hdepth
  obtain ⟨center, F, hmass, hF⟩ :=
    hfinite primes hprime depth hdepth _ hResidualMeas hResidualMass
      (fun _ => True) (ae_of_all _ (fun _ => True.intro))
  refine ⟨center, F, hmass, ?_⟩
  intro z hz
  obtain ⟨hpos, havoid, _, hprod, hdensity, hrec, hmod, hdet⟩ := hF z hz
  have herror := hUniform (center,z) havoid
  exact ⟨hpos, herror, hprod, hdensity, hrec, hmod, hdet⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedExternalCandidateFixedCenterDegreeModel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical TensorProduct NNReal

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

local instance fixedCenterDegreeSiteNonempty : Nonempty A.Site := A.site_nonempty

theorem exists_fixedCenter_degree_forecast_model (degree : ℕ)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget Pnative massLog capLog Edata P C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hNative : 0 ≤ Pnative)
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
    {Tests : A.Path → Type} [∀ z, Nonempty (Tests z)]
    {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)]
    [∀ z j, LieAlgebra ℚ (Ldetect z j)] {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
    (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) degree (dims z j))
    (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset A.Site)
    (origin : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (step : ∀ z, Tests z → ℕ)
    (length : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < step z j)
    (hshape : ∀ z j, (slices z j).image Subtype.val = commonStrideBox (origin z j) (step z j) (length z j))
    (hDense : ∀ z j, IsDenseCommonStrideBox A.sides pSlice ((slices z j).image Subtype.val))
    (hcomplex : ∀ z j, (Vdetect z j).ComplexityLE pTest)
    (hcap : ∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let tests : ∀ z, Tests z → A.Site → ℂ := fun z j t =>
      star ((Vdetect z j).eval (commonStrideIndex (origin z j) (step z j) t.val))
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
      sampledSliceSeminorm A.law (A.physicalBox hξone hmargin) slices tests model.residual ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).correlation
        model.residual (data f).target‖ ≤ Real.exp (-u)) ∧
      (model.nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) := by
  classical
  intro tests commonBudget Qmodel native
  let : ∀ x, NeZero (N x) := fun x => ⟨(A.size_pos x).ne'⟩
  have hsize := preparedCenteredForecast_slice_family_bounds B U b S slices hDense
  have htests (z) (j) (t : A.Site) : ‖tests z j t‖ ≤ 1 :=
    preparedCenteredForecast_niltest_star_eval_bound (Vdetect z j) (hcap z j)
      (commonStrideIndex (origin z j) (step z j) t.val)
  have hdetect := hdirect Ddetect Vdetect slices origin step length
    hstep hshape hDense hcomplex hcap
  obtain ⟨nterms, hn, models, coefficient, residual, hmodels, heq, hcoeff, hlocal, hforecast, hterms⟩ :=
    exists_fixedLaw_centered_forecast_twist_model degree N poly localBudget Pnative hbudget hNative
      A.law (A.physicalBox hξone hmargin) A.physical (fun _ _ => rfl)
      slices tests (fun f => (data f).target) hu hp (le_max_left 0 massLog)
      (Real.exp_nonneg _) hC (Real.exp_nonneg _) (Real.exp_le_exp.mpr hSliceLog)
      hCp (Real.exp_le_exp.mpr hCap) hPrecision hsize.2 htests (fun f => (data f).cap)
      hdetect (fun f => (data f).Term) (fun f => (data f).coefficient)
      (fun f => (data f).centerConstant) (fun f => (data f).twists)
      (fun f => (data f).mass.trans (Real.exp_le_exp.mpr (le_max_right 0 massLog)))
      (fun f v => ((data f).approximation v).trans (Real.exp_le_exp.mpr (neg_le_neg hAccuracy)))
      hexcess le_rfl input hinput
  exact ⟨⟨nterms, hn, models, coefficient, residual⟩,
    hmodels, heq, hcoeff, hlocal, hforecast, hterms⟩

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ScalarReferenceNativeDetectionCoordinateEquiv
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

private theorem normalizedSliceTest_equiv
    {T T' : Type*} [Fintype T] [Fintype T']
    (e : T ≃ T') (S : Finset T) (w : T → ℂ) (t : T) :
    normalizedSliceTest (S.map e.toEmbedding) (fun u => w (e.symm u)) (e t) =
      normalizedSliceTest S w t := by
  simp [normalizedSliceTest, Fintype.card_congr e]

private theorem sampledSingleSliceSeminorm_equiv
    {T T' X : Type*} [Fintype T] [Fintype T']
    (e : T ≃ T') (F : T → X) (S : Finset T) (w : T → ℂ) :
    sampledSingleTestSeminorm (fun u => F (e.symm u))
      (normalizedSliceTest (S.map e.toEmbedding) (fun u => w (e.symm u))) =
    sampledSingleTestSeminorm F (normalizedSliceTest S w) := by
  ext v
  change ‖𝔼 u : T', v (F (e.symm u)) *
    normalizedSliceTest (S.map e.toEmbedding) (fun t => w (e.symm t)) u‖ =
      ‖𝔼 t : T, v (F t) * normalizedSliceTest S w t‖
  congr 1
  symm
  apply Fintype.expect_equiv e
  intro t
  rw [e.symm_apply_apply, normalizedSliceTest_equiv]

theorem sampledSliceSeminorm_coordinateEquiv
    {Ω Ω' T T' X : Type*} [Fintype Ω] [Fintype Ω'] [Fintype T] [Fintype T']
    (e : Ω ≃ Ω') (d : T ≃ T')
    (p : FiniteProbabilityWeights Ω) (p' : FiniteProbabilityWeights Ω')
    (hweight : ∀ z, p'.weight (e z) = p.weight z)
    {Tests : Ω → Type*} (F : Ω → T → X)
    (S : ∀ z, Tests z → Finset T) (w : ∀ z, Tests z → T → ℂ) :
    sampledSliceSeminorm p' (fun z t => F (e.symm z) (d.symm t))
      (fun z (j : Tests (e.symm z)) => (S (e.symm z) j).map d.toEmbedding)
      (fun z j t => w (e.symm z) j (d.symm t)) =
    sampledSliceSeminorm p F S w := by
  ext v
  change p'.mean (fun z =>
    (⨆ j : Tests (e.symm z), sampledSingleTestSeminorm
      (fun t => F (e.symm z) (d.symm t))
      (normalizedSliceTest ((S (e.symm z) j).map d.toEmbedding)
        (fun t => w (e.symm z) j (d.symm t)))) v) =
    p.mean (fun z => (⨆ j : Tests z, sampledSingleTestSeminorm (F z)
      (normalizedSliceTest (S z j) (w z j))) v)
  simp_rw [sampledSingleSliceSeminorm_equiv]
  unfold FiniteProbabilityWeights.mean
  symm
  apply Fintype.sum_equiv e
  intro z
  rw [hweight]
  exact congrArg (fun z' => p.weight z *
    (⨆ j : Tests z', sampledSingleTestSeminorm (F z')
      (normalizedSliceTest (S z' j) (w z' j))) v) (e.symm_apply_apply z).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {K K' X : Type*}

def scalarNoiseIndexEquiv (e : K ≃ K') : Option K × X ≃ Option K' × X :=
  (Equiv.optionCongr e).prodCongr (Equiv.refl X)

@[simp] theorem scalarNoiseIndexEquiv_none (e : K ≃ K') (x : X) :
    scalarNoiseIndexEquiv e (none, x) = (none, x) := rfl

@[simp] theorem scalarNoiseIndexEquiv_some (e : K ≃ K') (k : K) (x : X) :
    scalarNoiseIndexEquiv e (some k, x) = (some (e k), x) := rfl

@[simp] theorem scalarNoiseIndexEquiv_symm (e : K ≃ K') :
    (scalarNoiseIndexEquiv (X := X) e).symm = scalarNoiseIndexEquiv e.symm := rfl

@[simp] theorem trimmedSpatialWidths_scalarNoiseIndexEquiv
    (e : K ≃ K') (B τ : ℝ) (N : X → ℕ) (i : Option K × X) :
    trimmedSpatialWidths B τ N (scalarNoiseIndexEquiv e i) =
      trimmedSpatialWidths B τ N i := by
  rcases i with ⟨k, x⟩
  cases k <;> rfl

variable [Fintype K] [Fintype K'] [Fintype X]

noncomputable def scalarNoiseSupportEquiv (e : K ≃ K') (B τ : ℝ) (N : X → ℕ) :
    rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1 ≃
      rectangularWeightIndices 0 (trimmedSpatialWidths (K := K') B τ N) 1 where
  toFun z := ⟨fun j => z.val ((scalarNoiseIndexEquiv e).symm j), by
    apply (mem_rectangularWeightIndices_zero_iff _ _).mpr
    intro j
    simpa only [scalarNoiseIndexEquiv_symm,
      trimmedSpatialWidths_scalarNoiseIndexEquiv] using
      (mem_rectangularWeightIndices_zero_iff _ _).mp z.property
        ((scalarNoiseIndexEquiv e).symm j)⟩
  invFun z := ⟨fun i => z.val (scalarNoiseIndexEquiv e i), by
    apply (mem_rectangularWeightIndices_zero_iff _ _).mpr
    intro i
    simpa only [trimmedSpatialWidths_scalarNoiseIndexEquiv] using
      (mem_rectangularWeightIndices_zero_iff _ _).mp z.property
        (scalarNoiseIndexEquiv e i)⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    exact congrArg z.val ((scalarNoiseIndexEquiv e).symm_apply_apply i)
  right_inv z := by
    apply Subtype.ext
    funext j
    exact congrArg z.val ((scalarNoiseIndexEquiv e).apply_symm_apply j)

@[simp] theorem scalarNoiseSupportEquiv_val (e : K ≃ K') (B τ : ℝ)
    (N : X → ℕ)
    (z : rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1) :
    (scalarNoiseSupportEquiv e B τ N z).val =
      fun j => z.val ((scalarNoiseIndexEquiv e).symm j) := rfl

@[simp] theorem scalarNoiseSupportEquiv_symm_val (e : K ≃ K') (B τ : ℝ)
    (N : X → ℕ)
    (z : rectangularWeightIndices 0 (trimmedSpatialWidths (K := K') B τ N) 1) :
    ((scalarNoiseSupportEquiv e B τ N).symm z).val =
      fun i => z.val (scalarNoiseIndexEquiv e i) := rfl

noncomputable def scalarJointPathEquiv (e : K ≃ K') (B τ : ℝ) (N : X → ℕ)
    (A : Type*) :
    A × rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1 ≃
      A × rectangularWeightIndices 0 (trimmedSpatialWidths (K := K') B τ N) 1 :=
  (Equiv.refl A).prodCongr (scalarNoiseSupportEquiv e B τ N)

@[simp] theorem scalarJointPathEquiv_fst (e : K ≃ K') (B τ : ℝ) (N : X → ℕ)
    (A : Type*)
    (z : A × rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1) :
    (scalarJointPathEquiv e B τ N A z).1 = z.1 := rfl

@[simp] theorem scalarJointPathEquiv_snd_val (e : K ≃ K') (B τ : ℝ) (N : X → ℕ)
    (A : Type*)
    (z : A × rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1) :
    (scalarJointPathEquiv e B τ N A z).2.val =
      fun j => z.2.val ((scalarNoiseIndexEquiv e).symm j) := rfl

namespace BooleanCubeKernel

omit [Fintype X] in

theorem jointIntegerPhysicalSite_scalarNoiseIndexEquiv (e : K ≃ K')
    (root : K → ℤ) (a : X → ℤ) (z : Option K × X → ℤ) :
    jointIntegerPhysicalSite (fun k' => root (e.symm k'))
        (a, fun j => z ((scalarNoiseIndexEquiv e).symm j)) =
      jointIntegerPhysicalSite root (a, z) := by
  funext x
  simp only [jointIntegerPhysicalSite, Pi.add_apply, integerPhysicalSite,
    scalarNoiseIndexEquiv_symm, scalarNoiseIndexEquiv_none, scalarNoiseIndexEquiv_some]
  congr 2
  exact e.symm.sum_comp (fun k => root k * z (some k, x))

theorem jointIntegerPhysicalSite_scalarNoiseSupportEquiv (e : K ≃ K')
    (B τ : ℝ) (N : X → ℕ) (root : K → ℤ) (a : X → ℤ)
    (z : rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1) :
    jointIntegerPhysicalSite (fun k' => root (e.symm k'))
        (a, (scalarNoiseSupportEquiv e B τ N z).val) =
      jointIntegerPhysicalSite root (a, z.val) :=
  jointIntegerPhysicalSite_scalarNoiseIndexEquiv e root a z.val

theorem jointIntegerPhysicalSite_scalarJointPathEquiv (e : K ≃ K')
    (B τ : ℝ) (N : X → ℕ) (A : Finset (X → ℤ)) (root : K → ℤ)
    (z : A × rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1) :
    jointIntegerPhysicalSite (fun k' => root (e.symm k'))
        ((scalarJointPathEquiv e B τ N A z).1.val,
          (scalarJointPathEquiv e B τ N A z).2.val) =
      jointIntegerPhysicalSite root (z.1.val, z.2.val) :=
  jointIntegerPhysicalSite_scalarNoiseIndexEquiv e root z.1.val z.2.val

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {K K' X : Type*} [Fintype K] [Fintype K'] [Fintype X]
    (e : K ≃ K') (B τ : ℝ) (N : X → ℕ)

local notation "W" => trimmedSpatialWidths (K := K) B τ N
local notation "W'" => trimmedSpatialWidths (K := K') B τ N

include e in
theorem selectedResidueSmoothMass_scalarCoordinateEquiv :
    (∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W' z) =
      ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z :=
  selectedResidueSmoothMass_one_reindex (scalarNoiseIndexEquiv e) W W'
    (trimmedSpatialWidths_scalarNoiseIndexEquiv e B τ N)

variable (hW : ∀ i : Option K × X, 0 < trimmedSpatialWidths B τ N i)
    (hW' : ∀ i : Option K' × X, 0 < trimmedSpatialWidths B τ N i)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := K) B τ N) z)
    (hZ' : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := K') B τ N) z)

include hW hW' hZ hZ'

theorem selectedResidueFiniteLaw_scalarCoordinateEquiv_weight
    (z : rectangularWeightIndices 0 W 1) :
    (selectedResidueFiniteLaw (fun _ : X => 1) {0} W' hW' hZ').weight
        (scalarNoiseSupportEquiv e B τ N z) =
      (selectedResidueFiniteLaw (fun _ : X => 1) {0} W hW hZ).weight z := by
  change selectedResidueSmoothWeight (fun _ : X => 1) {0} W'
      (scalarNoiseSupportEquiv e B τ N z).val /
      (∑' y, selectedResidueSmoothWeight (fun _ : X => 1) {0} W' y) =
    selectedResidueSmoothWeight (fun _ : X => 1) {0} W z.val /
      (∑' y, selectedResidueSmoothWeight (fun _ : X => 1) {0} W y)
  exact congrArg₂ (fun a b : ℝ => a / b)
    (selectedResidueSmoothWeight_one_reindex (scalarNoiseIndexEquiv e) W W'
      (trimmedSpatialWidths_scalarNoiseIndexEquiv e B τ N) z.val)
    (selectedResidueSmoothMass_scalarCoordinateEquiv e B τ N)

variable {Y : Type*} (A : Finset Y) (hA : A.Nonempty)

theorem selectedJointReference_scalarCoordinateEquiv_weight
    (z : A × rectangularWeightIndices 0 W 1) :
    (selectedJointReference A hA (fun _ : X => 1) {0} W' hW' hZ').weight
        (scalarJointPathEquiv e B τ N A z) =
      (selectedJointReference A hA (fun _ : X => 1) {0} W hW hZ).weight z := by
  change (FiniteProbabilityWeights.uniformFinset A hA).weight z.1 *
      (selectedResidueFiniteLaw (fun _ : X => 1) {0} W' hW' hZ').weight
        (scalarNoiseSupportEquiv e B τ N z.2) =
    (FiniteProbabilityWeights.uniformFinset A hA).weight z.1 *
      (selectedResidueFiniteLaw (fun _ : X => 1) {0} W hW hZ).weight z.2
  rw [selectedResidueFiniteLaw_scalarCoordinateEquiv_weight e B τ N hW hW' hZ hZ']

theorem selectedJointReference_scalarCoordinateEquiv_mean
    (f : A × rectangularWeightIndices 0 W' 1 → ℝ) :
    (selectedJointReference A hA (fun _ : X => 1) {0} W hW hZ).mean
        (fun z => f (scalarJointPathEquiv e B τ N A z)) =
      (selectedJointReference A hA (fun _ : X => 1) {0} W' hW' hZ').mean f := by
  unfold FiniteProbabilityWeights.mean
  apply Fintype.sum_equiv (scalarJointPathEquiv e B τ N A)
  intro z
  rw [selectedJointReference_scalarCoordinateEquiv_weight e B τ N hW hW' hZ hZ' A hA]

theorem selectedJointReference_scalarCoordinateEquiv_complexMean
    (f : A × rectangularWeightIndices 0 W' 1 → ℂ) :
    (selectedJointReference A hA (fun _ : X => 1) {0} W hW hZ).complexMean
        (fun z => f (scalarJointPathEquiv e B τ N A z)) =
      (selectedJointReference A hA (fun _ : X => 1) {0} W' hW' hZ').complexMean f := by
  unfold FiniteProbabilityWeights.complexMean
  apply Fintype.sum_equiv (scalarJointPathEquiv e B τ N A)
  intro z
  rw [selectedJointReference_scalarCoordinateEquiv_weight e B τ N hW hW' hZ hZ' A hA]

theorem selectedJointReference_scalarCoordinateEquiv_mass
    (retained : Finset (A × rectangularWeightIndices 0 W 1)) :
    (selectedJointReference A hA (fun _ : X => 1) {0} W' hW' hZ').mass
        (retained.image (scalarJointPathEquiv e B τ N A)) =
      (selectedJointReference A hA (fun _ : X => 1) {0} W hW hZ).mass retained := by
  classical
  unfold FiniteProbabilityWeights.mass
  rw [Finset.sum_image (scalarJointPathEquiv e B τ N A).injective.injOn]
  apply Finset.sum_congr rfl
  intro z _
  exact selectedJointReference_scalarCoordinateEquiv_weight e B τ N hW hW' hZ hZ' A hA z

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

def OrdinarySliceNativeDetection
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

private theorem niltestSliceSeminorm_coordinateEquiv
    {degree : ℕ} {X K K' Ω Ω' : Type}
    [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']
    [Fintype Ω] [Fintype Ω']
    (e : K ≃ K') (ep : Ω ≃ Ω') (sides : K → ℕ)
    (law : FiniteProbabilityWeights Ω) (law' : FiniteProbabilityWeights Ω')
    (hweight : ∀ z, law'.weight (ep z) = law.weight z)
    (physical : Ω → integerBox sides → X)
    {Tests : Ω → Type}
    {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)]
    [∀ z j, LieAlgebra ℚ (Ldetect z j)] {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
    (D : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) degree (dims z j))
    (V : ∀ z j, (D z j).Niltest (fun _ : K => 1))
    (slices : ∀ z, Tests z → Finset (integerBox sides))
    (origin : ∀ z, Tests z → K → ℤ) (step : ∀ z, Tests z → ℕ) :
    sampledSliceSeminorm law'
      (fun z t => physical (ep.symm z) ((integerBoxCoordinateEquiv e sides).symm t))
      (fun z (j : Tests (ep.symm z)) =>
        (slices (ep.symm z) j).map (integerBoxCoordinateEquiv e sides).toEmbedding)
      (fun z j t => star (((V (ep.symm z) j).coordinateEquiv e).eval
        (commonStrideIndex (integerPointCoordinateEquiv e (origin (ep.symm z) j))
          (step (ep.symm z) j) t.val))) =
    sampledSliceSeminorm law physical slices
      (fun z j t => star ((V z j).eval (commonStrideIndex (origin z j) (step z j) t.val))) := by
  have hcoord (z : Ω') (j : Tests (ep.symm z))
      (t : integerBox (coordinateReindexedSides e sides)) :
      ((V (ep.symm z) j).coordinateEquiv e).eval
        (commonStrideIndex (integerPointCoordinateEquiv e (origin (ep.symm z) j))
          (step (ep.symm z) j) t.val) =
      (V (ep.symm z) j).eval
        (commonStrideIndex (origin (ep.symm z) j) (step (ep.symm z) j)
          ((integerBoxCoordinateEquiv e sides).symm t).val) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_coordinateEquiv]
    congr 1
    funext k
    simp only [commonStrideIndex, integerPointCoordinateEquiv_apply,
      Equiv.symm_apply_apply, integerBoxCoordinateEquiv_symm_val,
      integerPointCoordinateEquiv_symm_apply]
  simp_rw [hcoord]
  exact sampledSliceSeminorm_coordinateEquiv ep (integerBoxCoordinateEquiv e sides)
    law law' hweight physical slices
    (fun z j t => star ((V z j).eval (commonStrideIndex (origin z j) (step z j) t.val)))

theorem OrdinarySliceNativeDetection.coordinateReturn
    {m degree : ℕ} {X K K' Ω Ω' : Type}
    [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] [Fintype Ω] [Fintype Ω']
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (e : K ≃ K') (ep : Ω ≃ Ω') (sides : K → ℕ)
    (law : FiniteProbabilityWeights Ω) (law' : FiniteProbabilityWeights Ω')
    (hweight : ∀ z, law'.weight (ep z) = law.weight z)
    (physical : Ω → integerBox sides → X → ℤ)
    (physical' : Ω' → integerBox (coordinateReindexedSides e sides) → X → ℤ)
    (hphysical : ∀ z t, physical' (ep z) (integerBoxCoordinateEquiv e sides t) = physical z t)
    (pSlice pTest pNative α : ℝ)
    (h : OrdinarySliceNativeDetection (degree := degree) J N hbox poly
      (coordinateReindexedSides e sides) law' physical' pSlice pTest pNative α) :
    OrdinarySliceNativeDetection (degree := degree) J N hbox poly
      sides law physical pSlice pTest pNative α := by
  have hphys : physical' = fun z t =>
      physical (ep.symm z) ((integerBoxCoordinateEquiv e sides).symm t) := by
    funext z t
    simpa only [Equiv.apply_symm_apply] using
      hphysical (ep.symm z) ((integerBoxCoordinateEquiv e sides).symm t)
  subst physical'
  intro Tests _ Ldetect _ _ dims _ _ _ _ D V slices origin step length
    hstep hshape hdense hcomplex hnorm
  let es := integerBoxCoordinateEquiv e sides
  let slices' := fun z (j : Tests (ep.symm z)) => (slices (ep.symm z) j).map es.toEmbedding
  have himage (z : Ω') (j : Tests (ep.symm z)) :
      (slices' z j).image Subtype.val =
        ((slices (ep.symm z) j).image Subtype.val).image (integerPointCoordinateEquiv e) := by
    simp only [slices', Finset.map_eq_image, Equiv.coe_toEmbedding, Finset.image_image]
    rfl
  have hshape' (z : Ω') (j : Tests (ep.symm z)) :
      (slices' z j).image Subtype.val =
        commonStrideBox (integerPointCoordinateEquiv e (origin (ep.symm z) j))
          (step (ep.symm z) j) (coordinateReindexedSides e (length (ep.symm z) j)) := by
    rw [himage, hshape, commonStrideBox_image_coordinateEquiv]
  have hdense' (z : Ω') (j : Tests (ep.symm z)) :
      IsDenseCommonStrideBox (coordinateReindexedSides e sides) pSlice
        ((slices' z j).image Subtype.val) := by
    rw [himage]
    exact (hdense (ep.symm z) j).coordinateEquiv e
  have hdet := h (fun z j => D (ep.symm z) j)
    (fun z j => (V (ep.symm z) j).coordinateEquiv e) slices'
    (fun z j => integerPointCoordinateEquiv e (origin (ep.symm z) j))
    (fun z j => step (ep.symm z) j)
    (fun z j => coordinateReindexedSides e (length (ep.symm z) j))
    (fun z j => hstep (ep.symm z) j) hshape' hdense'
    (fun z j => hcomplex (ep.symm z) j) (fun z j => hnorm (ep.symm z) j)
  have hseminorm := niltestSliceSeminorm_coordinateEquiv e ep sides law law' hweight
    physical D V slices origin step

  intro signal hsignal hsupp hlarge
  exact hdet signal hsignal hsupp (by rw [hseminorm]; exact hlarge)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

def ScalarReferenceNativeDetection
    {m degree : ℕ} {X K : Type} [Fintype X] [DecidableEq X]
    [Fintype K] [DecidableEq K]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (S : ℕ) (W τ : ℝ)
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hW : ∀ z : Option K × X, 0 < trimmedSpatialWidths W τ N z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := K) W τ N) z)
    (pSlice pTest pNative α : ℝ) : Prop :=
  OrdinarySliceNativeDetection (degree := degree) J N hbox poly (fun _ : K => S)
    (selectedJointReference _ hbase (fun _ : X => 1) {0}
      (trimmedSpatialWidths W τ N) hW hZ)
    (fun z t => jointIntegerPhysicalSite t.val (z.1.val, z.2.val))
    pSlice pTest pNative α

theorem ScalarReferenceNativeDetection.coordinateReturn
    {m degree : ℕ} {X K K' : Type}
    [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K']
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (e : K ≃ K') (S : ℕ) (W τ : ℝ)
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hW : ∀ z : Option K × X, 0 < trimmedSpatialWidths W τ N z)
    (hW' : ∀ z : Option K' × X, 0 < trimmedSpatialWidths W τ N z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := K) W τ N) z)
    (hZ' : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := K') W τ N) z)
    (pSlice pTest pNative α : ℝ)
    (h : ScalarReferenceNativeDetection (degree := degree) J N hbox poly S W τ
      hbase hW' hZ' pSlice pTest pNative α) :
    ScalarReferenceNativeDetection (degree := degree) J N hbox poly S W τ
      hbase hW hZ pSlice pTest pNative α := by
  exact OrdinarySliceNativeDetection.coordinateReturn J N hbox poly e
    (scalarJointPathEquiv e W τ N _) (fun _ : K => S)
    (selectedJointReference _ hbase _ _ _ hW hZ)
    (selectedJointReference _ hbase _ _ _ hW' hZ')
    (selectedJointReference_scalarCoordinateEquiv_weight e W τ N hW hW' hZ hZ' _ hbase)
    (fun z t => jointIntegerPhysicalSite t.val (z.1.val, z.2.val))
    (fun z t => jointIntegerPhysicalSite t.val (z.1.val, z.2.val))
    (fun z t => jointIntegerPhysicalSite_scalarJointPathEquiv e W τ N _ t.val z)
    pSlice pTest pNative α h

theorem ScalarReferenceNativeDetection.retag_of_isEmpty
    {m m' degree : ℕ} {X K : Type} [Fintype X] [DecidableEq X]
    [Fintype K] [DecidableEq K]
    (J : Fin m → Type) [∀ j, Fintype (J j)] [IsEmpty (Σ j, J j)]
    (J' : Fin m' → Type) [∀ j, Fintype (J' j)]
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (poly' : ∀ j, VectorPolynomial X ℝ (J' j → ℝ))
    (S : ℕ) (W τ : ℝ)
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hW : ∀ z : Option K × X, 0 < trimmedSpatialWidths W τ N z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := K) W τ N) z)
    (pSlice pTest pNative α : ℝ)
    (h : ScalarReferenceNativeDetection (degree := degree) J N hbox poly S W τ
      hbase hW hZ pSlice pTest pNative α) :
    ScalarReferenceNativeDetection (degree := degree) J' N hbox poly' S W τ
      hbase hW hZ pSlice pTest pNative α := by
  intro Tests _ Ldetect _ _ dims _ _ _ _ D V slices origin step length
    hstep hshape hdense hcomplex hnorm
  exact (h D V slices origin step length hstep hshape hdense hcomplex hnorm).retag_of_isEmpty
    J J' N hbox poly poly' _ _ _ _ degree pNative α

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedZeroLayerDetectorReturn
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (J j)]
    {n : Fin m → ℕ} [∀ j, IsEmpty (Fin (n j))]
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler
variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
  N poly hm τ ξ (fun _ : X => 1) {0} center)

omit [∀ j, IsEmpty (J j)]
  [∀ j, IsZLattice ℝ
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
include A in
theorem scalarWidths_pos_empty_layers :
    ∀ z : Option (LayerSamplerVariables G I n B) × X,
      0 < trimmedSpatialWidths ((Fintype.card G : ℝ) * S.value) τ N z := by
  simpa only [allocatedExternalCandidateWidths_empty_layers] using A.widths_pos

omit [∀ j, IsEmpty (J j)]
  [∀ j, IsZLattice ℝ
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
include A in
theorem scalarMass_pos_empty_layers :
    0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := LayerSamplerVariables G I n B)
        ((Fintype.card G : ℝ) * S.value) τ N) z := by
  simpa only [allocatedExternalCandidateWidths_empty_layers] using A.smooth_mass_pos

theorem nativeDetection_iff_scalarReference_empty_layers
    (hW : ∀ z : Option (LayerSamplerVariables G I n B) × X,
      0 < trimmedSpatialWidths ((Fintype.card G : ℝ) * S.value) τ N z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := LayerSamplerVariables G I n B)
        ((Fintype.card G : ℝ) * S.value) τ N) z)
    (degree : ℕ) (pSlice pTest pNative α : ℝ) :
    A.NativeDetection degree pSlice pTest pNative α ↔
    ScalarReferenceNativeDetection (degree := degree) J N A.integerBox_nonempty poly
      S.value ((Fintype.card G : ℝ) * S.value) τ A.bases_nonempty
      hW hZ pSlice pTest pNative α := by
  unfold NativeDetection ScalarReferenceNativeDetection OrdinarySliceNativeDetection
  simp only [law_empty_layers]
  unfold physical Path Site sides
  generalize_proofs hbox hbase hpos hmass
  revert hW hZ hpos hmass
  rw [allocatedExternalCandidateSides_empty_layers_fun,
    allocatedExternalCandidateWidths_empty_layers]
  intros
  rfl

omit [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (J j)] [∀ j, IsEmpty (Fin (n j))]
  [∀ j, IsZLattice ℝ
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
include A in
theorem scalarAxesWidths_pos_empty_layers :
    ∀ z : Option G × X,
      0 < trimmedSpatialWidths ((Fintype.card G : ℝ) * S.value) τ N z :=
  trimmedSpatialWidths_pos (by positivity) A.trim_pos N A.size_pos

omit [∀ j, IsEmpty (J j)]
  [∀ j, IsZLattice ℝ
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
include A in
theorem scalarAxesMass_pos_empty_layers :
    0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := G) ((Fintype.card G : ℝ) * S.value) τ N) z := by
  rw [selectedResidueSmoothMass_scalarCoordinateEquiv (emptyLayerVariablesEquiv B)
    ((Fintype.card G : ℝ) * S.value) τ N]
  exact A.scalarMass_pos_empty_layers

theorem nativeDetection_to_scalarAxes_empty_layers
    (degree : ℕ) (pSlice pTest pNative α : ℝ)
    (h : A.NativeDetection degree pSlice pTest pNative α) :
    ScalarReferenceNativeDetection (degree := degree) J N A.integerBox_nonempty poly
      S.value ((Fintype.card G : ℝ) * S.value) τ A.bases_nonempty
      A.scalarAxesWidths_pos_empty_layers A.scalarAxesMass_pos_empty_layers
      pSlice pTest pNative α := by
  have hlocal : ScalarReferenceNativeDetection (degree := degree) J N A.integerBox_nonempty poly
      S.value ((Fintype.card G : ℝ) * S.value) τ A.bases_nonempty
      A.scalarWidths_pos_empty_layers A.scalarMass_pos_empty_layers
      pSlice pTest pNative α := (A.nativeDetection_iff_scalarReference_empty_layers
    A.scalarWidths_pos_empty_layers A.scalarMass_pos_empty_layers
    degree pSlice pTest pNative α).mp h
  exact @ScalarReferenceNativeDetection.coordinateReturn m degree X G
    (LayerSamplerVariables G I n B) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance J inferInstance
    N A.integerBox_nonempty poly
    (emptyLayerVariablesEquiv (G := G) B).symm S.value ((Fintype.card G : ℝ) * S.value) τ
    A.bases_nonempty A.scalarAxesWidths_pos_empty_layers A.scalarWidths_pos_empty_layers
    A.scalarAxesMass_pos_empty_layers A.scalarMass_pos_empty_layers pSlice pTest pNative α (@hlocal)

theorem nativeDetection_from_scalarAxes_empty_layers
    (degree : ℕ) (pSlice pTest pNative α : ℝ)
    (h : ScalarReferenceNativeDetection (degree := degree) J N A.integerBox_nonempty poly
      S.value ((Fintype.card G : ℝ) * S.value) τ A.bases_nonempty
      A.scalarAxesWidths_pos_empty_layers A.scalarAxesMass_pos_empty_layers
      pSlice pTest pNative α) :
    A.NativeDetection degree pSlice pTest pNative α := by
  apply (A.nativeDetection_iff_scalarReference_empty_layers
    A.scalarWidths_pos_empty_layers A.scalarMass_pos_empty_layers
    degree pSlice pTest pNative α).mpr
  exact @ScalarReferenceNativeDetection.coordinateReturn m degree X
    (LayerSamplerVariables G I n B) G inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance J inferInstance
    N A.integerBox_nonempty poly
    (emptyLayerVariablesEquiv (G := G) B) S.value ((Fintype.card G : ℝ) * S.value) τ
    A.bases_nonempty A.scalarWidths_pos_empty_layers A.scalarAxesWidths_pos_empty_layers
    A.scalarMass_pos_empty_layers A.scalarAxesMass_pos_empty_layers pSlice pTest pNative α (@h)

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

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
    {τ ξ : ℝ} {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler
variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
  N poly hm τ ξ (fun _ : X => 1) {0} center)

omit [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
include A in
theorem scalarAxesMass_pos_zero_layers :
    0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := G) ((Fintype.card G : ℝ) * S.value) τ N) z := by
  let : ∀ j, IsEmpty (I j) := fun j => Fin.elim0 j
  let : ∀ j, IsEmpty (Fin (n j)) := fun j => Fin.elim0 j
  exact A.scalarAxesMass_pos_empty_layers

theorem nativeDetection_of_emptyTag_scalarReference
    {q : ℕ} (Jsource : Fin q → Type) [∀ j, Fintype (Jsource j)]
    [IsEmpty (Σ j, Jsource j)]
    (sourcePoly : ∀ j, VectorPolynomial X ℝ (Jsource j → ℝ))
    (degree : ℕ) (pSlice pTest pNative α : ℝ)
    (hsource : ScalarReferenceNativeDetection (degree := degree) Jsource N
      A.integerBox_nonempty sourcePoly S.value ((Fintype.card G : ℝ) * S.value) τ
      A.bases_nonempty A.scalarAxesWidths_pos_empty_layers A.scalarAxesMass_pos_zero_layers
      pSlice pTest pNative α) :
    A.NativeDetection degree pSlice pTest pNative α := by
  let : ∀ j, IsEmpty (I j) := fun j => Fin.elim0 j
  let : ∀ j, IsEmpty (J j) := fun j => Fin.elim0 j
  let : ∀ j, IsEmpty (Fin (n j)) := fun j => Fin.elim0 j
  have hscalar : ScalarReferenceNativeDetection (degree := degree) J N A.integerBox_nonempty poly
      S.value ((Fintype.card G : ℝ) * S.value) τ A.bases_nonempty
      A.scalarAxesWidths_pos_empty_layers A.scalarAxesMass_pos_empty_layers
      pSlice pTest pNative α :=
    @ScalarReferenceNativeDetection.retag_of_isEmpty q 0 degree X G
      inferInstance inferInstance inferInstance inferInstance
      Jsource inferInstance inferInstance J inferInstance N A.integerBox_nonempty
      sourcePoly poly S.value ((Fintype.card G : ℝ) * S.value) τ A.bases_nonempty
      A.scalarAxesWidths_pos_empty_layers A.scalarAxesMass_pos_zero_layers
      pSlice pTest pNative α (@hsource)
  apply (A.nativeDetection_iff_scalarReference_empty_layers
    A.scalarWidths_pos_empty_layers A.scalarMass_pos_empty_layers
    degree pSlice pTest pNative α).mpr
  exact @ScalarReferenceNativeDetection.coordinateReturn 0 degree X
    (LayerSamplerVariables G I n B) G inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance J inferInstance
    N A.integerBox_nonempty poly
    (emptyLayerVariablesEquiv (G := G) B) S.value ((Fintype.card G : ℝ) * S.value) τ
    A.bases_nonempty A.scalarWidths_pos_empty_layers A.scalarAxesWidths_pos_empty_layers
    A.scalarMass_pos_empty_layers A.scalarAxesMass_pos_empty_layers pSlice pTest pNative α (@hscalar)

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedProductivePathPullback
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {nX : ℕ} {N : Fin nX → ℕ}
    {widths : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ}
    {bases : Finset (Fin nX → ℤ)} {test : (Fin nX → ℝ) → ℝ} {gain : ℝ}
    {z : bases × rectangularWeightIndices 0 widths 1}

namespace AllocatedPathProductivity

variable (hproductive : AllocatedPathProductivity B U b S N widths bases test gain z)

include hproductive

theorem physical_injOn :
    Set.InjOn (fun q => jointIntegerPhysicalSite q (z.1.val, z.2.val))
      (↑(integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)))) := by
  intro u hu v hv huv
  exact congrArg Subtype.val (hproductive.1 (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)

theorem pullback_mem_Icc {f : (Fin nX → ℤ) → ℝ}
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ q ∈ integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)),
      f (jointIntegerPhysicalSite q (z.1.val, z.2.val)) ∈ Set.Icc (0 : ℝ) 1 := by
  intro q hq
  exact hf _ (hproductive.2.2 ⟨q, hq⟩)

theorem pullback_apFree {f : (Fin nX → ℤ) → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} k) :
    IntegerVectorAPFree
      {q | q ∈ integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) ∧
        f (jointIntegerPhysicalSite q (z.1.val, z.2.val)) ≠ 0} k := by
  apply (joint_sample_progression_free hfree hk (z.1.val, z.2.val)
    (↑(integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S))))
    hproductive.physical_injOn).mono
  intro q hq
  exact ⟨hq.1, hproductive.2.2 ⟨q, hq.1⟩, hq.2⟩

end AllocatedPathProductivity
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedProductiveRelativeScore
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

theorem relativePatchSourceTest_expect_physical
    {X Ω : Type*} [Fintype X] [Fintype Ω] {s d : ℕ}
    (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ) (A : PolynomialPatch X s d)
    (physical : Ω → X → ℤ) (hphysical : ∀ u, physical u ∈ integerBox N) :
    (𝔼 u, relativePatchSourceTest N f a A (fun x => (physical u x : ℝ))) =
      𝔼 u, (f (physical u) - a) * A.value (fun x => (physical u x : ℝ)) := by
  apply Finset.expect_congr rfl
  intro u _
  rw [relativePatchSourceTest_integer, relativeBoxInput_eq N f (hphysical u)]

variable {m nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {N : Fin nX → ℕ}
    {widths : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ}
    {bases : Finset (Fin nX → ℤ)}
    {f : (Fin nX → ℤ) → ℝ} {a gain : ℝ}
    {s d : ℕ} {A : PolynomialPatch (Fin nX) s d}
    {z : bases × rectangularWeightIndices 0 widths 1}

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

namespace AllocatedPathProductivity

theorem relativePatch_child_mem
    (hprod : AllocatedPathProductivity B U b S N widths bases
      (relativePatchSourceTest N f a A) gain z) :
    ∀ u ∈ integerBox sides,
      jointIntegerPhysicalSite u (z.1.val, z.2.val) ∈ integerBox N := by
  intro u hu
  exact hprod.2.2 ⟨u, hu⟩

theorem relativePatch_child_score
    (hprod : AllocatedPathProductivity B U b S N widths bases
      (relativePatchSourceTest N f a A) gain z) :
    gain / 2 ≤ 𝔼 u : integerBox sides,
      (f (jointIntegerPhysicalSite u.val (z.1.val, z.2.val)) - a) *
        A.value (fun x => (jointIntegerPhysicalSite u.val (z.1.val, z.2.val) x : ℝ)) := by
  have hscore : gain / 2 ≤ 𝔼 u : integerBox sides,
      relativePatchSourceTest N f a A
        (fun x => (jointIntegerPhysicalSite u.val (z.1.val, z.2.val) x : ℝ)) := hprod.2.1
  exact hscore.trans_eq (relativePatchSourceTest_expect_physical N f a A
    (fun u : integerBox sides => jointIntegerPhysicalSite u.val (z.1.val, z.2.val))
    (fun u => by simpa only [mem_integerBox] using hprod.2.2 u))

theorem relativePatch_child_unitInterval
    (hprod : AllocatedPathProductivity B U b S N widths bases
      (relativePatchSourceTest N f a A) gain z)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ u ∈ integerBox sides,
      f (jointIntegerPhysicalSite u (z.1.val, z.2.val)) ∈ Set.Icc (0 : ℝ) 1 := by
  intro u hu
  exact hf _ (hprod.2.2 ⟨u, hu⟩)

end AllocatedPathProductivity
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedScalarEmptyLayerSampler
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (J j)]
    {n : Fin m → ℕ} [∀ j, IsEmpty (Fin (n j))]
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    (τ ξ : ℝ) (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedExternalCandidateSampler_of_scalarReference_empty_layers
    (hN : ∀ x, 0 < N x) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0}
      (trimmedSpatialWidths (K := G) ((Fintype.card G : ℝ) * S.value) τ N) z) :
    AllocatedExternalCandidateSampler B U b S hb o hR hσ
      N poly hm τ ξ (fun _ : X => 1) {0} center := by
  apply allocatedExternalCandidateSampler_empty_layers B U b S hb o hR hσ poly hm
    center N τ ξ (fun _ : X => 1) {0} hN hτ hξ (fun _ => by norm_num) hbase
  rw [allocatedExternalCandidateWidths_empty_layers]
  rw [← selectedResidueSmoothMass_scalarCoordinateEquiv (emptyLayerVariablesEquiv B)
    ((Fintype.card G : ℝ) * S.value) τ N]
  exact hZ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedZeroLayerDetectionFromEmptySampler
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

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
    {τ ξ : ℝ} {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler
variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
  N poly hm τ ξ (fun _ : X => 1) {0} center)

theorem nativeDetection_of_emptyLayer_sampler
    {q : ℕ} {I' J' : Fin q → Type}
    [∀ j, Fintype (I' j)] [∀ j, Fintype (J' j)]
    [∀ j, IsEmpty (I' j)] [∀ j, IsEmpty (J' j)]
    {n' : Fin q → ℕ} [∀ j, IsEmpty (Fin (n' j))]
    {B' : LayerSamplerAxis I' n' → Type} [∀ a, Fintype (B' a)]
    {U' : ∀ j, Submodule ℝ (J' j → ℝ)}
    {b' : ∀ j, Basis (Fin (n' j)) ℝ (euclideanSubspace (U' j))ᗮ}
    {R' σ' : Fin q → ℝ} {S' : LayerSamplerScale (G := G) B' U' b' R' σ'}
    {hb' : ∀ j, span ℤ (Set.range (b' j)) = projectedIntegerLattice (euclideanSubspace (U' j))}
    {o' : ∀ j, OrthonormalBasis (I' j) ℝ (euclideanSubspace (U' j))}
    {hR' : ∀ j, 0 < R' j} {hσ' : ∀ j, 0 < σ' j}
    {poly' : ∀ j, VectorPolynomial X ℝ (J' j → ℝ)}
    {hm' : ∀ j e, coefficients (poly' j) e ∈ U' j}
    {ξ' : ℝ} {center' : CoefficientTorus (K := LayerSamplerVariables G I' n' B') U'}
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J' j)) (euclideanSubspace (U' j)))]
    (Asource : AllocatedExternalCandidateSampler B' U' b' S' hb' o' hR' hσ'
      N poly' hm' τ ξ' (fun _ : X => 1) {0} center')
    (hvalue : S'.value = S.value)
    (degree : ℕ) (pSlice pTest pNative α : ℝ)
    (hsource : Asource.NativeDetection degree pSlice pTest pNative α) :
    A.NativeDetection degree pSlice pTest pNative α := by
  have hscalarSource : ScalarReferenceNativeDetection (degree := degree) J' N
      Asource.integerBox_nonempty poly' S'.value ((Fintype.card G : ℝ) * S'.value) τ
      Asource.bases_nonempty Asource.scalarAxesWidths_pos_empty_layers
      Asource.scalarAxesMass_pos_empty_layers pSlice pTest pNative α :=
    @nativeDetection_to_scalarAxes_empty_layers q G X inferInstance inferInstance
      I' J' inferInstance inferInstance inferInstance inferInstance n' inferInstance
      B' inferInstance U' b' R' σ' S' hb' o' hR' hσ' N poly' hm' τ ξ' center'
      inferInstance Asource degree pSlice pTest pNative α (@hsource)
  have heq :
      ScalarReferenceNativeDetection (degree := degree) J' N
        Asource.integerBox_nonempty poly' S'.value ((Fintype.card G : ℝ) * S'.value) τ
        Asource.bases_nonempty Asource.scalarAxesWidths_pos_empty_layers
        Asource.scalarAxesMass_pos_empty_layers pSlice pTest pNative α =
      ScalarReferenceNativeDetection (degree := degree) J' N
        A.integerBox_nonempty poly' S.value ((Fintype.card G : ℝ) * S.value) τ
        A.bases_nonempty A.scalarAxesWidths_pos_empty_layers A.scalarAxesMass_pos_zero_layers
        pSlice pTest pNative α := by
    simp only [hvalue]
  let : IsEmpty (Σ j, J' j) := ⟨fun x => isEmptyElim x.2⟩
  exact @nativeDetection_of_emptyTag_scalarReference G X inferInstance inferInstance
    I J inferInstance inferInstance n B inferInstance U b R σ S hb o hR hσ N poly hm
    τ ξ center inferInstance A q J' inferInstance inferInstance poly'
    degree pSlice pTest pNative α (@Eq.mp _ _ heq (@hscalarSource))

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

