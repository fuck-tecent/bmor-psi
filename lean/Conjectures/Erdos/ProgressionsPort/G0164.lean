import Conjectures.Erdos.ProgressionsPort.G0161

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.ForecastNativeRawSpatialFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

 theorem forecastDensityPhysicalChartSource_mem_quarter
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (u : X → ℤ) (z : MixedCoveredJetSource I single Eout n N)
    (hz : chartSource u z ≠ 0) : z ∈ region := by
  have hc := forecastDensityPhysicalDeckSource_cutoff B U basis S density selected sample x
    active Y N volume base physicalN τ hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
    u (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())
    (fun j i => ((z.2 j () i).val : ℤ)) hz
  have hn : allocatedBufferedAmbientCutoff (R := R) U basis o r hr
      (mixedJetAmbientPoint U basis o z.1) ≠ 0 := by
    unfold allocatedBufferedAmbientCutoff
    rw [allocatedFullAmbientSiteCoordinates_point, hc]
    exact one_ne_zero
  have hsmall := allocatedBufferedAmbientCutoff_support U basis o r hr hR C hC hchart hbudget
    (mixedJetAmbientPoint U basis o z.1) hn
  intro j hj t ht
  cases t
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  exact hsmall ⟨j, (), i⟩

theorem forecastDensityPhysicalChartSource_haar_integral_unrestricted
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hdensity : Measurable density) (u : X → ℤ)
    (test : EuclideanJetLayers U single → ℂ) (htest : Measurable test) :
    let chart := mixedCoveredJetChart (O := single) U o basis hb bW N
    (∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y * test y
      ∂Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) =
      (coveredJetArrayScale (O := single) U : ℂ) *
        ∫ z, chartSource u z * test (chart z)
          ∂mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N := by
  intro chart
  rw [forecastDensityPhysicalChartSource_weighted_haar_integral B U basis S density selected
    sample x active Y N volume base physicalN τ o hb bW ν hdensity u test htest]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have he : chartSource u z = 0 := by
    by_contra hn
    exact hz (forecastDensityPhysicalChartSource_mem_quarter B U basis S density selected sample x
      active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
      C hC hchart hbudget u z hn)
  rw [he, zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

include o in
theorem forecastDensityPhysicalChartSource_integrable
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hdensity : Continuous density) (u : X → ℤ) :
    Integrable (chartSource u)
      (mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N) := by
  apply mixedCoveredJetRawReference_integrable_of_continuous_of_support U o basis N
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_isCompact (J j))
    (chartSource u)
    (forecastDensityPhysicalChartSource_continuous B U basis S density selected sample x
      active Y N volume base physicalN τ hdensity u)
  intro z hz
  exact forecastDensityPhysicalChartSource_mem_quarter B U basis S density selected sample x
    active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
    C hC hchart hbudget u z hz

theorem forecastDensityPhysicalChartSource_mul_test_integrable
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hdensity : Continuous density) (u : X → ℤ)
    (test : EuclideanJetLayers U single → ℂ) (htest : Measurable test)
    {testCap : ℝ} (hbound : ∀ y, ‖test y‖ ≤ testCap) :
    Integrable (fun z => chartSource u z * test (mixedCoveredJetChart U o basis hb bW N z))
      (mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N) := by
  have hsource := forecastDensityPhysicalChartSource_integrable B U basis S density selected sample x
    active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
    C hC hchart hbudget hdensity u
  have hm : Measurable (mixedCoveredJetChart (O := single) U o basis hb bW N) :=
    (coveredJetChart_continuous (O := single) U basis hb bW N).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := single) (B := Eout) (n := n) U o N)
  exact hsource.mul_bdd (htest.comp hm).aestronglyMeasurable
    (ae_of_all _ (fun z => hbound _))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}

theorem forecastNativeHaarMean_eq_rawSum
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hdensity : Continuous density) (κ : ℂ) :
    let chart := mixedCoveredJetChart (O := single) U o basis hb bW N
    κ * (𝔼 u ∈ integerBox physicalN,
      ∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y *
        nativeSingleSiteCoverObservable U W physicalN u N y
        ∂Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) =
      (κ * (coveredJetArrayScale (O := single) U : ℂ) /
        ((integerBox physicalN).card : ℂ)) *
      ∑ u ∈ integerBox physicalN,
        ∫ z, chartSource u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)
          ∂mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N := by
  intro chart
  have hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a := by
    intro a ha
    obtain ⟨i, hi⟩ := (allocatedShortIntegerAxisEquiv (I := I) U basis S.value).surjective ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hpoint (u : X → ℤ) :=
    forecastDensityPhysicalChartSource_haar_integral_unrestricted B U basis S density selected
      sample x active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive
      r hr hr3 hradius C hC hchart hbudget hb bW ν hdensity.measurable u
      (nativeSingleSiteCoverObservable U W physicalN u N)
      (nativeSingleSiteCoverObservable_continuous U W physicalN u N).measurable
  rw [Finset.expect_eq_sum_div_card]
  calc
    _ = κ * ((∑ u ∈ integerBox physicalN,
        (coveredJetArrayScale (O := single) U : ℂ) *
        ∫ z, chartSource u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)
          ∂mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N) /
        ((integerBox physicalN).card : ℂ)) := by
      congr 2
      apply Finset.sum_congr rfl
      intro u hu
      exact hpoint u
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem forecastNativeRawMean_normalization
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j)))]
    (hR : ∀ j, 0 < R j) (hN : ∀ x, 0 < physicalN x)
    (hV : 0 < volume) (hτ : 0 < τ) (rawSum jointMean : ℂ)
    (hraw : rawSum = ((∏ a : Σ j, I j, R a.1 : ℝ) : ℂ) *
      ((volume : ℂ) *
        ((∏ j, forecastJointGridScale U basis R S.value physicalN τ j : ℝ) : ℂ) *
        jointMean)) :
    ((forecastGeometricJacobian (X := X) (I := I) U basis R S.value volume τ : ℂ) *
      (coveredJetArrayScale (O := single) U : ℂ) /
      ((integerBox physicalN).card : ℂ)) * rawSum = jointMean := by
  rw [hraw]
  have hn := forecastJointScale_complex_normalization (I := I) U basis hR S.value
    physicalN hN hV hτ
  calc
    _ = ((forecastGeometricJacobian (X := X) (I := I) U basis R S.value volume τ : ℂ) *
      (coveredJetArrayScale (O := single) U : ℂ) *
      ((∏ a : Σ j, I j, R a.1 : ℝ) : ℂ) * (volume : ℂ) *
      ((∏ j, forecastJointGridScale U basis R S.value physicalN τ j : ℝ) : ℂ) /
      ((integerBox physicalN).card : ℂ)) * jointMean := by ring
    _ = jointMean := by rw [Complex.ofReal_prod, Complex.ofReal_prod, hn, one_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

include o in
theorem forecastDensityPhysicalChartSource_haar_normalized_split_integral
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hdensity : Continuous density) (u : X → ℤ)
    (test : EuclideanJetLayers U single → ℂ) (htest : Measurable test)
    {testCap : ℝ} (hbound : ∀ y, ‖test y‖ ≤ testCap) :
    let chart := mixedCoveredJetChart (O := single) U o basis hb bW N
    (∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y * test y
      ∂Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) =
      (coveredJetArrayScale (O := single) U : ℂ) *
        ((∏ a : Σ j, I j, R a.1 : ℝ) : ℂ) *
        ∫ v : (Σ j, I j) → ℝ,
          ∫ k : (AllocatedShortIntegerAxis U basis S.value → ℤ) ×
              (AllocatedActiveIntegerAxis U basis S.value → ℤ),
            ∫ deck : ForecastSingleDeckResidues Eout N,
              let z := forecastSingleMixedRawPoint I Eout n N
                (fun a => R a.1 * v a) (forecastIntegerAxisMerge U basis S.value k.1 k.2) deck
              chartSource u z * test (chart z)
              ∂mixedCoveredJetDeckReference single Eout N ∂Measure.count.prod Measure.count := by
  intro chart
  have hi := forecastDensityPhysicalChartSource_mul_test_integrable B U basis S density selected
    sample x active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3
    hradius C hC hchart hbudget hb bW hdensity u test htest hbound
  rw [forecastDensityPhysicalChartSource_haar_integral_unrestricted B U basis S density selected
    sample x active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3
    hradius C hC hchart hbudget hb bW ν hdensity.measurable u test htest]
  rw [forecastSingleMixedRaw_normalized_split_integral I Eout N U basis S.value R hR _ hi,
    mul_assoc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {pw cw : ℝ} {Lw : ℝ≥0}
variable (Wtest : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N
local notation "RawSource" => MixedCoveredJetSource I single Eout n N

noncomputable def forecastNativeRawSpatialFamily (u : X → ℤ) (z : RawSource) : ℂ :=
  chartSource u z * nativeSingleSiteCoverObservable U Wtest physicalN u N
    (mixedCoveredJetChart U o basis hb bW N z)

private theorem allShortSelection_exhaustive (T : ℕ) :
    ∀ a : LayerSamplerAxis I n, allocatedShortAxis U basis T a →
      ∃ i : AllocatedShortIntegerAxis U basis T,
      (⟨i.val.1, Sum.inr i.val.2⟩ : LayerSamplerAxis I n) = a := by
  let _ : ∀ j, Fintype (I j) := inferInstance
  rintro ⟨j, i | i⟩ ha
  · exact False.elim ha
  · exact ⟨⟨⟨j, i⟩, ha⟩, rfl⟩

theorem forecastNativeRawSpatialFamily_integrable
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hdensity : Continuous density) (u : X → ℤ) :
    Integrable (forecastNativeRawSpatialFamily B U basis S density sample x active Y N volume
      base physicalN τ o hb bW Wtest u) raw := by
  exact forecastDensityPhysicalChartSource_mul_test_integrable B U basis S density selected
    sample x active Y N volume base physicalN τ o hR hσ hs hσ1
    (allShortSelection_exhaustive (I := I) U basis S.value) hactive r hr hr3 hradius
    C hC hchart hbudget hb bW hdensity u
    (nativeSingleSiteCoverObservable U Wtest physicalN u N)
    (nativeSingleSiteCoverObservable_continuous U Wtest physicalN u N).measurable
    (norm_nativeSingleSiteCoverObservable_le U Wtest physicalN u N)

section OriginalDensity

variable [DecidableEq X] [∀ a, DecidableEq (B a)]
variable {Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {Wgeo Lgeo : ℝ} (hW : 0 ≤ Wgeo) (hL : 0 < Lgeo)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
local notation "original" => allocatedOriginalSampleForecastDensity (X := X)
  B U basis S s root D hp hW hL hB lower width sample

theorem forecastNativeRawSpatialFamily_original_zero_outside
    (hroot : (∑ j, |(root j : ℝ)|) ≤ Wgeo)
    (hN : ∀ i, 0 < physicalN i) (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (u : X → ℤ) (hu : u ∉ integerBox physicalN) (z : RawSource) :
    forecastNativeRawSpatialFamily B U basis S original sample x active Y N volume
      base physicalN τ o hb bW Wtest u z = 0 := by
  unfold forecastNativeRawSpatialFamily forecastDensityPhysicalChartSource
    forecastDensityPhysicalDeckSource
  rw [allocatedOriginalSampleForecastDensity_zero_outside_integerBox B U basis S
    s root D hp hW hL hB lower width hroot sample physicalN hN hτ hmargin base hbase u _ hu,
    Complex.ofReal_zero, zero_mul, zero_mul]

theorem forecastNativeRawSpatialFamily_original_integrable
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wgeo) (u : X → ℤ) :
    Integrable (forecastNativeRawSpatialFamily B U basis S original sample x active Y N volume
      base physicalN τ o hb bW Wtest u) raw := by
  let _ : DecidableEq X := inferInstance
  apply forecastNativeRawSpatialFamily_integrable B U basis S original sample x active Y N volume
    base physicalN τ o hb bW Wtest hR hσ hs hσ1
    (allocatedOriginalSampleForecastDensity_active_bound_three_of_supported
      B U basis hR hσ S s root D hp hW hL hB lower width hδ hw hl sample hs hwidth)
    r hr hr3 hradius C hC hchart hbudget
  exact allocatedOriginalSampleForecastDensity_continuous_of_supported
    B U basis hR hσ S s root D hp hW hL hB lower width hδ hw hl sample hs hroot

theorem forecastNativeRawSpatialFamily_original_normalized_integral
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hroot : (∑ j, |(root j : ℝ)|) ≤ Wgeo)
    (hN : ∀ i, 0 < physicalN i) (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN)) :
    let F := forecastNativeRawSpatialFamily B U basis S original sample x active Y N volume
      base physicalN τ o hb bW Wtest
    (∑ u ∈ integerBox physicalN, ∫ z, F u z ∂raw) =
      ((∏ a : Σ j, I j, R a.1 : ℝ) : ℂ) *
      ∫ deck : ForecastSingleDeckResidues Eout N,
        ∫ v : (Σ j, I j) → ℝ,
          ∑' ks : AllocatedShortIntegerAxis U basis S.value → ℤ,
          ∑' k : (X ⊕ AllocatedActiveIntegerAxis U basis S.value) → ℤ,
            F (fun i => k (Sum.inl i))
              (forecastSingleMixedRawPoint I Eout n N (fun a => R a.1 * v a)
                (forecastIntegerAxisMerge U basis S.value ks (fun a => k (Sum.inr a))) deck)
          ∂MeasureTheory.volume ∂mixedCoveredJetDeckReference single Eout N := by
  dsimp only
  apply forecastRawSpatialBox_normalized_integral I Eout N U basis S.value X R hR
  · intro u _
    apply forecastNativeRawSpatialFamily_original_integrable B U basis S sample x active Y N volume
      base physicalN τ o hb bW Wtest s root D hp hW hL hB lower width hR hσ hs hσ1
      r hr hr3 hradius C hC hchart hbudget hδ hw hl hwidth
    intro j
    have hj : |(root j : ℝ)| ≤ ∑ j, |(root j : ℝ)| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (root i : ℝ)) (Finset.mem_univ j)
    linarith
  · intro u hu z
    exact forecastNativeRawSpatialFamily_original_zero_outside B U basis S sample x active Y N volume
      base physicalN τ o hb bW Wtest s root D hp hW hL hB lower width hroot hN hτ hmargin
      hbase u hu z

end OriginalDensity

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedCenteredForecastSpatialBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

variable {G J X : Type*}

theorem preparedCenteredForecast_spatialBlock_eq
    (e : Fin 2 × X ↪ G) (W L τ ξ : ℝ) (N : X → ℕ)
    (noise : Option (G ⊕ J) × X → ℤ) (t : Bool) :
    fixedSpatialKernelBlock (spatialTwoBlockEquiv e) W L
      (fun k => (noise (Option.map Sum.inl k.1, k.2) : ℝ) / trimmedSpatialWidths W τ N k) t =
      (L / (1 + W)) • (fun i j => spatialMatrixNormalizedEntries e
        (narrowTrimmedSpatialWidths W τ ξ N) noise ((if t then 1 else 0), j, i) : Matrix X X ℝ) := by
  cases t <;> rfl

theorem preparedCenteredForecast_spatialBlock_abs_det [Fintype X] [DecidableEq X]
    (e : Fin 2 × X ↪ G) (W L τ ξ : ℝ) (N : X → ℕ)
    (noise : Option (G ⊕ J) × X → ℤ) (t : Bool) (hscale : 0 ≤ L / (1 + W)) :
    |(fixedSpatialKernelBlock (spatialTwoBlockEquiv e) W L
      (fun k => (noise (Option.map Sum.inl k.1, k.2) : ℝ) / trimmedSpatialWidths W τ N k) t).det| =
      (L / (1 + W)) ^ Fintype.card X * |Matrix.det (fun i j => spatialMatrixNormalizedEntries e
        (narrowTrimmedSpatialWidths W τ ξ N) noise ((if t then 1 else 0), j, i))| := by
  let A : Matrix X X ℝ := fun i j => spatialMatrixNormalizedEntries e
    (narrowTrimmedSpatialWidths W τ ξ N) noise ((if t then 1 else 0), j, i)
  have heq : fixedSpatialKernelBlock (spatialTwoBlockEquiv e) W L
      (fun k => (noise (Option.map Sum.inl k.1, k.2) : ℝ) / trimmedSpatialWidths W τ N k) t =
      (L / (1 + W)) • A := preparedCenteredForecast_spatialBlock_eq e W L τ ξ N noise t
  calc
    _ = |((L / (1 + W)) • A).det| := congrArg (fun M : Matrix X X ℝ => |M.det|) heq
    _ = (L / (1 + W)) ^ Fintype.card X * |A.det| := by
      rw [Matrix.det_smul, abs_mul, abs_of_nonneg (pow_nonneg hscale _)]

theorem preparedCenteredForecast_spatialBlock_entry_le_one
    [Fintype G] [Fintype J] [Fintype X]
    (e : Fin 2 × X ↪ G) {W L τ ξ : ℝ} (N : X → ℕ)
    (noise : Option (G ⊕ J) × X → ℤ)
    (hnoise : noise ∈ rectangularWeightIndices 0 (narrowTrimmedSpatialWidths W τ ξ N) 1)
    (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ) (hN : ∀ x, 0 < N x)
    (hscale : L / (1 + W) ∈ Set.Icc (0 : ℝ) 1) (t : Bool) (i j : X) :
    |fixedSpatialKernelBlock (spatialTwoBlockEquiv e) W L
      (fun k => (noise (Option.map Sum.inl k.1, k.2) : ℝ) / trimmedSpatialWidths W τ N k) t i j| ≤ 1 := by
  rw [preparedCenteredForecast_spatialBlock_eq e W L τ ξ N noise t]
  change |L / (1 + W) * spatialMatrixNormalizedEntries e
    (narrowTrimmedSpatialWidths W τ ξ N) noise ((if t then 1 else 0), j, i)| ≤ 1
  let slot := spatialMatrixBlockSlot (P := J) e ((if t then 1 else 0), j, i)
  have hwidth : 0 < narrowTrimmedSpatialWidths W τ ξ N slot :=
    narrowTrimmedSpatialWidths_pos hW hτ hξ N hN slot
  have hbound := rectangularWeightIndices_zero_bound
    (narrowTrimmedSpatialWidths W τ ξ N) hnoise slot
  have hentry : |spatialMatrixNormalizedEntries e
      (narrowTrimmedSpatialWidths W τ ξ N) noise ((if t then 1 else 0), j, i)| ≤ 1 := by
    change |(noise slot : ℝ) / narrowTrimmedSpatialWidths W τ ξ N slot| ≤ 1
    rw [abs_div, abs_of_pos hwidth]
    exact (div_le_one hwidth).mpr hbound
  rw [abs_mul, abs_of_nonneg hscale.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hscale.2).trans hentry

theorem preparedCenteredForecast_scaled_det_reciprocal
    {scale κ p K D : ℝ} (n : ℕ) (hscale : 0 < scale) (hκ : 0 < κ)
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ D)
    (hscaleinv : scale⁻¹ ≤ Real.exp p) (hκinv : κ⁻¹ ≤ Real.exp K) :
    0 < scale ^ n * κ ∧ (scale ^ n * κ)⁻¹ ≤ Real.exp (D * p + K) := by
  refine ⟨mul_pos (pow_pos hscale _) hκ, ?_⟩
  rw [mul_inv_rev, ← inv_pow]
  calc
    _ ≤ Real.exp K * (Real.exp p) ^ n :=
      mul_le_mul hκinv (pow_le_pow_left₀ (inv_nonneg.mpr hscale.le) hscaleinv _)
        (pow_nonneg (inv_nonneg.mpr hscale.le) _) (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) * p + K) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hn hp])

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedRelativeInitializerScalarInputs
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

theorem preparationCoordinateCap_mono {m s D t T : ℕ}
    (hms : m ≤ s) (htT : t ≤ T) :
    preparationCoordinateCap m D t ≤ preparationCoordinateCap s D T := by
  have hpow : (t + 1) ^ m ≤ (T + 1) ^ s :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right htT 1) m).trans
      (Nat.pow_le_pow_right (by omega) hms)
  have hprod := Nat.mul_le_mul_left D hpow
  unfold preparationCoordinateCap
  omega

variable {m s D nX : ℕ}

theorem preparedRelativeInitializer_padded_coordinate_card_le
    (prep : RankPreparationFamily (Fin nX) (Fin D) m) (hms : m ≤ s)
    (hcoord : ∀ j, Fintype.card (prep j).Coord ≤
      preparationCoordinateCap m D (m * D)) :
    ∀ j, Fintype.card (prep.pad (max m s) j).Coord ≤
      preparationCoordinateCap s D (s * D) := by
  apply prep.pad_coordinate_card_le
  intro j
  exact (hcoord j).trans
    (preparationCoordinateCap_mono hms (Nat.mul_le_mul_right D hms))

noncomputable abbrev preparedRelativeInitializerVariableCount
    (prep : RankPreparationFamily (Fin nX) (Fin D) m) (s M : ℕ) : ℕ :=
  Fintype.card (LayerSamplerVariables
    (EnlargedPreparedCommonKernel (max m s)
      (modularInitialBlockCount (max m s) (nX + max m s * M)))
    (PreparedSamplerContinuous (prep.pad (max m s)))
    (preparedSamplerTransverse (prep.pad (max m s)))
    (EnlargedPreparedCommonSamplerBlock (prep.pad (max m s))
      (modularInitialBlockCount (max m s) (nX + max m s * M))))

theorem preparedRelativeInitializerVariableCount_le
    (prep : RankPreparationFamily (Fin nX) (Fin D) m) (hms : m ≤ s)
    {M : ℕ} (hcoord : ∀ j, Fintype.card (prep j).Coord ≤ M) :
    preparedRelativeInitializerVariableCount prep s M ≤
      enlargedPreparedCommonSamplerDimension s M
        (modularInitialBlockCount s (nX + s * M)) := by
  have hdim := (enlargedPreparedCommonSampler_dimensions
    (prep.pad (max m s))
    (modularInitialBlockCount (max m s) (nX + max m s * M))
    (prep.pad_coordinate_card_le hcoord)).1
  calc
    preparedRelativeInitializerVariableCount prep s M ≤
        enlargedPreparedCommonSamplerDimension (max m s) M
          (modularInitialBlockCount (max m s) (nX + max m s * M)) := hdim
    _ = _ := by rw [max_eq_right hms]

theorem preparedRelativeInitializerVariableCount_le_dimension
    (prep : RankPreparationFamily (Fin nX) (Fin D) m) (hms : m ≤ s)
    (hcoord : ∀ j, Fintype.card (prep j).Coord ≤
      preparationCoordinateCap m D (m * D)) :
    let M := preparationCoordinateCap s D (s * D)
    preparedRelativeInitializerVariableCount prep s M ≤
      enlargedPreparedCommonSamplerDimension s M
        (modularInitialBlockCount s (nX + s * M)) := by
  apply preparedRelativeInitializerVariableCount_le prep hms
  intro j
  exact (hcoord j).trans
    (preparationCoordinateCap_mono hms (Nat.mul_le_mul_right D hms))

end Erdos3

end

section

namespace Erdos3
open VectorPolynomial

private theorem early_input_components {p t c z r B : ℝ} (s : ℕ)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hc : 0 ≤ c) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hB : r + 2 * z + ((s : ℝ) + 2) * c + 6 * t + p + s + 60 ≤ B) :
    z ≤ B ∧ r ≤ B ∧ p + 16 + ((s : ℝ) + 1) * c + z ≤ B ∧
      c + 1 ≤ B ∧ 6 * t + 35 ≤ B := by
  have hsc : 0 ≤ (s : ℝ) * c := mul_nonneg (Nat.cast_nonneg s) hc
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  constructor
  · nlinarith only [hp, ht, hc, hz, hr, hs, hsc, hB]
  constructor
  · nlinarith only [hp, ht, hc, hz, hr, hs, hsc, hB]
  constructor
  · nlinarith only [hp, ht, hc, hz, hr, hs, hsc, hB]
  constructor
  · nlinarith only [hp, ht, hc, hz, hr, hs, hsc, hB]
  · nlinarith only [hp, ht, hc, hz, hr, hs, hsc, hB]

theorem exists_preparedRelative_structural_input_power (s : ℕ) :
    ∃ relativePower : ℕ, 2 ≤ relativePower ∧ ∀ {p : ℝ}, 2 ≤ p →
    ∀ D nX : ℕ, (D : ℝ) ≤ p → (nX : ℝ) ≤ p →
      let M := preparationCoordinateCap s D (s * D)
      let Jalloc := modularInitialBlockCount s (nX + s * M)
      let dim := enlargedPreparedCommonSamplerDimension s M Jalloc
      let pRelative := (p + 2) ^ relativePower
      p ≤ pRelative ∧ (s : ℝ) + 3 ≤ pRelative ∧
        (M : ℝ) ≤ pRelative ∧ (Jalloc : ℝ) ≤ pRelative ∧
        (dim : ℝ) ≤ pRelative ∧ allocatedUniformChartLog (M : ℝ) + 1 ≤ pRelative := by
  obtain ⟨C, _, hstruct⟩ := exists_prepared_early_structural_power_budget s s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + 2) ^ C + X + Polynomial.C (s + 3) + 2
  obtain ⟨relativePower, hpower, hbound⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨relativePower, hpower, ?_⟩
  intro p hp D nX hD hnX M Jalloc dim pRelative
  have hp0 : 0 ≤ p := by linarith
  have hb : (p + 2) ^ C + p + ((s : ℝ) + 3) + 2 ≤ pRelative := by
    simpa [P, X, Polynomial.eval₂_pow, Nat.cast_add] using hbound p hp0
  have hs := hstruct p hp s D nX le_rfl hD hnX
  simp only [max_self] at hs
  change (M : ℝ) + Jalloc + dim + allocatedUniformChartLog (M : ℝ) ≤ (p + 2) ^ C at hs
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ Jalloc := Nat.cast_nonneg _
  have hdim : (0 : ℝ) ≤ dim := Nat.cast_nonneg _
  have hchart : 0 ≤ allocatedUniformChartLog (M : ℝ) := by
    unfold allocatedUniformChartLog
    positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hC0 : 0 ≤ (p + 2) ^ C := by positivity
  clear_value pRelative M Jalloc dim
  exact ⟨by linarith only [hb, hC0, hs0], by linarith only [hb, hC0, hp0],
    by linarith only [hb, hs, hJ, hdim, hchart, hp0, hs0],
    by linarith only [hb, hs, hM, hdim, hchart, hp0, hs0],
    by linarith only [hb, hs, hM, hJ, hchart, hp0, hs0],
    by linarith only [hb, hs, hM, hJ, hdim, hp0, hs0]⟩

theorem exists_preparedRelative_candidate_input_powers
    (s relativePower childExponent normalizationPower regularityPower : ℕ) :
    ∃ basePower precisionPower : ℕ, 2 ≤ basePower ∧ 2 ≤ precisionPower ∧
    ∀ {p vars : ℝ}, 0 ≤ p → 0 ≤ vars → vars ≤ (p + 2) ^ relativePower →
      let pRelative := (p + 2) ^ relativePower
      let childCost := (pRelative + 4) ^ childExponent
      let normBudget := (childCost + vars + 4) ^ normalizationPower
      let Bstruct := (p + 2) ^ basePower
      normBudget ≤ Bstruct ∧ (normBudget + 2) ^ regularityPower ≤ Bstruct ∧
        p + 16 + ((s : ℝ) + 1) * childCost + normBudget ≤ Bstruct ∧
        childCost + 1 ≤ Bstruct ∧ 6 * pRelative + 35 ≤ Bstruct ∧
        3 * pRelative + 130 ≤ (p + 2) ^ precisionPower := by
  let X : Polynomial ℕ := Polynomial.X
  let t := (X + 2) ^ relativePower
  let c := (t + 4) ^ childExponent
  let z := (c + t + 4) ^ normalizationPower
  let r := (z + 2) ^ regularityPower
  let P := r + 2 * z + (Polynomial.C s + 2) * c + 6 * t + X + Polynomial.C s + 60
  obtain ⟨basePower, hbase, hbound⟩ := exists_natPolynomial_fixed_power_budget P
  obtain ⟨precisionPower, hprecision, herror⟩ :=
    exists_natPolynomial_fixed_power_budget (3 * t + 130)
  refine ⟨basePower, precisionPower, hbase, hprecision, ?_⟩
  intro p vars hp hv hvt pRelative childCost normBudget Bstruct
  let zBound := (childCost + pRelative + 4) ^ normalizationPower
  let rBound := (zBound + 2) ^ regularityPower
  have ht0 : 0 ≤ pRelative := by dsimp only [pRelative]; positivity
  have hc0 : 0 ≤ childCost := by dsimp only [childCost]; positivity
  have hz0 : 0 ≤ zBound := by dsimp only [zBound]; positivity
  have hr0 : 0 ≤ rBound := by dsimp only [rBound]; positivity
  have hn0 : 0 ≤ normBudget := by dsimp only [normBudget]; positivity
  have hn : normBudget ≤ zBound :=
    pow_le_pow_left₀ (by positivity : 0 ≤ childCost + vars + 4)
      (by linarith only [hvt] : childCost + vars + 4 ≤ childCost + pRelative + 4) _
  have hreg : (normBudget + 2) ^ regularityPower ≤ rBound :=
    pow_le_pow_left₀ (by positivity) (add_le_add hn (le_refl (2 : ℝ))) _
  have hb : rBound + 2 * zBound + ((s : ℝ) + 2) * childCost + 6 * pRelative + p + s + 60 ≤ Bstruct := by
    simpa only [P, r, z, c, t, X, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat,
      Nat.coe_castRingHom, rBound, zBound, childCost, pRelative, Bstruct] using hbound p hp
  have herr : 3 * pRelative + 130 ≤ (p + 2) ^ precisionPower := by
    simpa only [t, X, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_ofNat, pRelative] using herror p hp
  obtain ⟨hz, hr, hm, hc, ht⟩ := early_input_components s hp ht0 hc0 hz0 hr0 hb
  exact ⟨hn.trans hz, hreg.trans hr,
    (add_le_add (le_refl _) hn).trans hm, hc, ht, herr⟩

end Erdos3

end

section

namespace Erdos3
open VectorPolynomial

structure PreparedRelativeInitializerScalarInputs
    {X : Type*} {s D E q : ℕ} (oldPatch : PolynomialPatch X s (D + E))
    (coordinates : Fin q → ℕ) (variableCount : ℕ)
    (p pRelative precisionBudget chartLog a Λ : ℝ) (n₀ d₀ : ℕ) : Prop where
  hpInit : 2 ≤ pRelative
  hDlog : (D : ℝ) ≤ Real.exp pRelative
  hqlog : (q : ℝ) ≤ Real.exp pRelative
  hLlog : (oldPatch.kernel.lip : ℝ) ≤ Real.exp pRelative
  hNlog : ∀ j, (coordinates j : ℝ) ≤ Real.exp pRelative
  hClog : ∀ _j : Fin q, Real.exp chartLog ≤ Real.exp pRelative
  hgainlog : Real.exp (-pRelative) ≤ Real.exp (-p)
  hδearly : Real.exp (-precisionBudget) ≤ Real.exp (-(3 * pRelative + 130))
  hpchild : pRelative + 2 ≤ pRelative + 2
  ha : Real.exp (-pRelative) ≤ a
  habsolute : RelativePatchAbsoluteRule s n₀ pRelative a Λ d₀
  hDim : (variableCount : ℝ) ≤ pRelative + 2
  hOldComplexity : relativePatchComplexity oldPatch ≤ pRelative + 2
  hgain1 : Real.exp (-p) ≤ 1
  hδ : 0 ≤ Real.exp (-precisionBudget)

theorem preparedRelativeInitializer_scalarInputs_of_bounds
    {X : Type*} {s D E q M variableCount n₀ d₀ : ℕ}
    (oldPatch : PolynomialPatch X s (D + E)) (coordinates : Fin q → ℕ)
    {p pRelative precisionBudget chartLog a Λ : ℝ}
    (hp : 2 ≤ p) (hpp : p ≤ pRelative)
    (hq : (q : ℝ) ≤ pRelative) (hM : (M : ℝ) ≤ pRelative)
    (hcoordinates : ∀ j, coordinates j ≤ M)
    (hvariableCount : (variableCount : ℝ) ≤ pRelative)
    (hchart : chartLog + 1 ≤ pRelative)
    (hprecision : 3 * pRelative + 130 ≤ precisionBudget)
    (hcomplexity : relativePatchComplexity oldPatch ≤ p)
    (ha : Real.exp (-p) ≤ a)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀) :
    PreparedRelativeInitializerScalarInputs oldPatch coordinates variableCount
      p pRelative precisionBudget chartLog a Λ n₀ d₀ := by
  have hRexp : pRelative ≤ Real.exp pRelative :=
    (by linarith : pRelative ≤ pRelative + 1).trans (Real.add_one_le_exp pRelative)
  have hD : (D : ℝ) ≤ p := by
    have hrank := (relativePatchComplexity_rank_le oldPatch).trans hcomplexity
    simp only [Nat.cast_add] at hrank
    linarith only [hrank, Nat.cast_nonneg (α := ℝ) E]
  have hkernel := relativePatchComplexity_kernel_bound oldPatch hcomplexity
  have hgain : Real.exp (-pRelative) ≤ Real.exp (-p) :=
    Real.exp_le_exp.mpr (neg_le_neg hpp)
  refine ⟨hp.trans hpp, (hD.trans hpp).trans hRexp, hq.trans hRexp,
    ?_, ?_, ?_, hgain, Real.exp_le_exp.mpr (neg_le_neg hprecision), le_rfl,
    hgain.trans ha, habsolute.mono hpp, ?_, ?_, ?_, (Real.exp_pos _).le⟩
  · exact (by linarith only [hkernel] : (oldPatch.kernel.lip : ℝ) ≤ Real.exp p).trans
      (Real.exp_le_exp.mpr hpp)
  · intro j
    exact ((Nat.cast_le.mpr (hcoordinates j)).trans hM).trans hRexp
  · intro _
    exact Real.exp_le_exp.mpr (by linarith only [hchart])
  · linarith only [hvariableCount]
  · exact hcomplexity.trans (by linarith only [hpp])
  · exact Real.exp_le_one_iff.mpr (by linarith only [hp])

theorem preparedRelativeInitializer_scalarInputs
    {nX s D E m n₀ d₀ : ℕ}
    (oldPatch : PolynomialPatch (Fin nX) s (D + E))
    (prep : RankPreparationFamily (Fin nX) (Fin D) m)
    {p pRelative precisionBudget a Λ : ℝ}
    (hp : 2 ≤ p) (hms : m ≤ s)
    (hcoord : ∀ j, Fintype.card (prep j).Coord ≤
      preparationCoordinateCap m D (m * D))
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
    let M := preparationCoordinateCap s D (s * D)
    PreparedRelativeInitializerScalarInputs oldPatch
      (fun j => Fintype.card (prep.pad (max m s) j).Coord)
      (preparedRelativeInitializerVariableCount prep s M)
      p pRelative precisionBudget (allocatedUniformChartLog (M : ℝ)) a Λ n₀ d₀ := by
  obtain ⟨hpp, hs, hM, _hJalloc, hdim, hchart⟩ := hstructure
  refine preparedRelativeInitializer_scalarInputs_of_bounds oldPatch _ hp hpp
    ?_ hM (preparedRelativeInitializer_padded_coordinate_card_le prep hms hcoord)
    ?_ hchart hprecision hcomplexity ha habsolute
  · rw [max_eq_right hms]
    linarith only [hs]
  · exact (Nat.cast_le.mpr
      (preparedRelativeInitializerVariableCount_le_dimension prep hms hcoord)).trans hdim

end Erdos3

end

end OAI
end

