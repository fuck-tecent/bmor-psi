import Conjectures.Erdos.ProgressionsPort.G0142

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCutoffMaskedIdeal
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
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

noncomputable def allocatedProductMaskedIdealSiteFactor {K : Type*}
    (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) (k : K) (s : Finset α)
    (w : MixedCoveredJetSource I (fun _ => Unit) E n d) : ℂ :=
  maskedSiteFactor
    (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
      fun j i => ((v.2 j () i).val : ZMod period))) label
    (fun k s v => allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f k s) (chart v)) k s w

omit [Fintype α] [DecidableEq α] [NeZero period] in
theorem allocatedProductMaskedIdealSiteFactor_norm {K : Type*}
    (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (hf : ∀ k s v, ‖f k s v‖ ≤ 1)
    (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) (k : K) (s : Finset α)
    (w : MixedCoveredJetSource I (fun _ => Unit) E n d) :
    ‖allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label k s w‖ ≤ 1 := by
  apply maskedSiteFactor_bound
  intro k s v
  exact allocatedBufferedSiteChartFactor_norm_le B U b S o hb bW d r hr (f k s) (hf k s) _

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hperiod hM hm hR hC hchart hbudget in
theorem exists_allocated_product_masked_ideal_approximation
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card α) p
    let A := Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, 2 * (sourceRadius : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset α) * maskCap * A) ∧
        (∀ label i s w,
          ‖allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label i s w‖ ≤ 1) ∧
        ∀ z : MixedCoveredJetSource I rowTypes E n d, z ∈ region →
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (chart z) -
            ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
              allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i *
                ∏ s, allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label i s
                  (mixedCoveredRowsSiteValue rowSets d z s)‖ ≤
            ‖inverseNormalizer‖ * maskCap * ε := by
  intro sourceRadius cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, _hmeas, _hbound, herr⟩ :=
    exists_allocated_buffered_row_ideal_approximation B U b S o hb bW d r hr rowSets hR C hC hchart hbudget
      δ hδ hδ1 hε hp hbox hεp hδp
  refine ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, ?_, ?_, ?_⟩
  · exact allocatedProductMaskedIdealCoefficient_bound B U b S rowSets x y₀ q d period hperiod hM hm a ha
  · exact allocatedProductMaskedIdealSiteFactor_norm B U b S d period r hr hb o bW f hf
  · intro z hz
    apply allocatedProductPrefactor_masked_error B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR a (fun k s v => allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f k s) (chart v)) δ ε z hz
    simpa only [mixedCoveredRowsSiteValue_chart] using herr z hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hperiod hM hm hR hC hchart hbudget in
theorem exists_allocated_product_masked_ideal_approximation_cutoff
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card α) p
    let A := Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, 2 * (sourceRadius : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset α) * maskCap * A) ∧
        (∀ label i s w,
          ‖allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label i s w‖ ≤ 1) ∧
        ∀ z : MixedCoveredJetSource I rowTypes E n d, z ∈ region →
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (chart z) -
            ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
              allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i *
                ∏ s, allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label i s
                  (mixedCoveredRowsSiteValue rowSets d z s)‖ ≤
            ‖inverseNormalizer‖ * maskCap * (‖cutoff (chart z)‖ * ε) := by
  intro sourceRadius cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, _hmeas, _hbound, herr⟩ :=
    exists_allocated_buffered_row_ideal_approximation_cutoff B U b S o hb bW d r hr rowSets hR C hC hchart hbudget
      δ hδ hδ1 hε hp hbox hεp hδp
  refine ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, ?_, ?_, ?_⟩
  · exact allocatedProductMaskedIdealCoefficient_bound B U b S rowSets x y₀ q d period hperiod hM hm a ha
  · exact allocatedProductMaskedIdealSiteFactor_norm B U b S d period r hr hb o bW f hf
  · intro z hz
    apply allocatedProductPrefactor_masked_error B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR a (fun k s v => allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f k s) (chart v)) δ (‖cutoff (chart z)‖ * ε) z hz
    simpa only [mixedCoveredRowsSiteValue_chart] using herr z hz

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedTranslatedCutoffSampling
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

def PhysicalAmbientRowsKernelSampling.{uX, uJ, uF} (m dim K : ℕ) (O : Fin m → Type)
    [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset (Fin dim)) : Prop :=
    ∀ {X : Type uX} [Fintype X] [DecidableEq X]
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)] {F : Type uF} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → JetAmbientIndex O J → ℤ) (_hfreq : ∀ a i, |(frequency a i : ℝ)| ≤ C)
    (c : F → ℂ) {A : ℝ} (_hA : 0 ≤ A) (_hAP : A ≤ Real.exp P) (_hsum : (∑ a, ‖c a‖) ≤ A)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d] (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (V : Option (Fin dim) × X → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (g : (JetAmbientIndex O J → UnitAddCircle) → ℝ)
    (_hg : Integrable (fun y => g (coveredJetAmbientTorus U 1 y))
      (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))))
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ y, ‖(g y : ℂ) - ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • y i)‖ ≤ η),
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z,
      |selectedResidueDensityMass stride cells V
          (fun z => g (coveredJetAmbientTorus U d
            (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)))) -
        (∫ y, g (coveredJetAmbientTorus U 1 y)
          ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))| ≤ 2 * η + ε

theorem exists_physical_standard_kernel_sampling (m dim : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ PhysicalAmbientRowsKernelSampling m dim K
      (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) (fun _ => Subtype.val) := by
  obtain ⟨K, hK, htest⟩ := exists_physical_jet_integral_comparison m dim
  refine ⟨K, hK, ?_⟩
  intro X _ _ J _ F _ P hP hn hdim U _ _ _ μ _ _ ν _ _ C hC hCP frequency hfreq c A hA hAP hsum
    p hp hm d _ stride hs R S₀ ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells V hV hwidth
    g hg η hη happrox
  have hfreq' (a : F) (j : Fin m) (e : Fin dim →₀ ℕ) (he : e.degree ≤ j.val + 1) (i : J j) :
      |(standardJetFrequency 1 (frequency a) j e i : ℝ)| ≤ C := by
    simpa only [Nat.cast_one, mul_one] using standardJetFrequency_bound 1 (frequency a) (hfreq a) j e he i
  have happrox' (y : CoefficientTorus (K := Fin dim) U) :
      ‖(g (coveredJetAmbientTorus U 1 (standardPhysicalJetMap U y)) : ℂ) -
        coefficientTorusFourierSum U (fun a => standardJetFrequency 1 (frequency a)) c y‖ ≤ η := by
    change ‖(g (coveredJetAmbientTorus U 1 (standardPhysicalJetMap U y)) : ℂ) -
      ∑ a, c a * coefficientTorusCharacter U (standardJetFrequency 1 (frequency a)) y‖ ≤ η
    simpa only [standardJetFrequency_character] using
      happrox (coveredJetAmbientTorus U 1 (standardPhysicalJetMap U y))
  obtain ⟨hZ, hclose⟩ := htest hP hn hdim U μ ν hC hCP
    (fun a => standardJetFrequency 1 (frequency a)) hfreq' c hA hAP hsum p hp hm
    1 Nat.zero_lt_one (by simpa only [Nat.cast_one] using Real.one_le_exp hP) stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells V hV hwidth
    (fun y => g (coveredJetAmbientTorus U 1 y)) hg hη happrox'
  refine ⟨hZ, ?_⟩
  simpa only [physicalCubeRowSample_standard, coveredJetAmbientTorus_sample] using hclose

theorem exists_physical_ambient_rows_kernel_sampling (m dim : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ inst : ∀ j : Fin m,
      Fintype {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)},
      @PhysicalAmbientRowsKernelSampling m dim K
        (fun j => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)})
        inst (fun _ => Subtype.val) := by
  obtain ⟨K, hK, htest⟩ := exists_physical_standard_kernel_sampling m dim
  refine ⟨K, hK, ?_⟩
  intro inst
  exact boundedBooleanJetRows_family_transport (fun j : Fin m => j.val + 1)
    (fun O _ rows => PhysicalAmbientRowsKernelSampling m dim K O rows) (@htest) inst

theorem physicalAmbientRowsKernelSampling_of_fourier.{uX, uJ}
    {m dim K : ℕ} {O : Fin m → Type} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim K O rows)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
    {F : Type} [Fintype F]
    {P : ℝ} (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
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
    (H : X → ℝ) (hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (hcells : cells.Nonempty)
    (V : Option (Fin dim) × X → ℝ) (hV : ∀ z, 0 < V z) (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (g : (JetAmbientIndex O J → UnitAddCircle) → ℝ)
    (hg : Integrable (fun y => g (coveredJetAmbientTorus U 1 y))
      (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))))
    {η L A M : ℝ} (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hfreqP : Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P)
    (hcoeffP : Real.exp (2 * L * (2 * L + 2) ^ 4) * A ≤ Real.exp P)
    (frequency : F → JetAmbientIndex O J → ℤ) (c : F → ℂ)
    (hfreq : ∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * L + 2) ^ 4))
    (hsum : (∑ a, ‖c a‖) ≤ Real.exp (2 * L * (2 * L + 2) ^ 4) * A)
    (happrox : ∀ y, ‖(g y : ℂ) - ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • y i)‖ ≤ η)
    (hmass : (∫ y, g (coveredJetAmbientTorus U 1 y)
      ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ M) :
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z,
      selectedResidueDensityMass stride cells V
        (fun z => g (coveredJetAmbientTorus U d
          (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)))) ≤ M + 2 * η + ε := by
  obtain ⟨hZ, hclose⟩ := hSampling (X := X) (J := J) (F := F) (P := P) hP hn hdim U μ ν (Real.exp_nonneg _) hfreqP frequency hfreq c
    (mul_nonneg (Real.exp_nonneg _) hA) hcoeffP hsum
    p hp hm d stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells V hV hwidth
    g hg hη happrox
  refine ⟨hZ, ?_⟩
  have he := sub_le_iff_le_add.mp ((le_abs_self _).trans hclose)
  have hadd : (2 * η + ε) + M = M + 2 * η + ε :=
    (add_comm _ _).trans (add_assoc _ _ _).symm
  exact he.trans ((add_le_add (le_refl (2 * η + ε)) hmass).trans_eq hadd)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem physicalAmbientRowsKernelSampling_difference.{uX, uJ}
    {m dim K : ℕ} {O : Fin m → Type} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim K O rows)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
    {P : ℝ} (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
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
    (H : X → ℝ) (hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (hcells : cells.Nonempty)
    (V : Option (Fin dim) × X → ℝ) (hV : ∀ z, 0 < V z) (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    {Kf Kg Cf Cg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ y, ‖f y‖ ≤ Cf) (hgb : ∀ y, ‖g y‖ ≤ Cg)
    {δ L E : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hambient : (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L)
    (hlip : ((Kf + Kg : ℝ≥0) : ℝ) ≤ Real.exp L) (hδL : δ⁻¹ ≤ Real.exp L)
    (hfreqP : Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P)
    (hcoeffP : Real.exp (2 * L * (2 * L + 2) ^ 4) * (Cf + Cg : ℝ≥0) ≤ Real.exp P)
    (hmass : (∫ y, ‖f (coveredJetAmbientTorus U 1 y) - g (coveredJetAmbientTorus U 1 y)‖
      ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ E) :
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z,
      selectedResidueDensityMass stride cells V
        (fun z => ‖f (coveredJetAmbientTorus U d
          (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z))) -
          g (coveredJetAmbientTorus U d
          (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)))‖) ≤ E + 2 * δ + ε := by
  let error := fun y => ‖f y - g y‖
  have hl : LipschitzWith (Kf + Kg) error := by
    simpa only [one_mul, Function.comp_def, Pi.sub_apply] using
      lipschitzWith_one_norm.comp (hf.sub hg)
  have hb (y) : error y ≤ (Cf + Cg : ℝ≥0) :=
    (norm_sub_le _ _).trans (add_le_add (hfb y) (hgb y))
  have hlc : LipschitzWith (Kf + Kg) (fun y => (error y : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Complex.isometry_ofReal.dist_eq]
    exact hl.dist_le_mul y z
  obtain ⟨F, inst, frequency, coeff, _, hfreq, hsum, happrox⟩ :=
    exists_ambient_torus_fourier_approximation (fun y => (error y : ℂ)) (Kf + Kg) (Cf + Cg) hlc
      (fun y => by simpa only [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ error y from norm_nonneg _)] using hb y)
      hδ hL hambient hlip hδL
  let _ := inst
  have hi : Integrable (fun y => error (coveredJetAmbientTorus U 1 y))
      (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) := by
    apply Integrable.of_bound (C := (Cf + Cg : ℝ≥0))
    · exact (hl.continuous.comp (coveredJetAmbientTorus_continuous U 1)).measurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hb _)
  exact physicalAmbientRowsKernelSampling_of_fourier rows hSampling hP hn hdim U μ ν p hp hm d stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells V hV hwidth error hi
    hδ.le (NNReal.coe_nonneg _) hfreqP hcoeffP frequency coeff hfreq hsum happrox hmass

end Erdos3.BooleanCubeKernel

end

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
include hR₀ hC hbudgetRows in
theorem allocatedNormalizedCutoff_pointBudget :
    ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R₀ j)) ≤ 1 / 4 := by
  intro j
  have hc : 0 ≤ C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R₀ j)) :=
    mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR₀ j).le))
  have hsite : (1 : ℝ) ≤ Fintype.card (Finset (Fin dim)) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Finset (Fin dim)) from Fintype.card_pos)
  have hfirst := mul_le_mul_of_nonneg_right hsite hc
  have hrow : (1 : ℝ) ≤ (rowSets j).card + 1 := by
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsecond := mul_le_mul_of_nonneg_right hrow (mul_nonneg (Nat.cast_nonneg (Fintype.card (Finset (Fin dim)))) hc)
  simp only [one_mul] at hfirst hsecond
  exact hfirst.trans (hsecond.trans (hbudgetRows j))

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
variable (κ : ℝ≥0) (hκ : ∀ j, (R₀ j)⁻¹ ≤ κ)

local notation "kernelLip" => (ampN * (Fintype.card (Finset (Fin dim)) *
  (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
    (κ * ∑ j, D j * Fintype.card (J j))) * ∑ j, (Finset.card (rowSets j) : ℝ≥0))))
local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets r *
  (2 * ((2 : ℝ) ^ dim * (2 * (r : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

include hR₀ hσ1 hC hchart hbudgetRows hb bW hD hκ in
theorem allocatedNormalizedCutoff_sampled {K : ℕ}
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim K rowTypes rows)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P : ℝ} (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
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
    (H : X → ℝ) (hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (hcells : cells.Nonempty)
    (V : Option (Fin dim) × X → ℝ) (hV : ∀ z, 0 < V z) (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (hamb : (Fintype.card (JetAmbientIndex rowTypes J) : ℝ) ≤ L)
    (hηL : η⁻¹ ≤ Real.exp L) (hLip : (kernelLip : ℝ) ≤ Real.exp L)
    (hfreqP : Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P)
    (hcoeffP : Real.exp (2 * L * (2 * L + 2) ^ 4) * amp ≤ Real.exp P) :
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z,
      selectedResidueDensityMass stride cells V
        (fun z => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
          (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z))‖) ≤
        massCap + 2 * η + ε := by
  have hpoint := allocatedNormalizedCutoff_pointBudget r hR₀ C hC rowSets hbudgetRows
  have hfour := exists_allocated_normalized_cutoff_fourier U b o r hr hR₀ C hC hchart hpoint rowSets B S D hD κ hκ
    hη hL hamb hLip hηL
  obtain ⟨F, inst, frequency, c, _hcard, hfreq, hsum, happrox⟩ := hfour
  let _ : Fintype F := inst
  let g := allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S
  have hmass := allocatedNormalizedProductTorusCutoff_mass U b o r hr hR₀ C hC hchart rowSets B S hb bW
    1 hbudgetRows ν hσ1
  have hmass' : (∫ y, g (coveredJetAmbientTorus U 1 y)
      ∂Measure.pi (fun j => Measure.pi (fun _ : rowTypes j => ν j))) ≤ massCap := by
    simpa only [g, Fintype.card_fin] using hmass.2
  obtain ⟨hZ, hbound⟩ := physicalAmbientRowsKernelSampling_of_fourier (X := X) (J := J) (F := F) rows hSampling hP hn hdim U μ ν
    p hp hm d stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells V hV hwidth
    g hmass.1 hη.le (norm_nonneg _) hfreqP hcoeffP frequency c hfreq hsum happrox hmass'
  refine ⟨hZ, ?_⟩
  have hfunction : (fun z => g (coveredJetAmbientTorus U d
      (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)))) =
      fun z => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
        (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z))‖ :=
    funext (fun z => allocatedNormalizedProductTorusCutoff_pullback U b o r hr hR₀ C hC hchart hpoint
      rowSets B S hb bW d (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)))
  rw [← hfunction]
  exact hbound

end Erdos3.BooleanCubeKernel

end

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
variable (κ : ℝ≥0) (hκ : ∀ j, (R₀ j)⁻¹ ≤ κ)

local notation "kernelLip" => (ampN * (Fintype.card (Finset (Fin dim)) *
  (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
    (κ * ∑ j, D j * Fintype.card (J j))) * ∑ j, (Finset.card (rowSets j) : ℝ≥0))))
local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets r *
  (2 * ((2 : ℝ) ^ dim * (2 * (r : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

include hR₀ hσ1 hC hchart hbudgetRows hb bW hD hκ in
theorem allocatedNormalizedCutoff_sampled_translate {K : ℕ}
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim K rowTypes rows)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P : ℝ} (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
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
    (H : X → ℝ) (hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (hcells : cells.Nonempty)
    (V : Option (Fin dim) × X → ℝ) (hV : ∀ z, 0 < V z) (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (hamb : (Fintype.card (JetAmbientIndex rowTypes J) : ℝ) ≤ L)
    (hηL : η⁻¹ ≤ Real.exp L) (hLip : (kernelLip : ℝ) ≤ Real.exp L)
    (hfreqP : Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P)
    (hcoeffP : Real.exp (2 * L * (2 * L + 2) ^ 4) * amp ≤ Real.exp P)
    (base : X → ℤ) :
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z,
      selectedResidueDensityMass stride cells V
        (fun z => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
          (physicalCubeRowSample U d rows p hm (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤
        massCap + 2 * η + ε := by
  have hp' (j : Fin m) : DegreeLE (1 : X → ℕ) (j.val + 1)
      (translate (fun t => (base t : ℝ)) (p j)) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ _ (hp j)
  have hrank' (j : Fin m) : HasLayerSamplingRank (j.val + 1) H R
      (U j) (translate (fun t => (base t : ℝ)) (p j)) :=
    (hasLayerSamplingRank_translate_iff _ _ _ _ _ _ (hp j)).mpr (hrank j)
  obtain ⟨hZ, hbound⟩ := allocatedNormalizedCutoff_sampled (X := X) (J := J) B U b o S r hr hR₀ hσ1 C hC hchart
    rowSets hbudgetRows hb bW D hD κ hκ hSampling hP hn hdim μ ν
    (fun j => translate (fun t => (base t : ℝ)) (p j)) hp'
    (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hm j))
    d stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank' hR cells hcells V hV hwidth
    hη hL hamb hηL hLip hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  have hfunction :
      (fun z => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
        (physicalCubeRowSample U d rows (fun j => translate (fun t => (base t : ℝ)) (p j))
          (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hm j))
          (standardPhysicalCubeOutput z))‖) =
      fun z => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
        (physicalCubeRowSample U d rows p hm (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖ :=
    funext (fun z => congrArg
      (fun y => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y‖)
      (physicalCubeRowSample_translate U d rows p hm base (standardPhysicalCubeOutput z)))
  rw [hfunction] at hbound
  exact hbound

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedCommonUniformSampling
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX uT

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
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

variable {T : Type uT} (period : T → ℕ) [∀ t, NeZero (period t)] (M₀ : ℕ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a} → ℕ) [∀ a, NeZero (M a)]
variable {p₀ p₁ w v E : ℝ}
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "δ" => allocatedSitePrimitiveTolerance m p₁ w v E
local notation "Λ" => allocatedSiteSpectrumLog m p₁ w v E
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

theorem exists_allocated_uniform_period_sampling
    (hp₀ : 0 ≤ p₀) (hcutoff : (M₀ : ℝ) ≤ Real.exp p₀)
    (hSourceLog : canonicalScalarSourceLog m p₀ ≤ p₁)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn : ∀ j, (n j : ℝ) ≤ p₁)
    (hperiod : ∀ t, period t ≤ M₀ ^ (m + 1))
    (hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (hM : ∀ a, M a = allocatedGridTorusFactor B (Fin dim) (ig a.val) *
      allocatedGridNaturalScale B U b S a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩)) :
    ∃ witnesses : (t : T) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses t r).expansion) ∧
      ∀ t r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (period t) (witnesses t r) δ := by
  have hp₁ := (canonicalScalarSourceLog_bounds m hp₀).1.trans hSourceLog
  have hPp := (canonicalScalarSourceEnvelope_le_exp m hp₀ hcutoff).trans
    (Real.exp_le_exp.mpr hSourceLog)
  obtain ⟨hP, hcP, hsources⟩ := canonicalScalarSourceEnvelope_bounds m M₀
  have hδ := allocatedSitePrimitiveTolerance_pos m p₁ w v E
  have hΛ := (allocatedSiteSpectrumLog_bounds m hp₁ hw hv hE).2.2.2.1
  have hspec := allocatedSiteSpectrum_primitive_budget B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hp₁ hw hv hE hP hPp hvars hI hn
  have hsizeFamily (t : T) : (Fintype.card (Fin dim) + 1) * period t ≤ S.value :=
    (Nat.mul_le_mul_left _ (hperiod t)).trans hsize
  have hsourceFamily (t : T) :
      scalarCubePrimitiveEnvelope (Fin dim) scalarSourceTransitionBound 1 0 (period t) ≤ P :=
    (scalarCubePrimitiveEnvelope_mono (Fin dim) scalarSourceTransitionBound
      (le_refl (1 : ℝ≥0)) (le_refl (0 : ℝ≥0)) (hperiod t)).trans (hsources dim hdimSmall)
  have hex (t : T) := exists_allocated_residue_site_sampling.{uG,uI,uB,uJ,uQ,uX}
    B U b hR hσ S (period t) (Nat.pos_of_ne_zero (NeZero.ne (period t))) (hsizeFamily t)
    P δ Λ M hP hδ hΛ hgamma scalarSourceTransitionBound scalarSourceTransitionBound_spec.2
    hcP (hsourceFamily t) hM hB
    (fun a => (hspec (ig a.val)).1)
    (fun a => (hspec (ig a.val)).2.1)
    (fun a => (hspec (ig a.val)).2.2)
  choose witnesses hBounds hWitnesses using hex
  exact ⟨witnesses, hBounds, hWitnesses⟩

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
variable {p c P e E w v : ℝ}

local notation "cutoff" => allocatedRefinedPeriodCutoff m P
local notation "cutoffLog" => allocatedRefinedPeriodLog m P + 1
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p c cutoffLog e E
local notation "sourceParameter" => allocatedCommonSourceLog m p c cutoffLog e E
local notation "scalarEnvelope" => canonicalScalarSourceEnvelope m cutoff
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter w v E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter w v E
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

theorem exists_common_scale_uniform_period_sampling
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (q : AllocatedRefinedPeriodCandidate m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r, allocatedActiveSiteBounds B U b S rowSets scalarEnvelope pointTolerance Λ
        sitePeriods (witnesses q r).expansion) ∧
      ∀ q r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) δ := by
  have hcutoffLog : 0 ≤ cutoffLog := by
    unfold allocatedRefinedPeriodLog
    positivity
  have hcutoff := (allocatedRefinedPeriodCutoff_bounds m hP).2
  obtain ⟨_, _, hpSource, _, _, _, hSourceLog, _, _⟩ :=
    allocatedCommonSourceLog_bounds m hp hc hcutoffLog he hE
  have hsize := allocatedCommonScale_period_window (G := G) B U b hR hσ
    hdimSmall hp hc hcutoffLog he hE hcutoff
  have hblocks := allocatedUniformBlocks_spectrum_bound B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hBlocks
  have hgamma (a : activeAxes) : principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤
        LayerSamplerScale.value S :=
    principalProfileSize_le_natScale (hR _).le (hR1 _) _
      (LayerSamplerScale.value S) (LayerSamplerScale.positive S)
  exact exists_allocated_uniform_period_sampling B U b hR hσ S
    (fun q : AllocatedRefinedPeriodCandidate m P => (q.val : ℕ)) cutoff sitePeriods
    hcutoffLog hcutoff hSourceLog hw hv hE hdimSmall
    (hvars.trans hpSource) (fun j => (hI j).trans hpSource) (fun j => (hn j).trans hpSource)
    (fun q => q.property) hsize hgamma (fun _ => rfl) (fun a => hblocks (ig a.val))

theorem exists_common_scale_refined_period_sampling
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (q : AllocatedRefinedPeriodCandidate m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r, allocatedActiveSiteBounds B U b S rowSets scalarEnvelope pointTolerance Λ
        sitePeriods (witnesses q r).expansion) ∧
      ∀ {X : Type uX} [Fintype X] {M modulus : ℕ}
        (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
        (hX : (Fintype.card X : ℝ) ≤ P) (hmodulusPos : 0 < modulus)
        (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
        (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P),
      let index := allocatedRefinedPeriodCandidate m hP hM hmodulus hX hmodulusPos stride hs hstride
      let _ : NeZero (residueRefinedPeriod modulus stride) :=
        ⟨(residueRefinedPeriod_pos hmodulusPos stride hs).ne'⟩
      ∀ r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride),
        AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
          B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses index r) δ := by
  obtain ⟨witnesses, hBounds, hSampling⟩ :=
    exists_common_scale_uniform_period_sampling.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ hp hc hP he hE hw hv hdimSmall hvars hI hn hR1 hBlocks
  refine ⟨witnesses, hBounds, ?_⟩
  intro X _ M modulus hM hmodulus hX hmodulusPos stride hs hstride index _ r
  exact hSampling index r

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedMaskedChartProduct
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ)

local notation "single" => (fun _ : Fin m => Unit)
local notation "quarter" => (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d quarter

noncomputable def mixedCoveredSiteResidue (w : MixedCoveredJetSource I single E n d) :
    (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period) :=
  (fun j i => ((w.1 j).2 i () : ZMod period), fun j i => ((w.2 j () i).val : ZMod period))

noncomputable def allocatedMaskedSiteChartFactor
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) : EuclideanJetLayers U single → ℂ :=
  restrictedComplexChartDensity chart region 1 (fun w =>
    if mixedCoveredSiteResidue d period w = label then
      allocatedBufferedMixedSiteFactor B U b S r hr f (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())
    else 0)

theorem allocatedMaskedSiteChartFactor_apply
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    (w : MixedCoveredJetSource I single E n d) (hw : w ∈ region) :
    allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f (chart w) =
      if mixedCoveredSiteResidue d period w = label then
        allocatedBufferedSiteChartFactor B U b S o hb bW d r hr f (chart w) else 0 := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  simp only [allocatedMaskedSiteChartFactor, allocatedBufferedSiteChartFactor,
    restrictedComplexChartDensity_apply _ _ _ _ hinj hw, Complex.ofReal_one, one_mul]

theorem allocatedMaskedSiteChartFactor_norm
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (hf : ∀ v, ‖f v‖ ≤ 1)
    (y : EuclideanJetLayers U single) :
    ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f y‖ ≤ 1 := by
  apply restrictedComplexChartDensity_norm_le chart region
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) _ zero_le_one
  intro w
  split_ifs
  · exact allocatedBufferedMixedSiteFactor_norm_le B U b S r hr f hf _
  · simp only [norm_zero, zero_le_one]

theorem allocatedMaskedSiteChartFactor_zero_of_cutoff_zero
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (y : EuclideanJetLayers U single)
    (hy : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) y = 0) :
    allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f y = 0 := by
  by_cases hmem : y ∈ chart '' region
  · obtain ⟨w, hw, rfl⟩ := hmem
    rw [allocatedMaskedSiteChartFactor_apply B U b S o hb bW d r hr period label f w hw]
    split_ifs
    · exact allocatedBufferedSiteChartFactor_zero_of_cutoff_zero B U b S o hb bW d r hr f _ hy
    · rfl
  · unfold allocatedMaskedSiteChartFactor
    exact restrictedComplexChartDensity_zero _ _ _ _ hmem

omit [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] in
theorem mixedCoveredSiteResidue_measurable [NeZero period] :
    Measurable (mixedCoveredSiteResidue (I := I) (E := E) (n := n) d period) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun z : ℤ => (z : ZMod period))).comp (by fun_prop)
  · apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun z : ZMod d => (z.val : ZMod period))).comp (by fun_prop)

theorem allocatedMaskedSiteChartFactor_measurable [NeZero period]
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ v, ‖f v‖ ≤ 1) :
    Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f) := by
  apply mixedCoveredJet_restrictedComplexDensity_measurable U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
  have hset : MeasurableSet {w : MixedCoveredJetSource I single E n d | mixedCoveredSiteResidue d period w = label} :=
    (mixedCoveredSiteResidue_measurable (I := I) (E := E) (n := n) d period) (measurableSet_singleton label)
  have hbuf : Measurable (fun w : MixedCoveredJetSource I single E n d =>
      allocatedBufferedMixedSiteFactor B U b S r hr f (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())) := by
    let : ∀ j, BorelSpace ((I j → ℝ) × (Fin (n j) → ℤ)) := fun _ => inferInstance
    let : BorelSpace (∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) := Pi.borelSpace
    apply (allocatedBufferedMixedSiteFactor_continuous B U b S r hr f hf hf1).measurable.comp
    change Measurable (fun w : MixedCoveredJetSource I single E n d =>
      fun j => ((fun i => (w.1 j).1 i ()), (fun i => (w.1 j).2 i ())))
    fun_prop
  exact hbuf.ite hset measurable_const

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

omit [Fintype α] [DecidableEq α] in
theorem allocatedProductMaskedIdealSiteFactor_zero
    {K : Type*} (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)))
    (k : K) (s : Finset α) (w : MixedCoveredJetSource I (fun _ => Unit) E n d)
    (hw : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) (chart w) = 0) :
    allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label k s w = 0 := by
  unfold allocatedProductMaskedIdealSiteFactor maskedSiteFactor
  dsimp only
  rw [allocatedBufferedSiteChartFactor_zero_of_cutoff_zero B U b S o hb bW d r hr (f k s) _ hw]
  split_ifs <;> rfl

theorem allocatedMaskedChartProduct_zero_of_cutoff_zero
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)))
    (y : EuclideanJetLayers U rowTypes) (hy : cutoff y = 0) :
    (∏ s, allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period (label s) (f s)
      (coveredRowsSiteValue rowSets U y s)) = 0 := by
  change (∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1)
    (coveredRowsSiteValue rowSets U y s)) = 0 at hy
  obtain ⟨s, hs, hsite⟩ := Finset.prod_eq_zero_iff.mp hy
  exact Finset.prod_eq_zero hs
    (allocatedMaskedSiteChartFactor_zero_of_cutoff_zero B U b S o hb bW d r hr period (label s) (f s) _ hsite)

theorem allocatedMaskedMixedProduct_zero_of_cutoff_zero
    {K : Type*} (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)))
    (k : K) (z : MixedCoveredJetSource I rowTypes E n d) (hz : cutoff (chart z) = 0) :
    (∏ s, allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label k s
      (mixedCoveredRowsSiteValue rowSets d z s)) = 0 := by
  change (∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1)
    (coveredRowsSiteValue rowSets U (chart z) s)) = 0 at hz
  obtain ⟨s, hs, hsite⟩ := Finset.prod_eq_zero_iff.mp hz
  refine Finset.prod_eq_zero hs (allocatedProductMaskedIdealSiteFactor_zero B U b S o hb bW d r hr period f label k s _ ?_)
  simpa only [mixedCoveredRowsSiteValue_chart] using hsite

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedMaskedChartProduct_eq_mixed
    {K : Type*} (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)))
    (k : K) (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    (∏ s, allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period (label s) (f k s)
      (coveredRowsSiteValue rowSets U (chart z) s)) =
    ∏ s, allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label k s
      (mixedCoveredRowsSiteValue rowSets d z s) := by
  by_cases hc : cutoff (chart z) = 0
  · rw [allocatedMaskedChartProduct_zero_of_cutoff_zero B U b S o hb bW d r hr period rowSets (f k) label _ hc,
      allocatedMaskedMixedProduct_zero_of_cutoff_zero B U b S o hb bW d r hr period rowSets f label k z hc]
  · have hsites := allocatedProductSiteCutoff_sites_quarter B U b S rowSets o hb bW d r hr
      hR C hC hchart hbudget z hz hc
    apply Finset.prod_congr rfl
    intro s _
    rw [← mixedCoveredRowsSiteValue_chart rowSets U o b hb bW d z s,
      allocatedMaskedSiteChartFactor_apply B U b S o hb bW d r hr period (label s) (f k s) _ (hsites s)]
    simp only [mixedCoveredSiteResidue, allocatedProductMaskedIdealSiteFactor, maskedSiteFactor]
    split_ifs with hlabel <;> simp_all

include hR hC hchart hbudget in
theorem allocatedMaskedChartProduct_zero_outside
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)))
    (y : EuclideanJetLayers U rowTypes) (hy : y ∉ chart '' region) :
    (∏ s, allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period (label s) (f s)
      (coveredRowsSiteValue rowSets U y s)) = 0 := by
  apply allocatedMaskedChartProduct_zero_of_cutoff_zero B U b S o hb bW d r hr period rowSets f label y
  apply allocatedProductSiteCutoff_zero_outside B U b S rowSets o hb bW d r hr hR C hC hchart _ y hy
  intro j
  have hn : 0 ≤ (Fintype.card (Finset α) : ℝ) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC j)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le)))
  have hb := hbudget j
  nlinarith [Nat.cast_nonneg (α := ℝ) (rowSets j).card]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedReconstructedCutoffMass
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin dim)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable {X : Type*} [Fintype X]
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (stride N : X → ℕ) (hs : ∀ t, 0 < stride t) (hN : ∀ t, 0 < N t)
variable (modulus : ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value) (base : X → ℤ)
variable {W τ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "H" => trimmedSpatialRootScale τ N stride
local notation "T" => trimmedSpatialSlopeScale W τ N stride
local notation "envelope" => referenceJetEnvelopeWidths (q := dim) stride H
local notation "volume" => (∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i)
local notation "factor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X)
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "point" => physicalCubeRowSample U d rows p hm
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride))

include hs hN hW hτ in
theorem allocatedNormalizedCutoff_reconstructed_cell_mass {M : ℝ}
    (hrows : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t)
    (href : ∀ cell : ColumnResiduePattern (Option (Fin dim)) X stride,
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {cell} envelope z,
        selectedResidueDensityMass stride {cell} envelope
          (fun z => amp * ‖cutoff (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ M)
    (label : labels) (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride) :
    (∑ v ∈ spatialWindow H 4, amp * ‖cutoff (point
      (allocatedWholeResidueReconstruction B U b S X modulus stride wholeReference x base label a v))‖) / volume ≤
      factor * M := by
  let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference label)
  let dirs := allocatedPhysicalCubeDirections B U b S x (wholeReference label)
  have hpos (t : X) := trimmedSpatial_scales_pos hW hτ N stride t (hN t) (hs t)
  exact physicalReconstruction_normalized_mass_le stride hs root dirs a base H T
    (fun t => (hpos t).1) (fun t => (hpos t).2) hW (Nat.cast_pos.mpr S.positive)
    (trimmedSpatial_scale_ratio hW N stride)
    (fun t i => (allocatedPhysicalCube_coefficient_row_sum B U b S (fun _ => 0) x
      (wholeReference label) i).trans (hrows t)) hscale
    (fun v => amp * ‖cutoff (point v)‖) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (href _)

include hs hN hW hτ in
theorem allocatedNormalizedCutoff_recentered_mass {M ξ : ℝ} (hξ : 0 < ξ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (hrows : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t)
    (href : ∀ cell : ColumnResiduePattern (Option (Fin dim)) X stride,
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {cell} envelope z,
        selectedResidueDensityMass stride {cell} envelope
          (fun z => amp * ‖cutoff (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ M) :
    (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mean
      (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ) B U b S X modulus stride
        wholeReference x N base cells point (fun _ y => ((amp * ‖cutoff y‖ : ℝ) : ℂ))) ≤ factor * M := by
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  have hV : ∀ z, 0 < V z := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
  have hnorm (y : EuclideanJetLayers U rowTypes) : ‖((amp * ‖cutoff y‖ : ℝ) : ℂ)‖ = amp * ‖cutoff y‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hlocal (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)) :
      allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ) B U b S X modulus stride
        wholeReference x N base cells point (fun _ y => ((amp * ‖cutoff y‖ : ℝ) : ℂ)) y ≤ factor * M := by
    change (∑ a : cells, selectedResidueCellWeight stride cells V a *
      ((∑ v ∈ spatialWindow H 4, ‖((amp * ‖cutoff (point
        (allocatedWholeResidueReconstruction B U b S X modulus stride wholeReference x base
          (principalResidueLabel (residueRefinedPeriod modulus stride) y) a.val v))‖ : ℝ) : ℂ)‖) / volume)) ≤ _
    simp only [hnorm]
    calc
      _ ≤ ∑ a : cells, selectedResidueCellWeight stride cells V a * (factor * M) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left
          (allocatedNormalizedCutoff_reconstructed_cell_mass B U b S rowSets o hb bW d r hr p hm
            stride N hs hN modulus wholeReference x base hW hτ hrows hscale href _ a.val)
          (selectedResidueCellWeight_nonneg stride cells V a)
      _ = factor * M := by
        rw [← Finset.sum_mul, selectedResidueCellWeight_sum stride cells V hV hZ, one_mul]
  exact ((principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mean_mono hlocal).trans_eq
    (FiniteProbabilityWeights.mean_const _ _)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRefinedCoverError
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem complexMean_fiber_reconstruction_error
    {Ω R V Y : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (label : Ω → R)
    (window : R → Finset V) (reconstruct : R → V → Y)
    (weight : R → V → ℂ) (source : Ω → Y → ℂ) (target : R → Y → ℂ)
    (error : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => label x = r))),
      (∑ v ∈ window r, ‖weight r v‖ *
        ‖(p.condition _ hr).complexMean (fun x => source x (reconstruct r v)) -
          target r (reconstruct r v)‖) ≤ error r) :
    ‖p.complexMean (fun x => ∑ v ∈ window (label x),
        weight (label x) v * source x (reconstruct (label x) v)) -
      (p.fiberLaw label).complexMean (fun r => ∑ v ∈ window r,
        weight r v * target r (reconstruct r v))‖ ≤ (p.fiberLaw label).mean error := by
  apply p.complexMean_supported_fiber_variable_error label
  intro r hr
  let c := p.condition (Finset.univ.filter (fun x => label x = r)) hr
  have hfreeze : c.complexMean (fun x => ∑ v ∈ window (label x),
      weight (label x) v * source x (reconstruct (label x) v)) =
      c.complexMean (fun x => ∑ v ∈ window r,
        weight r v * source x (reconstruct r v)) := by
    apply c.complexMean_congr_support
    intro x hx
    have hl : label x = r := (Finset.mem_filter.mp (condition_weight_support p _ hr x hx).1).2
    rw [hl]
  change ‖c.complexMean _ - _‖ ≤ _
  rw [hfreeze, c.complexMean_finset_sum]
  simp_rw [c.complexMean_mul_left]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul] using he r hr

end Erdos3.FiniteProbabilityWeights

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem physicalReconstruction_fiber_error
    {Ω R X K : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R]
    [Fintype X] [Fintype K] {dim : ℕ}
    (p : FiniteProbabilityWeights Ω) (label : Ω → R)
    (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    (root : R → K → ℤ) (D : R → Matrix (Fin dim) K ℤ) (base : R → X → ℤ)
    (residue : R → ColumnResiduePattern (Option K) X stride)
    (H : X → ℝ) (hH : ∀ x, 0 < H x)
    (hrows : ∀ r x i, (∑ k, |(physicalCubeCoefficient (root r) (D r) i k : ℝ)|) ≤ H x)
    (hscale : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
    (source : Ω → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    (target : R → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    (weight : R → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ r v, v ∈ spatialWindow H 4 → ‖weight r v‖ ≤ C)
    (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => label x = r))),
      let a := boundedColumnResidueRepresentative stride (residue r)
      let cell := columnResiduePattern stride
        (standardPhysicalCubeFrame (physicalCubeRootDifferences (root r) (D r) 0 a))
      let V := referenceJetEnvelopeWidths (q := dim) stride H
      (0 < ∑' z, selectedResidueSmoothWeight stride {cell} V z) ∧
      selectedResidueDensityMass stride {cell} V (fun z =>
        ‖(p.condition _ hr).complexMean (fun x =>
            source x (translatePhysicalCube (base r) (standardPhysicalCubeOutput z))) -
          target r (translatePhysicalCube (base r) (standardPhysicalCubeOutput z))‖) ≤ ε r) :
    let reconstruct := fun r => physicalResidueReconstruction (root r) (D r) (base r)
      (boundedColumnResidueRepresentative stride (residue r)) stride
    let factor := (3 / 2 : ℝ) ^ Fintype.card (Option (Fin dim) × X) *
      (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := dim) stride H) i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)
    ‖p.complexMean (fun x => ∑ v ∈ spatialWindow H 4,
        weight (label x) v * source x (reconstruct (label x) v)) -
      (p.fiberLaw label).complexMean (fun r => ∑ v ∈ spatialWindow H 4,
        weight r v * target r (reconstruct r v))‖ ≤
      C * factor * (p.fiberLaw label).mean ε := by
  intro reconstruct factor
  have hfactor : 0 ≤ factor := by
    apply div_nonneg
    · exact mul_nonneg (pow_nonneg (by norm_num) _)
        (Finset.prod_nonneg (fun i _ => (residueProfileWidth_pos stride _ hs
          (referenceJetEnvelopeWidths_pos stride hs H hH) i).le))
    · exact (pow_pos smoothProbabilityProfile_pos_zero _).le
  have hlocal (r) (hr : 0 < p.mass (Finset.univ.filter (fun x => label x = r))) :
      (∑ v ∈ spatialWindow H 4, ‖weight r v‖ *
        ‖(p.condition _ hr).complexMean (fun x => source x (reconstruct r v)) -
          target r (reconstruct r v)‖) ≤ C * factor * ε r := by
    let f := fun v => ‖(p.condition _ hr).complexMean (fun x =>
      source x (translatePhysicalCube (base r) v)) - target r (translatePhysicalCube (base r) v)‖
    have h := physicalReconstruction_sum_le_sampled_mass stride hs (root r) (D r)
      (residue r) H hH (hrows r) hscale f (fun _ => norm_nonneg _) (he r hr).1
    have hrec (v) : reconstruct r v = translatePhysicalCube (base r)
        (physicalResidueReconstruction (root r) (D r) 0
          (boundedColumnResidueRepresentative stride (residue r)) stride v) :=
      physicalResidueReconstruction_translate _ _ _ _ _ _
    have hsum : (∑ v ∈ spatialWindow H 4,
        ‖(p.condition _ hr).complexMean (fun x => source x (reconstruct r v)) -
          target r (reconstruct r v)‖) ≤ factor * ε r := by
      simp only [hrec]
      exact h.trans (mul_le_mul_of_nonneg_left (he r hr).2 hfactor)
    calc
      _ ≤ ∑ v ∈ spatialWindow H 4, C *
          ‖(p.condition _ hr).complexMean (fun x => source x (reconstruct r v)) -
            target r (reconstruct r v)‖ := by
        exact Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right (hw r v hv) (norm_nonneg _))
      _ = C * ∑ v ∈ spatialWindow H 4,
          ‖(p.condition _ hr).complexMean (fun x => source x (reconstruct r v)) -
            target r (reconstruct r v)‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (factor * ε r) := mul_le_mul_of_nonneg_left hsum hC
      _ = _ := (mul_assoc _ _ _).symm
  have h := p.complexMean_fiber_reconstruction_error label (fun _ => spatialWindow H 4)
    reconstruct weight source target (fun r => C * factor * ε r) hlocal
  simpa only [FiniteProbabilityWeights.mean_const_mul] using h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

theorem allocatedLongProfileDensity_eq_of_periods
    (u : PrincipalAxisTuples (α := α) grid sides)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (M N : ℕ)
    (r : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod M))
    (s : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod N))
    (hM : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hN : ∀ j, integerScalarLattice (O j) (N : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hr : ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) M = r j)
    (hs : ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) N = s j)
    (f : (output → ℝ) → ℝ) :
    allocatedLongProfileDensity B U b S x rows M r f =
      allocatedLongProfileDensity B U b S x rows N s f := by
  funext z
  unfold allocatedLongProfileDensity
  have hmask : (∏ a, allocatedLongJetMask B U b S x rows M r a (z a)) =
      ∏ a, allocatedLongJetMask B U b S x rows N s a (z a) :=
    Finset.prod_congr rfl (fun a _ => allocatedLongJetMask_eq_of_periods
      B U b S x rows u v M N r s hM hN hr hs a (z a))
  rw [hmask]

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem allocatedWholeMaskedGridlessProfile_eq_of_periods
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    (M N : ℕ)
    (hM : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hN : ∀ j, integerScalarLattice (O j) (N : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (f : (output → ℝ) → ℝ) :
    allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d M f =
      allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d N f := by
  unfold allocatedWholeMaskedGridlessProfile
  rw [allocatedLongProfileDensity_eq_of_periods B U b S x rows
    (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y)
    M N _ _ hM hN (fun _ => rfl) (fun _ => rfl)]

theorem allocatedWholeMaskedCoveredProfile_eq_of_periods [Fintype α]
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    (M N : ℕ)
    (hM : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hN : ∀ j, integerScalarLattice (O j) (N : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (f : (output → ℝ) → ℝ) :
    allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y M f =
      allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y N f := by
  unfold allocatedWholeMaskedCoveredProfile
  rw [allocatedLongProfileDensity_eq_of_periods B U b S x rows
    (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y)
    M N _ _ hM hN (fun _ => rfl) (fun _ => rfl)]

theorem allocatedWholeMaskedCoveredProfile_refine [Fintype α]
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α sides)
    (M N : ℕ) (hdiv : M ∣ N)
    (hM : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (f : (output → ℝ) → ℝ) :
    allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y M f =
      allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y N f :=
  allocatedWholeMaskedCoveredProfile_eq_of_periods B U b S x rows hR hσ hb o bW d y M N hM
    (fun j => (integerScalarLattice_nat_refinement (O j) hdiv).trans (hM j)) f

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "tuples" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  sides (allocatedPrincipalSides_pos B U b S)
local notation "tupleType" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides
local notation "vars" => LayerSamplerVariables G I n B

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (modulus refined : ℕ) (hdiv : modulus ∣ refined)
variable (hperiod : ∀ j : Fin m,
  integerScalarLattice {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)}
    (modulus : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1)
    (Subtype.val : {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)} →
      Finset (Fin dim))).mulVecLin.range)
variable (f : ((Σ a : {a : LayerSamplerAxis I n // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) ((Sigma.fst (Subtype.val a)).val + 1)}) → ℝ) → ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S refined) →
  AllocatedResidueSiteWitness (dim := dim) B U b S refined r.val)

local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)
local notation "target" => allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
local notation "conditionalError" r => allocatedSelectedConditionalError (O := rowTypes)
  B U b hR hσ S x (rows) hb o bW d refined
  (AllocatedResidueSiteWitness.representative (witnesses r))
  (AllocatedResidueSiteWitness.positive (witnesses r))
  (allocatedActiveGrid B U b S) f
  (allocatedActiveSiteApproximation B U b S rowSets (AllocatedResidueSiteWitness.expansion (witnesses r)))
  (allocatedActiveNaturalVolume B U b S rowSets)

include hdiv hperiod f

theorem allocatedSupportedResidueSiteProfile_refined_error
    (r : AllocatedPositiveResidue (dim := dim) B U b S refined) :
    (fun z => ((tuples).condition _ r.property).complexMean (fun y =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
        hb o bW d y modulus f z : ℂ)) - target r.val z) = conditionalError r := by
  simp_rw [allocatedWholeMaskedCoveredProfile_refine B U b S x (rows)
    hR hσ hb o bW d _ modulus refined hdiv hperiod f]
  exact allocatedSupportedResidueSiteProfile_error B U b hR hσ S refined x hb o bW d f witnesses r

variable [NeZero refined]

theorem allocatedRefinedCover_reconstruction_error
    {X : Type*} [Fintype X]
    (reference : labels → tupleType)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (base : X → ℤ)
    (residue : labels → ColumnResiduePattern (Option vars) X stride)
    (H : X → ℝ) (hH : ∀ t, 0 < H t)
    (hrows : ∀ t, Fintype.card (Option vars) * allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t)
    (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U rowTypes)
    (weight : labels → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ r v, v ∈ spatialWindow H 4 → ‖weight r v‖ ≤ C)
    (ε : labels → ℝ)
    (hsampled : ∀ r : AllocatedPositiveResidue (dim := dim) B U b S refined,
      let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r.val)
      let dirs := allocatedPhysicalCubeDirections B U b S x (reference r.val)
      let a := boundedColumnResidueRepresentative stride (residue r.val)
      let cell := columnResiduePattern stride
        (standardPhysicalCubeFrame (physicalCubeRootDifferences root dirs 0 a))
      let V := referenceJetEnvelopeWidths (q := dim) stride H
      (0 < ∑' z, selectedResidueSmoothWeight stride {cell} V z) ∧
      selectedResidueDensityMass stride {cell} V (fun z =>
        ‖(conditionalError r) (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ ε r.val) :
    let reconstruct := fun r => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
      (allocatedPhysicalCubeDirections B U b S x (reference r)) base
      (boundedColumnResidueRepresentative stride (residue r)) stride
    let factor := (3 / 2 : ℝ) ^ Fintype.card (Option (Fin dim) × X) *
      (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := dim) stride H) i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)
    ‖(tuples).complexMean (fun y => ∑ v ∈ spatialWindow H 4,
        weight (principalResidueLabel refined y) v *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
            hb o bW d y modulus f (point (reconstruct (principalResidueLabel refined y) v)) : ℂ)) -
      ((tuples).fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ v ∈ spatialWindow H 4, weight r v * target r (point (reconstruct r v)))‖ ≤
      C * factor * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε := by
  intro reconstruct factor
  apply physicalReconstruction_fiber_error (tuples) (principalResidueLabel refined) stride hs
    (fun r => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
    (fun r => allocatedPhysicalCubeDirections B U b S x (reference r)) (fun _ => base)
    residue H hH (fun r t i =>
      (allocatedPhysicalCube_coefficient_row_sum B U b S (fun _ => 0) x (reference r) i).trans (hrows t))
    hscale
    (fun y v => (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
      hb o bW d y modulus f (point v) : ℂ))
    (fun r v => target r (point v)) weight hC hw ε
  intro r hr
  let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
  refine ⟨(hsampled rr).1, ?_⟩
  have he := allocatedSupportedResidueSiteProfile_refined_error B U b hR hσ S x
    hb o bW d modulus refined hdiv hperiod f witnesses rr
  refine (le_of_eq ?_).trans (hsampled rr).2
  apply congrArg (selectedResidueDensityMass stride _ _)
  funext z
  exact congrArg norm (congrFun he (point (translatePhysicalCube base (standardPhysicalCubeOutput z))))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCommonCoarseBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCommonRefinedSourceLog {A : Type*} [Semiring A]
    (m : ℕ) (p c P e Eraw Esite : A) : A :=
  canonicalScalarSourceLog m (allocatedRefinedPeriodLog m P + 1) +
    allocatedCommonSourceLog m p c P e Eraw + 2 * p + Esite + 4

theorem allocatedCommonRefinedSourceLog_bounds (m : ℕ) {p c P e Eraw Esite : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e)
    (hEraw : 0 ≤ Eraw) (hEsite : 0 ≤ Esite) :
    let Q := allocatedCommonRefinedSourceLog m p c P e Eraw Esite
    0 ≤ Q ∧ p ≤ Q ∧ 2 * p ≤ Q ∧ c ≤ Q ∧ P ≤ Q ∧ Esite + 4 ≤ Q ∧
      allocatedRefinedPeriodLog m P + 1 ≤ Q ∧
      canonicalScalarSourceLog m (allocatedRefinedPeriodLog m P + 1) ≤ Q ∧
      allocatedCommonScaleLog m p c P e Eraw ≤ Q ∧
      allocatedCommonScaleNumeric m p c P Eraw ≤ Q ∧ Eraw + 4 ≤ Q := by
  have hlog : 0 ≤ allocatedRefinedPeriodLog m P + 1 := by
    unfold allocatedRefinedPeriodLog
    positivity
  obtain ⟨hcanon, hlogCanon⟩ := canonicalScalarSourceLog_bounds m hlog
  obtain ⟨hscale, hbase, hpBase, hcBase, hPBase, hRawBase, _, hscaleBase, hnumBase⟩ :=
    allocatedCommonSourceLog_bounds m hp hc hP he hEraw
  dsimp only [allocatedCommonRefinedSourceLog]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem allocatedCommonRefinedSourceLog_mono (m : ℕ)
    {p c P e Eraw Esite p' c' P' e' Eraw' Esite' : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e)
    (hEraw : 0 ≤ Eraw)
    (hpp : p ≤ p') (hcc : c ≤ c') (hPP : P ≤ P') (hee : e ≤ e')
    (hRaw : Eraw ≤ Eraw') (hSite : Esite ≤ Esite') :
    allocatedCommonRefinedSourceLog m p c P e Eraw Esite ≤
      allocatedCommonRefinedSourceLog m p' c' P' e' Eraw' Esite' := by
  have hcanon : canonicalScalarSourceLog m (allocatedRefinedPeriodLog m P + 1) ≤
      canonicalScalarSourceLog m (allocatedRefinedPeriodLog m P' + 1) := by
    unfold canonicalScalarSourceLog allocatedRefinedPeriodLog
    gcongr
  have hbase := allocatedCommonSourceLog_mono m hp hc hP he hEraw hpp hcc hPP hee hRaw
  unfold allocatedCommonRefinedSourceLog
  linarith

theorem exists_allocatedCommonRefinedSourceLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p c P e Eraw Esite : ℝ},
      0 ≤ p → 0 ≤ c → 0 ≤ P → 0 ≤ e → 0 ≤ Eraw → 0 ≤ Esite →
      allocatedCommonRefinedSourceLog m p c P e Eraw Esite ≤
        (p + c + P + e + Eraw + Esite + a) ^ a := by
  let poly : Polynomial ℕ := allocatedCommonRefinedSourceLog m
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p c P e Eraw Esite hp hc hP he hEraw hEsite
  have hmono := allocatedCommonRefinedSourceLog_mono m hp hc hP he hEraw
    (show p ≤ p + c + P + e + Eraw + Esite by linarith)
    (show c ≤ p + c + P + e + Eraw + Esite by linarith)
    (show P ≤ p + c + P + e + Eraw + Esite by linarith)
    (show e ≤ p + c + P + e + Eraw + Esite by linarith)
    (show Eraw ≤ p + c + P + e + Eraw + Esite by linarith)
    (show Esite ≤ p + c + P + e + Eraw + Esite by linarith)
  apply hmono.trans
  simpa [poly, allocatedCommonRefinedSourceLog, allocatedRefinedPeriodLog,
    allocatedCommonSourceLog, allocatedCommonScaleLog, allocatedCommonScaleNumeric,
    allocatedSiteScaleNumeric, allocatedSiteKernelMaskLog, canonicalScalarSourceLog,
    allocatedReferenceIdealError, profileReferenceErrorLog, coefficientErrorSpatialLog,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, allocatedComparisonDimension,
    allocatedIdealScaleLog, allocatedIdealScaleInput, allocatedPhysicalIdealLengthEnvelope,
    allocatedTestLengthEnvelope, allocatedJointLengthEnvelope, allocatedTestEnvelope,
    allocatedFrontEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope,
    allocatedKernelEnvelope, allocatedIdealMeshEnvelope, allocatedIdealGridEnvelope,
    allocatedIdealRadiusEnvelope, allocatedProxyLipEnvelope, allocatedIdealLipEnvelope,
    allocatedSupportEnvelope, allocatedDensityEnvelope, kernelOutputEnvelope,
    kernelGeometryEnvelope, kernelInverseEnvelope, Polynomial.eval₂_pow] using
    hbound (p + c + P + e + Eraw + Esite) (by positivity)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCommonCoverEarlyLog {A : Type*} [Semiring A]
    (m : ℕ) (p c P e E : A) : A :=
  let D := allocatedComparisonDimension m p
  let w := allocatedSiteKernelMaskLog m P
  8 + p + c + P + e + E + D + allocatedCommonScaleNumeric m p c P (E + 1 + 4) + w +
    allocatedReferenceIdealError m D P (E + 1 + 4) + allocatedProfileGainLog m D P w +
    allocatedOriginalCoverAccuracy P (E + 1)

theorem allocatedCommonCoverEarlyLog_bounds (m : ℕ) {p c P e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    let q := allocatedCommonCoverEarlyLog m p c P e E
    let D := allocatedComparisonDimension m p
    let w := allocatedSiteKernelMaskLog m P
    1 ≤ q ∧ p ≤ q ∧ c ≤ q ∧ P ≤ q ∧ e ≤ q ∧ E + 1 + 4 ≤ q ∧ D ≤ q ∧
      allocatedCommonScaleNumeric m p c P (E + 1 + 4) ≤ q ∧ w ≤ q ∧
      allocatedReferenceIdealError m D P (E + 1 + 4) ≤ q ∧
      allocatedProfileGainLog m D P w ≤ q ∧ allocatedOriginalCoverAccuracy P (E + 1) ≤ q := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hw := allocatedSiteKernelMaskLog_nonneg m hP
  have hnum := (allocatedCommonScaleNumeric_bounds m hp hc hP (by linarith : 0 ≤ E + 1 + 4)).1
  have herr := allocatedReferenceIdealError_nonneg m hD hP (by linarith : 0 ≤ E + 1 + 4)
  have hgain := allocatedProfileGainLog_nonneg m hD hP hw
  have hsite : 0 ≤ allocatedOriginalCoverAccuracy P (E + 1) := by
    have h := coefficientErrorSpatialLog_nonneg hP
    unfold allocatedOriginalCoverAccuracy
    linarith
  dsimp only [allocatedCommonCoverEarlyLog]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem allocatedCommonCoverEarlyLog_mono (m : ℕ) {p c P e E p' c' P' e' E' : ℝ}
    (hp : 0 ≤ p) (_hc : 0 ≤ c) (hP : 0 ≤ P) (_he : 0 ≤ e) (_hE : 0 ≤ E)
    (hpp : p ≤ p') (hcc : c ≤ c') (hPP : P ≤ P') (hee : e ≤ e') (hEE : E ≤ E') :
    allocatedCommonCoverEarlyLog m p c P e E ≤ allocatedCommonCoverEarlyLog m p' c' P' e' E' := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hDD := allocatedComparisonDimension_mono m hp hpp
  have hD' : 0 ≤ allocatedComparisonDimension m p' := hD.trans hDD
  have hP' : 0 ≤ P' := hP.trans hPP
  have hw := allocatedSiteKernelMaskLog_nonneg m hP
  have hww : allocatedSiteKernelMaskLog m P ≤ allocatedSiteKernelMaskLog m P' := by
    unfold allocatedSiteKernelMaskLog
    gcongr
  have hnum : allocatedCommonScaleNumeric m p c P (E + 1 + 4) ≤
      allocatedCommonScaleNumeric m p' c' P' (E' + 1 + 4) := by
    unfold allocatedCommonScaleNumeric allocatedSiteScaleNumeric profileReferenceErrorLog
      coefficientErrorSpatialLog coefficientErrorVolumeLog anisotropicSpatialCapLog
    gcongr
  have herr : allocatedReferenceIdealError m (allocatedComparisonDimension m p) P (E + 1 + 4) ≤
      allocatedReferenceIdealError m (allocatedComparisonDimension m p') P' (E' + 1 + 4) := by
    unfold allocatedReferenceIdealError profileReferenceErrorLog coefficientErrorSpatialLog
      coefficientErrorVolumeLog anisotropicSpatialCapLog
    gcongr
  have hgain : allocatedProfileGainLog m (allocatedComparisonDimension m p) P
      (allocatedSiteKernelMaskLog m P) ≤ allocatedProfileGainLog m (allocatedComparisonDimension m p') P'
        (allocatedSiteKernelMaskLog m P') := by
    unfold allocatedProfileGainLog
    gcongr
  have hsite : allocatedOriginalCoverAccuracy P (E + 1) ≤ allocatedOriginalCoverAccuracy P' (E' + 1) := by
    unfold allocatedOriginalCoverAccuracy coefficientErrorSpatialLog coefficientErrorVolumeLog
      anisotropicSpatialCapLog
    gcongr
  unfold allocatedCommonCoverEarlyLog
  linarith

theorem exists_allocatedCommonCoverEarlyLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p c P e E : ℝ},
      0 ≤ p → 0 ≤ c → 0 ≤ P → 0 ≤ e → 0 ≤ E →
      allocatedCommonCoverEarlyLog m p c P e E ≤ (p + c + P + e + E + a) ^ a := by
  let poly : Polynomial ℕ := allocatedCommonCoverEarlyLog m
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p c P e E hp hc hP he hE
  have hmono := allocatedCommonCoverEarlyLog_mono m hp hc hP he hE
    (show p ≤ p + c + P + e + E by linarith)
    (show c ≤ p + c + P + e + E by linarith)
    (show P ≤ p + c + P + e + E by linarith)
    (show e ≤ p + c + P + e + E by linarith)
    (show E ≤ p + c + P + e + E by linarith)
  apply hmono.trans
  simpa [poly, allocatedCommonCoverEarlyLog, allocatedComparisonDimension, allocatedSiteKernelMaskLog,
    allocatedCommonScaleNumeric, allocatedSiteScaleNumeric, allocatedReferenceIdealError,
    allocatedProfileGainLog, allocatedOriginalCoverAccuracy, profileReferenceErrorLog,
    coefficientErrorSpatialLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog,
    Polynomial.eval₂_pow] using hbound (p + c + P + e + E) (by positivity)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators NNReal

noncomputable def coarseProfileConstant : ℕ := ⌈30 / smoothProbabilityProfile 0⌉₊ + 1

noncomputable def allocatedCommonCoarseSourceLog {A : Type*} [Semiring A]
    (m : ℕ) (p c P e E : A) : A :=
  allocatedCommonRefinedSourceLog m p c P e ((E + 1) + 1 + 4)
    (allocatedOriginalCoverAccuracy P ((E + 1) + 1))

noncomputable def allocatedCommonCoarseMassLog {A : Type*} [Semiring A]
    (m : ℕ) (p c P e E : A) : A :=
  let u := allocatedCommonCoarseSourceLog m p c P e E
  allocatedSiteSpatialMassLog (allocatedComparisonDimension m u)
    (allocatedSiteKernelMaskLog m P) (allocatedIdealProfileLog m u e)

noncomputable def allocatedCommonCoarseMass (m dim : ℕ) (X : Type*) [Fintype X]
    (p c P e E : ℝ) : ℝ :=
  (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
    ((p + 1) ^ dim) ^ Fintype.card X *
    Real.exp (allocatedCommonCoarseMassLog m p c P e E + 1) * 2

noncomputable def allocatedCommonCoarseMesh (m : ℕ) {dim : ℕ} {G : Type*} [Fintype G]
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) (M modulus : ℕ)
    (p c P e E : ℝ) : ℝ :=
  allocatedRecenteredCoarseMesh (M := M) X modulus selection (allocatedPrimitiveRootRatio p)
    (allocatedCommonCoarseMass m dim X p c P e E) (normalizedSpatialShare E)

noncomputable def allocatedCoarseSourceEnvelope {A : Type*} [Semiring A] (m : ℕ) (s : A) : A :=
  let q := allocatedCommonCoverEarlyLog m s s s s (s + 1)
  allocatedCommonRefinedSourceLog m q q q q q q

noncomputable def allocatedCoarseMassEnvelope {A : Type*} [Semiring A] (m : ℕ) (s : A) : A :=
  let q := allocatedCommonCoverEarlyLog m s s s s (s + 1)
  let u := allocatedCoarseSourceEnvelope m s
  let D := allocatedComparisonDimension m u
  coefficientMajorantMassLog D + D * q + D * (u + q)

noncomputable def allocatedCoarseMassBudget {A : Type*} [Semiring A] (m dim : ℕ) (s : A) : A :=
  (coarseProfileConstant : ℕ) * (dim + 1 : ℕ) * s +
    (dim : ℕ) * (s + (m + dim + 2 : ℕ)) * s + allocatedCoarseMassEnvelope m s + 2

noncomputable def allocatedCoarseInputEnvelope {A : Type*} [Semiring A] (m dim : ℕ) (s : A) : A :=
  let R := s + (m + dim + 2 : ℕ)
  2 * R + R ^ 3 + anisotropicSpatialCapLog R + spatialLipschitzEnvelope R +
    allocatedCoarseMassBudget m dim s + 4

theorem allocatedCommonCoarseSourceLog_nonneg (m : ℕ) {p c P e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    0 ≤ allocatedCommonCoarseSourceLog m p c P e E := by
  have hsite : 0 ≤ allocatedOriginalCoverAccuracy P ((E + 1) + 1) := by
    have h := coefficientErrorSpatialLog_nonneg hP
    unfold allocatedOriginalCoverAccuracy
    linarith
  exact (allocatedCommonRefinedSourceLog_bounds m hp hc hP he (by linarith) hsite).1

theorem allocatedCommonCoarseEnvelope_bounds (m : ℕ) {p c P e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    let s := p + c + P + e + E
    0 ≤ allocatedCoarseSourceEnvelope m s ∧
      allocatedCommonCoarseSourceLog m p c P e E ≤ allocatedCoarseSourceEnvelope m s ∧
      0 ≤ allocatedCommonCoarseMassLog m p c P e E ∧
      allocatedCommonCoarseMassLog m p c P e E ≤ allocatedCoarseMassEnvelope m s ∧
      0 ≤ allocatedCoarseMassEnvelope m s := by
  intro s
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let q := allocatedCommonCoverEarlyLog m s s s s (s + 1)
  have hq : 0 ≤ q := zero_le_one.trans
    (allocatedCommonCoverEarlyLog_bounds m hs hs hs hs (by linarith : 0 ≤ s + 1)).1
  have hqq : allocatedCommonCoverEarlyLog m p c P e (E + 1) ≤ q := by
    apply allocatedCommonCoverEarlyLog_mono m hp hc hP he (by linarith)
    all_goals dsimp only [s]; linarith
  obtain ⟨_, hpq, hcq, hPq, heq, hrawq, _, _, hwq, _, _, hsiteq⟩ :=
    allocatedCommonCoverEarlyLog_bounds m hp hc hP he (show 0 ≤ E + 1 by linarith)
  have hu : 0 ≤ allocatedCoarseSourceEnvelope m s :=
    (allocatedCommonRefinedSourceLog_bounds m hq hq hq hq hq hq).1
  have hsource := allocatedCommonCoarseSourceLog_nonneg m hp hc hP he hE
  have hsourceu : allocatedCommonCoarseSourceLog m p c P e E ≤ allocatedCoarseSourceEnvelope m s := by
    exact allocatedCommonRefinedSourceLog_mono m hp hc hP he (by linarith)
      (hpq.trans hqq) (hcq.trans hqq) (hPq.trans hqq) (heq.trans hqq)
      (hrawq.trans hqq) (hsiteq.trans hqq)
  have hD := (allocatedComparisonDimension_bounds m hsource).1
  have hDu := (allocatedComparisonDimension_bounds m hu).1
  have hDD := allocatedComparisonDimension_mono m hsource hsourceu
  have hw := allocatedSiteKernelMaskLog_nonneg m hP
  have hwm : allocatedSiteKernelMaskLog m P ≤ q := hwq.trans hqq
  have hem : e ≤ q := heq.trans hqq
  have hmass : 0 ≤ allocatedCommonCoarseMassLog m p c P e E :=
    allocatedSiteSpatialMassLog_nonneg hD hw (allocatedIdealProfileLog_nonneg m hsource he)
  have hmassBound : allocatedCommonCoarseMassLog m p c P e E ≤ allocatedCoarseMassEnvelope m s := by
    have hbase : coefficientMajorantMassLog
        (allocatedComparisonDimension m (allocatedCommonCoarseSourceLog m p c P e E)) ≤
        coefficientMajorantMassLog (allocatedComparisonDimension m (allocatedCoarseSourceEnvelope m s)) := by
      unfold coefficientMajorantMassLog
      gcongr
    exact add_le_add (add_le_add hbase (mul_le_mul hDD hwm hw hDu))
      (mul_le_mul hDD (add_le_add hsourceu hem) (add_nonneg hsource he) hDu)
  exact ⟨hu, hsourceu, hmass, hmassBound, hmass.trans hmassBound⟩

theorem allocatedCommonCoarseMass_nonneg (m dim : ℕ) (X : Type*) [Fintype X]
    {p c P e E : ℝ} (hp : 0 ≤ p) : 0 ≤ allocatedCommonCoarseMass m dim X p c P e E := by
  have hf := smoothProbabilityProfile_pos_zero
  unfold allocatedCommonCoarseMass
  positivity

theorem allocatedCoarseMassBudget_nonneg (m dim : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ allocatedCoarseMassBudget m dim s := by
  have h := (allocatedCommonCoarseEnvelope_bounds m hs (le_refl 0) (le_refl 0)
    (le_refl 0) (le_refl 0)).2.2.2.2
  simp only [add_zero] at h
  unfold allocatedCoarseMassBudget
  positivity

set_option maxRecDepth 5500 in
set_option maxHeartbeats 590000 in
theorem allocatedCommonCoarseMass_le_exp (m dim : ℕ) (X : Type*) [Fintype X]
    {p c P e E : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hX : (Fintype.card X : ℝ) ≤ P) :
    allocatedCommonCoarseMass m dim X p c P e E ≤
      Real.exp (allocatedCoarseMassBudget m dim (p + c + P + e + E)) := by
  let s := p + c + P + e + E
  let R := s + (m + dim + 2 : ℕ)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hXs : (Fintype.card X : ℝ) ≤ s := hX.trans (by dsimp [s]; linarith)
  have hcount : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ (dim + 1 : ℕ) * s := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hXs (Nat.cast_nonneg _)
  have hbase0 : 0 ≤ 30 / smoothProbabilityProfile 0 := div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le
  have hbase : 30 / smoothProbabilityProfile 0 ≤ Real.exp (coarseProfileConstant : ℝ) := by
    have hceil : 30 / smoothProbabilityProfile 0 ≤ (coarseProfileConstant : ℝ) := by
      unfold coarseProfileConstant
      push_cast
      linarith [Nat.le_ceil (30 / smoothProbabilityProfile 0)]
    exact hceil.trans (by linarith [Real.add_one_le_exp (coarseProfileConstant : ℝ)])
  have hfirst := pow_le_exp_mul_of_le_exp hbase0 hbase (Nat.cast_nonneg coarseProfileConstant)
    (Fintype.card (Option (Fin dim) × X)) hcount
  have hpR : p + 1 ≤ R := by dsimp [R, s]; push_cast; linarith
  have hpExp : p + 1 ≤ Real.exp R := hpR.trans (by linarith [Real.add_one_le_exp R])
  have hinner := pow_le_exp_mul_of_le_exp (show 0 ≤ p + 1 by linarith) hpExp hR dim (le_refl (dim : ℝ))
  have hsecond := pow_le_exp_mul_of_le_exp (pow_nonneg (show 0 ≤ p + 1 by linarith) dim)
    hinner (mul_nonneg (Nat.cast_nonneg dim) hR) (Fintype.card X) hXs
  have hmass := (allocatedCommonCoarseEnvelope_bounds m hp hc hP he hE).2.2.2.1
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold allocatedCommonCoarseMass
  calc
    _ ≤ Real.exp (((dim + 1 : ℕ) * s) * (coarseProfileConstant : ℝ)) *
        Real.exp (s * ((dim : ℝ) * R)) * Real.exp (allocatedCoarseMassEnvelope m s + 1) * Real.exp 1 := by
      gcongr
    _ = _ := by
      simp only [← Real.exp_add]
      apply congrArg Real.exp
      unfold allocatedCoarseMassBudget
      dsimp only [R, s]
      ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedUniformPeriodSizes
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX uT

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
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

variable {T : Type uT} (period : T → ℕ) [∀ t, NeZero (period t)] (M₀ : ℕ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a} → ℕ) [∀ a, NeZero (M a)]
variable {p₀ p₁ w v E : ℝ}
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "δ" => allocatedSitePrimitiveTolerance m p₁ w v E
local notation "Λ" => allocatedSiteSpectrumLog m p₁ w v E
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

theorem exists_allocated_uniform_period_sampling_of_sizes
    (hp₀ : 0 ≤ p₀) (hcutoff : (M₀ : ℝ) ≤ Real.exp p₀)
    (hSourceLog : canonicalScalarSourceLog m p₀ ≤ p₁)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn : ∀ j, (n j : ℝ) ≤ p₁)
    (hperiod : ∀ t, period t ≤ M₀ ^ (m + 1))
    (hsize : ∀ t, (Fintype.card (Fin dim) + 1) * period t ≤ S.value)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (hM : ∀ a, M a = allocatedGridTorusFactor B (Fin dim) (ig a.val) *
      allocatedGridNaturalScale B U b S a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩)) :
    ∃ witnesses : (t : T) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses t r).expansion) ∧
      ∀ t r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (period t) (witnesses t r) δ := by
  have hp₁ := (canonicalScalarSourceLog_bounds m hp₀).1.trans hSourceLog
  have hPp := (canonicalScalarSourceEnvelope_le_exp m hp₀ hcutoff).trans
    (Real.exp_le_exp.mpr hSourceLog)
  obtain ⟨hP, hcP, hsources⟩ := canonicalScalarSourceEnvelope_bounds m M₀
  have hδ := allocatedSitePrimitiveTolerance_pos m p₁ w v E
  have hΛ := (allocatedSiteSpectrumLog_bounds m hp₁ hw hv hE).2.2.2.1
  have hspec := allocatedSiteSpectrum_primitive_budget B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hp₁ hw hv hE hP hPp hvars hI hn
  have hsourceFamily (t : T) :
      scalarCubePrimitiveEnvelope (Fin dim) scalarSourceTransitionBound 1 0 (period t) ≤ P :=
    (scalarCubePrimitiveEnvelope_mono (Fin dim) scalarSourceTransitionBound
      (le_refl (1 : ℝ≥0)) (le_refl (0 : ℝ≥0)) (hperiod t)).trans (hsources dim hdimSmall)
  have hex (t : T) := exists_allocated_residue_site_sampling.{uG,uI,uB,uJ,uQ,uX}
    B U b hR hσ S (period t) (Nat.pos_of_ne_zero (NeZero.ne (period t))) (hsize t)
    P δ Λ M hP hδ hΛ hgamma scalarSourceTransitionBound scalarSourceTransitionBound_spec.2
    hcP (hsourceFamily t) hM hB
    (fun a => (hspec (ig a.val)).1)
    (fun a => (hspec (ig a.val)).2.1)
    (fun a => (hspec (ig a.val)).2.2)
  choose witnesses hBounds hWitnesses using hex
  exact ⟨witnesses, hBounds, hWitnesses⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRecenteredIdealError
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
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

noncomputable def allocatedProductChartIdealApproximation {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (y : EuclideanJetLayers U rowTypes) : ℂ :=
  ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
    allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
      ∏ s, allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period (label s) (f k s)
        (coveredRowsSiteValue rowSets U y s)

theorem allocatedProductChartIdealApproximation_measurable {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : ∀ k s, LipschitzWith L (f k s)) (hf1 : ∀ k s v, ‖f k s v‖ ≤ 1) :
    Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) := by
  unfold allocatedProductChartIdealApproximation
  apply Finset.measurable_sum
  intro label _
  apply Finset.measurable_sum
  intro k _
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro s _
  apply (allocatedMaskedSiteChartFactor_measurable B U b S o hb bW d r hr period (label s) (f k s)
    (hf k s) (hf1 k s)).comp
  have hcont : Continuous (fun y : EuclideanJetLayers U rowTypes => coveredRowsSiteValue rowSets U y s) := by
    unfold coveredRowsSiteValue
    fun_prop
  exact hcont.measurable

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedProductChartIdealApproximation_eq_mixed {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f (chart z) =
      ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
          ∏ s, allocatedProductMaskedIdealSiteFactor B U b S d period r hr hb o bW f label k s
            (mixedCoveredRowsSiteValue rowSets d z s) := by
  unfold allocatedProductChartIdealApproximation
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro k _
  rw [allocatedMaskedChartProduct_eq_mixed B U b S o hb bW d r hr period rowSets hR C hC hchart hbudget f label k z hz]

include hR hC hchart hbudget in
theorem allocatedProductChartIdealApproximation_zero_outside {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (y : EuclideanJetLayers U rowTypes) (hy : y ∉ chart '' region) :
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y = 0 := by
  unfold allocatedProductChartIdealApproximation
  apply Finset.sum_eq_zero
  intro label _
  apply Finset.sum_eq_zero
  intro k _
  rw [allocatedMaskedChartProduct_zero_outside B U b S o hb bW d r hr period rowSets hR C hC hchart hbudget (f k) label y hy,
    mul_zero]

include hperiod hM hm hR hC hchart hbudget in
theorem exists_allocated_global_masked_ideal_approximation
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card α) p
    let A := Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, 2 * (sourceRadius : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset α) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        ∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * ε := by
  intro sourceRadius cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, hcoeff, _hfactor, herr⟩ :=
    exists_allocated_product_masked_ideal_approximation B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR C hC hchart hbudget δ hδ hδ1 hε hp hbox hεp hδp
  refine ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, hcoeff, ?_, ?_, ?_, ?_⟩
  · intro label i s y
    exact allocatedMaskedSiteChartFactor_norm B U b S o hb bW d r hr period label (f i s) (hf i s) y
  · intro label i s
    exact allocatedMaskedSiteChartFactor_measurable B U b S o hb bW d r hr period label (f i s) (hLf i s) (hf i s)
  · exact allocatedProductChartIdealApproximation_measurable B U b S rowSets x y₀ q d period r hr hb o bW a f hLf hf
  · intro y
    by_cases hy : y ∈ chart '' region
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [allocatedProductChartIdealApproximation_eq_mixed B U b S rowSets x y₀ q d period r hr hb o bW hR C hC hchart hbudget a f z hz]
      exact herr z hz
    · rw [allocatedProductFullGridPrefactor_zero B U b S rowSets d r hr x hb o bW q y₀
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y hy,
        allocatedProductChartIdealApproximation_zero_outside B U b S rowSets x y₀ q d period r hr hb o bW hR C hC hchart hbudget a f y hy,
        sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (coefficientDeckPeriodCap_nonneg rowTypes E period))) hε.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hperiod hM hm hR hC hchart hbudget in
theorem exists_allocated_global_masked_ideal_approximation_cutoff
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card α) p
    let A := Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, 2 * (sourceRadius : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset α) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        ∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * (‖cutoff y‖ * ε) := by
  intro sourceRadius cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, hcoeff, _hfactor, herr⟩ :=
    exists_allocated_product_masked_ideal_approximation_cutoff B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR C hC hchart hbudget δ hδ hδ1 hε hp hbox hεp hδp
  refine ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, hcoeff, ?_, ?_, ?_, ?_⟩
  · intro label i s y
    exact allocatedMaskedSiteChartFactor_norm B U b S o hb bW d r hr period label (f i s) (hf i s) y
  · intro label i s
    exact allocatedMaskedSiteChartFactor_measurable B U b S o hb bW d r hr period label (f i s) (hLf i s) (hf i s)
  · exact allocatedProductChartIdealApproximation_measurable B U b S rowSets x y₀ q d period r hr hb o bW a f hLf hf
  · intro y
    by_cases hy : y ∈ chart '' region
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [allocatedProductChartIdealApproximation_eq_mixed B U b S rowSets x y₀ q d period r hr hb o bW hR C hC hchart hbudget a f z hz]
      exact herr z hz
    · rw [allocatedProductFullGridPrefactor_zero B U b S rowSets d r hr x hb o bW q y₀
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y hy,
        allocatedProductChartIdealApproximation_zero_outside B U b S rowSets x y₀ q d period r hr hb o bW hR C hC hchart hbudget a f y hy,
        sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (coefficientDeckPeriodCap_nonneg rowTypes E period))) (mul_nonneg (norm_nonneg _) hε.le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} → ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

variable {T : Type*} [Fintype T] (a : T → ℂ)
variable (f : T → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
local notation "LongSpace" => ((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle))
local notation "GridSpace" => ((Σ j, J j) → UnitAddCircle)

variable {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

def AllocatedLongPhysicalExpansionIdentity (gl : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) → T → Finset (Fin dim) → LongSpace → ℂ) : Prop :=
  ∀ (v : X → (Unit ⊕ Fin dim) → ℤ),
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f
      (BooleanCubeKernel.physicalCubeRowSample U d rows p hm v) =
      ∑ label, ∑ i, ((2 : ℂ) ^ Fintype.card (Finset (Fin dim)) *
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i) * ∏ s, gl label i s (physicalMaskedFactorInput period p (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)))

def AllocatedGridPhysicalExpansionIdentity (gg : (∀ a, (e a).Term) → Finset (Fin dim) → GridSpace → ℂ) : Prop :=
  ∀ (v : X → (Unit ⊕ Fin dim) → ℤ),
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f
      (BooleanCubeKernel.physicalCubeRowSample U d rows p hm v) * allocatedFullGridChartModel B U b S rowSets d hb o bW e
      (BooleanCubeKernel.physicalCubeRowSample U d rows p hm v) =
      allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f
      (BooleanCubeKernel.physicalCubeRowSample U d rows p hm v) * ∑ k, coverSiteCoefficient e k * ∏ s, gg k s (physicalGridFactorInput (commonSitePeriod e k) p (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)))

def AllocatedModelPhysicalExpansionIdentity
    (g : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) → T → (∀ a, (e a).Term) → Finset (Fin dim) → LongSpace × GridSpace → ℂ) : Prop :=
  ∀ (v : X → (Unit ⊕ Fin dim) → ℤ),
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f
      (BooleanCubeKernel.physicalCubeRowSample U d rows p hm v) * allocatedFullGridChartModel B U b S rowSets d hb o bW e
      (BooleanCubeKernel.physicalCubeRowSample U d rows p hm v) =
      ∑ label, ∑ i, ∑ k, (((2 : ℂ) ^ Fintype.card (Finset (Fin dim)) *
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i) * coverSiteCoefficient e k) *
        ∏ s, g label i k s (physicalMaskedFactorInput period p (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)), physicalGridFactorInput (commonSitePeriod e k) p (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)))

theorem join_allocated_physical_expansions
    (gl : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) → T → Finset (Fin dim) → LongSpace → ℂ)
    (gg : (∀ a, (e a).Term) → Finset (Fin dim) → GridSpace → ℂ)
    {LL : ℝ≥0} {LG : (∀ a, (e a).Term) → ℝ≥0}
    (hgl : ∀ label i s, LipschitzWith LL (gl label i s))
    (hgg : ∀ k s, LipschitzWith (LG k) (gg k s))
    (hglb : ∀ label i s z, ‖gl label i s z‖ ≤ 1)
    (hggb : ∀ k s z, ‖gg k s z‖ ≤ 1)
    (hlong : AllocatedLongPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW a f p hm gl)
    (hgrid : AllocatedGridPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW e a f p hm gg) :
    ∃ g : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) → T → (∀ a, (e a).Term) → Finset (Fin dim) → LongSpace × GridSpace → ℂ,
      (∀ label i k s, LipschitzWith (LL + LG k) (g label i k s)) ∧
      (∀ label i k s z, ‖g label i k s z‖ ≤ 1) ∧
      AllocatedModelPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW e a f p hm g := by
  obtain ⟨g, hgL, hgb, hgv⟩ := finiteNestedSiteExpansion_product_functions gl gg hgl hgg hglb hggb
  refine ⟨g, hgL, hgb, ?_⟩
  intro v
  exact hgv
    (fun label i => (2 : ℂ) ^ Fintype.card (Finset (Fin dim)) *
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i) (coverSiteCoefficient e)
    (fun s => physicalMaskedFactorInput period p (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)))
    (fun k s => physicalGridFactorInput (commonSitePeriod e k) p (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)))
    _ _ (hlong v) (hgrid v)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period] (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))

variable {K : Type*} [Fintype K] (a : K → ℂ)
variable (f : K → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
variable {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (v : X → (Unit ⊕ Fin dim) → ℤ)

include hp in
theorem allocatedProductChartIdealApproximation_physical :
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f
      (physicalCubeRowSample U d rows p hm v) =
    ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
      allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
        ∏ s, allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period (label s) (f k s)
          (physicalSingleSiteValue U d p hm (fun z => (physicalCubeVertexValue v s z : ℝ))) := by
  unfold allocatedProductChartIdealApproximation
  simp_rw [coveredRowsSiteValue_physical U d p hm hp v]

include hp in
theorem allocatedProductPrefactor_physical_site_error (hR : ∀ j, 0 < R j) (δ : ℝ≥0) (error : ℝ)
    (herr : ∀ y : EuclideanJetLayers U rowTypes,
      ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
          (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
        allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤ error) :
    ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (physicalCubeRowSample U d rows p hm v) -
      ∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
          ∏ s, allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period (label s) (f k s)
            (physicalSingleSiteValue U d p hm (fun z => (physicalCubeVertexValue v s z : ℝ)))‖ ≤ error := by
  rw [← allocatedProductChartIdealApproximation_physical B U b S x y₀ q d period r hr hb o bW a f p hp hm v]
  exact herr _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

structure AllocatedFiniteIdealData {m : ℕ} (α : Type*) (I : Fin m → Type*) (n : Fin m → ℕ) where
  size : ℕ
  coefficient : (Finset α × LayerSamplerAxis I n → Fin size) → ℂ
  factor : (Finset α × LayerSamplerAxis I n → Fin size) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ

abbrev AllocatedFiniteIdealData.Term {m : ℕ} {α : Type*} {I : Fin m → Type*} {n : Fin m → ℕ}
    (F : AllocatedFiniteIdealData α I n) := Finset α × LayerSamplerAxis I n → Fin F.size

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "r" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "hr" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hR : ∀ j, 0 < R j)

def AllocatedFiniteIdealData.Bounds (δ : ℝ≥0) (ε p M : ℝ) (F : AllocatedFiniteIdealData α I n) : Prop :=
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card α) p
    let A := Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    (F.size : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card F.Term : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
        (∑ i, ‖F.coefficient i‖) ≤ A ∧
        (∀ i s v, ‖F.factor i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (F.factor i s)) ∧
        (∀ i s v, (∃ j, 2 * (sourceRadius : ℝ) < |v j|) → F.factor i s v = 0) ∧
        (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period F.coefficient label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset α) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (F.factor i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (F.factor i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW F.coefficient F.factor) ∧
        ∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW F.coefficient F.factor y‖ ≤
            ‖inverseNormalizer‖ * maskCap * (‖cutoff y‖ * ε)

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) *
    (2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) * R j)))) ≤ 1 / 4)

include hperiod hM hm hC hchart hbudget in
theorem exists_allocated_finite_ideal_data
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    ∃ F : AllocatedFiniteIdealData α I n,
      F.Bounds B U b S rowSets x y₀ q d period hb o bW hR δ ε p M := by
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLip, hsupport, hcoeff, hfactor, hmeas, happrox, herr⟩ :=
    exists_allocated_global_masked_ideal_approximation_cutoff B U b S rowSets x y₀ q d period r hr
      hb o bW hperiod hM hm hR C hC hchart hbudget δ hδ hδ1 hε hp hbox hεp hδp
  exact ⟨⟨k, a, f⟩, hk, hcard, ha, hf, hLip, hsupport, hcoeff, hfactor, hmeas, happrox, herr⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem finiteProbability_weightedError_test_le {Ω : Type*} [Fintype Ω]
    (law : FiniteProbabilityWeights Ω) (error : Ω → ℂ) (D : Ω → ℝ)
    {c M : ℝ} (hc : 0 ≤ c) (hpoint : ∀ z, ‖error z‖ ≤ c * D z)
    (hD : law.mean D ≤ M) :
    law.mean (fun z => ‖error z‖) ≤ c * M ∧
    ∀ φ : Ω → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
      ‖law.complexMean (fun z => error z * φ z)‖ ≤ c * M := by
  have hmean : law.mean (fun z => ‖error z‖) ≤ c * M :=
    (law.mean_mono hpoint).trans ((law.mean_const_mul c D).le.trans
      (mul_le_mul_of_nonneg_left hD hc))
  refine ⟨hmean, ?_⟩
  intro φ hφ
  apply (law.norm_complexMean_le_mean_norm _).trans
  apply (law.mean_mono (g := fun z => ‖error z‖) _).trans hmean
  intro z
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hφ z) (norm_nonneg _)).trans_eq (mul_one _)

theorem selectedResidue_weightedError_test_le {K X : Type*} [Fintype K] [Fintype X]
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern K X stride))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (error : (K × X → ℤ) → ℂ) (D : (K × X → ℤ) → ℝ)
    {c M : ℝ} (hc : 0 ≤ c) (hpoint : ∀ z, ‖error z‖ ≤ c * D z)
    (hD : selectedResidueDensityMass stride cells V D ≤ M) :
    selectedResidueDensityMass stride cells V (fun z => ‖error z‖) ≤ c * M ∧
    ∀ φ : (K × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
      ‖∑' z, ((selectedResidueSmoothPMF stride cells V hV hZ z).toReal : ℂ) *
        (error z * φ z)‖ ≤ c * M := by
  have hmean : (selectedResidueFiniteLaw stride cells V hV hZ).mean (fun z => D z.val) ≤ M := by
    rw [selectedResidueFiniteLaw_densityMass]
    exact hD
  obtain ⟨hbound, htest⟩ := finiteProbability_weightedError_test_le
    (selectedResidueFiniteLaw stride cells V hV hZ) (fun z => error z.val) (fun z => D z.val)
    hc (fun z => hpoint z.val) hmean
  rw [selectedResidueFiniteLaw_densityMass stride cells V hV hZ (fun z => ‖error z‖)] at hbound
  refine ⟨hbound, ?_⟩
  intro φ hφ
  have h := htest (fun z => φ z.val) (fun z => hφ z.val)
  rw [selectedResidueFiniteLaw_complexMean stride cells V hV hZ (fun z => error z * φ z)] at h
  exact h

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin dim)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q : ℕ) (δ : ℝ≥0)

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "actual" => allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
  (allocatedPhysicalLongIdeal B U b hR S rowSets δ)

theorem allocatedProductIdealError_sampled
    {X : Type*} [Fintype X]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride))
    (V : Option (Fin dim) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (P : EuclideanJetLayers U rowTypes → ℂ) {A ε M : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (herr : ∀ y, ‖actual y - P y‖ ≤ amp * A * (‖cutoff y‖ * ε))
    (hcutoff : selectedResidueDensityMass stride cells V
      (fun z => amp * ‖cutoff (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z))‖) ≤ M) :
    selectedResidueDensityMass stride cells V (fun z =>
      ‖actual (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)) -
        P (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z))‖) ≤ (A * ε) * M ∧
    ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
      ‖∑' z, ((selectedResidueSmoothPMF stride cells V hV hZ z).toReal : ℂ) *
        ((actual (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)) -
          P (physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z))) * φ z)‖ ≤ (A * ε) * M := by
  let sample := fun z : Option (Fin dim) × X → ℤ => physicalCubeRowSample U d rows p hm (standardPhysicalCubeOutput z)
  let error := fun z => actual (sample z) - P (sample z)
  have hpoint (z : Option (Fin dim) × X → ℤ) : ‖error z‖ ≤ (A * ε) * (amp * ‖cutoff (sample z)‖) := by
    apply (herr (sample z)).trans_eq
    ring
  exact selectedResidue_weightedError_test_le stride cells V hV hZ error
    (fun z => amp * ‖cutoff (sample z)‖) (mul_nonneg hA hε) hpoint hcutoff

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin dim)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset (Fin dim) // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin dim) // t ∈ rowSets j} → Finset (Fin dim))).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset (Fin dim) // t ∈ rowSets j} → Finset (Fin dim))) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset (Fin dim) // t ∈ rowSets j} → Finset (Fin dim))) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset (Fin dim) // t ∈ rowSets j} → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset (Fin dim) // t ∈ rowSets j} → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin dim)) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hperiod hM hm hR hC hchart hbudget in
theorem exists_allocated_global_masked_ideal_approximation_sampled
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card (Fin dim)) p
    let A := Real.exp ((Fintype.card (Finset (Fin dim)) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin dim) × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset (Fin dim)) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset (Fin dim) × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset (Fin dim) × LayerSamplerAxis I n → Fin k) → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, 2 * (sourceRadius : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset (Fin dim)) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        (∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * (‖cutoff y‖ * ε)) ∧
        ∀ {X : Type*} [Fintype X] (pPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hPoly : ∀ j e, coefficients (pPoly j) e ∈ U j)
          (stride : X → ℕ) (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride))
          (V : Option (Fin dim) × X → ℝ) (hV : ∀ z, 0 < V z)
          (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z) {T : ℝ},
          selectedResidueDensityMass stride cells V
            (fun z => ‖inverseNormalizer‖ * ‖cutoff (physicalCubeRowSample U d rows pPoly hPoly (standardPhysicalCubeOutput z))‖) ≤ T →
          selectedResidueDensityMass stride cells V
            (fun z => ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (physicalCubeRowSample U d rows pPoly hPoly (standardPhysicalCubeOutput z)) - allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f (physicalCubeRowSample U d rows pPoly hPoly (standardPhysicalCubeOutput z))‖) ≤ (maskCap * ε) * T ∧
          ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
            ‖∑' z, ((selectedResidueSmoothPMF stride cells V hV hZ z).toReal : ℂ) *
              ((allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (physicalCubeRowSample U d rows pPoly hPoly (standardPhysicalCubeOutput z)) - allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f (physicalCubeRowSample U d rows pPoly hPoly (standardPhysicalCubeOutput z))) * φ z)‖ ≤ (maskCap * ε) * T := by
  intro sourceRadius cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, hcoeff, hfactor, hmfactor, hP, herr⟩ :=
    exists_allocated_global_masked_ideal_approximation_cutoff B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR C hC hchart hbudget δ hδ hδ1 hε hp hbox hεp hδp
  refine ⟨k, hk, hcard, a, f, ha, hf, hLf, hs, hcoeff, hfactor, hmfactor, hP, herr, ?_⟩
  intro X _ pPoly hPoly stride cells V hV hZ T hcutoff
  exact allocatedProductIdealError_sampled B U b S rowSets o hb bW d r hr hR x y₀ q δ
    pPoly hPoly stride cells V hV hZ _
    (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (coefficientDeckPeriodCap_nonneg rowTypes E period))
    hε.le herr hcutoff

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem finite_weighted_window_norm_mono {A V : Type*} [Fintype A]
    (weight : A → ℝ) (hweight : ∀ a, 0 ≤ weight a) (window : Finset V)
    (F G : A → V → ℂ) (volume : ℝ) (hvolume : 0 ≤ volume) {c : ℝ}
    (hpoint : ∀ a v, v ∈ window → ‖F a v‖ ≤ c * ‖G a v‖) :
    (∑ a, weight a * ((∑ v ∈ window, ‖F a v‖) / volume)) ≤
      c * ∑ a, weight a * ((∑ v ∈ window, ‖G a v‖) / volume) := by
  calc
    _ ≤ ∑ a, weight a * ((∑ v ∈ window, c * ‖G a v‖) / volume) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v hv => hpoint a v hv)) hvolume)
        (hweight a)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum]
      ring

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin dim)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable {X : Type*} [Fintype X]
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j e, coefficients (p j) e ∈ U j)
variable (stride N : X → ℕ) (hs : ∀ t, 0 < stride t) (hN : ∀ t, 0 < N t)
variable (modulus : ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value) (base : X → ℤ)
variable {W τ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "H" => trimmedSpatialRootScale τ N stride
local notation "T" => trimmedSpatialSlopeScale W τ N stride
local notation "envelope" => referenceJetEnvelopeWidths (q := dim) stride H
local notation "volume" => (∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i)
local notation "factor" => ((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X)
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "point" => physicalCubeRowSample U d rows p hm
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride))

local notation "principalTuples" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S)

include hs hN hW hτ in
theorem allocatedProductIdealError_recentered_mass
    (hR : ∀ j, 0 < R j) (q : ℕ) (δ : ℝ≥0)
    (P : principalTuples → EuclideanJetLayers U rowTypes → ℂ)
    {A ε M ξ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (hrows : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t)
    (href : ∀ cell : ColumnResiduePattern (Option (Fin dim)) X stride,
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {cell} envelope z,
        selectedResidueDensityMass stride {cell} envelope
          (fun z => amp * ‖cutoff (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ M)
    (herr : ∀ y₀ y,
      ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y - P y₀ y‖ ≤ amp * A * (‖cutoff y‖ * ε)) :
    (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mean
      (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ) B U b S X modulus stride
        wholeReference x N base cells point
        (fun y₀ y => allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
          (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y - P y₀ y)) ≤ (A * ε) * (factor * M) := by
  let F : principalTuples → EuclideanJetLayers U rowTypes → ℂ := fun y₀ y =>
    allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
      (allocatedPhysicalLongIdeal B U b hR S rowSets δ) y - P y₀ y
  let cutoffF : principalTuples → EuclideanJetLayers U rowTypes → ℂ := fun _ y => ((amp * ‖cutoff y‖ : ℝ) : ℂ)
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
  have hpoint (y₀ : principalTuples) (y : EuclideanJetLayers U rowTypes) :
      ‖F y₀ y‖ ≤ (A * ε) * ‖cutoffF y₀ y‖ := by
    dsimp only [F, cutoffF]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply (herr y₀ y).trans_eq
    ring
  have hvolume : 0 < volume := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim)
      (trimmedSpatial_scales_pos hW hτ N stride t (hN t) (hs t)).1
      (trimmedSpatial_scales_pos hW hτ N stride t (hN t) (hs t)).2
      (Nat.cast_pos.mpr S.positive) i))
  have hlocal (y₀ : principalTuples) :
      allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ) B U b S X modulus stride
        wholeReference x N base cells point F y₀ ≤
      (A * ε) * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ) B U b S X modulus stride
        wholeReference x N base cells point cutoffF y₀ := by
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride wholeReference x base
      (principalResidueLabel (residueRefinedPeriod modulus stride) y₀)
    exact finite_weighted_window_norm_mono
      (fun a : cells => selectedResidueCellWeight stride cells V a)
      (fun a => selectedResidueCellWeight_nonneg stride cells V a) (spatialWindow H 4)
      (fun a v => F y₀ (point (reconstruct a.val v)))
      (fun a v => cutoffF y₀ (point (reconstruct a.val v))) volume hvolume.le
      (fun a v _ => hpoint y₀ (point (reconstruct a.val v)))
  have hmean := law.mean_mono hlocal
  rw [law.mean_const_mul] at hmean
  have hmass := allocatedNormalizedCutoff_recentered_mass B U b S rowSets o hb bW d r hr p hm
    stride N hs hN modulus wholeReference x base hW hτ hξ cells hZ hrows hscale href
  exact hmean.trans (mul_le_mul_of_nonneg_left hmass (mul_nonneg hA hε))

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedReferenceEnvelopeSampling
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
  AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
omit [NeZero q] in
theorem allocated_residue_site_reference_envelope_error :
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
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    let envelope := referenceJetEnvelopeWidths (q := dim) stride (trimmedSpatialRootScale ρ N stride)
    ∀ (base : X → ℤ) (cell : ColumnResiduePattern (Option (Fin dim)) X stride)
      (r : AllocatedPositiveResidue (dim := dim) B U b S q),
    let error := allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
      hb o bW d q (witnesses r).representative (witnesses r).positive (allocatedActiveGrid B U b S) f
      (allocatedActiveSiteApproximation B U b S rowSets (witnesses r).expansion)
      (allocatedActiveNaturalVolume B U b S rowSets)
    (0 < ∑' z, selectedResidueSmoothWeight stride {cell} envelope z) ∧
      selectedResidueDensityMass stride {cell} envelope
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
          (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖)
        ≤ mass + 2 * δFourier + ε := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP
    mass envelope base cell r error
  have hN (t : X) : (0 : ℝ) < N t := (Real.exp_pos _).trans_le (hsize₁ t)
  have hEnvelope (z : Option (Fin dim) × X) : 0 < envelope z := by
    change 0 < referenceJetEnvelopeWidths stride (trimmedSpatialRootScale ρ N stride) z
    rw [referenceJetEnvelopeWidths_trimmed stride N hs ρ z]
    exact mul_pos (mul_pos (by norm_num) hρ) (hN z.2)
  have hWidth (z : Option (Fin dim) × X) : ρ * (N z.2 : ℝ) ≤ envelope z := by
    change ρ * (N z.2 : ℝ) ≤ referenceJetEnvelopeWidths stride (trimmedSpatialRootScale ρ N stride) z
    rw [referenceJetEnvelopeWidths_trimmed stride N hs ρ z]
    nlinarith [mul_pos hρ (hN z.2)]
  have hp' (j : Fin m) : DegreeLE (1 : X → ℕ) (j.val + 1)
      (translate (fun t => (base t : ℝ)) (p j)) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ _ (hp j)
  have hrank' (j : Fin m) : HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁
      (U j) (translate (fun t => (base t : ℝ)) (p j)) :=
    (hasLayerSamplingRank_translate_iff _ _ _ _ _ _ (hp j)).mpr (hrank j)
  have hc := @hWitness r
  dsimp only [AllocatedResidueSiteSampling] at hc
  obtain ⟨hZ, hbound⟩ := @hc K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb
    (hmask (witnesses r).representative) hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _
    (fun j => translate (fun t => (base t : ℝ)) (p j)) hp'
    (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hmp j))
    stride hs R₁ S₀ ρ ε hS hSP hρ hε hρP hεP hstride (fun t => (N t : ℝ))
    hsize₁ hrank' hR₁ {cell} (Finset.singleton_nonempty cell) envelope hEnvelope hWidth
    δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  refine (le_of_eq ?_).trans hbound
  apply congrArg (selectedResidueDensityMass stride {cell} envelope)
  funext z
  exact congrArg (fun v => ‖error v‖)
    (physicalCubeRowSample_translate U d (rows) p hmp base (standardPhysicalCubeOutput z)).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedRefinedCoverMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "tuples" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  sides (allocatedPrincipalSides_pos B U b S)
local notation "tupleType" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides
local notation "vars" => LayerSamplerVariables G I n B

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (modulus refined : ℕ) [NeZero refined] (hdiv : modulus ∣ refined)
variable (hperiod : ∀ j : Fin m,
  integerScalarLattice {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)}
    (modulus : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1)
    (Subtype.val : {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)} →
      Finset (Fin dim))).mulVecLin.range)
variable (f : ((Σ a : {a : LayerSamplerAxis I n // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) ((Sigma.fst (Subtype.val a)).val + 1)}) → ℝ) → ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S refined) →
  AllocatedResidueSiteWitness (dim := dim) B U b S refined r.val)

local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)
local notation "target" => allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
local notation "conditionalError" r => allocatedSelectedConditionalError (O := rowTypes)
  B U b hR hσ S x (rows) hb o bW d refined
  (AllocatedResidueSiteWitness.representative (witnesses r))
  (AllocatedResidueSiteWitness.positive (witnesses r))
  (allocatedActiveGrid B U b S) f
  (allocatedActiveSiteApproximation B U b S rowSets (AllocatedResidueSiteWitness.expansion (witnesses r)))
  (allocatedActiveNaturalVolume B U b S rowSets)

include hdiv hperiod f

theorem allocatedRefinedCover_selected_reconstruction_error
    {X : Type*} [Fintype X]
    (reference : labels → tupleType)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option vars) X stride))
    (V₀ : Option vars × X → ℝ) (hV₀ : ∀ z, 0 < V₀ z)
    (hZ₀ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z)
    (H : X → ℝ) (hH : ∀ t, 0 < H t)
    (T : X → ℝ) {W L : ℝ} (hL : L ≠ 0) (hRatio : ∀ t, H t = (1 + W) * T t)
    (hA : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) L i)
    (hrows : ∀ t, Fintype.card (Option vars) * allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t)
    (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U rowTypes)
    (weight : labels → cells → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    {C Z : ℝ} (hC : 0 ≤ C) (hZ : 0 < Z)
    (hw : ∀ r a v, v ∈ spatialWindow H 4 → ‖weight r a v‖ ≤
      C / (∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) L i))
    (ε : labels → ℝ)
    (hsampled : ∀ (a : cells) (r : AllocatedPositiveResidue (dim := dim) B U b S refined),
      let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r.val)
      let dirs := allocatedPhysicalCubeDirections B U b S x (reference r.val)
      let cell := columnResiduePattern stride (standardPhysicalCubeFrame
        (physicalCubeRootDifferences root dirs 0 (boundedColumnResidueRepresentative stride a.val)))
      let V := referenceJetEnvelopeWidths (q := dim) stride H
      (0 < ∑' z, selectedResidueSmoothWeight stride {cell} V z) ∧
      selectedResidueDensityMass stride {cell} V (fun z =>
        ‖(conditionalError r) (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ ε r.val) :
    let reconstruct := fun r (a : cells) => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
      (allocatedPhysicalCubeDirections B U b S x (reference r)) base
      (boundedColumnResidueRepresentative stride a.val) stride
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    ‖((tuples).complexMean (fun y => ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ∑ v ∈ spatialWindow H 4, weight (principalResidueLabel refined y) a v *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
            hb o bW d y modulus f (point (reconstruct (principalResidueLabel refined y) a v)) : ℂ)) -
      ((tuples).fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a v)))) / (Z : ℂ)‖ ≤
      (C * factor * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε) / Z := by
  intro reconstruct factor
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) L i
  let E := C * factor * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε
  have hcancel : (C / A) * ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin dim) × X) *
      (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := dim) stride H) i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) = C * factor := by
    rw [referenceJetEnvelope_anisotropic_volume stride hs H T hL hRatio]
    change (C / A) * (factor * A) = C * factor
    field_simp [show A ≠ 0 from hA.ne']
  have heach (a : cells) := (allocatedRefinedCover_reconstruction_error
    B U b hR hσ S x hb o bW d modulus refined hdiv hperiod f witnesses reference
    stride hs base (fun _ => a.val) H hH hrows hscale point
    (fun r => weight r a) (div_nonneg hC hA.le) (fun r => hw r a) ε (hsampled a)).trans_eq
      (congrArg (fun c => c * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε) hcancel)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [(tuples).complexMean_sum, ((tuples).fiberLaw (principalResidueLabel refined)).complexMean_sum]
  simp_rw [FiniteProbabilityWeights.complexMean_mul_left]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ a : cells, ‖(selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ((tuples).complexMean (fun y => ∑ v ∈ spatialWindow H 4,
          weight (principalResidueLabel refined y) a v *
            (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
              hb o bW d y modulus f (point (reconstruct (principalResidueLabel refined y) a v)) : ℂ)) -
        ((tuples).fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a v))))‖ := norm_sum_le _ _
    _ ≤ ∑ a : cells, selectedResidueCellWeight stride cells V₀ a * E := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (selectedResidueCellWeight_nonneg _ _ _ a)]
      exact mul_le_mul_of_nonneg_left (heach a) (selectedResidueCellWeight_nonneg _ _ _ a)
    _ = E := by
      rw [← Finset.sum_mul, selectedResidueCellWeight_sum stride cells V₀ hV₀ hZ₀, one_mul]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedOriginalCommonSampling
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
variable {p c P e Eraw Esite w v : ℝ}

local notation "cutoff" => allocatedRefinedPeriodCutoff m P
local notation "cutoffLog" => allocatedRefinedPeriodLog m P + 1
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p c P e Eraw
local notation "sourceParameter" => allocatedCommonRefinedSourceLog m p c P e Eraw Esite
local notation "scalarEnvelope" => canonicalScalarSourceEnvelope m cutoff
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter w v Esite
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter w v Esite
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

theorem exists_original_common_period_sampling
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e)
    (hEraw : 0 ≤ Eraw) (hEsite : 0 ≤ Esite)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r, allocatedActiveSiteBounds B U b S rowSets scalarEnvelope pointTolerance Λ
        sitePeriods (witnesses q r).expansion) ∧
      ∀ q r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) δ := by
  have hcutoffLog : 0 ≤ cutoffLog := by
    unfold allocatedRefinedPeriodLog
    positivity
  have hcutoff := (allocatedRefinedPeriodCutoff_bounds m hP).2
  obtain ⟨_, hpSource, _, _, _, _, _, hSourceLog, _, _, _⟩ :=
    allocatedCommonRefinedSourceLog_bounds m hp hc hP he hEraw hEsite
  have hsize := allocatedCommonScale_cutoff_window (G := G) B U b hR hσ
    hdimSmall hp hc hP he hEraw
  have hblocks := allocatedUniformBlocks_spectrum_bound B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hBlocks
  have hgamma (a : activeAxes) : principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤
        LayerSamplerScale.value S :=
    principalProfileSize_le_natScale (hR _).le (hR1 _) _
      (LayerSamplerScale.value S) (LayerSamplerScale.positive S)
  exact exists_allocated_uniform_period_sampling_of_sizes B U b hR hσ S
    (fun q : AllocatedRefinedPeriodIndex m P => (q.val : ℕ)) cutoff sitePeriods
    hcutoffLog hcutoff hSourceLog hw hv hEsite hdimSmall
    (hvars.trans hpSource) (fun j => (hI j).trans hpSource) (fun j => (hn j).trans hpSource)
    (allocatedRefinedPeriodIndex_power m hP)
    (fun q => (Nat.mul_le_mul_left _ q.property).trans hsize)
    hgamma (fun _ => rfl) (fun a => hblocks (ig a.val))

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem original_common_period_scale_upper
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e)
    (hEraw : 0 ≤ Eraw) (hEsite : 0 ≤ Esite) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp c) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp c) :
    ((LayerSamplerScale.value S) : ℝ) ≤ Real.exp sourceParameter := by
  obtain ⟨_, _, _, _, _, _, _, _, hscale, _, _⟩ :=
    allocatedCommonRefinedSourceLog_bounds m hp hc hP he hEraw hEsite
  have hupper := allocatedCommonScale_upper (G := G) B U b hR hσ rows
    (by simpa only [Fintype.card_fin] using hdimSmall) (fun _ => Subtype.val_injective)
    hp hc hP he hEraw hvars hI hn hRi hσi
  exact hupper.trans (Real.exp_le_exp.mpr hscale)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedMaskedFactorBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ)

local notation "single" => (fun _ : Fin m => Unit)
local notation "quarter" => (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d quarter

local notation "coordinates" => (fun w : MixedCoveredJetSource I single E n d =>
  allocatedFullMixedSiteValue (R := R) U b (fun j => mixedArrayRegroup _ _ _ ((Prod.fst w) j) ()))
local notation "buffered" => bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value) r hr

theorem allocatedMaskedSiteChartFactor_normalized
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    (w : MixedCoveredJetSource I single E n d) (hw : w ∈ region) :
    allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f (chart w) =
      (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) *
        buffered f (coordinates w) := by
  rw [allocatedMaskedSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hw]
  simp only [Complex.ofReal_one, one_mul, allocatedBufferedMixedSiteFactor]
  split_ifs <;> simp

theorem exists_allocated_masked_normalized_factor
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    ∃ F : (LayerSamplerAxis I n → ℝ) → ℂ,
      (∀ z, ‖F z‖ ≤ 1) ∧
      LipschitzWith (L + Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) F ∧
      HasCompactSupport F ∧
      (∀ z, F z = (normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr z : ℂ) *
        f (coordinateZeroProjection (allocatedGridAxis (I := I) U b S.value) z)) ∧
      ∀ label (w : MixedCoveredJetSource I single E n d), w ∈ region →
        allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f (chart w) =
          (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) * F (coordinates w) := by
  refine ⟨buffered f, bufferedCoordinateProjection_norm_le _ r hr f hf1,
    bufferedCoordinateProjection_lipschitz _ r hr f hf hf1,
    bufferedCoordinateProjection_hasCompactSupport _ r hr f, fun _ => rfl, ?_⟩
  exact fun label w hw => allocatedMaskedSiteChartFactor_normalized B U b S o hb bW d r hr period label f w hw

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedMaskedSiteChartFactor_enlarge
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    (Ω : ∀ j, Unit → Set (EuclideanSpace ℝ (J j)))
    (hquarter : ∀ j t, standardLatticeClosedQuarterBox (J j) ⊆ Ω j t)
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)) :
    allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f =
      restrictedComplexChartDensity chart (mixedCoveredJetRegion U o b d Ω) 1 (fun w =>
        if mixedCoveredSiteResidue d period w = label then buffered f (coordinates w) else 0) := by
  unfold allocatedMaskedSiteChartFactor
  apply restrictedComplexChartDensity_enlarge chart region _
    (mixedCoveredJetRegion_mono U o b d hquarter) (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)
  intro w hw
  have hbuf : buffered f (coordinates w) ≠ 0 := by
    intro hzero
    apply hw
    dsimp only
    split_ifs <;> simp_all [allocatedBufferedMixedSiteFactor]
  exact allocatedBufferedMixedSiteFactor_nonzero_mem_quarter B U b S r hr f hR o d w hbuf C hC hchart hbudget

include hR hC hchart hbudget in
theorem allocatedMaskedSiteChartFactor_smallBox
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    (w : MixedCoveredJetSource I single E n d)
    (hw : w ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeSmallBox (J j))) :
    allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f (chart w) =
      (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) * buffered f (coordinates w) := by
  rw [allocatedMaskedSiteChartFactor_enlarge B U b S o hb bW d r hr period hR C hC hchart hbudget label f
    (fun j (_ : Unit) => standardLatticeSmallBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) (fun _ _ => Set.Subset.rfl)]
  rw [restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Set.Subset.rfl)) hw]
  simp only [Complex.ofReal_one, one_mul]
  split_ifs <;> simp

include hR hC hchart hbudget in
theorem allocatedMaskedPhysicalSite_normalized
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (u : X → ℝ)
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    (w : MixedCoveredJetSource I single E n d)
    (hw : w ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeSmallBox (J j)))
    (hphysical : chart w = BooleanCubeKernel.physicalSingleSiteValue U d p hm u) :
    allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f
        (BooleanCubeKernel.physicalSingleSiteValue U d p hm u) =
      (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) *
        (normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr (coordinates w) : ℂ) *
        f (allocatedNormalizedMixedSiteValue B U b S
          (fun j => mixedArrayRegroup _ _ _ ((Prod.fst w) j) ())) := by
  rw [← hphysical, allocatedMaskedSiteChartFactor_smallBox B U b S o hb bW d r hr period hR C hC hchart hbudget label f w hw]
  rw [bufferedCoordinateProjection, allocatedFullMixedSiteValue_projection, mul_assoc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]

abbrev MaskedSiteResidueIndex (n : Fin m → ℕ) (E : Fin m → Type*) :=
  (Σ j, Fin (n j)) ⊕ (Σ j, E j)

noncomputable def mixedCoveredSiteResidueIntegers
    (w : MixedCoveredJetSource I (fun _ => Unit) E n d) : MaskedSiteResidueIndex n E → ℤ
  | .inl ⟨j, i⟩ => (w.1 j).2 i ()
  | .inr ⟨j, i⟩ => (w.2 j () i).val

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J
local notation "RI" => MaskedSiteResidueIndex n E
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))

theorem exists_allocated_masked_ambient_factor
    (hR : ∀ j, 0 < R j) (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    let Lbuf := L + Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)
    let Lout := max (Lbuf * (K * ∑ j, Cforward j * Fintype.card (J j))) (2 * period)
    ∃ g : (RI → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ,
      LipschitzWith Lout g ∧ (∀ z, ‖g z‖ ≤ 1) ∧
      ∀ w : MixedCoveredJetSource I single E n d, w ∈ region →
        g ((fun i => (((mixedCoveredSiteResidueIntegers d w i : ℝ) / period : ℝ) : UnitAddCircle)),
          coveredJetAmbientTorus U d (chart w)) =
          allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f (chart w) / 4 := by
  intro Lbuf Lout
  let F := bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value) r hr f
  let decode := fun a : RI → ZMod period =>
    ((fun j i => a (.inl ⟨j,i⟩)), (fun j i => a (.inr ⟨j,i⟩)))
  let raw := fun a : RI → ZMod period => fun v : ambient → ℝ =>
    if decode a = label then F (allocatedFullAmbientSiteCoordinates (R := R) U b o v) else 0
  have hFl : LipschitzWith Lbuf F := bufferedCoordinateProjection_lipschitz _ r hr f hf hf1
  have hFb : ∀ z, ‖F z‖ ≤ 1 := bufferedCoordinateProjection_norm_le _ r hr f hf1
  have hraw (a) : LipschitzWith (Lbuf * (K * ∑ j, Cforward j * Fintype.card (J j))) (raw a) := by
    dsimp only [raw]
    split_ifs
    · exact hFl.comp (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR Cforward hforward K hK)
    · apply LipschitzWith.of_dist_le_mul
      intro v w
      simp only [dist_self]
      positivity
  have hrawb (a) (v) : ‖raw a v‖ ≤ 1 := by
    dsimp only [raw]
    split_ifs
    · exact hFb _
    · simp only [norm_zero, zero_le_one]
  obtain ⟨g₀, hg₀, hgb, hgv⟩ := exists_residue_quarter_extension (fun _ : RI => period)
    (period : ℝ≥0) (Lbuf * (K * ∑ j, Cforward j * Fintype.card (J j))) (fun _ => le_rfl) raw hraw hrawb
  refine ⟨fun z => g₀ z / 4, lipschitz_complex_div_four g₀ Lout hg₀,
    fun z => complex_div_four_norm_le (hgb z), ?_⟩
  intro w hw
  rw [coveredJetAmbientTorus_chart U b hb o bW d w]
  have hsmall : ∀ i, |mixedJetAmbientPoint U b o w.1 i| ≤ 1 / 4 := by
    rintro ⟨j, t, i⟩
    exact (hw j (mem_univ j) t (mem_univ t)).1 i
  have hv := hgv (fun i => (mixedCoveredSiteResidueIntegers d w i : ZMod period))
    (mixedJetAmbientPoint U b o w.1) hsmall
  have hc : (residueTuplePoint (fun _ : RI => period)
      (fun i => (mixedCoveredSiteResidueIntegers d w i : ZMod period))) =
      (fun i => (((mixedCoveredSiteResidueIntegers d w i : ℝ) / period : ℝ) : UnitAddCircle)) := by
    funext i
    exact ZMod.toAddCircle_intCast _
  rw [hc] at hv
  dsimp only
  rw [hv]
  congr 1
  rw [allocatedMaskedSiteChartFactor_normalized B U b S o hb bW d r hr period label f w hw]
  dsimp only [raw]
  rw [allocatedFullAmbientSiteCoordinates_point]
  have hdecode : decode (fun i => (mixedCoveredSiteResidueIntegers d w i : ZMod period)) =
      mixedCoveredSiteResidue d period w := by
    apply Prod.ext
    · rfl
    · funext j i
      exact Int.cast_natCast _
  rw [hdecode]
  change (if mixedCoveredSiteResidue d period w = label then F _ else 0) =
    (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) * F _
  split_ifs <;> simp only [one_mul, zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem bufferedCoordinateProjection_lipschitz_uniform
    {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P]
    (r : ℝ≥0) (hr : 0 < r) (hr1 : 1 ≤ r)
    (f : (D → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    LipschitzWith (L + Fintype.card D * normalizedSiteCutoffBound)
      (bufferedCoordinateProjection P r hr f) := by
  apply (bufferedCoordinateProjection_lipschitz P r hr f hf hf1).weaken
  apply add_le_add le_rfl
  apply div_le_self (by positivity)
  exact (by norm_num : (1 : ℝ≥0) ≤ 2).trans (le_mul_of_one_le_right (by norm_num) hr1)

namespace VectorPolynomial

theorem mixedCoveredSiteResidueLabels_card
    {m : ℕ} (n : Fin m → ℕ) (E : Fin m → Type*) [∀ j, Fintype (E j)]
    (V : Type*) [Fintype V] (period : ℕ) [NeZero period] :
    Fintype.card (V → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) =
      period ^ (((∑ j, n j) + ∑ j, Fintype.card (E j)) * Fintype.card V) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    ZMod.card, Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_mul]

theorem mixedCoveredSiteResidueLabels_card_le_exp
    {m : ℕ} (n : Fin m → ℕ) (E : Fin m → Type*) [∀ j, Fintype (E j)]
    (V : Type*) [Fintype V] (period : ℕ) [NeZero period]
    {P : ℝ} (hp : (period : ℝ) ≤ Real.exp P) :
    (Fintype.card (V → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) : ℝ) ≤
      Real.exp ((((∑ j, n j) + ∑ j, Fintype.card (E j)) * Fintype.card V : ℕ) * P) := by
  rw [mixedCoveredSiteResidueLabels_card n E V period, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg period) hp _).trans_eq (Real.exp_nat_mul _ _).symm

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedGoodKernelIdealFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

def allocatedFiniteIdealInputLog {A : Type*} [Semiring A] (m : ℕ) (D eδ eε : A) : A :=
  (8 * allocatedIdealCoverInputLog m D 0 + 14) + 2 * D + 2 + eδ + eε

theorem allocatedFiniteIdealInputLog_bounds (m : ℕ) {D eδ eε : ℝ}
    (hD : 0 ≤ D) (hδ : 0 ≤ eδ) (hε : 0 ≤ eε) :
    let p := allocatedFiniteIdealInputLog m D eδ eε
    0 ≤ p ∧ (8 * allocatedIdealCoverInputLog m D 0 + 14) + 2 * D + 2 ≤ p ∧
      eδ ≤ p ∧ eε ≤ p := by
  have hbase := (allocatedProductChartLog_bounds m hD (le_refl (0 : ℝ))).2.1
  dsimp only [allocatedFiniteIdealInputLog]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "tuples" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S)

variable {Dgeom cgeom : ℝ}
variable (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim)
  (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type)) Dgeom)
variable (hcgeom : 0 ≤ cgeom)
variable (hIgeom : ∀ j, (Fintype.card (I j) : ℝ) ≤ Dgeom) (hngeom : ∀ j, (n j : ℝ) ≤ Dgeom)
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hCgeom : ∀ j, C j ≤ Real.exp cgeom)
variable (hsmall : ∀ j, R j ≤ allocatedProductChartRadius m Dgeom cgeom)

include hR hM hx hgeom hcgeom hIgeom hngeom hC hchart hCgeom hsmall in
theorem exists_good_kernel_finite_ideal_family (hdim : dim ≤ m + 1)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε eδ eε : ℝ}
    (hε : 0 < ε) (heδ : 0 ≤ eδ) (heε : 0 ≤ eε)
    (hδexp : (δ : ℝ)⁻¹ ≤ Real.exp eδ) (hεexp : ε⁻¹ ≤ Real.exp eε) :
    ∃ t : Fin M,
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (kernelPeriodCandidate (m + 1) t : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (rowTypes j) (kernelPeriodCandidate (m + 1) t : ℤ) ≤
        (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ q : ℕ, ∃ F : tuples → AllocatedFiniteIdealData (Fin dim) I n,
        ∀ y₀, (F y₀).Bounds B U b S rowSets x y₀ q d (kernelPeriodCandidate (m + 1) t)
          hb o bW hR δ ε (allocatedFiniteIdealInputLog m Dgeom eδ eε) (layerKernelIndexBound m M) := by
  have hrows : ∀ j (s : rowTypes j), s.val.card ≤ j.val + 1 :=
    fun j s => (mem_boundedBooleanJetRows (j.val + 1) s.val).mp s.property
  obtain ⟨t, hspatial, hperiod⟩ := goodKernel_periodFamily selection x hx (m + 1) (by omega)
    (fun j : Fin m => j.val + 1) (fun j => by omega) rows (fun _ => Subtype.val_injective) hrows
  refine ⟨t, hspatial, hperiod, ?_⟩
  intro q
  obtain ⟨hp, hboxP, hδP, hεP⟩ := allocatedFiniteIdealInputLog_bounds m hgeom.nonneg heδ heε
  have hbox := allocatedProductIdealSiteRadius_exp_bound B rowSets hgeom (le_refl (0 : ℝ))
    hIgeom hngeom (fun _ => 0) (fun _ => le_rfl) (fun _ => (Real.exp_pos 0).le)
  have hbudget := allocatedProductChartRadius_recovery_budget B rowSets hgeom hcgeom
    hIgeom hngeom C hC hCgeom (fun j => (hR j).le) hsmall
  have hmaskOne : (1 : ℝ) ≤ layerKernelIndexBound m M := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < layerKernelIndexBound m M from pow_pos hM _)
  have hlocal (y₀ : tuples) : ∃ F : AllocatedFiniteIdealData (Fin dim) I n,
      F.Bounds B U b S rowSets x y₀ q d (kernelPeriodCandidate (m + 1) t)
        hb o bW hR δ ε (allocatedFiniteIdealInputLog m Dgeom eδ eε) (layerKernelIndexBound m M) := by
    apply exists_allocated_finite_ideal_data B U b S rowSets x y₀ q d
      (kernelPeriodCandidate (m + 1) t) hb o bW hR hperiod hmaskOne
      (fun j z => allocatedIntegerKernelMask_bound B U b S x rows hM selection hx
        (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) hrows j q _ z)
      C hC hchart hbudget δ hδ hδ1 hε hp
      (hbox.trans (Real.exp_le_exp.mpr hboxP))
      (hεexp.trans (Real.exp_le_exp.mpr hεP)) (hδexp.trans (Real.exp_le_exp.mpr hδP))
  choose F hF using hlocal
  exact ⟨F, hF⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalExponentialCover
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
  AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
theorem allocated_residue_site_reconstructed_comparison :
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
    (modulus : ℕ) (_hdiv : modulus ∣ q)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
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
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∀ (W : ℝ), 0 ≤ W →
    let H := trimmedSpatialRootScale ρ N stride
    let T := trimmedSpatialSlopeScale W ρ N stride
    let outputVolume := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses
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
      (Cweight * factor * (mass + 2 * δFourier + ε)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask modulus hdiv hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP
    mass W hW H T outputVolume point law target reference base cells V₀ hV₀ hZ₀
    hrows hscale weight Cweight Z hCweight hZ hweight reconstruct factor
  have hperiod' (j : Fin m) : integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range :=
    (integerScalarLattice_nat_refinement (rowTypes j) hdiv).trans (hperiod j)
  have hEnvelope := allocated_residue_site_reference_envelope_error B U b hR hσ S q δ witnesses
    hWitness hSampling x hb o bW d f CM Cf hCM hfb hmask hperiod' C V hC hV
    hP₀ hn hdim μ ν p hp hmp stride hs hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hscales (t : X) : 0 < H t ∧ 0 < T t := trimmedSpatial_scales_pos hW hρ N stride t (hN t) (hs t)
  have houtput : 0 < outputVolume := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales t).1 (hscales t).2
      (Nat.cast_pos.mpr S.positive) i))
  have hbound := allocatedRefinedCover_selected_reconstruction_error
    B U b hR hσ S x hb o bW d modulus q hdiv hperiod f witnesses reference
    stride hs base cells V₀ hV₀ hZ₀ H (fun t => (hscales t).1) T
    (Nat.cast_pos.mpr S.positive).ne' (trimmedSpatial_scale_ratio hW N stride) houtput
    hrows hscale point weight hCweight hZ hweight (fun _ => mass + 2 * δFourier + ε)
    (fun a r => hEnvelope base _ r)
  simpa only [FiniteProbabilityWeights.mean_const] using hbound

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
  AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
theorem allocated_residue_site_reconstructed_primitive_comparison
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
    (modulus : ℕ) (_hdiv : modulus ∣ q)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses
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
  have hprevious := allocated_residue_site_reconstructed_comparison B U b hR hσ S q δ witnesses
    hWitness (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask modulus hdiv hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ (physicalIdealErrorShare E 1)
    hS hSP hρ (physicalIdealErrorShare_pos E 1) hρP hεP hstride N hsize₁ hrank hR₁
    (physicalIdealErrorShare E 1) (allocatedSiteErrorFourierInput m p₁ w v)
    (physicalIdealErrorShare_pos E 1) hLF hamb hδL hLip (hfreq.trans heP) (hcoeff.trans heP)
    W hW reference base cells V₀ hV₀ hZ₀ hrows hscale weight Cweight Z hCweight hZ hweight
  have hmass := allocatedSiteSpatial_primitive_error_budget B U b (rows) hrowdim
    (fun _ => Subtype.val_injective) hb bW M₀ q hqM CM Cf C hp₁ hw hvars hI hn₁ hJ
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
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S))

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

variable (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)
variable (href : ∀ u r, principalResidueLabel (residueRefinedPeriod modulus q) (reference u r) = r)
variable (Q : ℝ≥0) (hQ : 1 ≤ Q) (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
  pivotFullImage
    (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
    (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
variable (hmesh : 0 < mesh) {ε : ℝ} (hε : 0 ≤ ε) (hmargin : (3 + 2 * mesh) + 2 * ε ≤ 4)
variable (hsize : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ ε * trimmedSpatialRootScale τ N q t)
variable (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "shiftError" => Fintype.card X *
  ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (8 * mesh + ε)) *
  (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X

local notation "wholeReference" => allocatedSupportedWholeReference (dim := dim) B U b S
  (residueRefinedPeriod modulus q)

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

include hq hN hτ href hQ hratio hbudget hperiod hmesh hε hmargin hsize htest in
theorem allocatedResidueWeightedReference_recenter_supported
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (Z : ℝ) (hZ : 0 < Z) :
    ‖(whole).complexMean
        (allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
          B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile) / (Z : ℂ) -
      (whole).complexMean
        (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)‖ ≤
      shiftError * (whole).mean
        (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x N base cells point profile) / Z := by
  apply allocatedResidueWeightedReference_recenter_error_support <;> try assumption
  intro y hy
  exact allocatedSupportedWholeReference_label B U b S (residueRefinedPeriod modulus q) y hy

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

noncomputable def allocatedRecenteredResidueWeight
    (r : labels) (a : cells) (v : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r
  (allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
    (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus (wholeReference r)) v / (A : ℂ)) *
      test (reconstruct a.val v)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedRecenteredProfileTerm_residue_weight
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple)
    (hwhole : principalResidueLabel refined
      (wholeReference (principalResidueLabel refined y)) = principalResidueLabel refined y) :
    allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile y =
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let r := principalResidueLabel refined y
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r
    ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ window,
        allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells test r a v *
          profile y (point (reconstruct a.val v)) := by
  have hcoarse := principalResidueLabel_eq_of_dvd _ _
    (show modulus ∣ residueRefinedPeriod modulus q from ⟨∏ t, q t, rfl⟩) hwhole
  simp only [allocatedRecenteredProfileTerm, allocatedRecenteredResidueWeight, hcoarse]

theorem allocatedRecenteredResidueWeight_norm_le
    (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (htest : ∀ v, ‖test v‖ ≤ 1)
    (r : labels) (a : cells) (v : X → (Unit ⊕ Fin dim) → ℤ) (hv : v ∈ window) :
    ‖allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells test r a v‖ ≤
      ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X /
      (∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
        (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i) := by
  let H := trimmedSpatialRootScale τ N q
  let T := trimmedSpatialSlopeScale W τ N q
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
  have hscales (t : X) : 0 < H t ∧ 0 < T t := trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)
  have hA : 0 < A := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales t).1 (hscales t).2 (Nat.cast_pos.mpr S.positive) i))
  have hK := allocatedResidueSpatialKernel_norm_le B U b S x X hM selection hx modulus H hW mesh
    (fun t => (hscales t).1) hbudget hmesh hperiod (principalResidueLabel modulus (wholeReference r)) v hv
  dsimp only [allocatedRecenteredResidueWeight]
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
  exact (mul_le_mul_of_nonneg_left (htest _) (div_nonneg (norm_nonneg _) hA.le)).trans
    ((mul_one _).le.trans (div_le_div_of_nonneg_right hK hA.le))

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
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_recentered_primitive_comparison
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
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
  have hprevious := allocated_residue_site_reconstructed_primitive_comparison B U b hR hσ S refined δ witnesses
    hWitness hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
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

theorem allocatedRecenteredProfileTerm_selected_mean
    (law : FiniteProbabilityWeights fullTuple) (r : labels)
    (hlabel : ∀ y, law.weight y ≠ 0 → principalResidueLabel refined y = r)
    (hwhole : principalResidueLabel refined (wholeReference r) = r)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) :
    law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) =
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r
    ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ window,
        allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
          N hW mesh base cells test r a v * law.complexMean (fun y => profile y (point (reconstruct a.val v))) := by
  dsimp only
  have hp (y) (hy : law.weight y ≠ 0) :=
    allocatedRecenteredProfileTerm_residue_weight (τ := τ) (ξ := ξ) B U b S X modulus q wholeReference x hM selection hx
      N hW mesh base cells point test profile y (by rw [hlabel y hy]; exact hwhole)
  have he := law.complexMean_congr_support (fun y hy => by
    simpa only [hlabel y hy] using hp y hy)
  refine he.trans ?_
  rw [FiniteProbabilityWeights.complexMean_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [FiniteProbabilityWeights.complexMean_mul_left]
  congr 1
  simp only [FiniteProbabilityWeights.complexMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro y _
  ring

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
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_original_primitive_comparison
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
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
      B U b hR hσ S x (rows) hb o bW d y modulus f z : ℂ)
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
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial
    Qratio hQratio hratio εshift hεshift hmargin hshiftSize longReference href test htest Z hZ
    profile reconstruct weight cap factor mass shiftError
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hshift := allocatedResidueWeightedReference_recenter_supported (ξ := ξ) B U b S X modulus stride
    longReference x hM selection hx N hW mesh base cells point test
    hs hN hρ href Qratio hQratio hratio hroot hspatial hmesh hεshift hmargin hshiftSize htest profile Z hZ
  have hprevious := allocated_recentered_primitive_comparison B U b hR hσ S stride hs modulus δ witnesses
    hWitness hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcover := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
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
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_original_bounded_comparison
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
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
      B U b hR hσ S x (rows) hb o bW d y modulus f z : ℂ)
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
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial
    Qratio hQratio hratio εshift hεshift hmargin hshiftSize longReference href test htest Z hZ
    profile reconstruct weight cap factor shiftError
  have hprevious := allocated_original_primitive_comparison B U b hR hσ S stride hs modulus δ witnesses
    hWitness hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcomparison := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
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
  have hmass := @hmassPrevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp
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
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_original_exponential_comparison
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
  let mesh := allocatedOriginalCoverMesh m Psp p₁ w v E
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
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
      B U b hR hσ S x (rows) hb o bW d y modulus f z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    ‖(law.complexMean (allocatedResidueWeightedProfileTerm (τ := ρ) (ξ := ξ)
        B U b S x X hM selection hx modulus stride longReference N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      Real.exp (-E) := by
  intro mesh K hK hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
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
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ mesh * H t := by
    simpa only [hentry, Fintype.card_option, Nat.cast_add, Nat.cast_one] using (hgeom t).1
  have hscale (t : X) : 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t := (hgeom t).2
  have hmesh1 : mesh ≤ 1 := by linarith [hmesh.2.1]
  have hrows (t : X) : Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t := by
    have hsmall := mul_le_mul_of_nonneg_right hmesh1 (hH t).le
    nlinarith [hshiftSize t, hH t]
  have hnum := allocatedOriginalCover_error_bound m dim selection
    hPsp hp₁ hw hv hE hM hMP hperiodSp hdimSp hGsp hXsp
    (by exact_mod_cast S.positive) hW hD hWD hZ hZi
  have hEcover : 0 ≤ allocatedOriginalCoverAccuracy Psp E := by
    have := coefficientErrorSpatialLog_nonneg hPsp
    unfold allocatedOriginalCoverAccuracy
    positivity
  have hprevious := allocated_original_bounded_comparison B U b hR hσ S stride hs modulus δ witnesses
    hWitness hp₁ hw hv hEcover hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcomparison := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmesh.1 hroot hspatial
    (Real.toNNReal (1 + D)) hnum.1 hnum.2.1 mesh hmesh.1.le hmesh.2.1 hshiftSize
    longReference href test htest Z hZ
  exact hcomparison.trans hnum.2.2

end Erdos3.VectorPolynomial

end

end OAI
end

