import Conjectures.Erdos.ProgressionsPort.G0139

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCanonicalNormalizer
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

variable (rowSets : Fin m → Finset (Finset α))

local notation "jets" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "siteRadius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

theorem allocatedRowIdealCutoff_complex_mul (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ a, |v a| ≤ (siteRadius : ℝ)) → χ v = 1)
    (z : AllocatedLongJetRows B U b S jets) :
    (∏ s : Finset α, (χ (allocatedRowIdealCoordinates B U b S rowSets z s) : ℂ)) *
      (allocatedPhysicalLongIdeal B U b hR S rowSets δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) =
      (allocatedPhysicalLongIdeal B U b hR S rowSets δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) := by
  by_cases hz : allocatedPhysicalLongIdeal B U b hR S rowSets δ
      (allocatedLongJetRealCoordinates B U b S z) = 0
  · rw [hz, Complex.ofReal_zero, mul_zero]
  · have hp : (∏ s : Finset α, (χ (allocatedRowIdealCoordinates B U b S rowSets z s) : ℂ)) = 1 := by
      apply Finset.prod_eq_one
      intro s _
      rw [hone _ (allocatedRowIdealCoordinates_bound B U b S rowSets hR δ hδ hδ1 z hz s),
        Complex.ofReal_one]
    rw [hp, one_mul]

theorem allocatedRowIdealApproximation_error {T : Type*} [Fintype T]
    (hR : ∀ j, 0 < R j) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ a, |v a| ≤ (siteRadius : ℝ)) → χ v = 1)
    (a : T → ℂ) (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) (ε : ℝ)
    (herr : ∀ v : Finset α → LayerSamplerAxis I n → ℝ,
      ‖(∏ s, (χ (v s) : ℂ)) * (activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ
          (booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α))
            (fun s d => v s d.val)) : ℂ) - ∑ i, a i * ∏ s, f i s (v s)‖ ≤ ε)
    (z : AllocatedLongJetRows B U b S jets) :
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
    ‖(volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
      ∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)‖ ≤ ε ∧
    ‖(physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
      (∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)) / (volume : ℂ)‖ ≤ ε / volume := by
  intro volume
  have hdensity := congrArg Complex.ofReal (allocatedRowIdealCoordinates_density B U b S rowSets hR δ z)
  simp only [Complex.ofReal_mul] at hdensity
  have hcutoff := allocatedRowIdealCutoff_complex_mul B U b S rowSets hR δ hδ hδ1 χ hone z
  dsimp only [allocatedPhysicalLongIdeal] at hdensity hcutoff
  have hpoint := herr (allocatedRowIdealCoordinates B U b S rowSets z)
  rw [← hdensity] at hpoint
  have hproduct : (∏ s : Finset α, (χ (allocatedRowIdealCoordinates B U b S rowSets z s) : ℂ)) *
      ((volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α)) (fun a => R a.1) (fun a => hR a.1) δ
        (allocatedLongJetRealCoordinates B U b S z) : ℂ)) =
      (volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α)) (fun a => R a.1) (fun a => hR a.1) δ
        (allocatedLongJetRealCoordinates B U b S z) : ℂ) := by
    rw [mul_left_comm, hcutoff]
  rw [hproduct] at hpoint
  refine ⟨hpoint, ?_⟩
  have hvolume : 0 < volume := Finset.prod_pos (fun q _ => hR q.1.val.1)
  have hvolumeC : (volume : ℂ) ≠ 0 := by exact_mod_cast hvolume.ne'
  calc
    _ = ‖((volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α)) (fun a => R a.1) (fun a => hR a.1) δ
          (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
        ∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)) / (volume : ℂ)‖ := by
      congr 1
      field_simp [hvolumeC]
    _ = _ := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvolume]
    _ ≤ _ := div_le_div_of_nonneg_right hpoint hvolume.le

theorem exists_allocated_row_ideal_site_approximation (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (siteRadius : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let radius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let C : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * radius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)) (Fintype.card α) p
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + C) (f i s)) ∧
        (∀ i s v, (∃ d, 2 * (radius : ℝ) < |v d|) → f i s v = 0) ∧
        ∀ z : AllocatedLongJetRows B U b S jets,
          ‖(volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
              (fun a => (Subtype.val : jets a.val.1 → Finset α))
              (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
            ∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)‖ ≤ ε ∧
          ‖(physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
              (fun a => (Subtype.val : jets a.val.1 → Finset α))
              (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
            (∑ i, a i * ∏ s, f i s (allocatedRowIdealCoordinates B U b S rowSets z s)) / (volume : ℂ)‖ ≤ ε / volume := by
  intro radius C Q volume
  obtain ⟨χ, hone, k, hk, hcard, a, f, ha, hf, hLf, hfsupport, herr⟩ :=
    exists_normalized_active_ideal_site_approximation (G := G) (Z := G × Option α) (B := B)
      (O := fun a : LayerSamplerAxis I n => jets a.1)
      hLayer grid (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ hδ
      radius (allocatedProductIdealSiteRadius_pos B rowSets) hε hp hbox hεp hδp
  let alternateUniverse : Finset (Finset α × LayerSamplerAxis I n → Fin k) :=
    @Finset.univ _ (@Pi.instFintype (Finset α × LayerSamplerAxis I n) (fun _ => Fin k)
      (@instDecidableEqProd (Finset α) (LayerSamplerAxis I n) inferInstance
        (fun a b => Classical.propDecidable (a = b)))
      inferInstance (fun _ => Fin.fintype k))
  have huniv : (Finset.univ : Finset (Finset α × LayerSamplerAxis I n → Fin k)) =
      alternateUniverse := by
    ext i
    simp only [alternateUniverse, Finset.mem_univ]
  have hcard' : (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
      Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) := by
    simpa only [Q, Fintype.card_eq_nat_card] using hcard
  refine ⟨k, hk, hcard', a, f, ?_, hf, ?_, hfsupport, ?_⟩
  · calc
      (∑ i, ‖a i‖) = alternateUniverse.sum (fun i => ‖a i‖) := by rw [huniv]
      _ ≤ _ := ha
  · simpa only [Q] using hLf
  · intro z
    refine allocatedRowIdealApproximation_error B U b S rowSets hR δ hδ hδ1 χ hone a f ε ?_ z
    intro v
    rw [huniv]
    exact herr v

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
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)

local notation "single" => (fun _ : Fin m => Unit)
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "factor" => allocatedBufferedSiteChartFactor B U b S o hb bW d r hr

theorem allocatedBufferedSiteChartFactor_on_chart
    (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    (w : MixedCoveredJetSource I single E n d) (hw : w ∈ siteRegion) :
    factor f (siteChart w) = factor (fun _ => 1) (siteChart w) *
      f (allocatedNormalizedMixedSiteValue B U b S (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())) := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  simp only [allocatedBufferedSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _ hinj hw,
    Complex.ofReal_one, one_mul, allocatedBufferedMixedSiteFactor, bufferedCoordinateProjection,
    allocatedFullMixedSiteValue_projection, mul_one]

theorem allocatedBufferedSiteChartFactor_zero_of_cutoff_zero
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (y : EuclideanJetLayers U single)
    (hy : factor (fun _ => 1) y = 0) : factor f y = 0 := by
  by_cases hmem : y ∈ siteChart '' siteRegion
  · obtain ⟨w, hw, rfl⟩ := hmem
    rw [allocatedBufferedSiteChartFactor_on_chart B U b S o hb bW d r hr f w hw, hy, zero_mul]
  · unfold allocatedBufferedSiteChartFactor
    exact restrictedComplexChartDensity_zero _ _ _ _ hmem

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

include hR hC hchart hbudget in
theorem allocatedBufferedRowIdealProduct
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region) :
    (∏ s, factor (f s) (coveredRowsSiteValue rowSets U (chart z) s)) =
      cutoff (chart z) * ∏ s, f s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s) := by
  by_cases hzero : cutoff (chart z) = 0
  · rw [hzero, zero_mul]
    change (∏ s, factor (fun _ => 1) (coveredRowsSiteValue rowSets U (chart z) s)) = 0 at hzero
    obtain ⟨s, hs, hsite⟩ := Finset.prod_eq_zero_iff.mp hzero
    exact Finset.prod_eq_zero hs
      (allocatedBufferedSiteChartFactor_zero_of_cutoff_zero B U b S o hb bW d r hr (f s) _ hsite)
  · have hsites := allocatedProductSiteCutoff_sites_quarter B U b S rowSets o hb bW d r hr
      hR C hC hchart hbudget z hz hzero
    calc
      _ = ∏ s, factor (fun _ => 1) (coveredRowsSiteValue rowSets U (chart z) s) *
          f s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s) := by
        apply Finset.prod_congr rfl
        intro s _
        rw [← mixedCoveredRowsSiteValue_chart rowSets U o b hb bW d z s,
          allocatedBufferedSiteChartFactor_on_chart B U b S o hb bW d r hr (f s) _ (hsites s),
          allocatedRowIdealCoordinates_mixed_value B U b S rowSets d z s]
      _ = _ := Finset.prod_mul_distrib

include hR hC hchart hbudget in
theorem allocatedBufferedRowIdealProduct_error {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (δ : ℝ≥0) (ε : ℝ) (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region)
    (herr : ‖((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ) -
        ∑ k, a k * ∏ s, f k s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s)‖ ≤ ε) :
    ‖cutoff (chart z) * (((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ)) -
      ∑ k, a k * ∏ s, factor (f k s) (coveredRowsSiteValue rowSets U (chart z) s)‖ ≤ ε := by
  have hsum : (∑ k, a k * ∏ s, factor (f k s) (coveredRowsSiteValue rowSets U (chart z) s)) =
      cutoff (chart z) *
        ∑ k, a k * ∏ s, f k s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s) := by
    simp_rw [allocatedBufferedRowIdealProduct B U b S o hb bW d r hr rowSets hR C hC hchart hbudget _ z hz]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_right (allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d r hr _)
    (norm_nonneg _)).trans (by simpa only [one_mul] using herr)

include hR hC hchart hbudget in
theorem exists_allocated_buffered_row_ideal_approximation
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card α) p
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ d, 2 * (sourceRadius : ℝ) < |v d|) → f i s v = 0) ∧
        (∀ i s, Measurable (factor (f i s))) ∧
        (∀ i s y, ‖factor (f i s) y‖ ≤ 1) ∧
        ∀ z : MixedCoveredJetSource I rowTypes E n d, z ∈ region →
          ‖cutoff (chart z) * ((volume : ℂ) *
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ
                (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ)) -
            ∑ i, a i * ∏ s, factor (f i s) (coveredRowsSiteValue rowSets U (chart z) s)‖ ≤ ε := by
  intro sourceRadius cutoffLip Q volume
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLf, hsupport, herr⟩ :=
    exists_allocated_row_ideal_site_approximation B U b S rowSets hR δ hδ hδ1 hε hp hbox hεp hδp
  refine ⟨k, hk, hcard, a, f, ha, hf, hLf, hsupport, ?_, ?_, ?_⟩
  · intro i s
    exact allocatedBufferedSiteChartFactor_measurable B U b S o hb bW d r hr (f i s) (hLf i s) (hf i s)
  · intro i s y
    exact allocatedBufferedSiteChartFactor_norm_le B U b S o hb bW d r hr (f i s) (hf i s) y
  · intro z hz
    apply allocatedBufferedRowIdealProduct_error B U b S o hb bW d r hr rowSets hR C hC hchart hbudget a f δ ε z hz
    simpa only [allocatedPhysicalLongIdeal] using (herr (split z.1).2).1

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
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)

local notation "single" => (fun _ : Fin m => Unit)
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "factor" => allocatedBufferedSiteChartFactor B U b S o hb bW d r hr

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

include hR hC hchart hbudget in
theorem allocatedBufferedRowIdealProduct_error_cutoff {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (δ : ℝ≥0) (ε : ℝ) (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region)
    (herr : ‖((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ) -
        ∑ k, a k * ∏ s, f k s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s)‖ ≤ ε) :
    ‖cutoff (chart z) * (((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ)) -
      ∑ k, a k * ∏ s, factor (f k s) (coveredRowsSiteValue rowSets U (chart z) s)‖ ≤ ‖cutoff (chart z)‖ * ε := by
  have hsum : (∑ k, a k * ∏ s, factor (f k s) (coveredRowsSiteValue rowSets U (chart z) s)) =
      cutoff (chart z) *
        ∑ k, a k * ∏ s, f k s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s) := by
    simp_rw [allocatedBufferedRowIdealProduct B U b S o hb bW d r hr rowSets hR C hC hchart hbudget _ z hz]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left herr (norm_nonneg _)

include hR hC hchart hbudget in
theorem exists_allocated_buffered_row_ideal_approximation_cutoff
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (allocatedProductIdealSiteRadius (G := G) B rowSets : ℝ) ≤ Real.exp p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let sourceRadius : ℝ≥0 := allocatedProductIdealSiteRadius (G := G) B rowSets
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * sourceRadius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1)) (Fintype.card α) p
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ d, 2 * (sourceRadius : ℝ) < |v d|) → f i s v = 0) ∧
        (∀ i s, Measurable (factor (f i s))) ∧
        (∀ i s y, ‖factor (f i s) y‖ ≤ 1) ∧
        ∀ z : MixedCoveredJetSource I rowTypes E n d, z ∈ region →
          ‖cutoff (chart z) * ((volume : ℂ) *
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ
                (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ)) -
            ∑ i, a i * ∏ s, factor (f i s) (coveredRowsSiteValue rowSets U (chart z) s)‖ ≤ ‖cutoff (chart z)‖ * ε := by
  intro sourceRadius cutoffLip Q volume
  obtain ⟨k, hk, hcard, a, f, ha, hf, hLf, hsupport, herr⟩ :=
    exists_allocated_row_ideal_site_approximation B U b S rowSets hR δ hδ hδ1 hε hp hbox hεp hδp
  refine ⟨k, hk, hcard, a, f, ha, hf, hLf, hsupport, ?_, ?_, ?_⟩
  · intro i s
    exact allocatedBufferedSiteChartFactor_measurable B U b S o hb bW d r hr (f i s) (hLf i s) (hf i s)
  · intro i s y
    exact allocatedBufferedSiteChartFactor_norm_le B U b S o hb bW d r hr (f i s) (hf i s) y
  · intro z hz
    apply allocatedBufferedRowIdealProduct_error_cutoff B U b S o hb bW d r hr rowSets hR C hC hchart hbudget a f δ ε z hz
    simpa only [allocatedPhysicalLongIdeal] using (herr (split z.1).2).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

section Extraction

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {I J E : Fin m → Type*} {n : Fin m → ℕ}
variable (rowSets : Fin m → Finset (Finset α)) (d : ℕ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)

variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [NeZero d]

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

theorem mixedCoveredRowsOfSites_chart_value
    (y : EuclideanJetLayers U rowTypes)
    (w : Finset α → MixedCoveredJetSource I single E n d)
    (hw : ∀ s, chart (w s) = coveredRowsSiteValue rowSets U y s) :
    chart (mixedCoveredRowsOfSites rowSets d w) = y := by
  funext j t
  rw [mixedCoveredRowsOfSites, mixedCoveredJetIntegerImage_chart]
  change (∑ s : Finset α, booleanJetExtractionMatrix Subtype.val t s • chart (w s) j ()) = _
  simp only [hw, coveredRowsSiteValue]
  exact rowRestrictedReconstruction_zsmul_inverse (rowSets j) (y j) t

end Extraction

section Cutoff

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "pointCap" => (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))

local notation "rowRegion" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

variable (hrow : ∀ j, Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j))) ≤ 1 / 4)

include hR hC hchart hrow in
theorem allocatedProductSiteCutoff_mem_chart
    (y : EuclideanJetLayers U rowTypes)
    (hne : allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y ≠ 0) :
    y ∈ chart '' rowRegion := by
  obtain ⟨w, hw, hp⟩ := allocatedProductSiteCutoff_small_representatives B U b S rowSets o hb bW d r hr
    hR C hC hchart y hne
  refine ⟨mixedCoveredRowsOfSites rowSets d w, ?_,
    mixedCoveredRowsOfSites_chart_value rowSets d U o b hb bW y w hw⟩
  intro j _ t _
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  have hc : ∀ j, 0 ≤ pointCap j := fun j =>
    mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le))
  have hn := (mixedCoveredRowsOfSites_point_bound rowSets d U o b w pointCap hc hp j t).trans (hrow j)
  exact (PiLp.norm_apply_le (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
    (mixedCoveredJetCoordinates U o d (mixedCoveredRowsOfSites rowSets d w) j t).1) i).trans hn

include hR hC hchart hrow in
theorem allocatedProductSiteCutoff_zero_outside
    (y : EuclideanJetLayers U rowTypes) (hy : y ∉ chart '' rowRegion) :
    allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y = 0 := by
  by_contra hn
  exact hy (allocatedProductSiteCutoff_mem_chart B U b S rowSets o hb bW d r hr hR C hC hchart hrow y hn)

include hR hC hchart hrow in
theorem allocatedBufferedSiteProduct_zero_outside
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (y : EuclideanJetLayers U rowTypes) (hy : y ∉ chart '' rowRegion) :
    (∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f s)
      (coveredRowsSiteValue rowSets U y s)) = 0 := by
  have hzero := allocatedProductSiteCutoff_zero_outside B U b S rowSets o hb bW d r hr hR C hC hchart hrow y hy
  change (∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1)
    (coveredRowsSiteValue rowSets U y s)) = 0 at hzero
  obtain ⟨s, hs, hsite⟩ := Finset.prod_eq_zero_iff.mp hzero
  exact Finset.prod_eq_zero hs
    (allocatedBufferedSiteChartFactor_zero_of_cutoff_zero B U b S o hb bW d r hr (f s) _ hsite)

end Cutoff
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

noncomputable def allocatedProductIdealNormalizer : ℝ := baseVolume * (∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ)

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

noncomputable def allocatedProductMaskedIdealCoefficient {K : Type*}
    (a : K → ℂ) (label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) (k : K) : ℂ :=
  inverseNormalizer * (mask label : ℂ) * a k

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

include hperiod hM hm in
theorem allocatedProductMaskedIdealCoefficient_bound {K : Type*} [Fintype K]
    (a : K → ℂ) {A : ℝ} (ha : (∑ k, ‖a k‖) ≤ A) :
    (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
      ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k‖) ≤
      ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset α) *
        (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) * A) := by
  have h := allocatedClippedPrefactorSiteMask_coefficient_sum (E := E) B U b S rowSets x y₀ q d period hperiod hM hm a ha
  calc
    _ = ‖inverseNormalizer‖ * ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k, ‖(mask label : ℂ) * a k‖ := by
      simp only [allocatedProductMaskedIdealCoefficient, norm_mul, Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)

include hperiod hM hm in
theorem allocatedProductPrefactor_masked_error (hR : ∀ j, 0 < R j)
    {K : Type*} [Fintype K] (a : K → ℂ)
    (f : K → Finset α → MixedCoveredJetSource I (fun _ => Unit) E n d → ℂ)
    (δ : ℝ≥0) (ε : ℝ) (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region)
    (herr : ‖cutoff (chart z) * (((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ)) -
      ∑ k, a k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s)‖ ≤ ε) :
    ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (chart z) -
      ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
          ∏ s, maskedSiteFactor
            (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
              fun j i => ((v.2 j () i).val : ZMod period))) label f k s
              (mixedCoveredRowsSiteValue rowSets d z s)‖ ≤
      ‖inverseNormalizer‖ *
        (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) * ε := by
  let label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) := fun s =>
    (fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period),
      fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val : ZMod period))
  have hmask : ‖(mask label : ℂ)‖ ≤
      M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact allocatedClippedPrefactorSiteMask_bound B U b S rowSets x y₀ q d period hperiod hM hm label
  have hcap : 0 ≤ M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (coefficientDeckPeriodCap_nonneg rowTypes E period)
  have hV : ((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) ≠ 0 := by
    have hp : 0 < (∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) := Finset.prod_pos (fun i _ => hR i.1.val.1)
    exact_mod_cast hp.ne'
  have halgebra (c t v a : ℂ) :
      c * (t * v / (baseVolume : ℂ)) - inverseNormalizer * (t * a) =
        inverseNormalizer * t * (c * (((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) * v) - a) := by
    simp only [allocatedProductIdealNormalizer, Complex.ofReal_mul]
    by_cases hN : (baseVolume : ℂ) = 0
    · simp only [hN, zero_mul, inv_zero, div_zero, mul_zero, zero_sub, neg_zero]
    · field_simp [hN, hV]
  have hsum : (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
      allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
        ∏ s, maskedSiteFactor
          (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
            fun j i => ((v.2 j () i).val : ZMod period))) label f k s
            (mixedCoveredRowsSiteValue rowSets d z s)) =
      inverseNormalizer * ((mask label : ℂ) * ∑ k, a k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s)) := by
    have hexp := maskedSiteExpansion_identity
      (fun (_ : Finset α) (v : MixedCoveredJetSource I (fun _ => Unit) E n d) =>
        (fun j i => ((v.1 j).2 i () : ZMod period), fun j i => ((v.2 j () i).val : ZMod period)))
      (fun label => (mask label : ℂ)) a f (mixedCoveredRowsSiteValue rowSets d z)
    change (∑ label, ∑ k, ((mask label : ℂ) * a k) * ∏ s, maskedSiteFactor
      (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
        fun j i => ((v.2 j () i).val : ZMod period))) label f k s
        (mixedCoveredRowsSiteValue rowSets d z s)) =
      (mask label : ℂ) * ∑ k, a k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s) at hexp
    rw [← hexp]
    simp only [allocatedProductMaskedIdealCoefficient, Finset.mul_sum, mul_assoc]
  rw [hsum, allocatedProductFullGridPrefactor_site_masks B U b S rowSets x y₀ q d period
    r hr hb o bW (allocatedPhysicalLongIdeal B U b hR S rowSets δ) hperiod z hz]
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  rw [halgebra, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmask (norm_nonneg _)) herr (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) hcap)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "naturalVolume" => allocatedFullGridNaturalVolume B U b S rowSets
local notation "gridScale" => allocatedGridJetScale B U b S (O := rowTypes)
local notation "longScale" => (∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)
local notation "radiusVolume" => (∏ t : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))), R (Sigma.fst (Subtype.val (Sigma.fst t))))

omit [Fintype α] [DecidableEq α] in
theorem allocatedGridJetScale_natural_ratio :
    gridScale / naturalVolume = ∏ a : {a // grid a},
      (allocatedPrincipalChartRatio (G := G) B U b (R := R) (ig a).1 (ig a).2) ^
        Fintype.card (rowTypes a.val.1) := by
  unfold allocatedGridJetScale allocatedFullGridNaturalVolume
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · simp only [allocatedGridAxisScale, allocatedGridNaturalScale, allocatedGridIntegerAxis,
      allocatedPrincipalChartRatio, Fintype.card_coe, div_pow, NNReal.coe_natCast]
    norm_cast

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hR : ∀ j, 0 < R j)

omit [Fintype α] [DecidableEq α] in
include hR in
theorem allocatedProductIdealNormalizer_pos :
    0 < allocatedProductIdealNormalizer B U b S rowSets := by
  exact mul_pos (mul_pos (mul_pos (allocatedFullGridNaturalVolume_pos B U b hR S rowSets)
    (coveredJetArrayScale_pos U))
    (Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)))
    (Finset.prod_pos (fun t _ => hR (Sigma.fst (Subtype.val (Sigma.fst t)))))

omit [Fintype α] [DecidableEq α] in
include hR in
theorem allocatedProductIdealNormalizer_inv_eq :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ =
      (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (rowTypes j)) *
      (∏ a : {a // grid a},
        allocatedPrincipalChartRatio (G := G) B U b (R := R) (ig a).1 (ig a).2 ^
          Fintype.card (rowTypes a.val.1)) * radiusVolume⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg
    (allocatedProductIdealNormalizer_pos B U b S rowSets hR).le]
  rw [← allocatedGridJetScale_natural_ratio B U b S rowSets,
    ← allocatedGridLongJetScale_covolume B U b S (O := rowTypes)]
  have hg := (allocatedGridJetScale_pos B U b S (O := rowTypes)).ne'
  have hn := (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).ne'
  have hl : longScale ≠ 0 := (Finset.prod_pos
    (fun a _ => allocatedLongJetOutputScale_pos B U b S a)).ne'
  have hc := (coveredJetArrayScale_pos (O := rowTypes) U).ne'
  have hr : radiusVolume ≠ 0 := (Finset.prod_pos (fun t _ => hR (Sigma.fst (Subtype.val (Sigma.fst t))))).ne'
  unfold allocatedProductIdealNormalizer
  field_simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "naturalVolume" => allocatedFullGridNaturalVolume B U b S rowSets
local notation "gridScale" => allocatedGridJetScale B U b S (O := rowTypes)
local notation "longScale" => (∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)
local notation "radiusVolume" => (∏ t : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))), R (Sigma.fst (Subtype.val (Sigma.fst t))))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hR : ∀ j, 0 < R j)

omit [Fintype α] [DecidableEq α] in
include hR in
theorem allocatedProductIdealNormalizer_inv_le (V : Fin m → ℝ)
    (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {Q κ : ℝ} (hQ : 1 ≤ Q) (hκ0 : 0 ≤ κ) (hκ : ∀ j, (R j)⁻¹ ≤ κ)
    (hslots : ∀ j i, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1) ≤ Q) :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ ≤
      (∏ j, V j ^ Fintype.card (rowTypes j)) *
        (Q * κ) ^ Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)) := by
  have hV0 (j) : 0 ≤ V j := (mixedDensityCovolumeRatio_pos (euclideanSubspace (U j)) (b j)).le.trans (hV j)
  have hbase : 0 ≤ Q * κ := mul_nonneg (zero_le_one.trans hQ) hκ0
  have hg0 : 0 ≤ ∏ a : {a // grid a},
      allocatedPrincipalChartRatio (G := G) B U b (R := R) (ig a).1 (ig a).2 ^
        Fintype.card (rowTypes a.val.1) :=
    Finset.prod_nonneg (fun a _ => pow_nonneg (allocatedPrincipalChartRatio_pos B U b hR _ _).le _)
  have hl0 : 0 ≤ radiusVolume⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg (fun t _ => (hR (Sigma.fst (Subtype.val (Sigma.fst t)))).le))
  have hgrid : (∏ a : {a // grid a},
      allocatedPrincipalChartRatio (G := G) B U b (R := R) (ig a).1 (ig a).2 ^
        Fintype.card (rowTypes a.val.1)) ≤
      ∏ a : {a // grid a}, (Q * κ) ^ Fintype.card (rowTypes a.val.1) := by
    apply Finset.prod_le_prod₀
    · intro a _
      exact pow_nonneg (allocatedPrincipalChartRatio_pos B U b hR _ _).le _
    · intro a _
      apply pow_le_pow_left₀ (allocatedPrincipalChartRatio_pos B U b hR _ _).le
      apply (allocatedPrincipalChartRatio_le B U b hR _ _).trans
      rw [div_eq_mul_inv]
      exact mul_le_mul (hslots _ _) (hκ _) (inv_nonneg.mpr (hR _).le) (zero_le_one.trans hQ)
  have hlong : radiusVolume⁻¹ ≤
      ∏ a : {a // ¬grid a}, (Q * κ) ^ Fintype.card (rowTypes a.val.1) := by
    simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, ← Finset.prod_inv_distrib, ← inv_pow]
    apply Finset.prod_le_prod₀
    · intro a _
      exact pow_nonneg (inv_nonneg.mpr (hR a.val.1).le) _
    · intro a _
      apply pow_le_pow_left₀ (inv_nonneg.mpr (hR a.val.1).le)
      exact (hκ a.val.1).trans (le_mul_of_one_le_left hκ0 hQ)
  have hcov : (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^
      Fintype.card (rowTypes j)) ≤ ∏ j, V j ^ Fintype.card (rowTypes j) := by
    apply Finset.prod_le_prod₀
    · intro j _
      exact pow_nonneg (mixedDensityCovolumeRatio_pos (euclideanSubspace (U j)) (b j)).le _
    · intro j _
      exact pow_le_pow_left₀ (mixedDensityCovolumeRatio_pos (euclideanSubspace (U j)) (b j)).le (hV j) _
  rw [allocatedProductIdealNormalizer_inv_eq B U b S rowSets hR, mul_assoc]
  calc
    _ ≤ (∏ j, V j ^ Fintype.card (rowTypes j)) *
        ((∏ a : {a // grid a}, (Q * κ) ^ Fintype.card (rowTypes a.val.1)) *
          ∏ a : {a // ¬grid a}, (Q * κ) ^ Fintype.card (rowTypes a.val.1)) :=
      mul_le_mul hcov
        (mul_le_mul hgrid hlong hl0 (Finset.prod_nonneg (fun a _ => pow_nonneg hbase _)))
        (mul_nonneg hg0 hl0) (Finset.prod_nonneg (fun j _ => pow_nonneg (hV0 j) _))
    _ = _ := by
      rw [Fintype.prod_subtype_mul_prod_subtype grid
        (fun a : LayerSamplerAxis I n => (Q * κ) ^ Fintype.card (rowTypes a.1)),
        Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]

omit [Fintype α] [DecidableEq α] in
include hR in
theorem allocatedProductIdealNormalizer_inv_le_exp {P : ℝ} (hP : 0 ≤ P)
    (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp P)
    (hκ : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hslots : ∀ j i, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1) ≤ Real.exp P) :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ ≤
      Real.exp (((∑ j, Fintype.card (rowTypes j) : ℕ) : ℝ) * P +
        (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)) : ℝ) * (2 * P)) := by
  have h := allocatedProductIdealNormalizer_inv_le B U b S rowSets hR (fun _ => Real.exp P) hV
    (Real.one_le_exp hP) (Real.exp_pos P).le hκ hslots
  apply h.trans_eq
  simp only [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

noncomputable def allocatedCanonicalNormalizerLog {A : Type*} [Semiring A]
    (m : ℕ) (D p g : A) : A :=
  (D ^ 2 + 2 * D) * (D + g + allocatedCommonProductRadiusLog m p g + 8)

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})

theorem allocatedCanonicalIdealNormalizer_pre_bound {D p g : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hgeom : AllocatedComparisonDimensions (G := G) B (Fin dim) rowTypes D)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m p g)
    (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp g) :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ ≤
      Real.exp (allocatedCanonicalNormalizerLog m D p g) := by
  rcases hgeom with ⟨hD, hm, _, _, _, _, _, hout, hrows, hcoeff, _⟩
  have hradius := allocatedCommonProductRadius_bounds m hp hg
  have hR (j : Fin m) : 0 < R j := by rw [hRadius j]; exact hradius.2.1
  let P := D + g + allocatedCommonProductRadiusLog m p g + 8
  have hP : 0 ≤ P := by dsimp [P]; linarith only [hD, hg, hradius.1]
  have hV' (j : Fin m) : mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp P :=
    (hV j).trans (Real.exp_le_exp.mpr (by dsimp [P]; linarith only [hD, hradius.1]))
  have hκ (j : Fin m) : (R j)⁻¹ ≤ Real.exp P := by
    rw [hRadius j, hradius.2.2.2.1]
    exact Real.exp_le_exp.mpr (by dsimp [P]; linarith only [hD, hg])
  have hslots (j : Fin m) (i : Fin (n j)) :
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1) ≤ Real.exp P := by
    have hc : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ D :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (hcoeff j)
    calc
      _ ≤ 8 * (D + 1) := by linarith only [hc]
      _ ≤ 8 * Real.exp D := mul_le_mul_of_nonneg_left (Real.add_one_le_exp D) (by norm_num)
      _ ≤ Real.exp 8 * Real.exp D := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (8 : ℝ)] : (8 : ℝ) ≤ Real.exp 8) (Real.exp_pos _).le
      _ = Real.exp (D + 8) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [P]; linarith only [hg, hradius.1])
  have hsum : ((∑ j, Fintype.card (rowTypes j) : ℕ) : ℝ) ≤ D ^ 2 := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _j : Fin m, D := Finset.sum_le_sum (fun j _ => hrows j)
      _ = (m : ℝ) * D := by simp
      _ ≤ D * D := mul_le_mul_of_nonneg_right hm hD
      _ = D ^ 2 := by ring
  have hbound := allocatedProductIdealNormalizer_inv_le_exp B U b S rowSets hR hP hV' hκ hslots
  have hcost : ((∑ j, Fintype.card (rowTypes j) : ℕ) : ℝ) * P +
      (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) : ℝ) * (2 * P) ≤
      allocatedCanonicalNormalizerLog m D p g := by
    calc
      _ ≤ D ^ 2 * P + D * (2 * P) := add_le_add
        (mul_le_mul_of_nonneg_right hsum hP)
        (mul_le_mul_of_nonneg_right hout (mul_nonneg (by norm_num) hP))
      _ = allocatedCanonicalNormalizerLog m D p g := by
        dsimp only [P, allocatedCanonicalNormalizerLog]
        ring
  apply hbound.trans
  apply Real.exp_le_exp.mpr
  simpa only [← Nat.card_eq_fintype_card] using hcost

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedResidueSitePrimitiveAverage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {X R K I : Type*} [Fintype X] [DecidableEq X]
variable [Fintype R] [DecidableEq R] [Fintype K] [Fintype I]
variable (p : FiniteProbabilityWeights X) (F : X → R)
variable (stride : I → ℕ) (cells : Finset (ColumnResiduePattern K I stride))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z)
variable (f : X → (K × I → ℤ) → ℂ) (target : R → (K × I → ℤ) → ℂ)

include hW hZ

theorem selectedResidue_supported_fiber_error (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      selectedResidueDensityMass stride cells W
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖) ≤ ε r) :
    selectedResidueDensityMass stride cells W
      (fun z => ‖p.complexMean (fun x => f x z) -
        (p.fiberLaw F).complexMean (fun r => target r z)‖) ≤ (p.fiberLaw F).mean ε := by
  have h := p.mean_norm_supported_fiber_error (selectedResidueFiniteLaw stride cells W hW hZ)
    F (fun x z => f x z.val) (fun r z => target r z.val) ε (fun r hr => by
      rw [selectedResidueFiniteLaw_densityMass stride cells W hW hZ
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖)]
      exact he r hr)
  rw [selectedResidueFiniteLaw_densityMass stride cells W hW hZ
    (fun z => ‖p.complexMean (fun x => f x z) - (p.fiberLaw F).complexMean (fun r => target r z)‖)] at h
  exact h

theorem selectedResidue_supported_fiber_error_uniform {ε : ℝ}
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      selectedResidueDensityMass stride cells W
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖) ≤ ε) :
    selectedResidueDensityMass stride cells W
      (fun z => ‖p.complexMean (fun x => f x z) -
        (p.fiberLaw F).complexMean (fun r => target r z)‖) ≤ ε := by
  simpa only [FiniteProbabilityWeights.mean_const] using
    selectedResidue_supported_fiber_error p F stride cells W hW hZ f target (fun _ => ε) he

theorem selectedResidue_supported_fiber_test_error (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      selectedResidueDensityMass stride cells W
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖) ≤ ε r)
    (φ : (K × I → ℤ) → ℂ) (hφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
      ((p.complexMean (fun x => f x z) - (p.fiberLaw F).complexMean (fun r => target r z)) * φ z)‖ ≤
        (p.fiberLaw F).mean ε := by
  have h := p.complexMean_supported_fiber_test_error (selectedResidueFiniteLaw stride cells W hW hZ)
    F (fun x z => f x z.val) (fun r z => target r z.val) ε (fun r hr => by
      rw [selectedResidueFiniteLaw_densityMass stride cells W hW hZ
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖)]
      exact he r hr) (fun z => φ z.val) (fun z => hφ z.val)
  rw [selectedResidueFiniteLaw_complexMean stride cells W hW hZ
    (fun z => (p.complexMean (fun x => f x z) - (p.fiberLaw F).complexMean (fun r => target r z)) * φ z)] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {X R K I : Type*} [Fintype X] [DecidableEq X]
variable [Fintype R] [DecidableEq R] [Fintype K] [Fintype I]
variable (p : FiniteProbabilityWeights X) (F : X → R)
variable (stride : I → ℕ) (cells : Finset (ColumnResiduePattern K I stride))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z)
variable (f : X → (K × I → ℤ) → ℂ) (target : R → (K × I → ℤ) → ℂ)
variable (weight : R → (K × I → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
variable (hweight : ∀ r z, ‖weight r z‖ ≤ C)

include hW hZ hC hweight

omit [Fintype R] in
theorem selectedResidue_weighted_condition_error (r : R)
    (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))) {ε : ℝ}
    (he : selectedResidueDensityMass stride cells W
      (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖) ≤ ε) :
    selectedResidueDensityMass stride cells W
      (fun z => ‖(p.condition _ hr).complexMean (fun x => weight (F x) z * f x z) -
        weight r z * target r z‖) ≤ C * ε := by
  let law := selectedResidueFiniteLaw stride cells W hW hZ
  rw [← selectedResidueFiniteLaw_densityMass stride cells W hW hZ
    (fun z => ‖(p.condition _ hr).complexMean (fun x => weight (F x) z * f x z) -
      weight r z * target r z‖)]
  have hid (z : K × I → ℤ) :
      (p.condition _ hr).complexMean (fun x => weight (F x) z * f x z) - weight r z * target r z =
        weight r z * ((p.condition _ hr).complexMean (fun x => f x z) - target r z) := by
    rw [p.condition_complexMean_fiber_mul F r hr (fun x => f x z) (fun r => weight r z), mul_sub]
  calc
    _ ≤ law.mean (fun z => C * ‖(p.condition _ hr).complexMean (fun x => f x z.val) - target r z.val‖) := by
      apply law.mean_mono
      intro z
      rw [hid, norm_mul]
      exact mul_le_mul_of_nonneg_right (hweight r z.val) (norm_nonneg _)
    _ = C * selectedResidueDensityMass stride cells W
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖) := by
      rw [law.mean_const_mul]
      exact congrArg (fun a : ℝ => C * a)
        (selectedResidueFiniteLaw_densityMass stride cells W hW hZ
          (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖))
    _ ≤ C * ε := mul_le_mul_of_nonneg_left he hC

theorem selectedResidue_supported_fiber_weighted_error (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      selectedResidueDensityMass stride cells W
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖) ≤ ε r) :
    selectedResidueDensityMass stride cells W
      (fun z => ‖p.complexMean (fun x => weight (F x) z * f x z) -
        (p.fiberLaw F).complexMean (fun r => weight r z * target r z)‖) ≤
      C * (p.fiberLaw F).mean ε := by
  have h := selectedResidue_supported_fiber_error p F stride cells W hW hZ
    (fun x z => weight (F x) z * f x z) (fun r z => weight r z * target r z)
    (fun r => C * ε r) (fun r hr => selectedResidue_weighted_condition_error
      p F stride cells W hW hZ f target weight hC hweight r hr (he r hr))
  simpa only [FiniteProbabilityWeights.mean_const_mul] using h

theorem selectedResidue_supported_fiber_weighted_test_error (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      selectedResidueDensityMass stride cells W
        (fun z => ‖(p.condition _ hr).complexMean (fun x => f x z) - target r z‖) ≤ ε r)
    (φ : (K × I → ℤ) → ℂ) (hφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
      ((p.complexMean (fun x => weight (F x) z * f x z) -
        (p.fiberLaw F).complexMean (fun r => weight r z * target r z)) * φ z)‖ ≤
      C * (p.fiberLaw F).mean ε := by
  have h := selectedResidue_supported_fiber_test_error p F stride cells W hW hZ
    (fun x z => weight (F x) z * f x z) (fun r z => weight r z * target r z)
    (fun r => C * ε r) (fun r hr => selectedResidue_weighted_condition_error
      p F stride cells W hW hZ f target weight hC hweight r hr (he r hr)) φ hφ
  simpa only [FiniteProbabilityWeights.mean_const_mul] using h

end Erdos3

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

variable (q : ℕ)

local notation "tupleType" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S)
local notation "tuples" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "labelType" => PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q
abbrev AllocatedPositiveResidue :=
  {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q //
    0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r))}

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}

structure AllocatedResidueSiteWitness (r : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)) where
  representative : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
    (allocatedPrincipalSides B U b S)
  label_eq : principalResidueLabel q representative = r
  positive : 0 < (tuples).mass (Finset.univ.filter
    (fun y => principalResidueLabel q y = principalResidueLabel q representative))
  expansion : activeAxes → ScalarSiteExpansion.{0,0} (Finset (Fin dim))

variable {r : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)}
variable (w : AllocatedResidueSiteWitness (dim := dim) B U b S q r)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) ((Sigma.fst (Subtype.val a)).val + 1)}) → ℝ) → ℝ)

noncomputable def allocatedResidueWitnessProfile : EuclideanJetLayers U (rowTypes) → ℂ :=
  allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q
    w.representative w.positive f w.expansion

noncomputable def allocatedSupportedResidueSiteProfile
    (W : (r : (AllocatedPositiveResidue (dim := dim) B U b S q)) → AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
    (r : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)) : EuclideanJetLayers U (rowTypes) → ℂ :=
  if hr : 0 < (tuples).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) then
    allocatedResidueWitnessProfile B U b hR hσ S q (W ⟨r, hr⟩) x hb o bW d f
  else fun _ => 0

theorem allocatedSupportedResidueSiteProfile_positive
    (W : (r : (AllocatedPositiveResidue (dim := dim) B U b S q)) → AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
    (r : (AllocatedPositiveResidue (dim := dim) B U b S q)) :
    allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f W r.val =
      allocatedResidueWitnessProfile B U b hR hσ S q (W r) x hb o bW d f := by
  unfold allocatedSupportedResidueSiteProfile
  rw [dite_eq_left r.property]

theorem allocatedResidueWitnessProfile_error
    (hr : 0 < (tuples).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
    (fun z => ((tuples).condition _ hr).complexMean (fun y =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y q f z : ℂ)) -
      allocatedResidueWitnessProfile B U b hR hσ S q w x hb o bW d f z) =
    allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows) hb o bW d q
      w.representative w.positive (allocatedActiveGrid B U b S) f
      (allocatedActiveSiteApproximation B U b S rowSets w.expansion)
      (allocatedActiveNaturalVolume B U b S rowSets) := by
  rcases w with ⟨y₀, hy₀, hcell, e⟩
  subst r
  simpa only [allocatedResidueWitnessProfile, FiniteProbabilityWeights.complexMean_ofReal] using
    allocatedActiveSiteProfile_error B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e

theorem allocatedSupportedResidueSiteProfile_error
    (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) → AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
    (r : AllocatedPositiveResidue (dim := dim) B U b S q) :
    (fun z => ((tuples).condition _ r.property).complexMean (fun y =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y q f z : ℂ)) -
      allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f W r.val z) =
    allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows) hb o bW d q
      (W r).representative (W r).positive (allocatedActiveGrid B U b S) f
      (allocatedActiveSiteApproximation B U b S rowSets (W r).expansion)
      (allocatedActiveNaturalVolume B U b S rowSets) := by
  rw [allocatedSupportedResidueSiteProfile_positive]
  exact allocatedResidueWitnessProfile_error B U b hR hσ S q (W r) x hb o bW d f r.property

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

variable {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q}
variable (w : AllocatedResidueSiteWitness (dim := dim) B U b S q r)

def AllocatedResidueSiteSampling (δ : ℝ) : Prop :=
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
    (_hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) w.representative)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) w.representative)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) w.representative)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) w.representative)) q) z ≤ CM)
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
    (W : Option (Fin dim) × X → ℝ) (_hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let error := allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
      hb o bW d q w.representative w.positive (allocatedActiveGrid B U b S) f
      (allocatedActiveSiteApproximation B U b S rowSets w.expansion)
      (allocatedActiveNaturalVolume B U b S rowSets)
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ mass + 2 * δFourier + ε

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

variable (hq : 0 < q) (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
variable (P δ Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap pointTolerance / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "cap" => (fun a : activeAxes => allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))))
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "freq" => (fun a : activeAxes => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) P ((torus) a : ℝ) ((bias) a)))
include hq hsize in
theorem exists_allocated_residue_site_sampling
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card (Fin dim) : ℝ≥0) ≤ Real.exp Λ) :
    ∃ W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) → AllocatedResidueSiteWitness (dim := dim) B U b S q r.val,
      (∀ r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (W r).expansion) ∧
      ∀ r, AllocatedResidueSiteSampling B U b hR hσ S q (W r) δ := by
  have hreps (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).exists_mem_positive_fiber
      (principalResidueLabel q) r.val r.property
  choose rep hrep using hreps
  have hc (r : AllocatedPositiveResidue (dim := dim) B U b S q) :
      0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
          (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q (rep r))) := by
    simpa only [hrep r] using r.property
  have hex (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_active_site_uniform_sampled_error
      B U b hR hσ S q (rep r) (hc r) hq hsize P δ Λ M hP hδ hΛ hgamma L hL hcP hsP hM hB hHΛ hδΛ hLΛ
  choose e hb he using hex
  let W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) → AllocatedResidueSiteWitness (dim := dim) B U b S q r.val :=
    fun r => ⟨rep r, hrep r, hc r, e r⟩
  refine ⟨W, ?_, ?_⟩
  · intro r
    exact hb r
  · intro r
    simpa only [AllocatedResidueSiteSampling, W] using @he r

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
theorem allocated_residue_site_sampled_error :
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses
    let error := fun y : EuclideanJetLayers U (rowTypes) =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => target r y)
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ mass + 2 * δFourier + ε ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)) * φ z)‖
          ≤ mass + 2 * δFourier + ε := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP law target error mass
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
    dsimp only [AllocatedResidueSiteSampling] at hc
    obtain ⟨hZ, hbound⟩ := @hc K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb
      (hmask (witnesses rr).representative) hperiod C V hC hV
      X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
      hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
      δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
    refine ⟨hZ, ?_⟩
    have hid := allocatedSupportedResidueSiteProfile_error B U b hR hσ S q x hb o bW d f witnesses rr
    have hfun :
        (fun z => ‖(law.condition _ hr).complexMean (fun y => source y z) - targetSample r z‖) =
        (fun z => ‖allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
          hb o bW d q (witnesses rr).representative (witnesses rr).positive
          (allocatedActiveGrid B U b S) f
          (allocatedActiveSiteApproximation B U b S rowSets (witnesses rr).expansion)
          (allocatedActiveNaturalVolume B U b S rowSets) (sample z)‖) := by
      funext z
      exact congrArg norm (congrFun hid (sample z))
    rw [hfun]
    exact hbound
  obtain ⟨r₀, hr₀⟩ := (law.fiberLaw (principalResidueLabel q)).exists_weight_pos
  rw [law.fiberLaw_weight_eq_mass] at hr₀
  obtain ⟨hZ, _⟩ := hlocal r₀ hr₀
  have heach r hr := (hlocal r hr).choose_spec
  refine ⟨hZ, ?_, ?_⟩
  · exact selectedResidue_supported_fiber_error_uniform law (principalResidueLabel q)
      stride cells W hW hZ source targetSample heach
  · intro φ hφ
    have h := selectedResidue_supported_fiber_test_error law (principalResidueLabel q)
      stride cells W hW hZ source targetSample (fun _ => mass + 2 * δFourier + ε) heach φ hφ
    simpa only [FiniteProbabilityWeights.mean_const] using h

section Constructed

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

variable (hq : 0 < q) (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
variable (P Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap pointTolerance / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "cap" => (fun a : activeAxes => allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))))
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "freq" => (fun a : activeAxes => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) P ((torus) a : ℝ) ((bias) a)))
include hq hsize in
theorem exists_allocated_residue_site_sampled_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card (Fin dim) : ℝ≥0) ≤ Real.exp Λ) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        AllocatedResidueSiteWitness (dim := dim) B U b S q r.val,
      (∀ r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses r).expansion) ∧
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses
    let error := fun y : EuclideanJetLayers U (rowTypes) =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => target r y)
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ mass + 2 * δFourier + ε ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)) * φ z)‖
          ≤ mass + 2 * δFourier + ε := by
  obtain ⟨K, hK, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  obtain ⟨witnesses, hBounds, hWitnesses⟩ := exists_allocated_residue_site_sampling
    B U b hR hσ S q hq hsize P δ Λ M hP hδ hΛ hgamma L hL hcP hsP hM hB hHΛ hδΛ hLΛ
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  exact allocated_residue_site_sampled_error B U b hR hσ S q δ witnesses hWitnesses
    (K := K) (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))

end Constructed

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
theorem allocated_residue_site_weighted_sampled_error :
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses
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
    dsimp only [AllocatedResidueSiteSampling] at hc
    obtain ⟨hZ, hbound⟩ := @hc K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb
      (hmask (witnesses rr).representative) hperiod C V hC hV
      X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
      hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
      δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
    refine ⟨hZ, ?_⟩
    have hid := allocatedSupportedResidueSiteProfile_error B U b hR hσ S q x hb o bW d f witnesses rr
    have hfun :
        (fun z => ‖(law.condition _ hr).complexMean (fun y => source y z) - targetSample r z‖) =
        (fun z => ‖allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
          hb o bW d q (witnesses rr).representative (witnesses rr).positive
          (allocatedActiveGrid B U b S) f
          (allocatedActiveSiteApproximation B U b S rowSets (witnesses rr).expansion)
          (allocatedActiveNaturalVolume B U b S rowSets) (sample z)‖) := by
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

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
theorem allocated_residue_site_primitive_error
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses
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
  have hprevious := allocated_residue_site_sampled_error B U b hR hσ S q δ witnesses hWitness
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

section Constructed

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

variable (hq : 0 < q) (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
variable (P Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap pointTolerance / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "cap" => (fun a : activeAxes => allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))))
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "freq" => (fun a : activeAxes => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) P ((torus) a : ℝ) ((bias) a)))
include hq hsize in
theorem exists_allocated_residue_site_primitive_error
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδbudget : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁)
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card (Fin dim) : ℝ≥0) ≤ Real.exp Λ) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        AllocatedResidueSiteWitness (dim := dim) B U b S q r.val,
      (∀ r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses r).expansion) ∧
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
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses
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
  obtain ⟨witnesses, hBounds, hWitnesses⟩ := exists_allocated_residue_site_sampling
    B U b hR hσ S q hq hsize P δ Λ M hP hδ hΛ hgamma L hL hcP hsP hM hB hHΛ hδΛ hLΛ
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  exact allocated_residue_site_primitive_error B U b hR hσ S q δ witnesses hWitnesses
    hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδbudget hEbudget
    (K := K) (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))

end Constructed

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductCutoffEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "coordinates" => allocatedRowIdealCoordinates B U b S rowSets
local notation "reference" => allocatedLongJetReference B U b S rowTypes
local notation "physicalVolume" => (∏ q : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))),
  R (Sigma.fst (Subtype.val (Sigma.fst q))) : ℝ)
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

omit [Fintype α] in
theorem allocatedRowIdealCoordinates_measurable : Measurable coordinates := by
  apply Measurable.of_eval
  intro s
  apply Measurable.of_eval
  intro a
  unfold allocatedRowIdealCoordinates realRowsSiteValue
  apply Finset.measurable_sum
  intro t _
  by_cases ha : ¬grid a
  · simpa only [dite_eq_left ha, Function.comp_def] using
      (((measurable_pi_apply ⟨⟨a, ha⟩, t⟩).comp
        (allocatedLongJetRealCoordinates_measurable B U b S (O := rowTypes))).div_const (R a.1)).mul_const
          (if t.val ⊆ s then (1 : ℝ) else 0)
  · simp only [dite_eq_right ha, zero_mul]
    exact measurable_const

theorem allocatedRowIdealCoordinates_rows_bound
    (z : AllocatedLongJetRows B U b S rowTypes) {T : ℝ} (hT : 0 ≤ T)
    (hz : ∀ s a, |coordinates z s a| ≤ T) :
    ‖fun q : (Σ a : {a // ¬grid a}, rowTypes a.val.1) =>
      allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1‖ ≤ (2 : ℝ) ^ Fintype.card α * T := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hT)).mpr
  intro q
  change |allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1| ≤ _
  rw [← allocatedRowIdealCoordinates_jet B U b S rowSets z q.1 q.2]
  exact (booleanCoefficient_abs_le _ _ (fun s _ => hz s q.1.val)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ q.2.val)) hT)

noncomputable def allocatedRowIdealEnvelope (r : ℝ≥0) (z : AllocatedLongJetRows B U b S rowTypes) : ℝ :=
  if ∀ s a, |coordinates z s a| ≤ 2 * (r : ℝ) then physicalVolume⁻¹ else 0

theorem allocatedRowIdealEnvelope_measurable (r : ℝ≥0) :
    Measurable (allocatedRowIdealEnvelope B U b S rowSets r) := by
  have hs : MeasurableSet {z : AllocatedLongJetRows B U b S rowTypes |
      ∀ s a, |coordinates z s a| ≤ 2 * (r : ℝ)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro s
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_le
      (((measurable_pi_apply a).comp ((measurable_pi_apply s).comp
        (allocatedRowIdealCoordinates_measurable B U b S rowSets))).abs) measurable_const
  exact Measurable.ite hs measurable_const measurable_const

theorem allocatedRowIdealEnvelope_nonneg (hR : ∀ j, 0 < R j) (r : ℝ≥0)
    (z : AllocatedLongJetRows B U b S rowTypes) :
    0 ≤ allocatedRowIdealEnvelope B U b S rowSets r z := by
  unfold allocatedRowIdealEnvelope
  split_ifs
  · exact inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le))
  · exact le_rfl

theorem allocatedRowIdealEnvelope_le_box (hR : ∀ j, 0 < R j) (r : ℝ≥0)
    (z : AllocatedLongJetRows B U b S rowTypes) :
    allocatedRowIdealEnvelope B U b S rowSets r z ≤
      (allocatedPhysicalLongJetBox B U b S rowTypes ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ)))).indicator
        (fun _ => physicalVolume⁻¹) z := by
  by_cases hs : ∀ s a, |coordinates z s a| ≤ 2 * (r : ℝ)
  · have hz := allocatedPhysicalLongJetBox_of_normalizedCoordinates B U b S rowTypes hR
      (T := (2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) (by positivity) z
      (allocatedRowIdealCoordinates_rows_bound B U b S rowSets z (by positivity) hs)
    simp only [allocatedRowIdealEnvelope, ite_eq_left hs, Set.indicator_of_mem hz, le_refl]
  · simp only [allocatedRowIdealEnvelope, ite_eq_right hs]
    exact Set.indicator_nonneg
      (fun _ _ => inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le))) z

theorem allocatedRowIdealEnvelope_integrable (hR : ∀ j, 0 < R j) (r : ℝ≥0) :
    Integrable (allocatedRowIdealEnvelope B U b S rowSets r) reference := by
  let T : ℝ := (2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))
  have hg : Integrable ((allocatedPhysicalLongJetBox B U b S rowTypes T).indicator
      (fun _ => physicalVolume⁻¹)) reference :=
    (integrableOn_const (allocatedPhysicalLongJetBox_measure_lt_top B U b S rowTypes T).ne).integrable_indicator
      (allocatedPhysicalLongJetBox_measurable B U b S rowTypes T)
  apply hg.mono' (allocatedRowIdealEnvelope_measurable B U b S rowSets r).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (allocatedRowIdealEnvelope_nonneg B U b S rowSets hR r z)]
  exact allocatedRowIdealEnvelope_le_box B U b S rowSets hR r z

theorem allocatedRowIdealEnvelope_integral_le (hR : ∀ j, 0 < R j)
    (hσ1 : ∀ j, σ j ≤ 1) (r : ℝ≥0) :
    (∫ z, allocatedRowIdealEnvelope B U b S rowSets r z ∂reference) ≤
      (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) * scale := by
  let T : ℝ := (2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))
  have hV : 0 < physicalVolume := Finset.prod_pos (fun q _ => hR q.1.val.1)
  have hg : Integrable ((allocatedPhysicalLongJetBox B U b S rowTypes T).indicator
      (fun _ => physicalVolume⁻¹)) reference :=
    (integrableOn_const (allocatedPhysicalLongJetBox_measure_lt_top B U b S rowTypes T).ne).integrable_indicator
      (allocatedPhysicalLongJetBox_measurable B U b S rowTypes T)
  calc
    _ ≤ ∫ z, (allocatedPhysicalLongJetBox B U b S rowTypes T).indicator
        (fun _ => physicalVolume⁻¹) z ∂reference :=
      integral_mono (allocatedRowIdealEnvelope_integrable B U b S rowSets hR r) hg
        (allocatedRowIdealEnvelope_le_box B U b S rowSets hR r)
    _ = physicalVolume⁻¹ * (reference).real (allocatedPhysicalLongJetBox B U b S rowTypes T) := by
      rw [integral_indicator (allocatedPhysicalLongJetBox_measurable B U b S rowTypes T),
        setIntegral_const, smul_eq_mul]
      ring
    _ ≤ physicalVolume⁻¹ * ((2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) *
        physicalVolume * scale) :=
      mul_le_mul_of_nonneg_left (allocatedPhysicalLongJetBox_measure_bound B U b S rowTypes hR hσ1 (by positivity))
        (inv_nonneg.mpr hV.le)
    _ = _ := by
      dsimp only [T]
      field_simp [hV.ne']

theorem allocatedRowIdealEnvelope_normalized_integral_le (hR : ∀ j, 0 < R j)
    (hσ1 : ∀ j, σ j ≤ 1) (r : ℝ≥0) :
    (∫ z, allocatedRowIdealEnvelope B U b S rowSets r z / scale ∂reference) ≤
      (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) := by
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  rw [integral_div]
  exact (div_le_iff₀ hscale).mpr (allocatedRowIdealEnvelope_integral_le B U b S rowSets hR hσ1 r)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "pointCap" => (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "physicalVolume" => (∏ q : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))),
  R (Sigma.fst (Subtype.val (Sigma.fst q))) : ℝ)

variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset α) * (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedProductSiteCutoff_row_support
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j)))
    (hne : cutoff (chart z) ≠ 0) :
    ∀ s a, |allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s a| ≤ 2 * (r : ℝ) := by
  intro s a
  have hs := allocatedProductSiteCutoff_sites_quarter B U b S rowSets o hb bW d r hr hR C hC hchart hbudget z hz hne s
  have hsite : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1)
      (coveredRowsSiteValue rowSets U (chart z) s) ≠ 0 := by
    intro he
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ s) he
  have hraw : allocatedBufferedMixedSiteFactor B U b S r hr (fun _ => 1)
      (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) ≠ 0 := by
    intro he
    apply hsite
    rw [← mixedCoveredRowsSiteValue_chart rowSets U o b hb bW d z s,
      allocatedBufferedSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
        (mixedCoveredJetChart_injOn U o b hb bW d
          (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
          (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hs,
      Complex.ofReal_one, one_mul, he]
  rw [allocatedRowIdealCoordinates_mixed_value B U b S rowSets d z s,
    ← allocatedFullMixedSiteValue_projection B U b S]
  have hbnd := bufferedCoordinateProjection_nonzero_box
    (allocatedGridAxis (I := I) U b S.value) r hr (fun _ => (1 : ℂ)) _ hraw a
  change |if grid a then 0 else _| ≤ _
  split_ifs
  · simpa only [abs_zero] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) r.coe_nonneg)
  · exact hbnd

include hR hC hchart hbudget in
theorem allocatedProductSiteCutoff_le_row_envelope
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))) :
    ‖cutoff (chart z)‖ / physicalVolume ≤
      allocatedRowIdealEnvelope B U b S rowSets r (split z.1).2 := by
  by_cases hzero : cutoff (chart z) = 0
  · simpa only [hzero, norm_zero, zero_div] using
      allocatedRowIdealEnvelope_nonneg B U b S rowSets hR r (split z.1).2
  · have hs := allocatedProductSiteCutoff_row_support B U b S rowSets o hb bW d r hr hR C hC hchart hbudget z hz hzero
    rw [allocatedRowIdealEnvelope, ite_eq_left hs]
    have hV : 0 < physicalVolume := Finset.prod_pos (fun q _ => hR q.1.val.1)
    apply (div_le_iff₀ hV).mpr
    simpa only [inv_mul_cancel₀ hV.ne'] using allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d r hr (chart z)

local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

include hR hC hchart hbudget in
theorem allocatedProductIdealNormalizer_cutoff_le_row_envelope
    {A : ℝ} (hA : 0 ≤ A) (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))) :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ * A * ‖cutoff (chart z)‖ ≤
      ‖((baseVolume : ℝ) : ℂ)⁻¹‖ * A * allocatedRowIdealEnvelope B U b S rowSets r (split z.1).2 := by
  have hV : 0 < physicalVolume := Finset.prod_pos (fun q _ => hR q.1.val.1)
  have hnorm : ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ =
      ‖((baseVolume : ℝ) : ℂ)⁻¹‖ / physicalVolume := by
    have hvnorm : ‖(physicalVolume : ℂ)‖ = physicalVolume := by
      rw [Complex.norm_real, Real.norm_of_nonneg hV.le]
    simp only [allocatedProductIdealNormalizer, Complex.ofReal_mul, norm_inv, norm_mul,
      hvnorm, mul_inv_rev, div_eq_mul_inv]
    ring
  calc
    _ = (‖((baseVolume : ℝ) : ℂ)⁻¹‖ * A) * (‖cutoff (chart z)‖ / physicalVolume) := by
      rw [hnorm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (allocatedProductSiteCutoff_le_row_envelope B U b S rowSets o hb bW d r hr hR C hC hchart hbudget z hz)
      (mul_nonneg (norm_nonneg _) hA)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedPointwiseResidueCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] activeAmbientAxisDecidableEq fullBooleanRowSetFintype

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
  AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

noncomputable def allocatedResidueCoverCoefficientMass : ℝ :=
  ((law).fiberLaw (principalResidueLabel q)).mean (fun r =>
    if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) then
      ∑ k, ‖coverSiteCoefficient (W ⟨r, hr⟩).expansion k‖
    else 0)

theorem allocatedResidueCoverCoefficientMass_le (C : ℝ)
    (h : ∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤ C) :
    allocatedResidueCoverCoefficientMass B U b S q W ≤ C := by
  let weights := (law).fiberLaw (principalResidueLabel q)
  apply (weights.mean_mono_on_support (g := fun _ => C) ?_).trans_eq (weights.mean_const C)
  intro r hr
  have hp : 0 < weights.weight r := lt_of_le_of_ne (weights.nonneg r) (Ne.symm hr)
  change 0 < ((law).fiberLaw (principalResidueLabel q)).weight r at hp
  rw [FiniteProbabilityWeights.fiberLaw_weight_eq_mass] at hp
  simpa only [dite_eq_left hp] using h ⟨r, hp⟩

noncomputable def allocatedSupportedIdealCoverValue
    (g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
      (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ))
    (δ : ℝ≥0) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) : ℂ :=
  if hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) then
    let rr : AllocatedPositiveResidue (dim := dim) B U b S q := ⟨r, hr⟩
    allocatedGlobalWindowPrefactor B U b hR hσ S rowSets d x q
        (W rr).representative (W rr).positive hb o bW
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
        (physicalCubeRowSample U d rows p hm v) *
      ∑ k, coverSiteCoefficient (W rr).expansion k * ∏ s,
        g rr k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
          (p a.1) a.2) / commonSitePeriod (W rr).expansion k : ℝ) : UnitAddCircle))
  else 0

theorem exists_allocated_ideal_residue_cover
    {Nt V Cc : activeAxes → ℝ} {L : ℝ≥0}
    (he : ∀ r a, ((W r).expansion a).Bounds (Nt a) (V a) (Cc a) L ((siteH) a))
    (Q : ℝ≥0) (hQ : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) (hσ1 : ∀ j, σ j ≤ 1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets C j) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod (W r).expansion k)
          (4 * commonSitePeriod (W r).expansion k)) (g r k s) ∧ ∀ v, ‖g r k s v‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedResidueCoverCoefficientMass B U b S q W ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (δ : ℝ≥0), 0 < δ → δ ≤ 1 →
        ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            ((law).fiberLaw (principalResidueLabel q)).complexMean (fun r =>
              allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d
                (allocatedPhysicalLongIdeal B U b hR S rowSets δ) W r
                (physicalCubeRowSample U d rows p hm v)) =
            ((law).fiberLaw (principalResidueLabel q)).complexMean
              (allocatedSupportedIdealCoverValue B U b hR hσ S q W hb o bW d g δ x p hm v) := by
  have hlocal (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_ideal_physical_cover B U b hR hσ S d q
      (W r).representative (W r).positive hb o bW (W r).expansion (he r)
      Q hQ Cforward hforward K hK hσ1 C hC hchart hsmall
  choose g hg hc hv using hlocal
  refine ⟨g, hg, hc, allocatedResidueCoverCoefficientMass_le B U b S q W _ hc, ?_⟩
  intro δ hδ hδ1 x X p hp hm v
  apply congrArg ((law).fiberLaw (principalResidueLabel q)).complexMean
  funext r
  by_cases hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))
  · simp only [allocatedSupportedResidueSiteProfile, allocatedSupportedIdealCoverValue, dite_eq_left hr]
    exact hv ⟨r, hr⟩ δ hδ hδ1 x p hp hm v
  · simp only [allocatedSupportedResidueSiteProfile, allocatedSupportedIdealCoverValue, dite_eq_right hr]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] activeAmbientAxisDecidableEq fullBooleanRowSetFintype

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
  AllocatedResidueSiteWitness (dim := dim) B U b S q r.val)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "law" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

theorem exists_allocated_ideal_residue_cover_pointwise
    {Nt V Cc : activeAxes → ℝ} {L : ℝ≥0}
    (he : ∀ r a, ((W r).expansion a).Bounds (Nt a) (V a) (Cc a) L ((siteH) a))
    (Q : ℝ≥0) (hQ : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) (hσ1 : ∀ j, σ j ≤ 1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets C j) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((W r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod (W r).expansion k)
          (4 * commonSitePeriod (W r).expansion k)) (g r k s) ∧ ∀ v, ‖g r k s v‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (W r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedResidueCoverCoefficientMass B U b S q W ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (δ : ℝ≥0), 0 < δ → δ ≤ 1 →
        ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ)
            (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q),
            allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d
              (allocatedPhysicalLongIdeal B U b hR S rowSets δ) W r
              (physicalCubeRowSample U d rows p hm v) =
            allocatedSupportedIdealCoverValue B U b hR hσ S q W hb o bW d g δ x p hm v r := by
  have hlocal (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_ideal_physical_cover B U b hR hσ S d q
      (W r).representative (W r).positive hb o bW (W r).expansion (he r)
      Q hQ Cforward hforward K hK hσ1 C hC hchart hsmall
  choose g hg hc hv using hlocal
  refine ⟨g, hg, hc, allocatedResidueCoverCoefficientMass_le B U b S q W _ hc, ?_⟩
  intro δ hδ hδ1 x X p hp hm v r
  by_cases hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))
  · simp only [allocatedSupportedResidueSiteProfile, allocatedSupportedIdealCoverValue, dite_eq_left hr]
    exact hv ⟨r, hr⟩ δ hδ hδ1 x p hp hm v
  · simp only [allocatedSupportedResidueSiteProfile, allocatedSupportedIdealCoverValue, dite_eq_right hr]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedUniformGridVolumeCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "pointCap" => (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "physicalVolume" => (∏ q : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))),
  R (Sigma.fst (Subtype.val (Sigma.fst q))) : ℝ)

variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset α) * (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedProductSiteCutoff_full_site_support
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j)))
    (hne : cutoff (chart z) ≠ 0) :
    ∀ s a, |allocatedFullMixedSiteValue (R := R) U b
      (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) a| ≤ 2 * (r : ℝ) := by
  intro s a
  have hs := allocatedProductSiteCutoff_sites_quarter B U b S rowSets o hb bW d r hr hR C hC hchart hbudget z hz hne s
  have hsite : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1)
      (coveredRowsSiteValue rowSets U (chart z) s) ≠ 0 := by
    intro he
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ s) he
  have hraw : allocatedBufferedMixedSiteFactor B U b S r hr (fun _ => 1)
      (fun j => mixedArrayRegroup _ _ _ ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) ≠ 0 := by
    intro he
    apply hsite
    rw [← mixedCoveredRowsSiteValue_chart rowSets U o b hb bW d z s,
      allocatedBufferedSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
        (mixedCoveredJetChart_injOn U o b hb bW d
          (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
          (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hs,
      Complex.ofReal_one, one_mul, he]
  exact bufferedCoordinateProjection_nonzero_box
    (allocatedGridAxis (I := I) U b S.value) r hr (fun _ => (1 : ℂ)) _ hraw a

include hR hC hchart hbudget in
theorem allocatedProductSiteCutoff_integer_rows
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j)))
    (hne : cutoff (chart z) ≠ 0) (j : Fin m) (i : Fin (n j)) (t : rowTypes j) :
    |((z.1 j).2 i t : ℝ)| ≤
      ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) * (R j * (basisAxisScale (b j) i : ℝ)) := by
  have hbpos : (0 : ℝ) < basisAxisScale (b j) i := Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)
  have hsites (s : Finset α) :
      |(integerBooleanSitesFromRows (rowSets j) ((z.1 j).2 i) s : ℝ)| ≤
        (2 * (r : ℝ)) * (R j * (basisAxisScale (b j) i : ℝ)) := by
    have h := allocatedProductSiteCutoff_full_site_support B U b S rowSets o hb bW d r hr
      hR C hC hchart hbudget z hz hne s ⟨j, .inr i⟩
    change |(((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ℝ) /
      (basisAxisScale (b j) i : ℝ) / R j| ≤ _ at h
    rw [mixedCoveredRowsSiteValue_integer, abs_div, abs_div, abs_of_pos hbpos, abs_of_pos (hR j)] at h
    have h1 := (div_le_iff₀ (hR j)).mp h
    have h2 := (div_le_iff₀ hbpos).mp h1
    nlinarith
  have h := integer_boolean_coefficient_degree_bound
    (integerBooleanSitesFromRows (rowSets j) ((z.1 j).2 i)) t.val (Finset.card_le_univ t.val)
    (by positivity : 0 ≤ 2 * (r : ℝ)) (mul_nonneg (hR j).le hbpos.le) hsites
  rw [integerBooleanSitesFromRows_coefficient_mem] at h
  simpa only [mul_assoc] using h

include hR hC hchart hbudget in
theorem allocatedProductSiteCutoff_grid_natural_bound
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j)))
    (hne : cutoff (chart z) ≠ 0)
    (a : {a // grid a}) (t : rowTypes (allocatedGridIntegerAxis B U b S a).1) :
    |(allocatedGridIntegerValues B U b S rowSets a ((split z.1).1 a) t : ℝ)| ≤
      (((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
        (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
          (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2) : ℝ) + 1))) *
        (allocatedGridNaturalScale B U b S a : ℝ) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · have hN : (0 : ℝ) < allocatedPrincipalGridScale (G := G) B U b (R := R) j i :=
      Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
    have hratio := allocatedPrincipalChartRatio_le (G := G) B U b hR j i
    change (basisAxisScale (b j) i : ℝ) / (allocatedPrincipalGridScale (G := G) B U b (R := R) j i : ℝ) ≤
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1) / R j at hratio
    have hscale := (div_le_div_iff₀ hN (hR j)).mp hratio
    have hrow := allocatedProductSiteCutoff_integer_rows B U b S rowSets o hb bW d r hr
      hR C hC hchart hbudget z hz hne j i t
    change |((z.1 j).2 i t : ℝ)| ≤ _
    apply hrow.trans
    have hT : 0 ≤ (2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ)) := by positivity
    simpa only [allocatedGridNaturalScale, allocatedGridIntegerAxis, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hscale hT

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal ENNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "pointCap" => (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "physicalVolume" => (∏ q : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))),
  R (Sigma.fst (Subtype.val (Sigma.fst q))) : ℝ)

variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset α) * (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "gridRef" => allocatedFrozenJetReference B U b S rowTypes

noncomputable def allocatedCutoffGridRadius (a : gridAxes) : ℝ :=
  ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
    (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a).1 (ig a).2) : ℝ) + 1))

omit [DecidableEq α] in
theorem allocatedCutoffGridRadius_nonneg (a : gridAxes) :
    0 ≤ allocatedCutoffGridRadius (α := α) B U b S r a := by
  unfold allocatedCutoffGridRadius
  positivity

noncomputable def allocatedCutoffGridRowWindow (a : gridAxes) :
    Finset (CoefficientJetAxisRow rowTypes a.val) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact naturalScaleIntegerWindow (rowSets j)
      (allocatedCutoffGridRadius (α := α) B U b S r ⟨⟨j, .inr i⟩, ha⟩)
      (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)

include hR in
omit [DecidableEq α] in
theorem allocatedCutoffGridRowWindow_card_le (a : gridAxes) :
    ((allocatedCutoffGridRowWindow B U b S rowSets r a).card : ℝ) ≤
      (2 * allocatedCutoffGridRadius (α := α) B U b S r a + 3) ^ (rowSets (ig a).1).card *
        (axisN a : ℝ) ^ (rowSets (ig a).1).card := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · dsimp only [allocatedCutoffGridRowWindow, allocatedGridNaturalScale, allocatedGridIntegerAxis]
    convert naturalScaleIntegerWindow_card_le (rowSets j)
      (allocatedCutoffGridRadius_nonneg (α := α) B U b S r ⟨⟨j, .inr i⟩, ha⟩)
      (allocatedPrincipalGridScale_pos_of_radius (G := G) B U b hR j i) using 1
    · congr 2
    · simp only [Fintype.card_coe]

omit [DecidableEq α] in
theorem allocatedCutoffGridRowWindow_measurable (a : gridAxes) :
    MeasurableSet (↑(allocatedCutoffGridRowWindow B U b S rowSets r a) : Set (CoefficientJetAxisRow rowTypes a.val)) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · change MeasurableSet (↑(naturalScaleIntegerWindow (rowSets j)
        (allocatedCutoffGridRadius (α := α) B U b S r ⟨⟨j, .inr i⟩, ha⟩)
        (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)) : Set (rowTypes j → ℤ))
    exact Finset.measurableSet _

omit [DecidableEq α] in
theorem allocatedCutoffGridRowWindow_measure_lt_top (a : gridAxes) :
    coefficientJetAxisReference rowTypes a.val (↑(allocatedCutoffGridRowWindow B U b S rowSets r a) :
      Set (CoefficientJetAxisRow rowTypes a.val)) < ∞ := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · change Measure.count (↑(naturalScaleIntegerWindow (rowSets j)
        (allocatedCutoffGridRadius (α := α) B U b S r ⟨⟨j, .inr i⟩, ha⟩)
        (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)) : Set (rowTypes j → ℤ)) < ∞
    rw [Measure.count_apply_finset]
    simp

noncomputable def allocatedCutoffGridRegion : Set (AllocatedFrozenJetRows B U b S rowTypes) :=
  Set.univ.pi (fun a => (↑(allocatedCutoffGridRowWindow B U b S rowSets r a) : Set (CoefficientJetAxisRow rowTypes a.val)))

noncomputable def allocatedCutoffGridVolumeCap : ℝ :=
  ∏ a : gridAxes, (2 * allocatedCutoffGridRadius (α := α) B U b S r a + 3) ^ (rowSets (ig a).1).card

omit [DecidableEq α] in
theorem allocatedCutoffGridRegion_measurable :
    MeasurableSet (allocatedCutoffGridRegion B U b S rowSets r) :=
  MeasurableSet.univ_pi (allocatedCutoffGridRowWindow_measurable B U b S rowSets r)

omit [DecidableEq α] in
theorem allocatedCutoffGridRegion_measure_lt_top :
    gridRef (allocatedCutoffGridRegion B U b S rowSets r) < ∞ := by
  rw [allocatedFrozenJetReference, allocatedCutoffGridRegion, Measure.pi_pi]
  exact ENNReal.prod_lt_top (fun a _ => allocatedCutoffGridRowWindow_measure_lt_top B U b S rowSets r a)

include hR in
omit [DecidableEq α] in
theorem allocatedCutoffGridRegion_measure_le :
    (gridRef).real (allocatedCutoffGridRegion B U b S rowSets r) ≤
      allocatedCutoffGridVolumeCap B U b S rowSets r * allocatedFullGridNaturalVolume B U b S rowSets := by
  have hrow (a : gridAxes) : (coefficientJetAxisReference rowTypes a.val).real
      (↑(allocatedCutoffGridRowWindow B U b S rowSets r a) : Set (CoefficientJetAxisRow rowTypes a.val)) ≤
        (2 * allocatedCutoffGridRadius (α := α) B U b S r a + 3) ^ (rowSets (ig a).1).card *
          (axisN a : ℝ) ^ (rowSets (ig a).1).card := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · change (Measure.count : Measure (rowTypes j → ℤ)).real
        (↑(naturalScaleIntegerWindow (rowSets j)
        (allocatedCutoffGridRadius (α := α) B U b S r ⟨⟨j, .inr i⟩, ha⟩)
        (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)) : Set (rowTypes j → ℤ)) ≤ _
      rw [measureReal_def, Measure.count_apply_finset, ENNReal.toReal_natCast]
      exact allocatedCutoffGridRowWindow_card_le B U b S rowSets r hR ⟨⟨j, .inr i⟩, ha⟩
  calc
    _ = ∏ a : gridAxes, (coefficientJetAxisReference rowTypes a.val).real
        (↑(allocatedCutoffGridRowWindow B U b S rowSets r a) : Set (CoefficientJetAxisRow rowTypes a.val)) := by
      simp only [measureReal_def, allocatedFrozenJetReference, allocatedCutoffGridRegion,
        Measure.pi_pi, ENNReal.toReal_prod]
    _ ≤ ∏ a : gridAxes, ((2 * allocatedCutoffGridRadius (α := α) B U b S r a + 3) ^ (rowSets (ig a).1).card *
          (axisN a : ℝ) ^ (rowSets (ig a).1).card) :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun a _ => hrow a)
    _ = _ := by rw [Finset.prod_mul_distrib]; rfl

omit [DecidableEq α] in
theorem allocatedCutoffGridRegion_mem_of_bound
    (z : AllocatedFrozenJetRows B U b S rowTypes)
    (hz : ∀ a t, |(allocatedGridIntegerValues B U b S rowSets a (z a) t : ℝ)| ≤
      allocatedCutoffGridRadius (α := α) B U b S r a * (axisN a : ℝ)) :
    z ∈ allocatedCutoffGridRegion B U b S rowSets r := by
  apply Set.mem_univ_pi.mpr
  intro a
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact mem_naturalScaleIntegerWindow_of_bound _ _ _ (hz ⟨⟨j, .inr i⟩, ha⟩)

include hR hC hchart hbudget in
theorem allocatedProductSiteCutoff_mem_gridRegion
    (z : MixedCoveredJetSource I rowTypes E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j)))
    (hne : cutoff (chart z) ≠ 0) :
    (split z.1).1 ∈ allocatedCutoffGridRegion B U b S rowSets r :=
  allocatedCutoffGridRegion_mem_of_bound B U b S rowSets r (split z.1).1
    (allocatedProductSiteCutoff_grid_natural_bound B U b S rowSets o hb bW d r hr hR C hC hchart hbudget z hz hne)

noncomputable def allocatedCutoffGridEnvelope (z : AllocatedFrozenJetRows B U b S rowTypes) : ℝ :=
  (allocatedCutoffGridRegion B U b S rowSets r).indicator
    (fun _ => (allocatedFullGridNaturalVolume B U b S rowSets)⁻¹) z

include hR in
omit [DecidableEq α] in
theorem allocatedCutoffGridEnvelope_nonneg (z : AllocatedFrozenJetRows B U b S rowTypes) :
    0 ≤ allocatedCutoffGridEnvelope B U b S rowSets r z := by
  apply Set.indicator_nonneg
  intro _ _
  exact inv_nonneg.mpr (allocatedFullGridNaturalVolume_pos B U b hR S rowSets).le

omit [DecidableEq α] in
theorem allocatedCutoffGridEnvelope_measurable :
    Measurable (allocatedCutoffGridEnvelope B U b S rowSets r) :=
  measurable_const.indicator (allocatedCutoffGridRegion_measurable B U b S rowSets r)

omit [DecidableEq α] in
theorem allocatedCutoffGridEnvelope_integrable :
    Integrable (allocatedCutoffGridEnvelope B U b S rowSets r) gridRef :=
  (integrableOn_const (allocatedCutoffGridRegion_measure_lt_top B U b S rowSets r).ne).integrable_indicator
    (allocatedCutoffGridRegion_measurable B U b S rowSets r)

include hR in
omit [DecidableEq α] in
theorem allocatedCutoffGridEnvelope_integral_le :
    (∫ z, allocatedCutoffGridEnvelope B U b S rowSets r z ∂gridRef) ≤
      allocatedCutoffGridVolumeCap B U b S rowSets r := by
  have hN := allocatedFullGridNaturalVolume_pos B U b hR S rowSets
  unfold allocatedCutoffGridEnvelope
  rw [integral_indicator (allocatedCutoffGridRegion_measurable B U b S rowSets r),
    setIntegral_const, smul_eq_mul]
  calc
    _ ≤ (allocatedCutoffGridVolumeCap B U b S rowSets r * allocatedFullGridNaturalVolume B U b S rowSets) *
        (allocatedFullGridNaturalVolume B U b S rowSets)⁻¹ :=
      mul_le_mul_of_nonneg_right (allocatedCutoffGridRegion_measure_le B U b S rowSets r hR) (inv_nonneg.mpr hN.le)
    _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hN.ne', mul_one]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal ENNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α]
variable (rowSets : Fin m → Finset (Finset α))
variable (r : ℝ≥0)

noncomputable def allocatedUniformGridVolumeCap : ℝ :=
  ∏ a : LayerSamplerAxis I n,
    (2 * (((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
      (8 * ((Fintype.card (B a) : ℝ) + 1))) + 3) ^ (rowSets a.1).card

theorem allocatedUniformGridVolumeCap_one_le :
    1 ≤ allocatedUniformGridVolumeCap B rowSets r := by
  unfold allocatedUniformGridVolumeCap
  apply Finset.one_le_prod₀
  intro a _
  apply one_le_pow₀
  have h : 0 ≤ (((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
      (8 * ((Fintype.card (B a) : ℝ) + 1))) := by positivity
  linarith

theorem allocatedCutoffGridVolumeCap_le_uniform :
    allocatedCutoffGridVolumeCap B U b S rowSets r ≤ allocatedUniformGridVolumeCap B rowSets r := by
  unfold allocatedCutoffGridVolumeCap allocatedUniformGridVolumeCap
  apply Finset.prod_le_prod_of_injOn₀
    (fun a : {a // allocatedGridAxis (I := I) U b S.value a} => a.val)
    (fun _ _ _ _ h => Subtype.ext h) (Finset.subset_univ _)
  · intro a _
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · dsimp only [allocatedCutoffGridRadius, allocatedGridIntegerAxis]
      rw [layerIntegerPrincipalSlots_card]
  · intro a _
    have hrad := allocatedCutoffGridRadius_nonneg (α := α) B U b S r a
    exact pow_nonneg (by positivity) _
  · intro a _ _
    apply one_le_pow₀
    have h : 0 ≤ (((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
        (8 * ((Fintype.card (B a) : ℝ) + 1))) := by positivity
    linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedScaledIdealCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)

include hWitness in
theorem exists_allocated_ideal_cover_error
    {p₁ w e E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w (allocatedIdealProfileLog m p₁ e) E)
    (hEbudget : E + 4 ≤ p₁)
    {Nt Den Cc : activeAxes → ℝ} {L : ℝ≥0}
    (hBounds : ∀ r a, ((witnesses r).expansion a).Bounds (Nt a) (Den a) (Cc a) L ((siteH) a))
    {K : ℕ} (hSampling : AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p₁) (hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j) :
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((witnesses r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
        (Real.toNNReal (Real.exp p₁) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses r).expansion k)
          (4 * commonSitePeriod (witnesses r).expansion k)) (g r k s) ∧ ∀ z, ‖g r k s z‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (witnesses r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      allocatedResidueCoverCoefficientMass B U b S q witnesses ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
        (x : G → IntegerScalarCubeBox (Fin dim) S.value)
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
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ Real.exp w)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w (allocatedIdealProfileLog m p₁ e) ≤ P₀)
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
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S q witnesses hb o bW d g τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  obtain ⟨g, hg, hc, hmass, hcover⟩ := exists_allocated_ideal_residue_cover B U b hR hσ S q
    witnesses hb o bW d hBounds Qsite hQsite C hC (Real.toNNReal (Real.exp p₁))
    (fun j => (hRi j).trans (Real.le_coe_toNNReal _)) hσ1 Cinv hCinv hchart hsmall
  refine ⟨g, hg, hc, hmass, ?_⟩
  intro τ hτ hτ1 hτe x hmask hperiod X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _
    p hp hmp stride hs R₁ S₀ ρ hS hSP hρ hρP hstride H hsize hrank hR₁ cells hcells W hW hwidth f law error
  let CM : ℝ≥0 := ⟨Real.exp w, (Real.exp_pos _).le⟩
  let Cf : ℝ≥0 := ⟨Real.exp (allocatedIdealProfileLog m p₁ e), (Real.exp_pos _).le⟩
  have hfb := allocatedPhysicalLongIdeal_primitive_bound B U b hR S rowSets hp₁ he
    (by simpa only [Fintype.card_fin] using hdimSmall) hvars hI hn₁ hRi τ hτ hτe
  have hprevious := allocated_residue_site_primitive_error B U b hR hσ S q δ witnesses hWitness
    hp₁ hw (allocatedIdealProfileLog_nonneg m hp₁ he) hE hdimSmall hvars hI hn₁ hJ
    M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  obtain ⟨hZ, hmean, htest⟩ := @hprevious x hb o Q _ bW d _ _ f CM Cf
    (Real.one_le_exp_iff.mpr hw) hfb (le_refl _) (le_refl _) hmask hperiod C V hC hV hCexp hVexp
    X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride H hsize hrank hR₁ cells hcells W hW hwidth
  let oldError := fun z : Option (Fin dim) × X → ℤ =>
    law.complexMean (fun y₀ =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f
        (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
    (law.fiberLaw (principalResidueLabel q)).complexMean (fun r =>
      allocatedSupportedResidueSiteProfile B U b hR hσ S q x hb o bW d f witnesses r
        (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)))
  have hid : oldError = error := by
    funext z
    exact congrArg (fun t : ℂ => law.complexMean (fun y₀ =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f
        (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) - t)
      (hcover τ hτ hτ1 x p hp hmp (standardPhysicalCubeOutput z))
  change selectedResidueDensityMass stride cells W (fun z => ‖oldError z‖) ≤ Real.exp (-E) at hmean
  refine ⟨hZ, by simpa only [hid] using hmean, ?_⟩
  intro φ hφ
  have ht := htest φ hφ
  change ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
    (oldError z * φ z)‖ ≤ Real.exp (-E) at ht
  simpa only [hid] using ht

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

variable {p₁ w e E : ℝ}
local notation "δ" => allocatedSitePrimitiveTolerance m p₁ w (allocatedIdealProfileLog m p₁ e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

variable (hq : 0 < q) (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
variable (P Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap pointTolerance / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "cap" => (fun a : activeAxes => allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))))
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "freq" => (fun a : activeAxes => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) P ((torus) a : ℝ) ((bias) a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

include hq hsize in
theorem exists_constructed_allocated_ideal_cover_error
    (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hEbudget : E + 4 ≤ p₁) (hP : 1 ≤ P)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (T : ℝ) (hT : 0 ≤ T)
    (hcap : allocatedGridFamilyCap B (rowFamily) P + 1 ≤ Real.exp T)
    (hΛbudget : allocatedSiteConstructionLog m p₁ w (allocatedIdealProfileLog m p₁ e) E T ≤ Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card (Fin dim) : ℝ≥0) ≤ Real.exp Λ) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        AllocatedResidueSiteWitness (dim := dim) B U b S q r.val,
      (∀ r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p₁) (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        (∀ a, ((witnesses r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp p₁) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses r).expansion k)
          (4 * commonSitePeriod (witnesses r).expansion k)) (g r k s) ∧ ∀ z, ‖g r k s z‖ ≤ 1) ∧
      (∀ r, (∑ k, ‖coverSiteCoefficient (witnesses r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      allocatedResidueCoverCoefficientMass B U b S q witnesses ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
        (x : G → IntegerScalarCubeBox (Fin dim) S.value)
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
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ Real.exp w)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w (allocatedIdealProfileLog m p₁ e) ≤ P₀)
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
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S q witnesses hb o bW d g τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  have hv := allocatedIdealProfileLog_nonneg m hp₁ he
  have hδ := allocatedSitePrimitiveTolerance_pos m p₁ w (allocatedIdealProfileLog m p₁ e) E
  have hΛ := (allocatedSiteConstructionLog_bounds m hp₁ hw hv hE hT).1.trans hΛbudget
  have hwindow := allocatedSiteConstruction_primitive_budget B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hp₁ hw hv hE hT hP hvars hI hn₁ hcap
  have hHΛ : ∀ a : activeAxes, (siteH) a ≤ Real.exp Λ :=
    fun a => ((hwindow (ig a.val)).1).trans (Real.exp_le_exp.mpr hΛbudget)
  have hδΛ : ∀ a : activeAxes, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ :=
    fun a => ((hwindow (ig a.val)).2).trans (Real.exp_le_exp.mpr hΛbudget)
  obtain ⟨K, hK, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  obtain ⟨witnesses, hBounds, hWitnesses⟩ := exists_allocated_residue_site_sampling
    B U b hR hσ S q hq hsize P δ Λ M hP hδ hΛ hgamma L hL hcP hsP hM hB hHΛ hδΛ hLΛ
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  intro hb o Q _ bW d _ _ C V hC hV hCexp hVexp hRi hσ1 Qsite hQsite Cinv hCinv hchart hsmall
  have hBounds' := hBounds
  dsimp only [allocatedActiveSiteBounds] at hBounds'
  exact exists_allocated_ideal_cover_error B U b hR hσ S q δ witnesses hWitnesses
    hp₁ hw he hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ (le_refl _) hEbudget hBounds'
    (K := K) (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))
    hb o bW d C V hC hV hCexp hVexp hRi hσ1 Qsite hQsite Cinv hCinv hchart hsmall

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

variable {p₀ p₁ w e E : ℝ}
local notation "δ" => allocatedSitePrimitiveTolerance m p₁ w (allocatedIdealProfileLog m p₁ e) E
local notation "Λ" => allocatedSiteSpectrumLog m p₁ w (allocatedIdealProfileLog m p₁ e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

variable (hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

include hsize in
theorem exists_cutoff_mask_good_kernel_ideal_cover_family
    (hw : 0 ≤ w) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (hp₀ : 0 ≤ p₀) (hcutoff : (M₀ : ℝ) ≤ Real.exp p₀)
    (hSourceLog : canonicalScalarSourceLog m p₀ ≤ p₁)
    (hmaskBudget : (m * 2 ^ (m + 1) : ℕ) * p₀ ≤ w)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hEbudget : E + 4 ≤ p₁)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩)) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p₁) (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp p₁) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w (allocatedIdealProfileLog m p₁ e) ≤ P₀)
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
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  have hp₁ := (canonicalScalarSourceLog_bounds m hp₀).1.trans hSourceLog
  have hM₀ := hcutoff.trans (Real.exp_le_exp.mpr
    ((canonicalScalarSourceLog_bounds m hp₀).2.trans hSourceLog))
  have hPp := (canonicalScalarSourceEnvelope_le_exp m hp₀ hcutoff).trans
    (Real.exp_le_exp.mpr hSourceLog)
  obtain ⟨hP, hcP, hsources⟩ := canonicalScalarSourceEnvelope_bounds m M₀
  have hsP := hsources dim hdimSmall
  have hL := scalarSourceTransitionBound_spec.2
  have hv := allocatedIdealProfileLog_nonneg m hp₁ he
  have hδ := allocatedSitePrimitiveTolerance_pos m p₁ w (allocatedIdealProfileLog m p₁ e) E
  have hΛ := (allocatedSiteSpectrumLog_bounds m hp₁ hw hv hE).2.2.2.1
  have hspec := allocatedSiteSpectrum_primitive_budget B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hp₁ hw hv hE hP hPp hvars hI hn₁
  obtain ⟨K, hK, hSampling⟩ :=
    exists_allocated_boolean_rows_sampling.{uX,uJ,uG,uI,uB,uQ} m dim
  have hsizeFamily (t : Fin M₀) : (Fintype.card (Fin dim) + 1) * period t ≤ S.value :=
    (Nat.mul_le_mul_left _ (kernelPeriodCandidate_le (m + 1) t)).trans hsize
  have hsourceFamily (t : Fin M₀) :
      scalarCubePrimitiveEnvelope (Fin dim) L 1 0 (period t) ≤ P := by
    have hperiodSize : (period t : ℝ) ≤ (M₀ ^ (m + 1) : ℕ) := by
      exact_mod_cast kernelPeriodCandidate_le (m + 1) t
    have hcap := paddedResidueDensityCap_mono (Fin dim) (kernelPeriodCandidate_le (m + 1) t)
    dsimp only [scalarCubePrimitiveEnvelope] at hsP ⊢
    linarith only [hsP, hperiodSize, hcap]
  have hex (t : Fin M₀) := exists_allocated_residue_site_sampling.{uG,uI,uB,uJ,uQ,uX}
    B U b hR hσ S (period t) (kernelPeriodCandidate_pos (m + 1) t) (hsizeFamily t)
    P δ Λ M hP hδ hΛ hgamma L hL hcP (hsourceFamily t) hM hB
    (fun a => (hspec (ig a.val)).1)
    (fun a => (hspec (ig a.val)).2.1)
    (fun a => (hspec (ig a.val)).2.2)
  choose witnesses hBounds hWitnesses using hex
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  intro hb o Q _ bW d _ _ C V hC hV hCexp hVexp hRi hσ1 Qsite hQsite Cinv hCinv hchart hsmall
  have hBounds' := hBounds
  dsimp only [allocatedActiveSiteBounds] at hBounds'
  have hcover (t : Fin M₀) := exists_allocated_ideal_cover_error B U b hR hσ S (period t)
    δ (witnesses t) (hWitnesses t) hp₁ hw he hE hdimSmall hvars hI hn₁ hJ
    M₀ (kernelPeriodCandidate_le (m + 1) t) hM₀ hS₁ (le_refl _) hEbudget (hBounds' t)
    (K := K) (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))
    hb o bW d C V hC hV hCexp hVexp hRi hσ1 Qsite hQsite Cinv hCinv hchart hsmall
  choose g hg hc hmass hcomparison using hcover
  refine ⟨g, hg, hc, hmass, ?_⟩
  intro x selection κ hx
  have hrows : ∀ j (z : rowTypes j), z.val.card ≤ j.val + 1 :=
    fun j z => (mem_boundedBooleanJetRows (j.val + 1) z.val).mp z.property
  obtain ⟨t, hspatial, hperiod⟩ := goodKernel_periodFamily selection x hx (m + 1) (by omega)
    (fun j : Fin m => j.val + 1) (fun j => by omega) rows
    (fun _ => Subtype.val_injective) hrows
  refine ⟨t, hspatial, hperiod, ?_⟩
  have hMpos : 0 < M₀ := by
    obtain ⟨a, ha, haM, _⟩ := hx.2
    exact ha.trans_le haM
  intro τ hτ hτ1 hτe
  refine @hcomparison t τ hτ hτ1 hτe x ?_ hperiod
  intro y₀ j z
  have hbound := allocatedIntegerKernelMask_bound B U b S x rows hMpos selection hx
    (by simpa only [Fintype.card_fin] using hdimSmall)
    (fun _ => Subtype.val_injective) hrows j (period t)
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict grid y₀) rows j
      (principalAxisRestrict (fun a => ¬grid a) y₀)) (period t)) z
  exact ⟨hbound.1, hbound.2.trans
    ((layerKernelIndexBound_le_exp m hcutoff).trans (Real.exp_le_exp.mpr hmaskBudget))⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p e E : ℝ}
local notation "S" => allocatedSiteScale (G := G) B U b hR hσ p e E
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

local notation "sourceParameter" => allocatedSiteSourceLog m p e E
local notation "maskLog" => allocatedSiteKernelMaskLog m p
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

theorem exists_scaled_good_kernel_ideal_cover_family
    (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn₁ : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hcutoff : (M₀ : ℝ) ≤ Real.exp p)
    (hRi₀ : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    (hσi₀ : ∀ j, (σ j)⁻¹ ≤ Real.exp p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ sitePeriods (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp sourceParameter) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp sourceParameter)
    (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp sourceParameter) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) (LayerSamplerScale.value S))
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) ≤ P₀)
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
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  obtain ⟨_, _, hpSource, hEbudget, hCSource, hScaleSource⟩ :=
    allocatedSiteSourceLog_bounds m hp he hE
  have hw := allocatedSiteKernelMaskLog_nonneg m hp
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hscale := allocatedSiteScale_upper (G := G) B U b hR hσ rows hrowdim
    (fun _ => Subtype.val_injective) hp he hE hvars hI hn₁ hRi₀ hσi₀
  have hsize := allocatedSiteScale_period_window (G := G) B U b hR hσ hdimSmall hp he hE hcutoff
  have hblocks := allocatedUniformBlocks_spectrum_bound B rowSets hrowdim hBlocks
  have hgamma (a : activeAxes) : principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ (LayerSamplerScale.value S) :=
    principalProfileSize_le_natScale (hR _).le (hR1 _) _ (LayerSamplerScale.value S) (LayerSamplerScale.positive S)
  obtain ⟨K, hK, witnesses, hBounds, hgeometry⟩ := exists_cutoff_mask_good_kernel_ideal_cover_family
    (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) («S» := S) (M₀ := M₀)
    (hsize := hsize) (M := sitePeriods) (p₀ := p) (p₁ := sourceParameter) (w := maskLog)
    hw he hE hdimSmall (hvars.trans hpSource) (fun j => (hI j).trans hpSource)
    (fun j => (hn₁ j).trans hpSource) (fun j => (hJ j).trans hpSource)
    hp hcutoff hCSource le_rfl (hscale.trans (Real.exp_le_exp.mpr hScaleSource))
    hEbudget hgamma (fun _ => rfl) (fun a => hblocks (ig a.val))
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  intro hb o Q _ bW d _ _ C V hC hV hCexp hVexp hσ1 Qsite hQsite Cinv hCinv hchart hsmall
  exact hgeometry hb o bW d C V hC hV hCexp hVexp
    (fun j => (hRi₀ j).trans (Real.exp_le_exp.mpr hpSource))
    hσ1 Qsite hQsite Cinv hCinv hchart hsmall

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedNormalizedTorusCutoff
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ} (r : ℝ≥0) (hr : 0 < r)
local notation "ambient" => JetAmbientIndex (fun _ : Fin m => Unit) J

noncomputable def allocatedBufferedTorusCutoff : (ambient → UnitAddCircle) → ℝ :=
  smallBoxTorusKernel (allocatedBufferedAmbientCutoff (R := R) U b o r hr)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedBufferedTorusCutoff_range (x : ambient → UnitAddCircle) :
    0 ≤ allocatedBufferedTorusCutoff (R := R) U b o r hr x ∧
      allocatedBufferedTorusCutoff (R := R) U b o r hr x ≤ 1 := by
  apply smallBoxTorusKernel_range _ zero_le_one (allocatedBufferedAmbientCutoff_range U b o r hr)
  intro z hz i
  exact (allocatedBufferedAmbientCutoff_support U b o r hr hR C hC hchart hbudget z hz i).trans_lt (by norm_num)

include hR hC hchart hbudget in
theorem allocatedBufferedTorusCutoff_lipschitz
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    LipschitzWith ((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
      (K * ∑ j, Cforward j * Fintype.card (J j))) (allocatedBufferedTorusCutoff (R := R) U b o r hr) := by
  apply smallBoxTorusKernel_lipschitz _
    (allocatedBufferedAmbientCutoff_lipschitz U b o r hr hR Cforward hforward K hK)
    (fun z => (allocatedBufferedAmbientCutoff_range U b o r hr z).1)
  intro z hz i
  exact (allocatedBufferedAmbientCutoff_support U b o r hr hR C hC hchart hbudget z hz i).trans_lt (by norm_num)

include hR hC hchart hbudget in
theorem allocatedBufferedTorusCutoff_local (z : ambient → ℝ) (hz : ∀ i, |z i| < 1 / 2) :
    allocatedBufferedTorusCutoff (R := R) U b o r hr (fun i => (z i : UnitAddCircle)) =
      allocatedBufferedAmbientCutoff (R := R) U b o r hr z := by
  apply smallBoxTorusKernel_local _ _ z hz
  intro v hv i
  exact (allocatedBufferedAmbientCutoff_support U b o r hr hR C hC hchart hbudget v hv i).trans_lt (by norm_num)

include hR hC hchart hbudget in
theorem allocatedBufferedTorusCutoff_zero_outside_quarter (x : ambient → UnitAddCircle)
    (hx : ∃ i, 1 / 4 < ‖x i‖) : allocatedBufferedTorusCutoff (R := R) U b o r hr x = 0 :=
  smallBoxTorusKernel_zero_outside_quarter _
    (allocatedBufferedAmbientCutoff_support U b o r hr hR C hC hchart hbudget) x hx

variable {G : Type*} [Fintype G]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

include hR hC hchart hbudget in
theorem allocatedBufferedTorusCutoff_eq_siteChart
    (y : EuclideanJetLayers U (fun _ => Unit)) :
    (allocatedBufferedTorusCutoff (R := R) U b o r hr (coveredJetAmbientTorus U d y) : ℂ) =
      allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) y := by
  let chart := mixedCoveredJetChart (O := fun _ => Unit) U o b hb bW d
  let region := mixedCoveredJetRegion (O := fun _ => Unit) (E := E) U o b d
    (fun j _ => standardLatticeSmallBox (J j))
  rw [allocatedBufferedSiteChartFactor_enlarge B U b S o hb bW d r hr (fun _ => 1)
    hR C hC hchart hbudget (fun j _ => standardLatticeSmallBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) (fun _ _ => Set.Subset.rfl)]
  by_cases hy : y ∈ chart '' region
  · obtain ⟨w, hw, rfl⟩ := hy
    rw [restrictedComplexChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Set.Subset.rfl)) hw,
      Complex.ofReal_one, one_mul, coveredJetAmbientTorus_chart U b hb o bW d w]
    have hs : ∀ i, |mixedJetAmbientPoint U b o w.1 i| < 1 / 2 := by
      rintro ⟨j, t, i⟩
      exact (hw j (Set.mem_univ j) t (Set.mem_univ t)).1 i
    rw [allocatedBufferedTorusCutoff_local U b o r hr hR C hC hchart hbudget _ hs]
    unfold allocatedBufferedAmbientCutoff allocatedBufferedMixedSiteFactor bufferedCoordinateProjection
    rw [allocatedFullAmbientSiteCoordinates_point, mul_one]
  · rw [restrictedComplexChartDensity_zero _ _ _ _ hy]
    suffices hz : allocatedBufferedTorusCutoff (R := R) U b o r hr (coveredJetAmbientTorus U d y) = 0 by
      rw [hz, Complex.ofReal_zero]
    by_contra hn
    obtain ⟨v, hv, he, _⟩ := smallBoxTorusKernel_nonzero_quarter_lift _
      (allocatedBufferedAmbientCutoff_support U b o r hr hR C hC hchart hbudget)
      (coveredJetAmbientTorus U d y) hn
    exact hy (coveredJetAmbientTorus_smallBox_mem_chart U b hb o bW d y v
      (fun i => congrFun he i) (fun i => (hv i).trans_lt (by norm_num)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J

variable (r : ℝ≥0) (hr : 0 < r)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rowAmbient" => JetAmbientIndex rowTypes J

noncomputable def allocatedProductTorusCutoff (z : rowAmbient → UnitAddCircle) : ℝ :=
  ∏ s : Finset α, allocatedBufferedTorusCutoff (R := R) U b o r hr (rowSiteAmbientTorus rowSets s z)

include hR hC hchart hbudget in
theorem allocatedProductTorusCutoff_range (z : rowAmbient → UnitAddCircle) :
    0 ≤ allocatedProductTorusCutoff (R := R) U b o r hr rowSets z ∧
      allocatedProductTorusCutoff (R := R) U b o r hr rowSets z ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun s _ => (allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget _).1)
  · exact Finset.prod_le_one₀ (fun s _ => (allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget _).1)
      (fun s _ => (allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget _).2)

include hR hC hchart hbudget in
theorem allocatedProductTorusCutoff_lipschitz (D : Fin m → ℝ≥0)
    (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    LipschitzWith (Fintype.card (Finset α) *
      (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
        (K * ∑ j, D j * Fintype.card (J j))) * ∑ j, ((rowSets j).card : ℝ≥0)))
      (allocatedProductTorusCutoff (R := R) U b o r hr rowSets) := by
  let f := fun s (z : rowAmbient → UnitAddCircle) =>
    (allocatedBufferedTorusCutoff (R := R) U b o r hr (rowSiteAmbientTorus rowSets s z) : ℂ)
  have hf (s : Finset α) : LipschitzWith
      (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
        (K * ∑ j, D j * Fintype.card (J j))) * ∑ j, ((rowSets j).card : ℝ≥0)) (f s) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Complex.isometry_ofReal.dist_eq]
    exact ((allocatedBufferedTorusCutoff_lipschitz U b o r hr hR C hC hchart hbudget D hD K hK).comp
      (rowSiteAmbientTorus_lipschitz rowSets s)).dist_le_mul z w
  have hbnd (s : Finset α) (z : rowAmbient → UnitAddCircle) : ‖f s z‖ ≤ (1 : ℝ≥0) := by
    have h := allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget (rowSiteAmbientTorus rowSets s z)
    simpa only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1, NNReal.coe_one] using h.2
  have h := (bounded_lipschitz_fintype_prod f (B := 1) le_rfl hf hbnd).2
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hd := h.dist_le_mul z w
  simpa only [f, ← Complex.ofReal_prod, Complex.isometry_ofReal.dist_eq,
    one_pow, mul_one, allocatedProductTorusCutoff] using hd

variable {G : Type*} [Fintype G]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

include hR hC hchart hbudget in
theorem allocatedProductTorusCutoff_eq (y : EuclideanJetLayers U rowTypes) :
    (allocatedProductTorusCutoff (R := R) U b o r hr rowSets (coveredJetAmbientTorus U d y) : ℂ) =
      allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y := by
  unfold allocatedProductTorusCutoff allocatedProductSiteCutoff
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro s _
  rw [← coveredRowsSiteValue_ambient]
  exact allocatedBufferedTorusCutoff_eq_siteChart U b o r hr hR C hC hchart hbudget B S hb bW d _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J

variable (r : ℝ≥0) (hr : 0 < r)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rowAmbient" => JetAmbientIndex rowTypes J

variable {G : Type*} [Fintype G]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "ampN" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖₊

noncomputable def allocatedNormalizedProductTorusCutoff (z : rowAmbient → UnitAddCircle) : ℝ :=
  amp * allocatedProductTorusCutoff (R := R) U b o r hr rowSets z

omit [∀ j, Fintype (E j)] [NeZero d] in
include hR hC hchart hbudget in
theorem allocatedNormalizedProductTorusCutoff_range (z : rowAmbient → UnitAddCircle) :
    0 ≤ allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S z ∧
      allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S z ≤ amp := by
  have h := allocatedProductTorusCutoff_range U b o r hr hR C hC hchart hbudget rowSets z
  exact ⟨mul_nonneg (norm_nonneg _) h.1,
    (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)).trans_eq (mul_one _)⟩

include hR hC hchart hbudget in
theorem allocatedNormalizedProductTorusCutoff_pullback (y : EuclideanJetLayers U rowTypes) :
    allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S (coveredJetAmbientTorus U d y) =
      amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr y‖ := by
  have he := congrArg norm (allocatedProductTorusCutoff_eq U b o r hr hR C hC hchart hbudget rowSets B S hb bW d y)
  rw [Complex.norm_real, Real.norm_of_nonneg
    (allocatedProductTorusCutoff_range U b o r hr hR C hC hchart hbudget rowSets _).1] at he
  exact congrArg (fun z => amp * z) he

variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
variable (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
local notation "cutoffL" => (Fintype.card (Finset α) *
  (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
    (K * ∑ j, D j * Fintype.card (J j))) * ∑ j, (Finset.card (rowSets j) : ℝ≥0)))

omit [∀ j, Fintype (E j)] [NeZero d] in
include hR hC hchart hbudget hD hK in
theorem allocatedNormalizedProductTorusCutoff_lipschitz :
    LipschitzWith (ampN * cutoffL) (allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S) := by
  have h := allocatedProductTorusCutoff_lipschitz U b o r hr hR C hC hchart hbudget rowSets D hD K hK
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change |amp * allocatedProductTorusCutoff U b o r hr rowSets z -
    amp * allocatedProductTorusCutoff U b o r hr rowSets w| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
  have hh := mul_le_mul_of_nonneg_left (h.dist_le_mul z w) (norm_nonneg (((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹))
  simpa only [Real.dist_eq, NNReal.coe_mul, coe_nnnorm, mul_assoc] using hh

omit [∀ j, Fintype (E j)] [NeZero d] in
include hR hC hchart hbudget hD hK in
theorem exists_allocated_normalized_cutoff_fourier {δ P : ℝ}
    (hδ : 0 < δ) (hP : 0 ≤ P) (hdim : (Fintype.card rowAmbient : ℝ) ≤ P)
    (hLip : ((ampN * cutoffL : ℝ≥0) : ℝ) ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), let _ : Fintype F := inst
    ∃ (frequency : F → rowAmbient → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * amp ∧
      ∀ z, ‖(allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S z : ℂ) -
        ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • z i)‖ ≤ δ := by
  have h := allocatedNormalizedProductTorusCutoff_lipschitz U b o r hr hR C hC hchart hbudget rowSets B S D hD K hK
  have hl : LipschitzWith (ampN * cutoffL)
      (fun z => (allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S z : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Complex.isometry_ofReal.dist_eq]
    exact h.dist_le_mul z w
  apply exists_ambient_torus_fourier_approximation _ (ampN * cutoffL) ampN hl _ hδ hP hdim hLip hδP
  intro z
  have hz := allocatedNormalizedProductTorusCutoff_range U b o r hr hR C hC hchart hbudget rowSets B S z
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.1, coe_nnnorm] using hz.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCutoffCoveredEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

set_option maxHeartbeats 650000 in
theorem mixedCoveredReference_product_mass_data
    {m : ℕ} {I O E : Fin m → Type*} {n : Fin m → ℕ}
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (E j)]
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P] (d : ℕ) [NeZero d]
    (g : (∀ a : {a // P a}, CoefficientJetAxisRow O a.val) → ℝ)
    (f : (∀ a : {a // ¬P a}, CoefficientJetAxisRow O a.val) → ℝ)
    (hg : Integrable g (Measure.pi (fun a : {a // P a} => coefficientJetAxisReference O a.val)))
    (hf : Integrable f (Measure.pi (fun a : {a // ¬P a} => coefficientJetAxisReference O a.val))) :
    Integrable (fun z : MixedCoveredJetSource I O E n d =>
      g (coefficientJetAxisSplit O I n P z.1).1 * f (coefficientJetAxisSplit O I n P z.1).2)
        (mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) d) ∧
      (∫ z : MixedCoveredJetSource I O E n d,
        g (coefficientJetAxisSplit O I n P z.1).1 * f (coefficientJetAxisSplit O I n P z.1).2
          ∂mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) d) =
        (∫ z, g z ∂Measure.pi (fun a : {a // P a} => coefficientJetAxisReference O a.val)) *
          ∫ z, f z ∂Measure.pi (fun a : {a // ¬P a} => coefficientJetAxisReference O a.val) := by
  let μd := (PMF.uniformOnFinite (∀ j, O j → E j → ZMod d)).toMeasure
  let μ := Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))
  let split := coefficientJetAxisSplit O I n P
  let F := fun z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ) =>
    g (split z).1 * f (split z).2
  have hs := coefficientJetAxisSplit_measurePreserving O I n P
  have hF : Integrable F μ := by
    have hp := hs.integrable_comp_of_integrable (hg.mul_prod hf)
    exact hp
  have hmass : μd.real Set.univ = 1 := by simp
  constructor
  · change Integrable (fun z : MixedCoveredJetSource I O E n d => F z.1) (μ.prod μd)
    exact hF.comp_fst μd
  · change (∫ z, F z.1 ∂μ.prod μd) = _
    rw [integral_fun_fst, hmass, one_smul]
    change (∫ z, (fun w : (∀ a : {a // P a}, CoefficientJetAxisRow O a.val) ×
      (∀ a : {a // ¬P a}, CoefficientJetAxisRow O a.val) => g w.1 * f w.2) (split z) ∂μ) = _
    dsimp only [split, μ]
    exact (hs.integral_comp split.measurableEmbedding
      (fun w : (∀ a : {a // P a}, CoefficientJetAxisRow O a.val) ×
        (∀ a : {a // ¬P a}, CoefficientJetAxisRow O a.val) => g w.1 * f w.2)).trans
      (integral_prod_mul g f)

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "pointCap" => (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "physicalVolume" => (∏ q : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))),
  R (Sigma.fst (Subtype.val (Sigma.fst q))) : ℝ)

variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset α) * (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

local notation "gridRef" => allocatedFrozenJetReference B U b S rowTypes
local notation "longRef" => allocatedLongJetReference B U b S rowTypes
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := rowTypes) (E := E) (n := n) d
local notation "gridE" => allocatedCutoffGridEnvelope B U b S rowSets r
local notation "longE" => allocatedRowIdealEnvelope B U b S rowSets r
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

noncomputable def allocatedCutoffRawEnvelope (z : MixedCoveredJetSource I rowTypes E n d) : ℝ :=
  gridE (split z.1).1 * (longE (split z.1).2 / scale)

omit [∀ j, Fintype (E j)] [NeZero d] in
theorem allocatedCutoffRawEnvelope_measurable :
    Measurable (allocatedCutoffRawEnvelope (E := E) B U b S rowSets d r) := by
  have hs : Measurable (fun z : MixedCoveredJetSource I rowTypes E n d => split z.1) :=
    (split).measurable.comp measurable_fst
  exact ((allocatedCutoffGridEnvelope_measurable B U b S rowSets r).comp (measurable_fst.comp hs)).mul
    (((allocatedRowIdealEnvelope_measurable B U b S rowSets r).comp (measurable_snd.comp hs)).div_const _)

include hR in
omit [∀ j, Fintype (E j)] [NeZero d] in
theorem allocatedCutoffRawEnvelope_nonneg (z : MixedCoveredJetSource I rowTypes E n d) :
    0 ≤ allocatedCutoffRawEnvelope B U b S rowSets d r z := by
  exact mul_nonneg (allocatedCutoffGridEnvelope_nonneg B U b S rowSets r hR _)
    (div_nonneg (allocatedRowIdealEnvelope_nonneg B U b S rowSets hR r _)
      (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U b S a).le)))

include hR in
theorem allocatedCutoffRawEnvelope_mass_data :
    Integrable (allocatedCutoffRawEnvelope (E := E) B U b S rowSets d r) raw ∧
      (∫ z, allocatedCutoffRawEnvelope (E := E) B U b S rowSets d r z ∂raw) =
        (∫ z, gridE z ∂gridRef) * ∫ z, longE z / scale ∂longRef := by
  exact mixedCoveredReference_product_mass_data (O := rowTypes) (E := E) grid d
    gridE (fun z => longE z / scale) (allocatedCutoffGridEnvelope_integrable B U b S rowSets r)
    ((allocatedRowIdealEnvelope_integrable B U b S rowSets hR r).div_const _)

include hR in
theorem allocatedCutoffRawEnvelope_integral_le (hσ1 : ∀ j, σ j ≤ 1) :
    (∫ z, allocatedCutoffRawEnvelope (E := E) B U b S rowSets d r z ∂raw) ≤
      allocatedCutoffGridVolumeCap B U b S rowSets r *
        (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) := by
  rw [(allocatedCutoffRawEnvelope_mass_data (E := E) B U b S rowSets d r hR).2]
  have hg := allocatedCutoffGridEnvelope_integral_le B U b S rowSets r hR
  have hl := allocatedRowIdealEnvelope_normalized_integral_le B U b S rowSets hR hσ1 r
  apply mul_le_mul hg hl
  · apply integral_nonneg
    intro z
    exact div_nonneg (allocatedRowIdealEnvelope_nonneg B U b S rowSets hR r z)
      (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U b S a).le))
  · exact (integral_nonneg (allocatedCutoffGridEnvelope_nonneg B U b S rowSets r hR)).trans hg

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "pointCap" => (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "physicalVolume" => (∏ q : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))),
  R (Sigma.fst (Subtype.val (Sigma.fst q))) : ℝ)

variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset α) * (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

local notation "gridRef" => allocatedFrozenJetReference B U b S rowTypes
local notation "longRef" => allocatedLongJetReference B U b S rowTypes
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := rowTypes) (E := E) (n := n) d
local notation "gridE" => allocatedCutoffGridEnvelope B U b S rowSets r
local notation "longE" => allocatedRowIdealEnvelope B U b S rowSets r
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "rawE" => allocatedCutoffRawEnvelope (E := E) B U b S rowSets d r
local notation "coverScale" => coveredJetArrayScale (O := rowTypes) U

noncomputable def allocatedCutoffCoveredEnvelope : EuclideanJetLayers U rowTypes → ℝ :=
  restrictedChartDensity chart region 1 (fun z => rawE z / coverScale)

theorem allocatedCutoffCoveredEnvelope_measurable :
    Measurable (allocatedCutoffCoveredEnvelope B U b S rowSets o hb bW d r) :=
  mixedCoveredJet_restrictedDensity_measurable U o b hb bW d _
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) _
    ((allocatedCutoffRawEnvelope_measurable (E := E) B U b S rowSets d r).div_const _)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

include hR in
theorem allocatedCutoffCoveredEnvelope_nonneg (y : EuclideanJetLayers U rowTypes) :
    0 ≤ allocatedCutoffCoveredEnvelope B U b S rowSets o hb bW d r y := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedCutoffCoveredEnvelope, restrictedChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o b hb bW d _
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz, one_mul]
    exact div_nonneg (allocatedCutoffRawEnvelope_nonneg B U b S rowSets d r hR z) (coveredJetArrayScale_pos U).le
  · rw [allocatedCutoffCoveredEnvelope, restrictedChartDensity_zero _ _ _ _ hy]

include hR hC hchart hbudget in
theorem allocatedProductIdealNormalizer_cutoff_le_covered_envelope
    (y : EuclideanJetLayers U rowTypes) :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ * ‖cutoff y‖ ≤
      allocatedCutoffCoveredEnvelope B U b S rowSets o hb bW d r y := by
  by_cases hzero : cutoff y = 0
  · simpa only [hzero, norm_zero, mul_zero] using
      allocatedCutoffCoveredEnvelope_nonneg B U b S rowSets o hb bW d r hR y
  have hrow : ∀ j, Fintype.card (Finset α) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j))) ≤ 1 / 4 := by
    intro j
    have hn : 0 ≤ (Fintype.card (Finset α) : ℝ) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC j)
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le)))
    nlinarith [hbudget j, Nat.cast_nonneg (α := ℝ) (rowSets j).card]
  obtain ⟨z, hz, rfl⟩ := allocatedProductSiteCutoff_mem_chart B U b S rowSets o hb bW d r hr
    hR C hC hchart hrow y hzero
  have hg := allocatedProductSiteCutoff_mem_gridRegion B U b S rowSets o hb bW d r hr
    hR C hC hchart hbudget z hz hzero
  have h := allocatedProductIdealNormalizer_cutoff_le_row_envelope B U b S rowSets o hb bW d r hr
    hR C hC hchart hbudget (A := 1) zero_le_one z hz
  simp only [mul_one] at h
  apply h.trans_eq
  rw [allocatedCutoffCoveredEnvelope, restrictedChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d _
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz, one_mul,
    allocatedCutoffRawEnvelope, allocatedCutoffGridEnvelope, Set.indicator_of_mem hg]
  have hN := allocatedFullGridNaturalVolume_pos B U b hR S rowSets
  have hS : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have hcov : 0 < coverScale := coveredJetArrayScale_pos U
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos (mul_pos hN hcov) hS).le]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : rowTypes j => ν j))

include hR in
theorem allocatedCutoffCoveredEnvelope_integrable :
    Integrable (allocatedCutoffCoveredEnvelope B U b S rowSets o hb bW d r) haar :=
  mixedCoveredJet_normalized_integrable U o b hb bW d ν _
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) rawE
    (allocatedCutoffRawEnvelope_measurable (E := E) B U b S rowSets d r)
    (allocatedCutoffRawEnvelope_mass_data (E := E) B U b S rowSets d r hR).1

include hR in
theorem allocatedCutoffCoveredEnvelope_integral_abs_le (hσ1 : ∀ j, σ j ≤ 1) :
    (∫ y, |allocatedCutoffCoveredEnvelope B U b S rowSets o hb bW d r y| ∂haar) ≤
      allocatedCutoffGridVolumeCap B U b S rowSets r *
        (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) := by
  have h := mixedCoveredJet_normalized_integral_abs_le U o b hb bW d ν _
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) rawE
    (allocatedCutoffRawEnvelope_measurable (E := E) B U b S rowSets d r)
    (allocatedCutoffRawEnvelope_mass_data (E := E) B U b S rowSets d r hR).1
  have habs : (fun z => |rawE z|) = rawE := funext (fun z =>
    abs_of_nonneg (allocatedCutoffRawEnvelope_nonneg B U b S rowSets d r hR z))
  rw [habs] at h
  exact h.trans (allocatedCutoffRawEnvelope_integral_le (E := E) B U b S rowSets d r hR hσ1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFixedSamplingCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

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

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

variable {p₀ p₁ w e E : ℝ}
local notation "δ" => allocatedSitePrimitiveTolerance m p₁ w (allocatedIdealProfileLog m p₁ e) E
local notation "Λ" => allocatedSiteSpectrumLog m p₁ w (allocatedIdealProfileLog m p₁ e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

variable (hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

variable {K : ℕ}
variable (hSampling : ∀ inst : ∀ j : Fin m,
    Fintype {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)},
  @AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K
    (fun j => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)})
    inst (fun _ => Subtype.val))

include hsize hSampling in
theorem cutoff_mask_good_kernel_ideal_cover_at_sampling
    (hw : 0 ≤ w) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (hp₀ : 0 ≤ p₀) (hcutoff : (M₀ : ℝ) ≤ Real.exp p₀)
    (hSourceLog : canonicalScalarSourceLog m p₀ ≤ p₁)
    (hmaskBudget : (m * 2 ^ (m + 1) : ℕ) * p₀ ≤ w)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hEbudget : E + 4 ≤ p₁)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩)) :
    ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p₁) (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp p₁) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w (allocatedIdealProfileLog m p₁ e) ≤ P₀)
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
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  have hp₁ := (canonicalScalarSourceLog_bounds m hp₀).1.trans hSourceLog
  have hM₀ := hcutoff.trans (Real.exp_le_exp.mpr
    ((canonicalScalarSourceLog_bounds m hp₀).2.trans hSourceLog))
  have hPp := (canonicalScalarSourceEnvelope_le_exp m hp₀ hcutoff).trans
    (Real.exp_le_exp.mpr hSourceLog)
  obtain ⟨hP, hcP, hsources⟩ := canonicalScalarSourceEnvelope_bounds m M₀
  have hsP := hsources dim hdimSmall
  have hL := scalarSourceTransitionBound_spec.2
  have hv := allocatedIdealProfileLog_nonneg m hp₁ he
  have hδ := allocatedSitePrimitiveTolerance_pos m p₁ w (allocatedIdealProfileLog m p₁ e) E
  have hΛ := (allocatedSiteSpectrumLog_bounds m hp₁ hw hv hE).2.2.2.1
  have hspec := allocatedSiteSpectrum_primitive_budget B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hp₁ hw hv hE hP hPp hvars hI hn₁
  have hsizeFamily (t : Fin M₀) : (Fintype.card (Fin dim) + 1) * period t ≤ S.value :=
    (Nat.mul_le_mul_left _ (kernelPeriodCandidate_le (m + 1) t)).trans hsize
  have hsourceFamily (t : Fin M₀) :
      scalarCubePrimitiveEnvelope (Fin dim) L 1 0 (period t) ≤ P := by
    have hperiodSize : (period t : ℝ) ≤ (M₀ ^ (m + 1) : ℕ) := by
      exact_mod_cast kernelPeriodCandidate_le (m + 1) t
    have hcap := paddedResidueDensityCap_mono (Fin dim) (kernelPeriodCandidate_le (m + 1) t)
    dsimp only [scalarCubePrimitiveEnvelope] at hsP ⊢
    linarith only [hsP, hperiodSize, hcap]
  have hex (t : Fin M₀) := exists_allocated_residue_site_sampling.{uG,uI,uB,uJ,uQ,uX}
    B U b hR hσ S (period t) (kernelPeriodCandidate_pos (m + 1) t) (hsizeFamily t)
    P δ Λ M hP hδ hΛ hgamma L hL hcP (hsourceFamily t) hM hB
    (fun a => (hspec (ig a.val)).1)
    (fun a => (hspec (ig a.val)).2.1)
    (fun a => (hspec (ig a.val)).2.2)
  choose witnesses hBounds hWitnesses using hex
  refine ⟨witnesses, hBounds, ?_⟩
  intro hb o Q _ bW d _ _ C V hC hV hCexp hVexp hRi hσ1 Qsite hQsite Cinv hCinv hchart hsmall
  have hBounds' := hBounds
  dsimp only [allocatedActiveSiteBounds] at hBounds'
  have hcover (t : Fin M₀) := exists_allocated_ideal_cover_error B U b hR hσ S (period t)
    δ (witnesses t) (hWitnesses t) hp₁ hw he hE hdimSmall hvars hI hn₁ hJ
    M₀ (kernelPeriodCandidate_le (m + 1) t) hM₀ hS₁ (le_refl _) hEbudget (hBounds' t)
    (K := K) (@hSampling (fun j => Finset.Subtype.fintype (rowSets j)))
    hb o bW d C V hC hV hCexp hVexp hRi hσ1 Qsite hQsite Cinv hCinv hchart hsmall
  choose g hg hc hmass hcomparison using hcover
  refine ⟨g, hg, hc, hmass, ?_⟩
  intro x selection κ hx
  have hrows : ∀ j (z : rowTypes j), z.val.card ≤ j.val + 1 :=
    fun j z => (mem_boundedBooleanJetRows (j.val + 1) z.val).mp z.property
  obtain ⟨t, hspatial, hperiod⟩ := goodKernel_periodFamily selection x hx (m + 1) (by omega)
    (fun j : Fin m => j.val + 1) (fun j => by omega) rows
    (fun _ => Subtype.val_injective) hrows
  refine ⟨t, hspatial, hperiod, ?_⟩
  have hMpos : 0 < M₀ := by
    obtain ⟨a, ha, haM, _⟩ := hx.2
    exact ha.trans_le haM
  intro τ hτ hτ1 hτe
  refine @hcomparison t τ hτ hτ1 hτe x ?_ hperiod
  intro y₀ j z
  have hbound := allocatedIntegerKernelMask_bound B U b S x rows hMpos selection hx
    (by simpa only [Fintype.card_fin] using hdimSmall)
    (fun _ => Subtype.val_injective) hrows j (period t)
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict grid y₀) rows j
      (principalAxisRestrict (fun a => ¬grid a) y₀)) (period t)) z
  exact ⟨hbound.1, hbound.2.trans
    ((layerKernelIndexBound_le_exp m hcutoff).trans (Real.exp_le_exp.mpr hmaskBudget))⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedNormalizedCutoffMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J

variable (r : ℝ≥0) (hr : 0 < r)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rowAmbient" => JetAmbientIndex rowTypes J

variable {G : Type*} [Fintype G]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "ampN" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖₊

variable (hbudgetRows : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset α) * (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : rowTypes j => ν j))
local notation "envelope" => allocatedCutoffCoveredEnvelope B U b S rowSets o hb bW d r
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

include hR hC hchart hbudgetRows hb bW in
theorem allocatedNormalizedProductTorusCutoff_mass (hσ1 : ∀ j, σ j ≤ 1) :
    Integrable (fun y => allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S
      (coveredJetAmbientTorus U d y)) haar ∧
    (∫ y, allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S
      (coveredJetAmbientTorus U d y) ∂haar) ≤
      allocatedUniformGridVolumeCap B rowSets r *
        (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
          Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) := by
  have hpoint : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4 := by
    intro j
    have hcost : 0 ≤ C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) :=
      mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le))
    have hsite : (1 : ℝ) ≤ Fintype.card (Finset α) := by
      exact_mod_cast (show 1 ≤ Fintype.card (Finset α) from Fintype.card_pos)
    have hcost' := mul_le_mul_of_nonneg_right hsite hcost
    have hprod : 0 ≤ (Fintype.card (Finset α) : ℝ) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j))) :=
      mul_nonneg (Nat.cast_nonneg _) hcost
    have hrow : (1 : ℝ) ≤ (rowSets j).card + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (rowSets j).card]
    have hstep := mul_le_mul_of_nonneg_right hrow hprod
    simp only [one_mul] at hcost' hstep
    exact hcost'.trans (hstep.trans (hbudgetRows j))
  have heq : (fun y : EuclideanJetLayers U rowTypes => allocatedNormalizedProductTorusCutoff U b o r hr rowSets B S
      (coveredJetAmbientTorus U d y)) = fun y => amp * ‖cutoff y‖ :=
    funext (fun y => allocatedNormalizedProductTorusCutoff_pullback U b o r hr hR C hC hchart hpoint rowSets B S hb bW d y)
  rw [heq]
  have hle (y : EuclideanJetLayers U rowTypes) : amp * ‖cutoff y‖ ≤ envelope y :=
    allocatedProductIdealNormalizer_cutoff_le_covered_envelope B U b S rowSets o hb bW d r hr
      hR C hC hchart hbudgetRows y
  have hE := allocatedCutoffCoveredEnvelope_integrable B U b S rowSets o hb bW d r hR ν
  have hm : Measurable (fun y => amp * ‖cutoff y‖) := measurable_const.mul
    (allocatedProductSiteCutoff_measurable B U b S rowSets d r hr hb o bW).norm
  have hi : Integrable (fun y => amp * ‖cutoff y‖) haar := hE.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hle y))
  refine ⟨hi, ?_⟩
  have hmass := allocatedCutoffCoveredEnvelope_integral_abs_le B U b S rowSets o hb bW d r hR ν hσ1
  have hmass' : (∫ y, envelope y ∂haar) ≤ allocatedCutoffGridVolumeCap B U b S rowSets r *
      (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) := by
    simpa only [abs_of_nonneg (allocatedCutoffCoveredEnvelope_nonneg B U b S rowSets o hb bW d r hR _)] using hmass
  exact (integral_mono hi hE hle).trans (hmass'.trans
    (mul_le_mul_of_nonneg_right (allocatedCutoffGridVolumeCap_le_uniform B U b S rowSets r) (by positivity)))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCommonCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedCommonScale (p c P e E : ℝ) : LayerSamplerScale (G := G) B U b R σ :=
  allocatedIdealScale (G := G) B U b hR hσ (allocatedComparisonDimension m p)
    (allocatedCommonScaleNumeric m p c P E) e (allocatedSiteKernelMaskLog m P)
    (allocatedReferenceIdealError m (allocatedComparisonDimension m p) P E)

theorem allocatedCommonScale_lower {p c P e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    Real.exp (allocatedCommonScaleNumeric m p c P E) ≤
      (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  exact allocatedIdealScale_ge_exp B U b hR hσ hD
    (allocatedCommonScaleNumeric_bounds m hp hc hP hE).1 he
    (allocatedSiteKernelMaskLog_nonneg m hP) (allocatedReferenceIdealError_nonneg m hD hP hE)

theorem allocatedCommonScale_period_window {dim M : ℕ} {p c P e E : ℝ}
    (hdim : dim ≤ m + 1) (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hM : (M : ℝ) ≤ Real.exp P) :
    (Fintype.card (Fin dim) + 1) * M ^ (m + 1) ≤
      (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value := by
  have hd : ((dim + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by
    exact_mod_cast (show dim + 1 ≤ m + 2 by omega)
  have hdim' : ((dim + 1 : ℕ) : ℝ) ≤ Real.exp (m + 2 : ℕ) :=
    hd.trans (by linarith [Real.add_one_le_exp ((m + 2 : ℕ) : ℝ)])
  have hpow := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg M) hM hP (m + 1) le_rfl
  have hprod := (mul_le_mul hdim' hpow (pow_nonneg (Nat.cast_nonneg M) _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  obtain ⟨_, _, _, _, _, _, hnum⟩ := allocatedCommonScaleNumeric_bounds m hp hc hP hE
  have hlog : ((m + 2 : ℕ) : ℝ) + (m + 1 : ℕ) * P ≤ allocatedCommonScaleNumeric m p c P E := by
    nlinarith [sq_nonneg P]
  have hout := hprod.trans ((Real.exp_le_exp.mpr hlog).trans
    (allocatedCommonScale_lower (G := G) B U b hR hσ hp hc hP he hE))
  simpa only [Fintype.card_fin] using
    (show (dim + 1) * M ^ (m + 1) ≤ (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value by
      exact_mod_cast hout)

theorem allocatedCommonScale_upper
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ m + 1)
    (hinj : ∀ j, Function.Injective (rows j))
    {p c P e E : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp c) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp c) :
    ((allocatedCommonScale (G := G) B U b hR hσ p c P e E).value : ℝ) ≤
      Real.exp (allocatedCommonScaleLog m p c P e E) := by
  have hd := allocatedComparisonDimensions_of_primitive B rows hq hinj hp hvars hI hn
  obtain ⟨hq, _, hcq, _⟩ := allocatedCommonScaleNumeric_bounds m hp hc hP hE
  exact allocatedIdealScale_upper B U b hR hσ hd hq he
    (allocatedSiteKernelMaskLog_nonneg m hP) (allocatedReferenceIdealError_nonneg m hd.nonneg hP hE)
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hcq))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hcq))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedCommonScale_refined_period_window
    {dim M modulus : ℕ} {p c P e E : ℝ}
    (hdim : dim ≤ m + 1) (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P)
    (he : 0 ≤ e) (hE : 0 ≤ E)
    (hmodulus : modulus ≤ M ^ (m + 1)) (hM : (M : ℝ) ≤ Real.exp P)
    {X : Type*} [Fintype X] (hX : (Fintype.card X : ℝ) ≤ P)
    (stride : X → ℕ) (hs : ∀ t, (stride t : ℝ) ≤ Real.exp P) :
    (Fintype.card (Fin dim) + 1) * residueRefinedPeriod modulus stride ≤
      (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value := by
  have hmod : (modulus : ℝ) ≤ Real.exp ((m + 1 : ℕ) * P) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hmodulus
      _ ≤ (Real.exp P) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul P (m + 1)).symm
  have hrefined := residueRefinedPeriod_exp_bound modulus stride hmod hs
  have hd : ((dim + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by
    exact_mod_cast (show dim + 1 ≤ m + 2 by omega)
  have hde : ((dim + 1 : ℕ) : ℝ) ≤ Real.exp (m + 2 : ℕ) :=
    hd.trans (by linarith [Real.add_one_le_exp ((m + 2 : ℕ) : ℝ)])
  obtain ⟨_, _, _, _, _, _, hnum⟩ := allocatedCommonScaleNumeric_bounds m hp hc hP hE
  have hcost : ((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) * P + Fintype.card X * P) ≤
      allocatedCommonScaleNumeric m p c P E := by
    nlinarith [mul_le_mul_of_nonneg_right hX hP]
  have hsize : ((dim + 1 : ℕ) : ℝ) * residueRefinedPeriod modulus stride ≤
      ((allocatedCommonScale (G := G) B U b hR hσ p c P e E).value : ℝ) := by
    calc
      _ ≤ Real.exp (m + 2 : ℕ) * Real.exp ((m + 1 : ℕ) * P + Fintype.card X * P) :=
        mul_le_mul hde hrefined (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) * P + Fintype.card X * P)) :=
        (Real.exp_add _ _).symm
      _ ≤ Real.exp (allocatedCommonScaleNumeric m p c P E) := Real.exp_le_exp.mpr hcost
      _ ≤ _ := allocatedCommonScale_lower (G := G) B U b hR hσ hp hc hP he hE
  simpa only [Fintype.card_fin] using
    (show (dim + 1) * residueRefinedPeriod modulus stride ≤
      (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value by exact_mod_cast hsize)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

def allocatedRefinedPeriodLog {A : Type*} [Semiring A] (m : ℕ) (P : A) : A :=
  (m + 1 : ℕ) * P + P ^ 2

noncomputable def allocatedRefinedPeriodCutoff (m : ℕ) (P : ℝ) : ℕ :=
  ⌈Real.exp (allocatedRefinedPeriodLog m P)⌉₊

theorem allocatedRefinedPeriodCutoff_bounds (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    1 ≤ allocatedRefinedPeriodCutoff m P ∧
      (allocatedRefinedPeriodCutoff m P : ℝ) ≤ Real.exp (allocatedRefinedPeriodLog m P + 1) := by
  refine ⟨one_le_ceil_exp _, ?_⟩
  apply ceil_exp_le_exp_add_one
  unfold allocatedRefinedPeriodLog
  positivity

theorem allocatedRefinedPeriodCutoff_contains {X : Type*} [Fintype X]
    (m : ℕ) {P : ℝ} {M modulus : ℕ} (hP : 0 ≤ P)
    (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
    (hX : (Fintype.card X : ℝ) ≤ P) (stride : X → ℕ)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) :
    residueRefinedPeriod modulus stride ≤ allocatedRefinedPeriodCutoff m P := by
  have hmod : (modulus : ℝ) ≤ Real.exp ((m + 1 : ℕ) * P) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hmodulus
      _ ≤ (Real.exp P) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul P (m + 1)).symm
  have hbound := residueRefinedPeriod_exp_bound modulus stride hmod hstride
  have hlog : ((m + 1 : ℕ) : ℝ) * P + Fintype.card X * P ≤ allocatedRefinedPeriodLog m P := by
    unfold allocatedRefinedPeriodLog
    nlinarith [mul_le_mul_of_nonneg_right hX hP]
  have hreal := hbound.trans ((Real.exp_le_exp.mpr hlog).trans (Nat.le_ceil _))
  exact_mod_cast hreal

theorem allocatedRefinedPeriodCutoff_contains_power {X : Type*} [Fintype X]
    (m : ℕ) {P : ℝ} {M modulus : ℕ} (hP : 0 ≤ P)
    (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
    (hX : (Fintype.card X : ℝ) ≤ P) (stride : X → ℕ)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) :
    residueRefinedPeriod modulus stride ≤ allocatedRefinedPeriodCutoff m P ^ (m + 1) := by
  apply (allocatedRefinedPeriodCutoff_contains m hP hM hmodulus hX stride hstride).trans
  calc
    _ = allocatedRefinedPeriodCutoff m P ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (allocatedRefinedPeriodCutoff_bounds m hP).1 (by omega)

abbrev AllocatedRefinedPeriodCandidate (m : ℕ) (P : ℝ) :=
  {q : ℕ+ // (q : ℕ) ≤ allocatedRefinedPeriodCutoff m P ^ (m + 1)}

noncomputable def allocatedRefinedPeriodCandidate {X : Type*} [Fintype X]
    (m : ℕ) {P : ℝ} {M modulus : ℕ} (hP : 0 ≤ P)
    (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
    (hX : (Fintype.card X : ℝ) ≤ P) (hmodulusPos : 0 < modulus)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) : AllocatedRefinedPeriodCandidate m P :=
  ⟨⟨residueRefinedPeriod modulus stride, residueRefinedPeriod_pos hmodulusPos stride hs⟩,
    allocatedRefinedPeriodCutoff_contains_power m hP hM hmodulus hX stride hstride⟩

theorem allocatedRefinedPeriodCandidate_value {X : Type*} [Fintype X]
    (m : ℕ) {P : ℝ} {M modulus : ℕ} (hP : 0 ≤ P)
    (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
    (hX : (Fintype.card X : ℝ) ≤ P) (hmodulusPos : 0 < modulus)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) :
    ((allocatedRefinedPeriodCandidate m hP hM hmodulus hX hmodulusPos stride hs hstride).val : ℕ) =
      residueRefinedPeriod modulus stride := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedCommonScale_cutoff_window
    {dim : ℕ} {p c P e E : ℝ} (hdim : dim ≤ m + 1)
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (Fintype.card (Fin dim) + 1) * allocatedRefinedPeriodCutoff m P ≤
      (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value := by
  have hd : ((dim + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show dim + 1 ≤ (m + 1) + 1 from Nat.succ_le_succ hdim)
  have hde := hd.trans (Real.add_one_le_exp ((m + 1 : ℕ) : ℝ))
  have hcutoff := (allocatedRefinedPeriodCutoff_bounds m hP).2
  obtain ⟨_, _, _, _, _, _, hnum⟩ := allocatedCommonScaleNumeric_bounds m hp hc hP hE
  have hcost : ((m + 1 : ℕ) : ℝ) + (allocatedRefinedPeriodLog m P + 1) ≤
      allocatedCommonScaleNumeric m p c P E := by
    dsimp only [allocatedRefinedPeriodLog]
    push_cast at hnum ⊢
    linarith
  have hsize : ((dim + 1 : ℕ) : ℝ) * allocatedRefinedPeriodCutoff m P ≤
      ((allocatedCommonScale (G := G) B U b hR hσ p c P e E).value : ℝ) := by
    calc
      _ ≤ Real.exp ((m + 1 : ℕ) : ℝ) * Real.exp (allocatedRefinedPeriodLog m P + 1) :=
        mul_le_mul hde hcutoff (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((m + 1 : ℕ) : ℝ) + (allocatedRefinedPeriodLog m P + 1)) :=
        (Real.exp_add _ _).symm
      _ ≤ Real.exp (allocatedCommonScaleNumeric m p c P E) := Real.exp_le_exp.mpr hcost
      _ ≤ _ := allocatedCommonScale_lower (G := G) B U b hR hσ hp hc hP he hE
  simpa only [Fintype.card_fin] using
    (show (dim + 1) * allocatedRefinedPeriodCutoff m P ≤
      (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value by exact_mod_cast hsize)

abbrev AllocatedRefinedPeriodIndex (m : ℕ) (P : ℝ) :=
  {q : ℕ+ // (q : ℕ) ≤ allocatedRefinedPeriodCutoff m P}

theorem allocatedRefinedPeriodIndex_power (m : ℕ) {P : ℝ} (hP : 0 ≤ P)
    (q : AllocatedRefinedPeriodIndex m P) :
    (q.val : ℕ) ≤ allocatedRefinedPeriodCutoff m P ^ (m + 1) := by
  calc
    _ ≤ allocatedRefinedPeriodCutoff m P := q.property
    _ = allocatedRefinedPeriodCutoff m P ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (allocatedRefinedPeriodCutoff_bounds m hP).1 (by omega)

noncomputable def allocatedRefinedPeriodIndex {X : Type*} [Fintype X]
    (m : ℕ) {P : ℝ} {M modulus : ℕ} (hP : 0 ≤ P)
    (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
    (hX : (Fintype.card X : ℝ) ≤ P) (hmodulusPos : 0 < modulus)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) : AllocatedRefinedPeriodIndex m P :=
  ⟨⟨residueRefinedPeriod modulus stride, residueRefinedPeriod_pos hmodulusPos stride hs⟩,
    allocatedRefinedPeriodCutoff_contains m hP hM hmodulus hX stride hstride⟩

theorem allocatedRefinedPeriodIndex_value {X : Type*} [Fintype X]
    (m : ℕ) {P : ℝ} {M modulus : ℕ} (hP : 0 ≤ P)
    (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
    (hX : (Fintype.card X : ℝ) ≤ P) (hmodulusPos : 0 < modulus)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) :
    ((allocatedRefinedPeriodIndex m hP hM hmodulus hX hmodulusPos stride hs hstride).val : ℕ) =
      residueRefinedPeriod modulus stride := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

abbrev AllocatedFittingPeriod (m dim L : ℕ) (P : ℝ) :=
  {q : ℕ+ // (q : ℕ) ≤ allocatedRefinedPeriodCutoff m P ∧ (dim + 1) * (q : ℕ) ≤ L}

theorem allocatedFittingPeriod_power {m dim L : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (q : AllocatedFittingPeriod m dim L P) :
    (q.val : ℕ) ≤ allocatedRefinedPeriodCutoff m P ^ (m + 1) := by
  apply q.property.1.trans
  calc
    _ = allocatedRefinedPeriodCutoff m P ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (allocatedRefinedPeriodCutoff_bounds m hP).1 (by omega)

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedCommonFittingPeriod
    {dim M modulus : ℕ} {p c P e E : ℝ}
    (hdim : dim ≤ m + 1) (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P)
    (he : 0 ≤ e) (hE : 0 ≤ E)
    (hmodulus : modulus ≤ M ^ (m + 1)) (hM : (M : ℝ) ≤ Real.exp P)
    {X : Type*} [Fintype X] (hX : (Fintype.card X : ℝ) ≤ P)
    (hmodulusPos : 0 < modulus) (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) :
    AllocatedFittingPeriod m dim (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value P :=
  ⟨⟨residueRefinedPeriod modulus stride, residueRefinedPeriod_pos hmodulusPos stride hs⟩,
    allocatedRefinedPeriodCutoff_contains m hP hM hmodulus hX stride hstride,
    by simpa only [Fintype.card_fin, PNat.mk_coe] using
      allocatedCommonScale_refined_period_window (G := G) B U b hR hσ hdim hp hc hP he hE
        hmodulus hM hX stride hstride⟩

theorem allocatedCommonFittingPeriod_value
    {dim M modulus : ℕ} {p c P e E : ℝ}
    (hdim : dim ≤ m + 1) (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P)
    (he : 0 ≤ e) (hE : 0 ≤ E)
    (hmodulus : modulus ≤ M ^ (m + 1)) (hM : (M : ℝ) ≤ Real.exp P)
    {X : Type*} [Fintype X] (hX : (Fintype.card X : ℝ) ≤ P)
    (hmodulusPos : 0 < modulus) (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P) :
    ((allocatedCommonFittingPeriod (G := G) B U b hR hσ hdim hp hc hP he hE hmodulus hM hX
      hmodulusPos stride hs hstride).val : ℕ) = residueRefinedPeriod modulus stride := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p c Psp e E : ℝ}
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p c Psp e E
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

local notation "sourceParameter" => allocatedCommonSourceLog m p c Psp e E
local notation "maskLog" => allocatedSiteKernelMaskLog m Psp
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

variable {K : ℕ}
variable (hSampling : ∀ inst : ∀ j : Fin m,
    Fintype {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)},
  @AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K
    (fun j => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)})
    inst (fun _ => Subtype.val))

include hSampling in
theorem common_scale_good_kernel_ideal_cover_at_sampling
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hPsp : 0 ≤ Psp) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn₁ : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hcutoff : (M₀ : ℝ) ≤ Real.exp Psp)
    (hRi₀ : ∀ j, (R j)⁻¹ ≤ Real.exp c)
    (hσi₀ : ∀ j, (σ j)⁻¹ ≤ Real.exp c)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ sitePeriods (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp sourceParameter) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp sourceParameter)
    (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp sourceParameter) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) (LayerSamplerScale.value S))
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) ≤ P₀)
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
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  obtain ⟨_, _, hpSource, hcSource, _, hEbudget, hCSource, hScaleSource, _⟩ :=
    allocatedCommonSourceLog_bounds m hp hc hPsp he hE
  have hw := allocatedSiteKernelMaskLog_nonneg m hPsp
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hscale := allocatedCommonScale_upper (G := G) B U b hR hσ rows hrowdim
    (fun _ => Subtype.val_injective) hp hc hPsp he hE hvars hI hn₁ hRi₀ hσi₀
  have hsize := allocatedCommonScale_period_window (G := G) B U b hR hσ hdimSmall hp hc hPsp he hE hcutoff
  have hblocks := allocatedUniformBlocks_spectrum_bound B rowSets hrowdim hBlocks
  have hgamma (a : activeAxes) : principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ (LayerSamplerScale.value S) :=
    principalProfileSize_le_natScale (hR _).le (hR1 _) _ (LayerSamplerScale.value S) (LayerSamplerScale.positive S)
  obtain ⟨witnesses, hBounds, hgeometry⟩ := cutoff_mask_good_kernel_ideal_cover_at_sampling
    (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) («S» := S) (M₀ := M₀)
    (hsize := hsize) (M := sitePeriods) (hSampling := hSampling) (p₀ := Psp) (p₁ := sourceParameter) (w := maskLog)
    hw he hE hdimSmall (hvars.trans hpSource) (fun j => (hI j).trans hpSource)
    (fun j => (hn₁ j).trans hpSource) (fun j => (hJ j).trans hpSource)
    hPsp hcutoff hCSource le_rfl (hscale.trans (Real.exp_le_exp.mpr hScaleSource))
    hEbudget hgamma (fun _ => rfl) (fun a => hblocks (ig a.val))
  refine ⟨witnesses, hBounds, ?_⟩
  intro hb o Q _ bW d _ _ C V hC hV hCexp hVexp hσ1 Qsite hQsite Cinv hCinv hchart hsmall
  exact hgeometry hb o bW d C V hC hV hCexp hVexp
    (fun j => (hRi₀ j).trans (Real.exp_le_exp.mpr hcSource))
    hσ1 Qsite hQsite Cinv hCinv hchart hsmall

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCompatibleSourceBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCompatibleSourceLog {A : Type*} [Semiring A]
    (m : ℕ) (p c P e E : A) : A :=
  canonicalScalarSourceLog m (allocatedRefinedPeriodLog m P + 1) +
    allocatedCommonSourceLog m p c P e (E + 5) + allocatedOriginalCoverAccuracy P (E + 1) + 4

theorem allocatedCompatibleSourceLog_bounds (m : ℕ) {p c P e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    let p₁ := allocatedCompatibleSourceLog m p c P e E
    0 ≤ p₁ ∧ p ≤ p₁ ∧ c ≤ p₁ ∧ P ≤ p₁ ∧
      allocatedRefinedPeriodLog m P + 1 ≤ p₁ ∧
      canonicalScalarSourceLog m (allocatedRefinedPeriodLog m P + 1) ≤ p₁ ∧
      allocatedCommonSourceLog m p c P e (E + 5) ≤ p₁ ∧
      allocatedCommonScaleLog m p c P e (E + 5) ≤ p₁ ∧
      allocatedCommonScaleNumeric m p c P (E + 5) ≤ p₁ ∧
      allocatedOriginalCoverAccuracy P (E + 1) + 4 ≤ p₁ := by
  have hE5 : 0 ≤ E + 5 := by linarith
  have hcut : 0 ≤ allocatedRefinedPeriodLog m P + 1 := by
    unfold allocatedRefinedPeriodLog
    positivity
  obtain ⟨hcanon, hcutcanon⟩ := canonicalScalarSourceLog_bounds m hcut
  obtain ⟨hscale, hcommon, hpcommon, hccommon, hPcommon, _, _, hscalecommon, hnumcommon⟩ :=
    allocatedCommonSourceLog_bounds m hp hc hP he hE5
  have haccuracy : 0 ≤ allocatedOriginalCoverAccuracy P (E + 1) := by
    have := coefficientErrorSpatialLog_nonneg hP
    unfold allocatedOriginalCoverAccuracy
    linarith
  dsimp only [allocatedCompatibleSourceLog]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Erdos3.VectorPolynomial

end

end OAI
end

