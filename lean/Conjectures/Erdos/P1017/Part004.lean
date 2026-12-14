import Conjectures.Erdos.P1017.Part003
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.CompletelyRegular

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CappedGraphBound
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.WeightedGraph
variable {n : ℕ}
theorem capped_objective_le_subset_cost (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (r : ℕ)
    (hzero : ∀ i j, ¬G.Adj i j → y i j = 0)
    (htests : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r →
      G.IsClique (S : Set (Fin n)) → charge y S ≤ 1)
    (w : Finset (Fin n) → ℝ) (hw : FractionalGraph.SubsetFeasible G w)
    (horder : ∀ S, w S ≠ 0 → S.card ≤ r) :
    objective (fun _ => 1) y ≤ ∑ S, w S := by
  have hcharge : objective (fun _ => 1) y = ∑ S, w S * charge y S := by
    rw [weighted_charge_identity]
    unfold objective
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : G.Adj i j
    · simp [hw.2.2 i j hij]
    · simp [hzero i j hij]
  rw [hcharge]
  apply Finset.sum_le_sum
  intro S _
  by_cases hz : w S = 0
  · simp [hz]
  · obtain ⟨hsize, hclique⟩ := hw.2.1 S hz
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (htests S hsize (horder S hz) hclique) (hw.1 S)
theorem capped_objective_le_value (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (r : ℕ) (hr : 2 ≤ r)
    (hzero : ∀ i j, ¬G.Adj i j → y i j = 0)
    (htests : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r →
      G.IsClique (S : Set (Fin n)) → charge y S ≤ 1) :
    objective (fun _ => 1) y ≤
      FractionalGraph.value G + (G.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ) := by
  obtain ⟨w, hw, horder, hcost⟩ :=
    FractionalGraph.exists_bounded_clique_partition G r hr
  exact (capped_objective_le_subset_cost G y r hzero htests w hw horder).trans hcost
end Erdos1017.WeightedGraph
namespace Erdos1017.CappedModel
variable {n : ℕ}
theorem configuration_charge_le_value (c : CliquePair n → CappedColor)
    (r : ℕ) (hr : 2 ≤ r)
    (htests : ∀ k, 2 ≤ k → k ≤ r → ∀ e : Fin k ↪o Fin n,
      violation (fun p => c (pairEmbedding e p)) = 0) :
    (∑ p, CappedColor.charge (c p)) ≤ FractionalGraph.value (configurationGraph c) +
      ((configurationGraph c).edgeSet.ncard : ℝ) / (r.choose 2 : ℝ) := by
  rw [← chargeMatrix_objective]
  apply WeightedGraph.capped_objective_le_value (configurationGraph c)
    (chargeMatrix c) r hr (chargeMatrix_nonedge c)
  intro S hsize horder hclique
  let e := S.orderEmbOfFin rfl
  have ht := htests S.card hsize horder e
  have hp (p : CliquePair S.card) : CappedColor.adjacency (c (pairEmbedding e p)) = 1 := by
    have h := hclique (S.orderEmbOfFin_mem rfl p.val.1)
      (S.orderEmbOfFin_mem rfl p.val.2) (e.strictMono p.property).ne
    change CappedColor.adjacency (pairColor c (e p.val.1) (e p.val.2)) = 1 at h
    rwa [pairColor_lt _ _ _ (e.strictMono p.property)] at h
  simp only [violation, hp, Finset.prod_const_one, mul_one] at ht
  rw [chargeMatrix_subset]
  have hle := le_max_left ((∑ p, CappedColor.charge (c (pairEmbedding e p))) - 1) 0
  rw [ht] at hle
  linarith
theorem ae_configuration_charge_le_value {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (W : Model Ω μ) {r : ℕ} (hr : 2 ≤ r) (hW : Feasible r W) (n : ℕ) :
    ∀ᵐ x ∂MeasureTheory.Measure.pi (fun _ : Fin n => μ), ∀ᵐ c ∂cliqueLaw W x,
      (∑ p, CappedColor.charge (c p)) ≤ FractionalGraph.value (configurationGraph c) +
        ((configurationGraph c).edgeSet.ncard : ℝ) / (r.choose 2 : ℝ) := by
  filter_upwards [ae_all_subclique_tests W hW n] with x hx
  filter_upwards [hx] with c hc
  exact configuration_charge_le_value c r hr hc
end Erdos1017.CappedModel
end
end
-- CappedSampleStatistics
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {n : ℕ}
def sampleDensity (c : CliquePair n → CappedColor) : ℝ :=
  (∑ p, CappedColor.adjacency (c p)) / (n : ℝ) ^ 2
def sampleCharge (c : CliquePair n → CappedColor) : ℝ :=
  (∑ p, CappedColor.charge (c p)) / (n : ℝ) ^ 2
theorem configuration_adjacency_sum (c : CliquePair n → CappedColor) :
    (∑ p, CappedColor.adjacency (c p)) =
      ((configurationGraph c).edgeSet.ncard : ℝ) := by
  classical
  have hmatrix (i j : Fin n) :
      WeightedGraph.adjacencyMatrix (configurationGraph c) i j =
        CappedColor.adjacency (pairColor c i j) := by
    by_cases h : CappedColor.adjacency (pairColor c i j) = 1
    · simp [WeightedGraph.adjacencyMatrix, configurationGraph, h]
    · rw [color_eq_absent_of_not_present _ h]
      simp [WeightedGraph.adjacencyMatrix, configurationGraph, h]
  rw [← WeightedGraph.adjacency_objective]
  simp only [WeightedGraph.objective, mul_one, hmatrix]
  rw [ordered_sum_eq_twice_upper _
    (fun i j => congrArg CappedColor.adjacency (pairColor_symm c i j))
    (fun i => by simp)]
  have hupper : (∑ i, ∑ j, if i < j then CappedColor.adjacency (pairColor c i j) else 0) =
      ∑ i, ∑ j, if h : i < j then CappedColor.adjacency (c ⟨(i, j), h⟩) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij, pairColor]
  have hpair := sum_cliquePair_eq_upper (fun p : CliquePair n => CappedColor.adjacency (c p))
  rw [hupper, ← hpair]
  ring
theorem sampleCharge_le_densityLimit (c : CliquePair n → CappedColor)
    (hn : 0 < n) (r : ℕ) (hr : 2 ≤ r) (d : ℝ)
    (htests : ∀ k, 2 ≤ k → k ≤ r → ∀ e : Fin k ↪o Fin n,
      violation (fun p => c (pairEmbedding e p)) = 0) :
    sampleCharge c ≤ FractionalGraph.densityLimit d + 3 * |sampleDensity c - d| +
      sampleDensity c / (r.choose 2 : ℝ) := by
  have hcap := configuration_charge_le_value c r hr htests
  rw [← configuration_adjacency_sum c] at hcap
  have hf := FractionalGraph.finite_graph_le_densityLimit (configurationGraph c) hn d
  rw [← configuration_adjacency_sum c] at hf
  have hfinite : FractionalGraph.value (configurationGraph c) / (n : ℝ) ^ 2 ≤
      FractionalGraph.densityLimit d + 3 * |sampleDensity c - d| := by
    change _ - 3 * |sampleDensity c - d| ≤ _ at hf
    linarith
  calc
    sampleCharge c ≤ (FractionalGraph.value (configurationGraph c) +
        (∑ p, CappedColor.adjacency (c p)) / (r.choose 2 : ℝ)) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hcap (sq_nonneg _)
    _ = FractionalGraph.value (configurationGraph c) / (n : ℝ) ^ 2 +
        sampleDensity c / (r.choose 2 : ℝ) := by
      unfold sampleDensity
      rw [add_div]
      ring
    _ ≤ _ := by linarith
theorem ae_sampleCharge_le_densityLimit {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (W : Model Ω μ) {r : ℕ} (hr : 2 ≤ r) (hW : Feasible r W)
    (n : ℕ) (hn : 0 < n) (d : ℝ) :
    ∀ᵐ x ∂MeasureTheory.Measure.pi (fun _ : Fin n => μ), ∀ᵐ c ∂cliqueLaw W x,
      sampleCharge c ≤ FractionalGraph.densityLimit d + 3 * |sampleDensity c - d| +
        sampleDensity c / (r.choose 2 : ℝ) := by
  filter_upwards [ae_all_subclique_tests W hW n] with x hx
  filter_upwards [hx] with c hc
  exact sampleCharge_le_densityLimit c hn r hr d hc
end Erdos1017.CappedModel
end
end
-- DecoratedTensorApproximation
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.DecoratedTensor
variable {C ι : Type*} [TopologicalSpace C] [Fintype ι]
def pureTensor (f : ι → C(C, ℝ)) : C(ι → C, ℝ) :=
  ⟨fun c => ∏ i, f i (c i), by
    apply continuous_finsetProd
    intro i _
    exact (f i).continuous.comp (continuous_apply i)⟩
@[simp] theorem pureTensor_apply (f : ι → C(C, ℝ)) (c : ι → C) :
    pureTensor f c = ∏ i, f i (c i) := rfl
end Erdos1017.DecoratedTensor
namespace Erdos1017.DecoratedTensor
variable {C ι : Type*} [TopologicalSpace C] [Fintype ι]
def tensorSpan : Submodule ℝ C(ι → C, ℝ) :=
  Submodule.span ℝ (Set.range (pureTensor (C := C) (ι := ι)))
private theorem pureTensor_one :
    pureTensor (C := C) (ι := ι) (fun _ => 1) = 1 := by
  ext c
  simp [pureTensor]
private theorem pureTensor_mul (f g : ι → C(C, ℝ)) :
    pureTensor f * pureTensor g = pureTensor (fun i => f i * g i) := by
  ext c
  simp only [ContinuousMap.mul_apply, pureTensor_apply, ContinuousMap.mul_apply,
    Finset.prod_mul_distrib]
def tensorAlgebra : Subalgebra ℝ C(ι → C, ℝ) :=
  { carrier := tensorSpan (C := C) (ι := ι), add_mem' := (tensorSpan (C := C) (ι := ι)).add_mem
    zero_mem' := (tensorSpan (C := C) (ι := ι)).zero_mem
    algebraMap_mem' r := by
      rw [Algebra.algebraMap_eq_smul_one, ← pureTensor_one (C := C) (ι := ι)]
      exact (tensorSpan (C := C) (ι := ι)).smul_mem r
        (Submodule.subset_span ⟨fun _ => 1, rfl⟩)
    mul_mem' := by
      intro a b ha hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro x ⟨f, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro y ⟨g, rfl⟩
          rw [pureTensor_mul]
          exact Submodule.subset_span ⟨fun i => f i * g i, rfl⟩
        · simp
        · intro y z _ _ hy hz
          rw [mul_add]
          exact (tensorSpan (C := C) (ι := ι)).add_mem hy hz
        · intro r y _ hy
          rw [mul_smul_comm]
          exact (tensorSpan (C := C) (ι := ι)).smul_mem r hy
      · simp
      · intro x y _ _ hx hy
        rw [add_mul]
        exact (tensorSpan (C := C) (ι := ι)).add_mem hx hy
      · intro r x _ hx
        rw [smul_mul_assoc]
        exact (tensorSpan (C := C) (ι := ι)).smul_mem r hx
  }
variable [T35Space C]
theorem tensorAlgebra_separatesPoints :
    (tensorAlgebra (C := C) (ι := ι)).SeparatesPoints := by
  classical
  intro c d hcd
  have hdiff : ∃ i, c i ≠ d i := by
    by_contra h
    push Not at h
    exact hcd (funext h)
  obtain ⟨i, hi⟩ := hdiff
  obtain ⟨g, hgcont, hg⟩ := separatesPoints_continuous_of_t35Space hi
  let f : ι → C(C, ℝ) := fun j => if j = i then ⟨g, hgcont⟩ else 1
  have hmem : pureTensor f ∈ tensorAlgebra (C := C) (ι := ι) :=
    Submodule.subset_span ⟨f, rfl⟩
  have hcoord (z : ι → C) : pureTensor f z = g (z i) := by
    rw [pureTensor_apply, Finset.prod_eq_single i]
    · simp [f]
    · intro j _ hji
      simp [f, hji]
    · simp
  exact ⟨pureTensor f, ⟨pureTensor f, hmem, rfl⟩, by simpa [hcoord] using hg⟩
variable [CompactSpace C]
theorem exists_tensorSpan_approx (F : C(ι → C, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ G ∈ tensorSpan (C := C) (ι := ι), ‖G - F‖ < ε := by
  obtain ⟨G, hG⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (tensorAlgebra (C := C) (ι := ι)) tensorAlgebra_separatesPoints F ε hε
  exact ⟨G, G.property, hG⟩
variable [MeasurableSpace C] [BorelSpace C] [OpensMeasurableSpace C] [SecondCountableTopology C]
omit [T35Space C] [BorelSpace C] in
private theorem integrable_continuousTest (ν : ProbabilityMeasure (ι → C))
    (F : C(ι → C, ℝ)) : Integrable (fun c => F c) (ν : Measure (ι → C)) :=
  Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
    (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
def expectationLinear (ν : ProbabilityMeasure (ι → C)) : C(ι → C, ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ c, F c ∂(ν : Measure (ι → C))
  map_add' F G := by
    change (∫ c, (F + G) c ∂(ν : Measure (ι → C))) = _
    simp only [ContinuousMap.add_apply]
    exact integral_add (integrable_continuousTest ν F) (integrable_continuousTest ν G)
  map_smul' r F := by
    change (∫ c, (r • F) c ∂(ν : Measure (ι → C))) = _
    simp only [ContinuousMap.smul_apply]
    exact integral_const_mul r _
omit [T35Space C] [BorelSpace C] in
private theorem norm_expectationLinear_le (ν : ProbabilityMeasure (ι → C))
    (F : C(ι → C, ℝ)) : ‖expectationLinear ν F‖ ≤ ‖F‖ := by
  change ‖∫ c, F c ∂(ν : Measure (ι → C))‖ ≤ ‖F‖
  have h := norm_integral_le_of_norm_le_const (μ := (ν : Measure (ι → C)))
    (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
  simpa using h
omit [BorelSpace C] in
theorem tendsto_integral_of_tendsto_tensor
    (ν : ℕ → ProbabilityMeasure (ι → C)) (νlim : ProbabilityMeasure (ι → C))
    (h : ∀ f : ι → C(C, ℝ), Filter.Tendsto
      (fun k => expectationLinear (ν k) (pureTensor f)) Filter.atTop
      (nhds (expectationLinear νlim (pureTensor f))))
    (F : C(ι → C, ℝ)) :
    Filter.Tendsto (fun k => expectationLinear (ν k) F) Filter.atTop
      (nhds (expectationLinear νlim F)) := by
  classical
  have hspan (G : C(ι → C, ℝ)) (hG : G ∈ tensorSpan (C := C) (ι := ι)) :
      Filter.Tendsto (fun k => expectationLinear (ν k) G) Filter.atTop
        (nhds (expectationLinear νlim G)) := by
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨f, rfl⟩ := hG
      exact h f
    | zero =>
      simp
    | add G H _ _ hG hH =>
      simpa only [map_add] using hG.add hH
    | smul r G _ hG =>
      simpa only [map_smul, smul_eq_mul] using hG.const_smul r
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨G, hG, hclose⟩ := exists_tensorSpan_approx F (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hspan G hG) (ε / 3) (by positivity)
  refine ⟨N, ?_⟩
  intro k hk
  have hmid : |expectationLinear (ν k) G - expectationLinear νlim G| < ε / 3 := by
    simpa only [Real.dist_eq] using hN k hk
  have hleft : |expectationLinear (ν k) F - expectationLinear (ν k) G| < ε / 3 := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact lt_of_le_of_lt (norm_expectationLinear_le (ν k) (F - G))
      (by simpa only [norm_sub_rev] using hclose)
  have hright : |expectationLinear νlim G - expectationLinear νlim F| < ε / 3 := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact lt_of_le_of_lt (norm_expectationLinear_le νlim (G - F)) hclose
  have htri₁ := abs_sub_le (expectationLinear (ν k) F)
    (expectationLinear (ν k) G) (expectationLinear νlim F)
  have htri₂ := abs_sub_le (expectationLinear (ν k) G)
    (expectationLinear νlim G) (expectationLinear νlim F)
  rw [Real.dist_eq]
  linarith
end Erdos1017.DecoratedTensor
namespace Erdos1017.DecoratedTensor
variable {C ι : Type*} [TopologicalSpace C] [Fintype ι]
def normalizedTensors : Set C(ι → C, ℝ) :=
  {G | ∃ f : ι → C(C, ℝ), (∀ i c, f i c ∈ Set.Icc 0 1) ∧ G = pureTensor f}
def normalizedTensorSpan : Submodule ℝ C(ι → C, ℝ) :=
  Submodule.span ℝ (normalizedTensors (C := C) (ι := ι))
private theorem normalizedTensors_one : (1 : C(ι → C, ℝ)) ∈ normalizedTensors (C := C) (ι := ι) := by
  refine ⟨fun _ => 1, ?_, (pureTensor_one (C := C) (ι := ι)).symm⟩
  intro i c
  simp
private theorem normalizedTensors_mul {F G : C(ι → C, ℝ)}
    (hF : F ∈ normalizedTensors (C := C) (ι := ι))
    (hG : G ∈ normalizedTensors (C := C) (ι := ι)) :
    F * G ∈ normalizedTensors (C := C) (ι := ι) := by
  obtain ⟨f, hf, rfl⟩ := hF
  obtain ⟨g, hg, rfl⟩ := hG
  refine ⟨fun i => f i * g i, ?_, pureTensor_mul f g⟩
  intro i c
  refine ⟨mul_nonneg (hf i c).1 (hg i c).1, ?_⟩
  calc f i c * g i c ≤ 1 * g i c :=
      mul_le_mul_of_nonneg_right (hf i c).2 (hg i c).1
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hg i c).2 (by norm_num)
    _ = 1 := by ring
def normalizedTensorAlgebra : Subalgebra ℝ C(ι → C, ℝ) :=
  { carrier := normalizedTensorSpan (C := C) (ι := ι), add_mem' := (normalizedTensorSpan (C := C) (ι := ι)).add_mem
    zero_mem' := (normalizedTensorSpan (C := C) (ι := ι)).zero_mem
    algebraMap_mem' r := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (normalizedTensorSpan (C := C) (ι := ι)).smul_mem r
        (Submodule.subset_span normalizedTensors_one)
    mul_mem' := by
      intro a b ha hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · intro y hy
          exact Submodule.subset_span (normalizedTensors_mul hx hy)
        · simp
        · intro y z _ _ hy hz
          rw [mul_add]
          exact (normalizedTensorSpan (C := C) (ι := ι)).add_mem hy hz
        · intro r y _ hy
          rw [mul_smul_comm]
          exact (normalizedTensorSpan (C := C) (ι := ι)).smul_mem r hy
      · simp
      · intro x y _ _ hx hy
        rw [add_mul]
        exact (normalizedTensorSpan (C := C) (ι := ι)).add_mem hx hy
      · intro r x _ hx
        rw [smul_mul_assoc]
        exact (normalizedTensorSpan (C := C) (ι := ι)).smul_mem r hx
  }
variable [T35Space C]
theorem normalizedTensorAlgebra_separatesPoints :
    (normalizedTensorAlgebra (C := C) (ι := ι)).SeparatesPoints := by
  classical
  intro c d hcd
  have hdiff : ∃ i, c i ≠ d i := by
    by_contra h
    push Not at h
    exact hcd (funext h)
  obtain ⟨i, hi⟩ := hdiff
  obtain ⟨g, hgcont, hg⟩ := separatesPoints_continuous_of_t35Space_Icc hi
  let g' : C(C, ℝ) := ⟨fun z => (g z : ℝ), continuous_subtype_val.comp hgcont⟩
  let f : ι → C(C, ℝ) := fun j => if j = i then g' else 1
  have hf : ∀ j z, f j z ∈ Set.Icc 0 1 := by
    intro j z
    by_cases hji : j = i
    · simp only [f, hji, ↓reduceIte, g']
      exact (g z).property
    · simp [f, hji]
  have hmem : pureTensor f ∈ normalizedTensorAlgebra (C := C) (ι := ι) :=
    Submodule.subset_span ⟨f, hf, rfl⟩
  have hcoord (z : ι → C) : pureTensor f z = (g (z i) : ℝ) := by
    rw [pureTensor_apply, Finset.prod_eq_single i]
    · simp [f, g']
    · intro j _ hji
      simp [f, hji]
    · simp
  have hg' : (g (c i) : ℝ) ≠ (g (d i) : ℝ) := by
    intro h
    exact hg (Subtype.ext h)
  exact ⟨pureTensor f, ⟨pureTensor f, hmem, rfl⟩, by simpa [hcoord] using hg'⟩
variable [CompactSpace C]
theorem exists_normalizedTensorSpan_approx (F : C(ι → C, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ G ∈ normalizedTensorSpan (C := C) (ι := ι), ‖G - F‖ < ε := by
  obtain ⟨G, hG⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (normalizedTensorAlgebra (C := C) (ι := ι))
      normalizedTensorAlgebra_separatesPoints F ε hε
  exact ⟨G, G.property, hG⟩
end Erdos1017.DecoratedTensor
namespace Erdos1017.DecoratedTensor
variable {C ι : Type*} [TopologicalSpace C] [Fintype ι] [T35Space C] [CompactSpace C]
  [MeasurableSpace C] [OpensMeasurableSpace C] [SecondCountableTopology C]
theorem tendsto_integral_of_tendsto_normalizedTensor
    (ν : ℕ → ProbabilityMeasure (ι → C)) (νlim : ProbabilityMeasure (ι → C))
    (h : ∀ f : ι → C(C, ℝ), (∀ i c, f i c ∈ Set.Icc 0 1) → Filter.Tendsto
      (fun k => expectationLinear (ν k) (pureTensor f)) Filter.atTop
      (nhds (expectationLinear νlim (pureTensor f))))
    (F : C(ι → C, ℝ)) :
    Filter.Tendsto (fun k => expectationLinear (ν k) F) Filter.atTop
      (nhds (expectationLinear νlim F)) := by
  classical
  have hspan (G : C(ι → C, ℝ)) (hG : G ∈ normalizedTensorSpan (C := C) (ι := ι)) :
      Filter.Tendsto (fun k => expectationLinear (ν k) G) Filter.atTop
        (nhds (expectationLinear νlim G)) := by
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨f, hf, rfl⟩ := hG
      exact h f hf
    | zero =>
      simp
    | add G H _ _ hG hH =>
      simpa only [map_add] using hG.add hH
    | smul r G _ hG =>
      simpa only [map_smul, smul_eq_mul] using hG.const_smul r
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨G, hG, hclose⟩ := exists_normalizedTensorSpan_approx F (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hspan G hG) (ε / 3) (by positivity)
  refine ⟨N, ?_⟩
  intro k hk
  have hmid : |expectationLinear (ν k) G - expectationLinear νlim G| < ε / 3 := by
    simpa only [Real.dist_eq] using hN k hk
  have hleft : |expectationLinear (ν k) F - expectationLinear (ν k) G| < ε / 3 := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact lt_of_le_of_lt (norm_expectationLinear_le (ν k) (F - G))
      (by simpa only [norm_sub_rev] using hclose)
  have hright : |expectationLinear νlim G - expectationLinear νlim F| < ε / 3 := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact lt_of_le_of_lt (norm_expectationLinear_le νlim (G - F)) hclose
  have htri₁ := abs_sub_le (expectationLinear (ν k) F)
    (expectationLinear (ν k) G) (expectationLinear νlim F)
  have htri₂ := abs_sub_le (expectationLinear (ν k) G)
    (expectationLinear νlim G) (expectationLinear νlim F)
  rw [Real.dist_eq]
  linarith
end Erdos1017.DecoratedTensor
end
end
-- DecoratedTestConvergence
section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos1017.DecoratedKernel
variable {Ω C ι : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  {μ : Measure Ω} [Fintype ι]
theorem sampleLaw_integral_tensor (W : DecoratedKernel Ω C μ)
    (pairs : ι → Ω × Ω) (f : ι → C → ℝ) :
    (∫ c, ∏ i, f i (c i) ∂W.sampleLaw pairs) =
      ∏ i, W.moment (f i) (pairs i) := by
  simpa only [sampleLaw, moment] using
    (integral_fintype_prod_eq_prod (μ := fun i => W.kernel (pairs i)) f)
end Erdos1017.DecoratedKernel
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def tensorTestIntegral (W : Model Ω μ) (n : ℕ)
    (f : CliquePair n → CappedColor → ℝ) : ℝ :=
  ∫ x : Fin n → Ω, ∫ c, ∏ e, f e (c e) ∂cliqueLaw W x
    ∂Measure.pi (fun _ : Fin n => μ)
theorem tensorTestIntegral_eq_momentIntegral (W : Model Ω μ) (n : ℕ)
    (f : CliquePair n → CappedColor → ℝ) :
    tensorTestIntegral W n f =
      ∫ x : Fin n → Ω,
        ∏ e, W.moment (f e) (x e.val.1, x e.val.2)
          ∂Measure.pi (fun _ : Fin n => μ) := by
  unfold tensorTestIntegral cliqueLaw
  congr 1
  funext x
  exact W.sampleLaw_integral_tensor _ f
end Erdos1017.CappedModel
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def continuousTestIntegral (W : Model Ω μ) (n : ℕ)
    (F : C(CliquePair n → CappedColor, ℝ)) : ℝ :=
  ∫ x : Fin n → Ω, ∫ c, F c ∂cliqueLaw W x
    ∂Measure.pi (fun _ : Fin n => μ)
theorem integrable_continuousTest (W : Model Ω μ) (n : ℕ)
    (F : C(CliquePair n → CappedColor, ℝ)) (x : Fin n → Ω) :
    Integrable (fun c => F c) (cliqueLaw W x) :=
  Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
    (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
end Erdos1017.CappedModel
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ofReal_continuousTestIntegral (W : Model Ω μ) (n : ℕ)
    (F : C(CliquePair n → CappedColor, ℝ)) (hF : ∀ c, 0 ≤ F c) :
    ENNReal.ofReal (continuousTestIntegral W n F) =
      ∫⁻ x : Fin n → Ω, ∫⁻ c, ENNReal.ofReal (F c) ∂cliqueLaw W x
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have hsm : StronglyMeasurable (fun c : CliquePair n → CappedColor => F c) :=
    F.continuous.stronglyMeasurable
  have houtsm : StronglyMeasurable (fun x : Fin n → Ω =>
      ∫ c, F c ∂cliqueLaw W x) := by
    change StronglyMeasurable (fun x => ∫ c, F c ∂cliqueKernel W n x)
    exact hsm.integral_kernel
  have hbound : ∀ x : Fin n → Ω, ‖∫ c, F c ∂cliqueLaw W x‖ ≤ ‖F‖ := by
    intro x
    have h := norm_integral_le_of_norm_le_const
      (μ := cliqueLaw W x) (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
    simpa using h
  have houter : Integrable (fun x : Fin n → Ω => ∫ c, F c ∂cliqueLaw W x)
      (Measure.pi (fun _ : Fin n => μ)) :=
    Integrable.of_bound houtsm.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall hbound)
  have houter_nonneg : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => μ)]
      fun x : Fin n → Ω => ∫ c, F c ∂cliqueLaw W x :=
    Filter.Eventually.of_forall (fun x => integral_nonneg hF)
  rw [continuousTestIntegral]
  rw [ofReal_integral_eq_lintegral_ofReal houter houter_nonneg]
  apply lintegral_congr
  intro x
  exact ofReal_integral_eq_lintegral_ofReal (integrable_continuousTest W n F x)
    (Filter.Eventually.of_forall hF)
theorem testIntegral_eq_ofReal_continuousTestIntegral (W : Model Ω μ) (n : ℕ) :
    testIntegral W n = ENNReal.ofReal
      (continuousTestIntegral W n ⟨violation, continuous_violation n⟩) := by
  exact (ofReal_continuousTestIntegral W n
    ⟨violation, continuous_violation n⟩ (fun c => violation_nonneg c)).symm
def sampledColorLaw (W : Model Ω μ) (n : ℕ) :
    ProbabilityMeasure (CliquePair n → CappedColor) :=
  ⟨cliqueKernel W n ∘ₘ Measure.pi (fun _ : Fin n => μ), inferInstance⟩
theorem integral_sampledColorLaw (W : Model Ω μ) (n : ℕ)
    (F : C(CliquePair n → CappedColor, ℝ)) :
    (∫ c, F c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      continuousTestIntegral W n F := by
  change (∫ c, F c ∂(cliqueKernel W n ∘ₘ Measure.pi (fun _ : Fin n => μ))) = _
  rw [Measure.comp_eq_comp_const_apply]
  have hF : Integrable (fun c => F c)
      ((cliqueKernel W n ∘ₖ Kernel.const Unit (Measure.pi (fun _ : Fin n => μ))) ()) := by
    exact Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
  simpa [continuousTestIntegral, cliqueKernel, cliqueLaw, DecoratedKernel.sampleKernel]
    using Kernel.integral_comp hF
private theorem expectation_pureTensor_eq_tensorTestIntegral (W : Model Ω μ) (n : ℕ)
    (f : CliquePair n → C(CappedColor, ℝ)) :
    DecoratedTensor.expectationLinear (sampledColorLaw W n) (DecoratedTensor.pureTensor f) =
      tensorTestIntegral W n (fun e => f e) := by
  change (∫ c, DecoratedTensor.pureTensor f c
    ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) = _
  rw [integral_sampledColorLaw]
  rfl
theorem continuousTestIntegral_tendsto_of_tensorTestIntegral
    (W : ℕ → Model Ω μ) (V : Model Ω μ) (n : ℕ)
    (h : ∀ f : CliquePair n → C(CappedColor, ℝ), Filter.Tendsto
      (fun k => tensorTestIntegral (W k) n (fun e => f e)) Filter.atTop
      (nhds (tensorTestIntegral V n (fun e => f e))))
    (F : C(CliquePair n → CappedColor, ℝ)) :
    Filter.Tendsto (fun k => continuousTestIntegral (W k) n F) Filter.atTop
      (nhds (continuousTestIntegral V n F)) := by
  have h' := DecoratedTensor.tendsto_integral_of_tendsto_tensor
    (fun k => sampledColorLaw (W k) n) (sampledColorLaw V n)
    (fun f => by simpa only [expectation_pureTensor_eq_tensorTestIntegral] using h f) F
  change Filter.Tendsto (fun k => ∫ c, F c
    ∂(sampledColorLaw (W k) n : Measure (CliquePair n → CappedColor))) Filter.atTop
    (nhds (∫ c, F c ∂(sampledColorLaw V n : Measure (CliquePair n → CappedColor)))) at h'
  simpa only [integral_sampledColorLaw] using h'
theorem continuousTestIntegral_tendsto_of_normalizedTensor
    (W : ℕ → Model Ω μ) (V : Model Ω μ) (n : ℕ)
    (h : ∀ f : CliquePair n → C(CappedColor, ℝ),
      (∀ e c, f e c ∈ Set.Icc 0 1) → Filter.Tendsto
      (fun k => tensorTestIntegral (W k) n (fun e => f e)) Filter.atTop
      (nhds (tensorTestIntegral V n (fun e => f e))))
    (F : C(CliquePair n → CappedColor, ℝ)) :
    Filter.Tendsto (fun k => continuousTestIntegral (W k) n F) Filter.atTop
      (nhds (continuousTestIntegral V n F)) := by
  have h' := DecoratedTensor.tendsto_integral_of_tendsto_normalizedTensor
    (fun k => sampledColorLaw (W k) n) (sampledColorLaw V n)
    (fun f hf => by simpa only [expectation_pureTensor_eq_tensorTestIntegral] using h f hf) F
  change Filter.Tendsto (fun k => ∫ c, F c
    ∂(sampledColorLaw (W k) n : Measure (CliquePair n → CappedColor))) Filter.atTop
    (nhds (∫ c, F c ∂(sampledColorLaw V n : Measure (CliquePair n → CappedColor)))) at h'
  simpa only [integral_sampledColorLaw] using h'
end Erdos1017.CappedModel
end
end
-- DecoratedCountingIntegration
section
noncomputable section
open MeasureTheory
namespace Erdos1017.DecoratedCounting
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def pairIndexEquiv {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Fin 2 ≃ {i : Fin n // i = a ∨ i = b} :=
  Equiv.ofBijective
    (fun j : Fin 2 => if j = 0 then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩)
    (by
      constructor
      · intro j k hjk
        fin_cases j <;> fin_cases k <;> simp_all
      · rintro ⟨i, hi⟩
        rcases hi with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩)
def pairCoordinates {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ({i : Fin n // i = a ∨ i = b} → Ω) ≃ᵐ Ω × Ω :=
  (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i = a ∨ i = b} => Ω)
    (pairIndexEquiv a b hab)).symm.trans MeasurableEquiv.finTwoArrow
private theorem pairCoordinates_measurePreserving {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    MeasurePreserving (pairCoordinates (Ω := Ω) a b hab)
      (Measure.pi (fun _ : {i : Fin n // i = a ∨ i = b} => μ)) (μ.prod μ) := by
  apply (measurePreserving_finTwoArrow μ).comp
  exact (measurePreserving_piCongrLeft (fun _ : {i : Fin n // i = a ∨ i = b} => μ)
    (pairIndexEquiv a b hab)).symm
def splitCoordinates {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (Fin n → Ω) ≃ᵐ (Ω × Ω) × ({i : Fin n // ¬(i = a ∨ i = b)} → Ω) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Ω)
    (fun i => i = a ∨ i = b)).trans
      ((pairCoordinates (Ω := Ω) a b hab).prodCongr (MeasurableEquiv.refl _))
private theorem splitCoordinates_measurePreserving {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    MeasurePreserving (splitCoordinates (Ω := Ω) a b hab)
      (Measure.pi (fun _ : Fin n => μ))
      ((μ.prod μ).prod (Measure.pi (fun _ : {i : Fin n // ¬(i = a ∨ i = b)} => μ))) := by
  apply ((pairCoordinates_measurePreserving (μ := μ) a b hab).prod
    (MeasurePreserving.id _)).comp
  exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ)
    (fun i => i = a ∨ i = b)
private theorem splitCoordinates_apply_fst {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (z : Fin n → Ω) : (splitCoordinates a b hab z).1 = (z a, z b) := by
  change pairCoordinates a b hab (fun i => z i) = (z a, z b)
  have h0 : pairIndexEquiv a b hab 0 = ⟨a, Or.inl rfl⟩ := by
    apply Subtype.ext
    change (if (0 : Fin 2) = 0 then a else b) = a
    simp
  have h1 : pairIndexEquiv a b hab 1 = ⟨b, Or.inr rfl⟩ := by
    apply Subtype.ext
    change (if (1 : Fin 2) = 0 then a else b) = b
    simp
  simp [pairCoordinates, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft_symm_apply, h0, h1]
private theorem splitCoordinates_apply_snd {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (z : Fin n → Ω) : (splitCoordinates a b hab z).2 =
      fun i : {i : Fin n // ¬(i = a ∨ i = b)} => z i := rfl
private theorem splitCoordinates_symm_apply_a {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p : Ω × Ω) (t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω) :
    ((splitCoordinates a b hab).symm (p, t)) a = p.1 := by
  have h := splitCoordinates_apply_fst a b hab ((splitCoordinates a b hab).symm (p, t))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm
private theorem splitCoordinates_symm_apply_b {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p : Ω × Ω) (t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω) :
    ((splitCoordinates a b hab).symm (p, t)) b = p.2 := by
  have h := splitCoordinates_apply_fst a b hab ((splitCoordinates a b hab).symm (p, t))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm
private theorem splitCoordinates_symm_apply_other {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p : Ω × Ω) (t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω)
    (i : Fin n) (hi : ¬(i = a ∨ i = b)) :
    ((splitCoordinates a b hab).symm (p, t)) i = t ⟨i, hi⟩ := by
  have h := splitCoordinates_apply_snd a b hab ((splitCoordinates a b hab).symm (p, t))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, hi⟩).symm
theorem measurePreserving_pairProjection {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    MeasurePreserving (fun z : Fin n → Ω => (z a, z b))
      (Measure.pi (fun _ : Fin n => μ)) (μ.prod μ) := by
  have h := (measurePreserving_fst (μ := μ.prod μ)
    (ν := Measure.pi (fun _ : {i : Fin n // ¬(i = a ∨ i = b)} => μ))).comp
      (splitCoordinates_measurePreserving (μ := μ) a b hab)
  convert h using 1
  funext z
  exact (splitCoordinates_apply_fst a b hab z).symm
private theorem splitCoordinates_symm_update_a {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (x x' y : Ω) (t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω) :
    (splitCoordinates a b hab).symm ((x', y), t) =
      Function.update ((splitCoordinates a b hab).symm ((x, y), t)) a x' := by
  funext i
  by_cases hia : i = a
  · subst i
    simp [splitCoordinates_symm_apply_a]
  by_cases hib : i = b
  · subst i
    rw [Function.update_of_ne (Ne.symm hab), splitCoordinates_symm_apply_b,
      splitCoordinates_symm_apply_b]
  have hi : ¬(i = a ∨ i = b) := by simp [hia, hib]
  rw [Function.update_of_ne hia, splitCoordinates_symm_apply_other a b hab _ t i hi,
    splitCoordinates_symm_apply_other a b hab _ t i hi]
private theorem splitCoordinates_symm_update_b {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (x y y' : Ω) (t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω) :
    (splitCoordinates a b hab).symm ((x, y'), t) =
      Function.update ((splitCoordinates a b hab).symm ((x, y), t)) b y' := by
  funext i
  by_cases hib : i = b
  · subst i
    simp [splitCoordinates_symm_apply_b]
  by_cases hia : i = a
  · subst i
    rw [Function.update_of_ne hab, splitCoordinates_symm_apply_a,
      splitCoordinates_symm_apply_a]
  have hi : ¬(i = a ∨ i = b) := by simp [hia, hib]
  rw [Function.update_of_ne hib, splitCoordinates_symm_apply_other a b hab _ t i hi,
    splitCoordinates_symm_apply_other a b hab _ t i hi]
theorem integral_two_coordinates {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (H : (Fin n → Ω) → ℝ) (hH : Integrable H (Measure.pi (fun _ : Fin n => μ))) :
    (∫ z, H z ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω,
        ∫ p : Ω × Ω, H ((splitCoordinates a b hab).symm (p, t)) ∂μ.prod μ
          ∂Measure.pi (fun _ => μ) := by
  let e := splitCoordinates (Ω := Ω) a b hab
  have he := (splitCoordinates_measurePreserving (μ := μ) a b hab).symm.integral_comp' H
  have hint : Integrable (fun q : (Ω × Ω) ×
      ({i : Fin n // ¬(i = a ∨ i = b)} → Ω) => H (e.symm q))
      ((μ.prod μ).prod (Measure.pi (fun _ => μ))) := by
    exact ((splitCoordinates_measurePreserving (μ := μ) a b hab).symm.integrable_comp_emb
      e.symm.measurableEmbedding).2 hH
  rw [integral_prod_symm _ hint] at he
  exact he.symm
theorem abs_integral_changed_edge_le {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (U V : Graphon Ω μ) (r f g : (Fin n → Ω) → ℝ)
    (hr : Measurable r) (hf : Measurable f) (hg : Measurable g)
    (hrb : ∀ z, r z ∈ Set.Icc 0 1) (hfb : ∀ z, f z ∈ Set.Icc 0 1)
    (hgb : ∀ z, g z ∈ Set.Icc 0 1)
    (hra : ∀ z x, r (Function.update z a x) = r z)
    (hrb' : ∀ z y, r (Function.update z b y) = r z)
    (hfb' : ∀ z y, f (Function.update z b y) = f z)
    (hga : ∀ z x, g (Function.update z a x) = g z) :
    |∫ z : Fin n → Ω, r z * f z * g z *
      (U.toAEEqFun (z a, z b) - V.toAEEqFun (z a, z b))
      ∂Measure.pi (fun _ : Fin n => μ)| ≤ Graphon.cutNormDiff U V := by
  let e := splitCoordinates (Ω := Ω) a b hab
  let κ := fun p : Ω × Ω => U.toAEEqFun p - V.toAEEqFun p
  let H := fun z : Fin n → Ω => r z * f z * g z * κ (z a, z b)
  have hκ : Integrable κ (μ.prod μ) :=
    (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable V)
  have hκpull : Integrable (fun z : Fin n → Ω => κ (z a, z b))
      (Measure.pi (fun _ : Fin n => μ)) :=
    (measurePreserving_pairProjection (μ := μ) a b hab).integrable_comp_of_integrable hκ
  have hweight (z : Fin n → Ω) : r z * f z * g z ∈ Set.Icc 0 1 := by
    have hrf0 : 0 ≤ r z * f z := mul_nonneg (hrb z).1 (hfb z).1
    have hrf1 : r z * f z ≤ 1 := by
      calc
        r z * f z ≤ 1 * f z := mul_le_mul_of_nonneg_right (hrb z).2 (hfb z).1
        _ ≤ 1 := by simpa using (hfb z).2
    exact ⟨mul_nonneg hrf0 (hgb z).1, by
      calc
        r z * f z * g z ≤ 1 * g z := mul_le_mul_of_nonneg_right hrf1 (hgb z).1
        _ ≤ 1 := by simpa using (hgb z).2⟩
  have hH : Integrable H (Measure.pi (fun _ : Fin n => μ)) := by
    apply hκpull.bdd_mul ((hr.mul hf).mul hg).aestronglyMeasurable
    filter_upwards with z
    simpa only [Pi.mul_apply, Real.norm_eq_abs,
      abs_of_nonneg (hweight z).1] using (hweight z).2
  rw [show (∫ z, H z ∂Measure.pi (fun _ : Fin n => μ)) = _ from
    integral_two_coordinates a b hab H hH]
  let tμ : Measure ({i : Fin n // ¬(i = a ∨ i = b)} → Ω) := Measure.pi (fun _ => μ)
  have htint : Integrable (fun t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω =>
      ∫ p : Ω × Ω, H (e.symm (p, t)) ∂μ.prod μ) tμ := by
    have hint : Integrable (fun q : (Ω × Ω) ×
        ({i : Fin n // ¬(i = a ∨ i = b)} → Ω) => H (e.symm q))
        ((μ.prod μ).prod tμ) :=
      ((splitCoordinates_measurePreserving (μ := μ) a b hab).symm.integrable_comp_emb
        e.symm.measurableEmbedding).2 hH
    exact hint.integral_prod_right
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  have hbound (t : {i : Fin n // ¬(i = a ∨ i = b)} → Ω) :
      |∫ p : Ω × Ω, H (e.symm (p, t)) ∂μ.prod μ| ≤
        Graphon.cutNormDiff U V := by
    let z₀ := e.symm ((x₀, x₀), t)
    let R := r z₀
    let F := fun x : Ω => f (e.symm ((x, x₀), t))
    let G := fun y : Ω => g (e.symm ((x₀, y), t))
    have hF : Measurable F := by fun_prop
    have hG : Measurable G := by fun_prop
    have hFb (x : Ω) : F x ∈ Set.Icc 0 1 := hfb _
    have hGb (y : Ω) : G y ∈ Set.Icc 0 1 := hgb _
    have hfactor (x y : Ω) :
        r (e.symm ((x, y), t)) * f (e.symm ((x, y), t)) *
          g (e.symm ((x, y), t)) = R * F x * G y := by
      have h₁ := hra (e.symm ((x₀, y), t)) x
      rw [← splitCoordinates_symm_update_a a b hab x₀ x y t] at h₁
      have h₂ := hrb' z₀ y
      rw [← splitCoordinates_symm_update_b a b hab x₀ x₀ y t] at h₂
      have h₃ := hfb' (e.symm ((x, x₀), t)) y
      rw [← splitCoordinates_symm_update_b a b hab x x₀ y t] at h₃
      have h₄ := hga (e.symm ((x₀, y), t)) x
      rw [← splitCoordinates_symm_update_a a b hab x₀ x y t] at h₄
      rw [h₁, h₂, h₃, h₄]
    have hfg : Integrable (fun p : Ω × Ω => F p.1 * G p.2 * κ p) (μ.prod μ) := by
      apply hκ.bdd_mul ((hF.comp measurable_fst).mul
        (hG.comp measurable_snd)).aestronglyMeasurable
      filter_upwards with p
      have h0 : 0 ≤ F p.1 * G p.2 := mul_nonneg (hFb p.1).1 (hGb p.2).1
      have h1 : F p.1 * G p.2 ≤ 1 := by
        calc
          F p.1 * G p.2 ≤ 1 * G p.2 :=
            mul_le_mul_of_nonneg_right (hFb p.1).2 (hGb p.2).1
          _ ≤ 1 := by simpa using (hGb p.2).2
      simpa only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg h0] using h1
    have hcut : |∫ p : Ω × Ω, F p.1 * G p.2 * κ p ∂μ.prod μ| ≤
        Graphon.cutNormDiff U V := by
      rw [integral_prod _ hfg]
      exact Graphon.abs_weighted_integral_diff_le U V F G hF hG hFb hGb
    have heq : (∫ p : Ω × Ω, H (e.symm (p, t)) ∂μ.prod μ) =
        R * ∫ p : Ω × Ω, F p.1 * G p.2 * κ p ∂μ.prod μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      change r (e.symm (p, t)) * f (e.symm (p, t)) * g (e.symm (p, t)) *
        κ (((e.symm (p, t)) a), ((e.symm (p, t)) b)) =
          R * (F p.1 * G p.2 * κ p)
      rw [show (e.symm (p, t)) a = p.1 from splitCoordinates_symm_apply_a a b hab p t,
        show (e.symm (p, t)) b = p.2 from splitCoordinates_symm_apply_b a b hab p t]
      rw [hfactor p.1 p.2]
      ring
    rw [heq, abs_mul, abs_of_nonneg (hrb z₀).1]
    exact (mul_le_mul_of_nonneg_left hcut (hrb z₀).1).trans (by
      simpa using mul_le_mul_of_nonneg_right (hrb z₀).2 (Graphon.cutNormDiff_nonneg U V))
  calc
    |∫ t, ∫ p : Ω × Ω, H (e.symm (p, t)) ∂μ.prod μ ∂tμ| ≤
        ∫ t, |∫ p : Ω × Ω, H (e.symm (p, t)) ∂μ.prod μ| ∂tμ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : {i : Fin n // ¬(i = a ∨ i = b)} → Ω,
        Graphon.cutNormDiff U V ∂tμ :=
      integral_mono htint.abs (integrable_const _) hbound
    _ = Graphon.cutNormDiff U V := by simp
end Erdos1017.DecoratedCounting
end
end
-- DecoratedSamplingIndependence
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integral_sampledColorLaw_pair (W : Model Ω μ) (n : ℕ)
    (e : CliquePair n) (f : C(CappedColor, ℝ)) :
    (∫ c, f (c e) ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      ∫ p, W.moment f p ∂μ.prod μ := by
  let F : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => f (c e), f.continuous.comp (continuous_apply e)⟩
  change (∫ c, F c ∂(sampledColorLaw W n : Measure _)) = _
  rw [integral_sampledColorLaw]
  have hinner (x : Fin n → Ω) :
      (∫ c, f (c e) ∂cliqueLaw W x) = W.moment f (x e.val.1, x e.val.2) := by
    change (∫ c : CliquePair n → CappedColor, f (c e)
      ∂W.sampleLaw (fun i => (x i.val.1, x i.val.2))) = _
    exact integral_comp_eval f.continuous.aestronglyMeasurable
  change (∫ x : Fin n → Ω, ∫ c, f (c e) ∂cliqueLaw W x
    ∂Measure.pi (fun _ : Fin n => μ)) = _
  simp_rw [hinner]
  have hpair := DecoratedCounting.measurePreserving_pairProjection (μ := μ)
    e.val.1 e.val.2 (ne_of_lt e.property)
  have he := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun _ : Fin n => μ))
    hpair.measurable (W.stronglyMeasurable_moment f.continuous.stronglyMeasurable)
  rw [hpair.map_eq] at he
  exact he.symm
theorem integral_sampledColorLaw_disjoint_pairs (W : Model Ω μ) (n : ℕ)
    (e f : CliquePair n)
    (h11 : e.val.1 ≠ f.val.1) (h12 : e.val.1 ≠ f.val.2)
    (h21 : e.val.2 ≠ f.val.1) (h22 : e.val.2 ≠ f.val.2)
    (a b : C(CappedColor, ℝ)) :
    (∫ c, a (c e) * b (c f)
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      (∫ p, W.moment a p ∂μ.prod μ) * (∫ p, W.moment b p ∂μ.prod μ) := by
  let F : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => a (c e) * b (c f),
      (a.continuous.comp (continuous_apply e)).mul
        (b.continuous.comp (continuous_apply f))⟩
  change (∫ c, F c ∂(sampledColorLaw W n : Measure _)) = _
  rw [integral_sampledColorLaw]
  have hef : e ≠ f := by
    intro h
    exact h11 (congrArg (fun q : CliquePair n => q.val.1) h)
  have hinner (x : Fin n → Ω) :
      (∫ c, a (c e) * b (c f) ∂cliqueLaw W x) =
        W.moment a (x e.val.1, x e.val.2) *
          W.moment b (x f.val.1, x f.val.2) := by
    let ν : CliquePair n → Measure CappedColor :=
      fun i => W.kernel (x i.val.1, x i.val.2)
    have hcolor : iIndepFun (fun i (c : CliquePair n → CappedColor) => c i)
        (Measure.pi ν) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hind : (fun c : CliquePair n → CappedColor => a (c e)) ⟂ᵢ[Measure.pi ν]
        (fun c => b (c f)) := by
      simpa only [Function.comp_def] using
        (hcolor.indepFun hef).comp a.continuous.measurable b.continuous.measurable
    have hprod := hind.integral_fun_mul_eq_mul_integral
      (a.continuous.stronglyMeasurable.comp_measurable (measurable_pi_apply e)).aestronglyMeasurable
      (b.continuous.stronglyMeasurable.comp_measurable (measurable_pi_apply f)).aestronglyMeasurable
    have heval := integral_comp_eval (μ := ν) (i := e)
      a.continuous.aestronglyMeasurable
    have hfval := integral_comp_eval (μ := ν) (i := f)
      b.continuous.aestronglyMeasurable
    simpa only [cliqueLaw, DecoratedKernel.sampleLaw, DecoratedKernel.moment, ν,
      heval, hfval] using hprod
  change (∫ x : Fin n → Ω, ∫ c, a (c e) * b (c f) ∂cliqueLaw W x
    ∂Measure.pi (fun _ : Fin n => μ)) = _
  simp_rw [hinner]
  have hlatent : iIndepFun (fun i (x : Fin n → Ω) => x i)
      (Measure.pi (fun _ : Fin n => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h4 := hlatent.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    e.val.1 e.val.2 f.val.1 f.val.2 h11 h12 h21 h22
  have hma : Measurable (W.moment a) :=
    (W.stronglyMeasurable_moment a.continuous.stronglyMeasurable).measurable
  have hmb : Measurable (W.moment b) :=
    (W.stronglyMeasurable_moment b.continuous.stronglyMeasurable).measurable
  have h4' : (fun x : Fin n → Ω => W.moment a (x e.val.1, x e.val.2)) ⟂ᵢ[Measure.pi (fun _ : Fin n => μ)]
      (fun x => W.moment b (x f.val.1, x f.val.2)) := by
    simpa only [Function.comp_def] using h4.comp hma hmb
  have hprod := h4'.integral_fun_mul_eq_mul_integral
    (hma.comp ((measurable_pi_apply e.val.1).prodMk (measurable_pi_apply e.val.2))).aestronglyMeasurable
    (hmb.comp ((measurable_pi_apply f.val.1).prodMk (measurable_pi_apply f.val.2))).aestronglyMeasurable
  have hepair := DecoratedCounting.measurePreserving_pairProjection (μ := μ)
    e.val.1 e.val.2 (ne_of_lt e.property)
  have hfpair := DecoratedCounting.measurePreserving_pairProjection (μ := μ)
    f.val.1 f.val.2 (ne_of_lt f.property)
  have heavg := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun _ : Fin n => μ))
    hepair.measurable (W.stronglyMeasurable_moment a.continuous.stronglyMeasurable)
  have hfavg := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun _ : Fin n => μ))
    hfpair.measurable (W.stronglyMeasurable_moment b.continuous.stronglyMeasurable)
  rw [hepair.map_eq] at heavg
  rw [hfpair.map_eq] at hfavg
  simpa only [heavg, hfavg] using hprod
end Erdos1017.CappedModel
end
end
-- DecoratedSamplingMoments
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem card_cliquePair (n : ℕ) : Fintype.card (CliquePair n) = n.choose 2 := by
  classical
  rw [Fintype.card_subtype]
  simpa using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))
theorem integral_sampledColorLaw_sum (W : Model Ω μ) (n : ℕ)
    (f : C(CappedColor, ℝ)) :
    (∫ c, ∑ e : CliquePair n, f (c e)
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      (n.choose 2 : ℝ) * ∫ p, W.moment f p ∂μ.prod μ := by
  have hint (e : CliquePair n) : Integrable
      (fun c : CliquePair n → CappedColor => f (c e))
      (sampledColorLaw W n : Measure (CliquePair n → CappedColor)) := by
    apply Integrable.of_bound
      (f.continuous.comp (continuous_apply e)).aestronglyMeasurable ‖f‖
    exact Filter.Eventually.of_forall (fun c => f.norm_coe_le_norm (c e))
  rw [integral_finsetSum Finset.univ (fun e _ => hint e)]
  simp_rw [integral_sampledColorLaw_pair W n]
  simp only [Finset.sum_const, Finset.card_univ, card_cliquePair, nsmul_eq_mul]
theorem integral_sampleDensity (W : Model Ω μ) (n : ℕ) (hn : 0 < n) :
    (∫ c, sampleDensity c
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      (1 - 1 / (n : ℝ)) * density W := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    Nat.cast_choose_two ℝ n
  have hsum : (∫ c, ∑ e : CliquePair n, CappedColor.adjacency (c e)
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      (n.choose 2 : ℝ) * ∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ :=
    integral_sampledColorLaw_sum W n ⟨CappedColor.adjacency, CappedColor.continuous_adjacency⟩
  unfold sampleDensity density
  simp only [div_eq_mul_inv, integral_mul_const]
  rw [hsum, hcard]
  field_simp
theorem integral_sampleCharge (W : Model Ω μ) (n : ℕ) (hn : 0 < n) :
    (∫ c, sampleCharge c
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      (1 - 1 / (n : ℝ)) * objective W := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    Nat.cast_choose_two ℝ n
  have hsum : (∫ c, ∑ e : CliquePair n, CappedColor.charge (c e)
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) =
      (n.choose 2 : ℝ) * ∫ p, W.moment CappedColor.charge p ∂μ.prod μ :=
    integral_sampledColorLaw_sum W n ⟨CappedColor.charge, CappedColor.continuous_charge⟩
  unfold sampleCharge objective
  simp only [div_eq_mul_inv, integral_mul_const]
  rw [hsum, hcard]
  field_simp
end Erdos1017.CappedModel
end
end
-- CappedConfigurationInsertion
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {n : ℕ}
open scoped Classical in
def missingPairs (c : CliquePair n → CappedColor) : Finset (CliquePair n) :=
  Finset.univ.filter (fun p => CappedColor.adjacency (c p) ≠ 1)
theorem missingPairs_card (c : CliquePair n → CappedColor) :
    (missingPairs c).card =
      (FractionalGraph.finiteEdges (⊤ : SimpleGraph (Fin n)) \
        FractionalGraph.finiteEdges (configurationGraph c)).card := by
  classical
  apply Finset.card_bij (fun p _ => s(p.val.1, p.val.2))
  · intro p hp
    simp only [Finset.mem_sdiff, FractionalGraph.mem_finiteEdges, SimpleGraph.top_adj]
    refine ⟨p.property.ne, ?_⟩
    change CappedColor.adjacency (pairColor c p.val.1 p.val.2) ≠ 1
    rw [pairColor_lt _ _ _ p.property]
    exact (Finset.mem_filter.mp hp).2
  · intro p hp q hq hpq
    rcases Sym2.eq_iff.mp hpq with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have hlt := p.property
      rw [h.1, h.2] at hlt
      exact False.elim (lt_asymm hlt q.property)
  · intro z hz
    induction z using Sym2.ind with
    | h i j =>
      have hz' := hz
      simp only [Finset.mem_sdiff, FractionalGraph.mem_finiteEdges, SimpleGraph.top_adj] at hz'
      rcases lt_or_gt_of_ne hz'.1 with hij | hij
      · let p : CliquePair n := ⟨(i, j), hij⟩
        refine ⟨p, ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hno := hz'.2
        change CappedColor.adjacency (pairColor c i j) ≠ 1 at hno
        rw [pairColor_lt c i j hij] at hno
        exact hno
      · let p : CliquePair n := ⟨(j, i), hij⟩
        refine ⟨p, ?_, Sym2.eq_swap⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hno : CappedColor.adjacency (pairColor c j i) ≠ 1 := by
          rw [pairColor_symm]
          exact hz'.2
        simpa [p, pairColor_lt c j i hij] using hno
def negativeThree : CappedColor := CappedColor.present (-3) ⟨le_rfl, by norm_num⟩
@[simp] theorem adjacency_negativeThree : CappedColor.adjacency negativeThree = 1 := rfl
@[simp] theorem charge_negativeThree : CappedColor.charge negativeThree = -3 := rfl
open scoped Classical in
def insertColor (c : CappedColor) : CappedColor :=
  if CappedColor.adjacency c = 1 then c else negativeThree
theorem sum_insertColor (c : CliquePair n → CappedColor) :
    (∑ p, CappedColor.charge (insertColor (c p))) =
      (∑ p, CappedColor.charge (c p)) - 3 * ((missingPairs c).card : ℝ) := by
  classical
  have hpoint (p : CliquePair n) : CappedColor.charge (insertColor (c p)) =
      CappedColor.charge (c p) - 3 * (if CappedColor.adjacency (c p) ≠ 1 then 1 else 0) := by
    by_cases hp : CappedColor.adjacency (c p) = 1
    · simp [insertColor, hp]
    · simp [insertColor, color_eq_absent_of_not_present (c p) hp]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  rfl
theorem sum_insertColor_le_one (c : CliquePair n → CappedColor) (hn : 2 ≤ n)
    (htests : ∀ k, 2 ≤ k → k ≤ n → ∀ e : Fin k ↪o Fin n,
      violation (fun p => c (pairEmbedding e p)) = 0) :
    (∑ p, CappedColor.charge (insertColor (c p))) ≤ 1 := by
  have h := WeightedGraph.dual_charge_minus_three_missing_le_one (configurationGraph c) hn
    (chargeMatrix c) (configuration_dualFeasible c htests)
  rw [chargeMatrix_objective, ← missingPairs_card] at h
  rwa [sum_insertColor]
end Erdos1017.CappedModel
end
end
-- CappedPairEdits
section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace Erdos1017.DecoratedKernel
variable {Ω C D : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace D]
  {μ : Measure Ω}
def editKernel (W : DecoratedKernel Ω C μ) (f : (Ω × Ω) × C → D) : Kernel (Ω × Ω) D :=
  (Kernel.id ×ₖ W.kernel).map f
theorem editKernel_apply (W : DecoratedKernel Ω C μ) (f : (Ω × Ω) × C → D)
    (hf : Measurable f) (p : Ω × Ω) :
    W.editKernel f p = (W.kernel p).map (fun c => f (p, c)) := by
  rw [editKernel, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl
theorem editKernel_markov (W : DecoratedKernel Ω C μ) (f : (Ω × Ω) × C → D) (hf : Measurable f) :
    IsMarkovKernel (W.editKernel f) :=
  Kernel.IsMarkovKernel.map _ hf
def edit (W : DecoratedKernel Ω C μ) (f : (Ω × Ω) × C → D) (hf : Measurable f)
    (hsym : ∀ᵐ p ∂μ.prod μ, ∀ c, f (p.swap, c) = f (p, c)) : DecoratedKernel Ω D μ where
  kernel := W.editKernel f
  markov := editKernel_markov W f hf
  symm := by
    filter_upwards [W.symm, hsym] with p hp hfp
    rw [editKernel_apply W f hf, editKernel_apply W f hf, hp]
    exact Measure.map_congr (Filter.Eventually.of_forall hfp)
theorem sampleLaw_edit {ι : Type*} [Fintype ι] (W : DecoratedKernel Ω C μ)
    (f : (Ω × Ω) × C → D) (hf : Measurable f)
    (hsym : ∀ᵐ p ∂μ.prod μ, ∀ c, f (p.swap, c) = f (p, c)) (pairs : ι → Ω × Ω) :
    (W.edit f hf hsym).sampleLaw pairs =
      (W.sampleLaw pairs).map (fun c i => f (pairs i, c i)) := by
  unfold sampleLaw
  simp only [edit, editKernel_apply W f hf]
  exact (Measure.pi_map_pi (fun i =>
    (hf.comp measurable_prodMk_left).aemeasurable)).symm
end Erdos1017.DecoratedKernel
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem feasible_edit_deletion (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (f : (Ω × Ω) × CappedColor → CappedColor) (hf : Measurable f)
    (hsym : ∀ᵐ p ∂μ.prod μ, ∀ c, f (p.swap, c) = f (p, c))
    (hdelete : ∀ p c, f (p, c) = CappedColor.absent ∨ f (p, c) = c) :
    Feasible r (W.edit f hf hsym) := by
  intro n hn hnr
  filter_upwards [hW n hn hnr] with x hx
  unfold cliqueLaw
  rw [DecoratedKernel.sampleLaw_edit]
  have hm : Measurable (fun c : CliquePair n → CappedColor =>
      fun e => f ((x e.val.1, x e.val.2), c e)) :=
    measurable_pi_iff.mpr (fun e =>
      hf.comp (measurable_const.prodMk (measurable_pi_apply e)))
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (continuous_violation n).measurable measurable_const)).2
  filter_upwards [hx] with c hc
  classical
  by_cases h : ∃ e, f ((x e.val.1, x e.val.2), c e) = CappedColor.absent
  · obtain ⟨e, he⟩ := h
    have hprod : (∏ i, CappedColor.adjacency (f ((x i.val.1, x i.val.2), c i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he]; rfl)
    simp only [violation, hprod, mul_zero]
  · have heq : ∀ e, f ((x e.val.1, x e.val.2), c e) = c e := by
      intro e
      exact (hdelete _ _).resolve_left (fun he => h ⟨e, he⟩)
    simpa only [heq] using hc
end Erdos1017.CappedModel
end
end
-- CappedRandomDeletion
section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace Erdos1017.DecoratedKernel
variable {Ω C U : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace U]
  {μ : Measure Ω}
def couple (W : DecoratedKernel Ω C μ) (η : Measure U) [IsProbabilityMeasure η] :
    DecoratedKernel Ω (C × U) μ where
  kernel := W.kernel ×ₖ Kernel.const (Ω × Ω) η
  markov := by infer_instance
  symm := by
    filter_upwards [W.symm] with p hp
    simp only [Kernel.prod_apply, Kernel.const_apply, hp]
theorem sampleLaw_couple_fst {ι : Type*} [Fintype ι] (W : DecoratedKernel Ω C μ)
    (η : Measure U) [IsProbabilityMeasure η] (pairs : ι → Ω × Ω) :
    ((W.couple η).sampleLaw pairs).map (fun c i => (c i).1) = W.sampleLaw pairs := by
  unfold sampleLaw
  rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
  simp only [couple, Kernel.prod_apply, Kernel.const_apply, Measure.map_fst_prod,
    measure_univ, one_smul]
end Erdos1017.DecoratedKernel
namespace Erdos1017.CappedModel
variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {μ : Measure Ω}
theorem feasible_random_deletion (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (η : Measure U) [IsProbabilityMeasure η]
    (f : (Ω × Ω) × (CappedColor × U) → CappedColor) (hf : Measurable f)
    (hsym : ∀ᵐ p ∂μ.prod μ, ∀ c, f (p.swap, c) = f (p, c))
    (hdelete : ∀ p c u, f (p, (c, u)) = CappedColor.absent ∨ f (p, (c, u)) = c) :
    Feasible r ((W.couple η).edit f hf hsym) := by
  intro n hn hnr
  filter_upwards [hW n hn hnr] with x hx
  let pairs : CliquePair n → Ω × Ω := fun e => (x e.val.1, x e.val.2)
  have hproj : ∀ᵐ c ∂(W.couple η).sampleLaw pairs,
      violation (fun e => (c e).1) = 0 := by
    have hm : Measurable (fun c : CliquePair n → CappedColor × U => fun e => (c e).1) :=
      measurable_pi_iff.mpr (fun e => measurable_fst.comp (measurable_pi_apply e))
    change ∀ᵐ c ∂W.sampleLaw pairs, violation c = 0 at hx
    rw [← DecoratedKernel.sampleLaw_couple_fst W η pairs] at hx
    exact ae_of_ae_map hm.aemeasurable hx
  unfold cliqueLaw
  rw [DecoratedKernel.sampleLaw_edit]
  have hm : Measurable (fun c : CliquePair n → CappedColor × U =>
      fun e => f (pairs e, c e)) :=
    measurable_pi_iff.mpr (fun e =>
      hf.comp (measurable_const.prodMk (measurable_pi_apply e)))
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (continuous_violation n).measurable measurable_const)).2
  filter_upwards [hproj] with c hc
  classical
  by_cases h : ∃ e, f (pairs e, c e) = CappedColor.absent
  · obtain ⟨e, he⟩ := h
    have hprod : (∏ i, CappedColor.adjacency (f (pairs i, c i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he]; rfl)
    simp only [violation, hprod, mul_zero]
  · have heq : ∀ e, f (pairs e, c e) = (c e).1 := by
      intro e
      exact (hdelete _ _ _).resolve_left (fun he => h ⟨e, he⟩)
    simpa only [heq] using hc
def coinDelete (z : (Ω × Ω) × (CappedColor × Bool)) : CappedColor :=
  if z.2.2 = true then CappedColor.absent else z.2.1
theorem measurable_coinDelete : Measurable (coinDelete (Ω := Ω)) := by
  have hs : MeasurableSet {z : (Ω × Ω) × (CappedColor × Bool) | z.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  exact measurable_const.ite hs (measurable_fst.comp measurable_snd)
def thin (W : Model Ω μ) (t : unitInterval) : Model Ω μ :=
  (W.couple (bernoulliMeasure true false t)).edit coinDelete measurable_coinDelete
    (Filter.Eventually.of_forall (fun _ _ => rfl))
theorem feasible_thin (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) (t : unitInterval) :
    Feasible r (thin W t) := by
  apply feasible_random_deletion W hW
  intro p c u
  cases u <;> simp [coinDelete]
theorem moment_thin (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω)
    (h : CappedColor → ℝ) (hh : StronglyMeasurable h) (hzero : h CappedColor.absent = 0)
    (B : ℝ) (hB : ∀ c, ‖h c‖ ≤ B) :
    (thin W t).moment h p = (1 - (t : ℝ)) * W.moment h p := by
  change (∫ c, h c ∂(W.couple (bernoulliMeasure true false t)).editKernel coinDelete p) = _
  rw [DecoratedKernel.editKernel_apply _ _ measurable_coinDelete,
    integral_map_of_stronglyMeasurable
      (φ := fun c : CappedColor × Bool => coinDelete (p, c))
      (measurable_coinDelete.comp measurable_prodMk_left) hh]
  simp only [DecoratedKernel.couple, Kernel.prod_apply, Kernel.const_apply]
  have hint : Integrable (fun q : CappedColor × Bool => h (coinDelete (p, q)))
      ((W.kernel p).prod (bernoulliMeasure true false t)) :=
    Integrable.of_bound (hh.comp_measurable
      (measurable_coinDelete.comp measurable_prodMk_left)).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun q => hB _))
  rw [integral_prod _ hint]
  simp only [integral_bernoulliMeasure, coinDelete,
    ↓reduceIte, hzero, smul_eq_mul, mul_zero, zero_add]
  exact integral_const_mul _ _
theorem density_thin (W : Model Ω μ) (t : unitInterval) :
    density (thin W t) = (1 - (t : ℝ)) * density W := by
  have hm (p : Ω × Ω) := moment_thin W t p CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable
    CappedColor.adjacency_absent 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  unfold density
  simp_rw [hm]
  rw [integral_const_mul]
  ring
theorem objective_thin (W : Model Ω μ) (t : unitInterval) :
    objective (thin W t) = (1 - (t : ℝ)) * objective W := by
  have hm (p : Ω × Ω) := moment_thin W t p CappedColor.charge
    CappedColor.continuous_charge.measurable.stronglyMeasurable
    CappedColor.charge_absent 3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
  unfold objective
  simp_rw [hm]
  rw [integral_const_mul]
  ring
end Erdos1017.CappedModel
end
end
-- CappedInsertion
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem measurable_insertColor : Measurable insertColor := by
  exact measurable_id.ite
    (measurableSet_eq_fun CappedColor.continuous_adjacency.measurable measurable_const)
    measurable_const
theorem violation_insertColor {n : ℕ} (c : CliquePair n → CappedColor) (hn : 2 ≤ n)
    (htests : ∀ k, 2 ≤ k → k ≤ n → ∀ e : Fin k ↪o Fin n,
      violation (fun p => c (pairEmbedding e p)) = 0) :
    violation (fun p => insertColor (c p)) = 0 := by
  have hsum := sum_insertColor_le_one c hn htests
  simp only [violation, max_eq_right (sub_nonpos.mpr hsum), zero_mul]
def insertAbsent (W : Model Ω μ) : Model Ω μ := W.map insertColor measurable_insertColor
theorem feasible_insertAbsent (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) :
    Feasible r (insertAbsent W) := by
  intro n hn hnr
  filter_upwards [ae_all_subclique_tests W hW n] with x hx
  unfold cliqueLaw insertAbsent
  rw [DecoratedKernel.sampleLaw_map]
  have hm : Measurable (fun c : CliquePair n → CappedColor => fun p => insertColor (c p)) :=
    measurable_pi_iff.mpr (fun p => measurable_insertColor.comp (measurable_pi_apply p))
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (continuous_violation n).measurable measurable_const)).2
  filter_upwards [hx] with c hc
  exact violation_insertColor c hn (fun k hk hkn e => hc k hk (hkn.trans hnr) e)
theorem feasible_random_insertion (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (η : Measure U) [IsProbabilityMeasure η]
    (f : (Ω × Ω) × (CappedColor × U) → CappedColor) (hf : Measurable f)
    (hsym : ∀ᵐ p ∂μ.prod μ, ∀ c, f (p.swap, c) = f (p, c))
    (hinsert : ∀ p c u, f (p, (c, u)) = c ∨
      (CappedColor.adjacency c ≠ 1 ∧ f (p, (c, u)) = negativeThree)) :
    Feasible r ((W.couple η).edit f hf hsym) := by
  intro n hn hnr
  filter_upwards [ae_all_subclique_tests W hW n] with x hx
  let pairs : CliquePair n → Ω × Ω := fun p => (x p.val.1, x p.val.2)
  have hproj : ∀ᵐ c ∂(W.couple η).sampleLaw pairs,
      ∀ k, 2 ≤ k → k ≤ r → ∀ e : Fin k ↪o Fin n,
        violation (fun p => (c (pairEmbedding e p)).1) = 0 := by
    have hm : Measurable (fun c : CliquePair n → CappedColor × U => fun p => (c p).1) :=
      measurable_pi_iff.mpr (fun p => measurable_fst.comp (measurable_pi_apply p))
    change ∀ᵐ c ∂W.sampleLaw pairs, _ at hx
    rw [← DecoratedKernel.sampleLaw_couple_fst W η pairs] at hx
    exact ae_of_ae_map hm.aemeasurable hx
  unfold cliqueLaw
  rw [DecoratedKernel.sampleLaw_edit]
  have hm : Measurable (fun c : CliquePair n → CappedColor × U =>
      fun p => f (pairs p, c p)) :=
    measurable_pi_iff.mpr (fun p =>
      hf.comp (measurable_const.prodMk (measurable_pi_apply p)))
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (continuous_violation n).measurable measurable_const)).2
  filter_upwards [hproj] with c hc
  classical
  by_cases hz : ∃ p, CappedColor.adjacency (f (pairs p, c p)) = 0
  · obtain ⟨p, hp⟩ := hz
    have hp' : (∏ q, CappedColor.adjacency (f (pairs q, c q))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) hp
    simp only [violation, hp', mul_zero]
  · have heq (p : CliquePair n) : f (pairs p, c p) = insertColor (c p).1 := by
      rcases hinsert (pairs p) (c p).1 (c p).2 with hkeep | ⟨habs, hnew⟩
      · have hold : CappedColor.adjacency (c p).1 = 1 := by
          rcases CappedColor.adjacency_eq_zero_or_one (c p).1 with hzero | hone
          · exact False.elim (hz ⟨p, hkeep ▸ hzero⟩)
          · exact hone
        simp only [insertColor, hold, ↓reduceIte, hkeep]
      · simp only [insertColor, habs, ↓reduceIte, hnew]
    simp only [heq]
    exact violation_insertColor (fun p => (c p).1) hn
      (fun k hk hkn e => hc k hk (hkn.trans hnr) e)
def insertCoin (z : (Ω × Ω) × (CappedColor × Bool)) : CappedColor :=
  if CappedColor.adjacency z.2.1 = 1 then z.2.1
  else if z.2.2 = true then negativeThree else z.2.1
theorem measurable_insertCoin : Measurable (insertCoin (Ω := Ω)) := by
  have hp : Measurable (fun z : (Ω × Ω) × (CappedColor × Bool) =>
      CappedColor.adjacency z.2.1) :=
    CappedColor.continuous_adjacency.measurable.comp (measurable_fst.comp measurable_snd)
  have hcoin : MeasurableSet {z : (Ω × Ω) × (CappedColor × Bool) | z.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  exact (measurable_fst.comp measurable_snd).ite (measurableSet_eq_fun hp measurable_const)
    (measurable_const.ite hcoin (measurable_fst.comp measurable_snd))
def sprinkle (W : Model Ω μ) (t : unitInterval) : Model Ω μ :=
  (W.couple (bernoulliMeasure true false t)).edit insertCoin measurable_insertCoin
    (Filter.Eventually.of_forall (fun _ _ => rfl))
theorem feasible_sprinkle (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) (t : unitInterval) :
    Feasible r (sprinkle W t) := by
  apply feasible_random_insertion W hW
  intro p c u
  by_cases hc : CappedColor.adjacency c = 1
  · simp [insertCoin, hc]
  · cases u <;> simp [insertCoin, hc]
end Erdos1017.CappedModel
end
end
-- CappedInsertionMoments
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem moment_insertAbsent (W : Model Ω μ) (p : Ω × Ω)
    (h : CappedColor → ℝ) (hh : StronglyMeasurable h) :
    (insertAbsent W).moment h p = ∫ c, h (insertColor c) ∂W.kernel p := by
  change (∫ c, h c ∂(W.kernel.map insertColor) p) = _
  rw [ProbabilityTheory.Kernel.map_apply _ measurable_insertColor,
    integral_map_of_stronglyMeasurable measurable_insertColor hh]
theorem moment_sprinkle (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω)
    (h : CappedColor → ℝ) (hh : StronglyMeasurable h) (B : ℝ) (hB : ∀ c, ‖h c‖ ≤ B) :
    (sprinkle W t).moment h p = (t : ℝ) * (insertAbsent W).moment h p +
      (1 - (t : ℝ)) * W.moment h p := by
  change (∫ c, h c ∂(W.couple (bernoulliMeasure true false t)).editKernel insertCoin p) = _
  rw [DecoratedKernel.editKernel_apply _ _ measurable_insertCoin,
    integral_map_of_stronglyMeasurable
      (φ := fun c : CappedColor × Bool => insertCoin (p, c))
      (measurable_insertCoin.comp measurable_prodMk_left) hh]
  simp only [DecoratedKernel.couple, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.const_apply]
  have hint : Integrable (fun q : CappedColor × Bool => h (insertCoin (p, q)))
      ((W.kernel p).prod (bernoulliMeasure true false t)) :=
    Integrable.of_bound (hh.comp_measurable
      (measurable_insertCoin.comp measurable_prodMk_left)).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun q => hB _))
  rw [integral_prod _ hint]
  have hcoin (c : CappedColor) : (∫ u, h (insertCoin (p, (c, u)))
      ∂bernoulliMeasure true false t) =
      (t : ℝ) * h (insertColor c) + (1 - (t : ℝ)) * h c := by
    rw [integral_bernoulliMeasure]
    by_cases hc : CappedColor.adjacency c = 1 <;> simp [insertCoin, insertColor, hc, smul_eq_mul]
  simp_rw [hcoin]
  have hold : Integrable h (W.kernel p) :=
    Integrable.of_bound hh.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hnew : Integrable (fun c => h (insertColor c)) (W.kernel p) :=
    Integrable.of_bound (hh.comp_measurable measurable_insertColor).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun c => hB _))
  rw [integral_add (hnew.const_mul _) (hold.const_mul _), integral_const_mul, integral_const_mul,
    moment_insertAbsent W p h hh]
  rfl
@[simp] theorem adjacency_insertColor (c : CappedColor) :
    CappedColor.adjacency (insertColor c) = 1 := by
  by_cases hc : CappedColor.adjacency c = 1 <;> simp [insertColor, hc]
theorem charge_insertColor (c : CappedColor) :
    CappedColor.charge (insertColor c) =
      CappedColor.charge c - 3 * (1 - CappedColor.adjacency c) := by
  by_cases hc : CappedColor.adjacency c = 1
  · simp [insertColor, hc]
  · rw [color_eq_absent_of_not_present c hc]
    norm_num [insertColor]
theorem adjacency_moment_insertAbsent (W : Model Ω μ) (p : Ω × Ω) :
    (insertAbsent W).moment CappedColor.adjacency p = 1 := by
  rw [moment_insertAbsent W p _ CappedColor.continuous_adjacency.measurable.stronglyMeasurable]
  simp
theorem charge_moment_insertAbsent (W : Model Ω μ) (p : Ω × Ω) :
    (insertAbsent W).moment CappedColor.charge p = W.moment CappedColor.charge p -
      3 * (1 - W.moment CappedColor.adjacency p) := by
  have ha : Integrable CappedColor.adjacency (W.kernel p) :=
    Integrable.of_bound CappedColor.continuous_adjacency.measurable.stronglyMeasurable.aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2))
  have hy : Integrable CappedColor.charge (W.kernel p) :=
    Integrable.of_bound CappedColor.continuous_charge.measurable.stronglyMeasurable.aestronglyMeasurable
      3 (Filter.Eventually.of_forall (fun c => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
          (CappedColor.charge_mem c).2.trans (by norm_num)⟩))
  rw [moment_insertAbsent W p _ CappedColor.continuous_charge.measurable.stronglyMeasurable]
  simp_rw [charge_insertColor]
  rw [integral_sub (f := CappedColor.charge)
    (g := fun c => 3 * (1 - CappedColor.adjacency c)) hy
    (((integrable_const 1).sub ha).const_mul 3), integral_const_mul,
    integral_sub (f := fun _ => (1 : ℝ)) (g := CappedColor.adjacency) (integrable_const 1) ha]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, DecoratedKernel.moment]
theorem adjacency_moment_sprinkle (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (sprinkle W t).moment CappedColor.adjacency p =
      (t : ℝ) + (1 - (t : ℝ)) * W.moment CappedColor.adjacency p := by
  rw [moment_sprinkle W t p _ CappedColor.continuous_adjacency.measurable.stronglyMeasurable
    1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2), adjacency_moment_insertAbsent, mul_one]
theorem charge_moment_sprinkle (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (sprinkle W t).moment CappedColor.charge p = W.moment CappedColor.charge p -
      3 * (t : ℝ) * (1 - W.moment CappedColor.adjacency p) := by
  rw [moment_sprinkle W t p _ CappedColor.continuous_charge.measurable.stronglyMeasurable
    3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩), charge_moment_insertAbsent]
  ring
variable [IsProbabilityMeasure μ]
theorem integrable_bounded_moment (W : Model Ω μ) (h : CappedColor → ℝ)
    (hh : StronglyMeasurable h) (B : ℝ) (hB : ∀ c, ‖h c‖ ≤ B) :
    Integrable (W.moment h) (μ.prod μ) := by
  apply Integrable.of_bound (W.stronglyMeasurable_moment hh).aestronglyMeasurable B
  filter_upwards with p
  have he := norm_integral_le_of_norm_le_const (μ := W.kernel p)
    (Filter.Eventually.of_forall hB)
  simpa only [DecoratedKernel.moment, probReal_univ, mul_one] using he
theorem density_sprinkle (W : Model Ω μ) (t : unitInterval) :
    density (sprinkle W t) = density W + (t : ℝ) * (1 / 2 - density W) := by
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  unfold density
  simp_rw [adjacency_moment_sprinkle]
  rw [integral_add (integrable_const _) (ha.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring
theorem objective_sprinkle (W : Model Ω μ) (t : unitInterval) :
    objective (sprinkle W t) = objective W - 3 * (t : ℝ) * (1 / 2 - density W) := by
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  have hy := integrable_bounded_moment W CappedColor.charge
    CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
  unfold objective density
  simp_rw [charge_moment_sprinkle]
  rw [integral_sub (f := W.moment CappedColor.charge)
    (g := fun p => 3 * (t : ℝ) * (1 - W.moment CappedColor.adjacency p)) hy
    (((integrable_const 1).sub ha).const_mul (3 * (t : ℝ))), integral_const_mul,
    integral_sub (f := fun _ => (1 : ℝ)) (g := W.moment CappedColor.adjacency)
      (integrable_const 1) ha]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring
end Erdos1017.CappedModel
end
end
-- KernelOperator
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
def applyKernel (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, K x y * f y ∂μ
theorem integrable_joint {K : Ω → Ω → ℝ} {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun z : Ω × Ω => K z.1 z.2 * f z.2) (μ.prod μ) := by
  apply ((hf.norm.comp_snd μ).const_mul B).mono'
    (hK.mul hf.aestronglyMeasurable.comp_snd)
  filter_upwards [hB] with z hz
  simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right hz (norm_nonneg (f z.2))
theorem applyKernel_bound {K : Ω → Ω → ℝ} {B : ℝ}
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ‖applyKernel (μ := μ) K f x‖ ≤ B * ∫ y, ‖f y‖ ∂μ := by
  filter_upwards [Measure.ae_ae_of_ae_prod hB] with x hx
  calc
    ‖applyKernel (μ := μ) K f x‖ ≤ ∫ y, B * ‖f y‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.const_mul B)
      filter_upwards [hx] with y hy
      simpa only [norm_mul] using mul_le_mul_of_nonneg_right hy (norm_nonneg (f y))
    _ = B * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _
theorem applyKernel_memLp {K : Ω → Ω → ℝ} {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    MemLp (applyKernel (μ := μ) K f) 2 μ := by
  have hfi := hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  exact MemLp.of_bound (integrable_joint hK hB hfi).aestronglyMeasurable.integral_prod_right'
    (B * ∫ y, ‖f y‖ ∂μ) (applyKernel_bound hB hfi)
omit [IsProbabilityMeasure μ] in
theorem applyKernel_congr {K : Ω → Ω → ℝ} {f g : Ω → ℝ}
    (hfg : f =ᵐ[μ] g) : applyKernel (μ := μ) K f = applyKernel (μ := μ) K g := by
  funext x
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
theorem integral_norm_le_L2 (f : Lp ℝ 2 μ) : (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.memLp f).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.memLp f).aestronglyMeasurable]
  change (eLpNorm (⇑f) 1 μ).toReal ≤ (eLpNorm (⇑f) 2 μ).toReal
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
def onL2 (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (applyKernel_memLp hK hB (Lp.memLp f)).toLp (applyKernel (μ := μ) K f)
theorem onL2_coe (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f : Lp ℝ 2 μ) :
    ⇑(onL2 K hK hB f) =ᵐ[μ] applyKernel (μ := μ) K f := MemLp.coeFn_toLp _
theorem onL2_norm_le (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f : Lp ℝ 2 μ) :
    ‖onL2 K hK hB f‖ ≤ B * ‖f‖ := by
  have hpoint : ∀ᵐ x ∂μ, ‖onL2 K hK hB f x‖ ≤ B * ‖f‖ := by
    filter_upwards [onL2_coe K hK hB f,
      applyKernel_bound hB ((Lp.memLp f).integrable (by norm_num))] with x hx hb
    rw [hx]
    exact hb.trans (mul_le_mul_of_nonneg_left (integral_norm_le_L2 f) hB0)
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (mul_nonneg hB0 (norm_nonneg f)) hpoint
theorem onL2_add (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f g : Lp ℝ 2 μ) :
    onL2 K hK hB (f + g) = onL2 K hK hB f + onL2 K hK hB g := by
  apply Lp.ext
  have hf := integrable_joint hK hB ((Lp.memLp f).integrable (by norm_num))
  have hg := integrable_joint hK hB ((Lp.memLp g).integrable (by norm_num))
  filter_upwards [onL2_coe K hK hB (f + g), onL2_coe K hK hB f,
    onL2_coe K hK hB g, Lp.coeFn_add (onL2 K hK hB f) (onL2 K hK hB g),
    hf.prod_right_ae, hg.prod_right_ae] with x hsum hfx hgx hadd hfi hgi
  rw [hsum, hadd, Pi.add_apply, hfx, hgx, applyKernel_congr (Lp.coeFn_add f g)]
  simp only [applyKernel, Pi.add_apply, mul_add]
  exact integral_add hfi hgi
theorem onL2_smul (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (c : ℝ) (f : Lp ℝ 2 μ) :
    onL2 K hK hB (c • f) = c • onL2 K hK hB f := by
  apply Lp.ext
  filter_upwards [onL2_coe K hK hB (c • f), onL2_coe K hK hB f,
    Lp.coeFn_smul c (onL2 K hK hB f)] with x hcf hf hsmul
  rw [hcf, hsmul, Pi.smul_apply, hf, applyKernel_congr (Lp.coeFn_smul c f)]
  simp only [applyKernel, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (K x _) c]
  rw [show (fun y => c * K x y * f y) = (fun y => c * (K x y * f y)) by
    funext y; ring, integral_const_mul]
def operator (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := onL2 K hK hB
      map_add' := onL2_add K hK hB
      map_smul' := onL2_smul K hK hB }
    B (onL2_norm_le K hB0 hK hB)
theorem integrable_bilinear {K : Ω → Ω → ℝ} {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f g : Lp ℝ 2 μ) :
    Integrable (fun z : Ω × Ω => K z.1 z.2 * f z.2 * g z.1) (μ.prod μ) := by
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hg := (Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  apply ((hg.norm.mul_prod hf.norm).const_mul B).mono'
    ((hK.mul hf.aestronglyMeasurable.comp_snd).mul hg.aestronglyMeasurable.comp_fst)
  filter_upwards [hB] with z hz
  simp only [Pi.mul_apply, norm_mul]
  calc
    ‖K z.1 z.2‖ * ‖f z.2‖ * ‖g z.1‖ ≤ B * ‖f z.2‖ * ‖g z.1‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) (norm_nonneg _)
    _ = B * (‖g z.1‖ * ‖f z.2‖) := by ring
theorem operator_inner (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (f g : Lp ℝ 2 μ) :
    ⟪operator K hB0 hK hB f, g⟫ =
      ∫ z : Ω × Ω, K z.1 z.2 * f z.2 * g z.1 ∂μ.prod μ := by
  rw [L2.inner_def, integral_prod _ (integrable_bilinear hK hB f g)]
  apply integral_congr_ae
  filter_upwards [onL2_coe K hK hB f] with x hx
  change inner ℝ (onL2 K hK hB f x) (g x) = _
  rw [hx, RCLike.inner_apply]
  simp only [conj_trivial, applyKernel, integral_mul_const]
  ring
theorem operator_symmetric (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hsym : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = K z.2 z.1) :
    (operator K hB0 hK hB).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪operator K hB0 hK hB f, g⟫ = ⟪f, operator K hB0 hK hB g⟫
  rw [← real_inner_comm f (operator K hB0 hK hB g), operator_inner K hB0 hK hB f g,
    operator_inner K hB0 hK hB g f,
    ← integral_prod_swap (fun z : Ω × Ω => K z.1 z.2 * g z.2 * f z.1)]
  apply integral_congr_ae
  filter_upwards [hsym] with z hz
  change K z.1 z.2 * f z.2 * g z.1 = K z.2 z.1 * g z.1 * f z.2
  rw [hz]
  ring
end Erdos1017.KernelOperator
end
end
-- KernelCompactness
section
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem exists_weak_subsequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (C : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ v : E, ‖v‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ w : E, Tendsto (fun n => ⟪u (φ n), w⟫) atTop (𝓝 ⟪v, w⟫) := by
  let d : ℕ → WeakDual ℝ E := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n))
  have hd (n : ℕ) : d n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C := by
    simpa [d, Metric.mem_closedBall, dist_zero_right] using hu n
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 C) hd
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual v), ?_, φ, hφ, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hv
  · intro w
    have h := ((WeakDual.eval_continuous w).tendsto v).comp hlim
    simpa [d, Function.comp_def, InnerProductSpace.toDual_symm_apply] using h
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
theorem bounded_ae_tendsto_L2 (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    (C : ℝ) (hC : 0 ≤ C) (hu : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C)
    (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto u atTop (𝓝 v) := by
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖‖u n x - v x‖ ^ 2‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [hu n, hv] with x hx hy
    have hd := (norm_sub_le (u n x) (v x)).trans (add_le_add hx hy)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (u n x - v x)]
  have hs := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖u n x - v x‖ ^ 2) (f := fun _ => 0)
    (fun _ => (2 * C) ^ 2)
    (fun n => ((Lp.memLp (u n)).aestronglyMeasurable.sub
      (Lp.memLp v).aestronglyMeasurable).norm.pow 2)
    (integrable_const _) hbound (hlim.mono fun x hx => by
      simpa using ((hx.sub (tendsto_const_nhds (x := v x))).norm.pow 2))
  have heq (n : ℕ) : (∫ x, ‖u n x - v x‖ ^ 2 ∂μ) = ‖u n - v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u n) v] with x hx
    rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq]
  simp only [heq, integral_zero] at hs
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn
theorem ae_memLp_row {K : Ω → Ω → ℝ} {B : ℝ}
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) :
    ∀ᵐ x ∂μ, MemLp (K x) 2 μ := by
  have hi : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ) :=
    (show MemLp (fun z : Ω × Ω => K z.1 z.2) 1 (μ.prod μ) from
      MemLp.of_bound hK B hB).integrable le_rfl
  filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hB] with x hx hb
  exact MemLp.of_bound hx.aestronglyMeasurable B hb
omit [IsProbabilityMeasure μ] in
theorem applyKernel_eq_inner {K : Ω → Ω → ℝ} {x : Ω}
    (hx : MemLp (K x) 2 μ) (f : Lp ℝ 2 μ) :
    applyKernel (μ := μ) K f x = ⟪f, hx.toLp (K x)⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with y hy
  simp only [RCLike.inner_apply, conj_trivial, hy]
theorem operator_tendsto_of_weak (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ n, ‖u n‖ ≤ C) (hv : ‖v‖ ≤ C)
    (hweak : ∀ w : Lp ℝ 2 μ,
      Tendsto (fun n => ⟪u n, w⟫) atTop (𝓝 ⟪v, w⟫)) :
    Tendsto (fun n => operator K hB0 hK hB (u n)) atTop
      (𝓝 (operator K hB0 hK hB v)) := by
  have hbnd (f : Lp ℝ 2 μ) (hf : ‖f‖ ≤ C) :
      ∀ᵐ x ∂μ, ‖onL2 K hK hB f x‖ ≤ B * C := by
    filter_upwards [onL2_coe K hK hB f,
      applyKernel_bound hB ((Lp.memLp f).integrable (by norm_num))] with x hx hb
    rw [hx]
    exact hb.trans (mul_le_mul_of_nonneg_left ((integral_norm_le_L2 f).trans hf) hB0)
  apply bounded_ae_tendsto_L2 _ _ (B * C) (mul_nonneg hB0 hC)
    (fun n => hbnd (u n) (hu n)) (hbnd v hv)
  have hall : ∀ᵐ x ∂μ, ∀ n, onL2 K hK hB (u n) x = applyKernel (μ := μ) K (u n) x :=
    ae_all_iff.mpr (fun n => onL2_coe K hK hB (u n))
  filter_upwards [ae_memLp_row hK hB, hall, onL2_coe K hK hB v] with x hx hurow hvrow
  simp_rw [hurow, hvrow, applyKernel_eq_inner hx]
  exact hweak _
theorem operator_isCompact [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) :
    IsCompactOperator (operator K hB0 hK hB) := by
  let T := operator K hB0 hK hB
  have hcompact : IsSeqCompact (T '' Metric.closedBall (0 : Lp ℝ 2 μ) 1) := by
    intro u hu
    choose f hf hfeq using hu
    have hfn (n : ℕ) : ‖f n‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hf n
    obtain ⟨v, hv, φ, hφ, hweak⟩ := exists_weak_subsequence f 1 hfn
    refine ⟨T v, ⟨v, ?_, rfl⟩, φ, hφ, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    · have hlim := operator_tendsto_of_weak K hB0 hK hB (fun n => f (φ n)) v 1
        zero_le_one (fun n => hfn (φ n)) hv hweak
      simpa only [Function.comp_def, ← hfeq] using hlim
  exact (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
    ⟨_, hcompact.isCompact, Set.Subset.rfl⟩
end Erdos1017.KernelOperator
end
end
-- KernelSpectrum
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem eigenspaces_orthogonal_eq_bot (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hsym : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = K z.2 z.1) :
    (⨆ t : ℝ, Module.End.eigenspace (operator K hB0 hK hB).toLinearMap t)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (operator_isCompact K hB0 hK hB) (operator_symmetric K hB0 hK hB hsym)
theorem finiteDimensional_eigenspace (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) (t : ℝ) (ht : t ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace (operator K hB0 hK hB).toLinearMap t) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (operator_isCompact K hB0 hK hB) t ht
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem eigenfunction_bound (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (f : Lp ℝ 2 μ) (t : ℝ) (ht : t ≠ 0)
    (heigen : operator K hB0 hK hB f = t • f) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ B * ‖f‖ / ‖t‖ := by
  have hcoe : ⇑(onL2 K hK hB f) =ᵐ[μ] t • ⇑f := by
    change ⇑(operator K hB0 hK hB f) =ᵐ[μ] t • ⇑f
    rw [heigen]
    exact Lp.coeFn_smul t f
  filter_upwards [hcoe, onL2_coe K hK hB f,
    applyKernel_bound hB ((Lp.memLp f).integrable (by norm_num))] with x heq hx hb
  rw [← hx, heq, Pi.smul_apply, norm_smul] at hb
  apply (le_div_iff₀ (norm_pos_iff.mpr ht)).mpr
  rw [mul_comm]
  exact hb.trans (mul_le_mul_of_nonneg_left (integral_norm_le_L2 f) hB0)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem finite_positive_energy_bound {ι : Type*} [Fintype ι]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (f : ι → Lp ℝ 2 μ) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (hnorm : ∀ i, ‖f i‖ = 1)
    (heigen : ∀ i, operator K hB0 hK hB (f i) = t i • f i) :
    ∀ᵐ x ∂μ, ∑ i, t i * (f i x) ^ 2 ≤ B ^ 2 * ∑ i, (t i)⁻¹ := by
  have hall : ∀ᵐ x ∂μ, ∀ i, ‖f i x‖ ≤ B / t i := by
    apply ae_all_iff.mpr
    intro i
    simpa [hnorm i, Real.norm_of_nonneg (ht i).le] using
      eigenfunction_bound K hB0 hK hB (f i) (t i) (ht i).ne' (heigen i)
  filter_upwards [hall] with x hx
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs : (f i x) ^ 2 ≤ (B / t i) ^ 2 := by
    have hb := hx i
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  calc
    t i * (f i x) ^ 2 ≤ t i * (B / t i) ^ 2 := mul_le_mul_of_nonneg_left hs (ht i).le
    _ = B ^ 2 * (t i)⁻¹ := by field_simp
end Erdos1017.KernelOperator
end
end
-- CompactEigenbasis
section
noncomputable section
open Module
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
universe u
theorem exists_eigen_hilbertBasis {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ E) (t : ι → ℝ),
      ∀ i, T (b i) = t i • b i := by
  classical
  let V := fun t : ℝ => End.eigenspace T.toLinearMap t
  let hcomplete (t : ℝ) : CompleteSpace (V t) :=
    (ContinuousLinearMap.isClosed_eigenspace T t).completeSpace_coe
  choose I b hb using fun t : ℝ => exists_hilbertBasis ℝ (V t)
  let e : (Σ t, I t) → E := fun i => (b i.1 i.2 : E)
  have hon : Orthonormal ℝ e := by
    constructor
    · intro i
      exact (b i.1).orthonormal.norm_eq_one i.2
    · rintro ⟨t, i⟩ ⟨s, j⟩ hij
      by_cases hts : t = s
      · subst s
        have hij' : i ≠ j := fun h => hij (by cases h; rfl)
        exact (b t).orthonormal.inner_eq_zero hij'
      · exact hs.orthogonalFamily_eigenspaces hts (b t i) (b s j)
  have htotal : (Submodule.span ℝ (Set.range e))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have he (i : Σ t, I t) : ⟪e i, v⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv (e i) (Submodule.subset_span (Set.mem_range_self i))
    have hrow (t : ℝ) (u : V t) : ⟪(u : E), v⟫ = 0 := by
      let L : V t →L[ℝ] ℝ := (innerSL ℝ v).comp (V t).subtypeL
      have hspan : Submodule.span ℝ (Set.range (b t)) ≤ L.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change ⟪v, (b t i : E)⟫ = 0
        rw [real_inner_comm]
        exact he ⟨t, i⟩
      have htop : (⊤ : Submodule ℝ (V t)) ≤ L.ker := by
        rw [← (b t).dense_span]
        exact (Submodule.span ℝ (Set.range (b t))).topologicalClosure_minimal hspan L.isClosed_ker
      have hz := htop (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ (V t)))
      change ⟪v, (u : E)⟫ = 0 at hz
      rwa [real_inner_comm] at hz
    have hv' : v ∈ (⨆ t : ℝ, V t)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      apply (Submodule.mem_iInf _).mpr
      intro t
      apply (Submodule.mem_orthogonal _ _).mpr
      intro u hu
      exact hrow t ⟨u, hu⟩
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hv'
    exact hv'
  refine ⟨Σ t, I t, HilbertBasis.mkOfOrthogonalEqBot hon htotal, Sigma.fst, ?_⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (End.mem_eigenspace_iff.mp (b i.1 i.2).property)
theorem hasSum_eigen_quadratic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (b : HilbertBasis ι ℝ E)
    (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) (x : E) :
    HasSum (fun i => t i * ⟪b i, x⟫ ^ 2) ⟪T x, x⟫ := by
  convert b.hasSum_inner_mul_inner (T x) x using 1
  funext i
  rw [show ⟪T x, b i⟫ = ⟪x, T (b i)⟫ from hs x (b i), heigen i,
    inner_smul_right, real_inner_comm x (b i)]
  ring
theorem eigen_quadratic_le_finite_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (b : HilbertBasis ι ℝ E)
    (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) (s : Finset ι)
    (houtside : ∀ i ∉ s, t i ≤ 0) (x : E) :
    ⟪T x, x⟫ ≤ ∑ i ∈ s, t i * ⟪b i, x⟫ ^ 2 := by
  classical
  let q : ι → ℝ := fun i => if i ∈ s then t i * ⟪b i, x⟫ ^ 2 else 0
  have hzero : ∀ i ∉ s, q i = 0 := fun i hi => by simp [q, hi]
  have hle (i : ι) : t i * ⟪b i, x⟫ ^ 2 ≤ q i := by
    by_cases hi : i ∈ s
    · simp [q, hi]
    · simpa [q, hi] using mul_nonpos_of_nonpos_of_nonneg (houtside i hi) (sq_nonneg _)
  have h := (hasSum_eigen_quadratic b T hs t heigen x)
  rw [← h.tsum_eq]
  calc
    ∑' i, t i * ⟪b i, x⟫ ^ 2 ≤ ∑' i, q i :=
      Summable.tsum_le_tsum hle h.summable (summable_of_ne_finset_zero hzero)
    _ = ∑ i ∈ s, t i * ⟪b i, x⟫ ^ 2 := by rw [tsum_eq_sum hzero]; simp [q]
theorem orthonormal_countable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {ι : Type*} {b : ι → E} (hb : Orthonormal ℝ b) : Countable ι := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1 / 2))
      (Metric.ball (b j) (1 / 2))) := by
    intro i j hij
    have hdist : 1 ≤ dist (b i) (b j) := by
      have hs := norm_sub_sq_real (b i) (b j)
      rw [hb.norm_eq_one i, hb.norm_eq_one j, hb.inner_eq_zero hij] at hs
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (b i - b j)]
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have htri := dist_triangle (b i) x (b j)
    rw [Metric.mem_ball, dist_comm x (b i)] at hxi
    rw [Metric.mem_ball] at hxj
    linarith
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
theorem exists_countable_eigen_hilbertBasis {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (T : E →L[ℝ] E) (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℝ E) (t : ι → ℝ),
      ∀ i, T (b i) = t i • b i := by
  obtain ⟨ι, b, t, heigen⟩ := exists_eigen_hilbertBasis T hc hs
  exact ⟨ι, orthonormal_countable b.orthonormal, b, t, heigen⟩
def finiteSpectralOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (b : ι → E) (t : ι → ℝ) (s : Finset ι) : E →L[ℝ] E :=
  ∑ i ∈ s, t i • InnerProductSpace.rankOne ℝ (b i) (b i)
theorem finiteSpectralOperator_quadratic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (b : ι → E) (t : ι → ℝ) (s : Finset ι) (x : E) :
    ⟪finiteSpectralOperator b t s x, x⟫ = ∑ i ∈ s, t i * ⟪b i, x⟫ ^ 2 := by
  simp only [finiteSpectralOperator, sum_apply,
    smul_apply, sum_inner, real_inner_smul_left,
    InnerProductSpace.rankOne_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem finiteSpectralOperator_sub_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (b : HilbertBasis ι ℝ E)
    (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) (s : Finset ι)
    (houtside : ∀ i ∉ s, t i ≤ 0) (x : E) :
    0 ≤ ⟪(finiteSpectralOperator b t s - T) x, x⟫ := by
  rw [sub_apply, inner_sub_left, finiteSpectralOperator_quadratic]
  exact sub_nonneg.mpr (eigen_quadratic_le_finite_sum b T hs t heigen s houtside x)
end Erdos1017.KernelOperator
end
end
-- KernelSpectralPart
section
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
def finiteSpectralKernel (b : ι → Lp ℝ 2 μ) (t : ι → ℝ) (s : Finset ι)
    (x y : Ω) : ℝ := ∑ i ∈ s, t i * b i x * b i y
theorem finiteSpectralKernel_measurable (b : ι → Lp ℝ 2 μ) (t : ι → ℝ) (s : Finset ι) :
    AEStronglyMeasurable (fun z : Ω × Ω => finiteSpectralKernel (μ := μ) b t s z.1 z.2) (μ.prod μ) := by
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  exact ((Lp.memLp (b i)).aestronglyMeasurable.comp_fst.const_mul (t i)).mul
    (Lp.memLp (b i)).aestronglyMeasurable.comp_snd
omit [IsProbabilityMeasure μ] in
theorem apply_finiteSpectralKernel (b : ι → Lp ℝ 2 μ) (t : ι → ℝ) (s : Finset ι)
    (f : Lp ℝ 2 μ) (x : Ω) :
    applyKernel (μ := μ) (finiteSpectralKernel (μ := μ) b t s) f x =
      ∑ i ∈ s, t i * ⟪b i, f⟫ * b i x := by
  simp only [applyKernel, finiteSpectralKernel, Finset.sum_mul]
  have hi (i : ι) : Integrable (fun y => t i * b i x * b i y * f y) μ := by
    simpa only [Pi.mul_apply, mul_assoc] using
      ((Lp.memLp (b i)).integrable_mul (Lp.memLp f)).const_mul (t i * b i x)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hinner : (∫ y, b i y * f y ∂μ) = ⟪b i, f⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by simp [RCLike.inner_apply, mul_comm])
  calc
    (∫ y, t i * b i x * b i y * f y ∂μ) =
        (t i * b i x) * ∫ y, b i y * f y ∂μ := by
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_const_mul]
    _ = t i * ⟪b i, f⟫ * b i x := by rw [hinner]; ring
theorem operator_finiteSpectralKernel (b : ι → Lp ℝ 2 μ) (t : ι → ℝ) (s : Finset ι)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => finiteSpectralKernel (μ := μ) b t s z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤ B) :
    operator (Ω := Ω) (μ := μ) (B := B) (finiteSpectralKernel (μ := μ) b t s) hB0 hK hB =
      finiteSpectralOperator (E := Lp ℝ 2 μ) (ι := ι) b t s := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hsum := Lp.coeFn_fun_finsetSum s (fun i => (t i * ⟪b i, f⟫) • b i)
  have hsmul : ∀ᵐ x ∂μ, ∀ i ∈ s,
      ((t i * ⟪b i, f⟫) • b i) x = (t i * ⟪b i, f⟫) * b i x := by
    exact (s.eventually_all.mpr (fun i _ => Lp.coeFn_smul (t i * ⟪b i, f⟫) (b i)))
  filter_upwards [onL2_coe (finiteSpectralKernel (μ := μ) b t s)
    hK hB f, hsum, hsmul] with x hx hsumx hsmulx
  change onL2 (finiteSpectralKernel (μ := μ) b t s) hK hB f x = _
  rw [hx, apply_finiteSpectralKernel]
  have heq : finiteSpectralOperator b t s f = ∑ i ∈ s, (t i * ⟪b i, f⟫) • b i := by
    simp [finiteSpectralOperator, InnerProductSpace.rankOne_apply, smul_smul]
  rw [heq, hsumx]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hsmulx i hi).symm
theorem finiteSpectralKernel_bound (b : ι → Lp ℝ 2 μ) (t : ι → ℝ) (s : Finset ι)
    (a : ι → ℝ) (hb : ∀ i ∈ s, ∀ᵐ x ∂μ, ‖b i x‖ ≤ a i) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤
      ∑ i ∈ s, ‖t i‖ * (a i) ^ 2 := by
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ s, ‖b i x‖ ≤ a i := s.eventually_all.mpr hb
  have hx := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hall
  have hy := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hall
  filter_upwards [hx, hy] with z hx hy
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hnonneg : 0 ≤ a i := (norm_nonneg _).trans (hx i hi)
  simp only [norm_mul]
  calc
    ‖t i‖ * ‖b i z.1‖ * ‖b i z.2‖ = ‖t i‖ * (‖b i z.1‖ * ‖b i z.2‖) := mul_assoc _ _ _
    _ ≤ ‖t i‖ * (a i * a i) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hx i hi) (hy i hi) (norm_nonneg _) hnonneg) (norm_nonneg _)
    _ = ‖t i‖ * (a i) ^ 2 := by ring
omit [IsProbabilityMeasure μ] in
theorem kernel_sub_bound {K L : Ω → Ω → ℝ} {B C : ℝ}
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖L z.1 z.2‖ ≤ C) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2 - L z.1 z.2‖ ≤ B + C := by
  filter_upwards [hB, hC] with z hb hc
  exact (norm_sub_le _ _).trans (add_le_add hb hc)
theorem operator_sub (K L : Ω → Ω → ℝ) {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖L z.1 z.2‖ ≤ C) :
    operator (μ := μ) (fun x y => K x y - L x y) (add_nonneg hB0 hC0)
      (hK.sub hL) (kernel_sub_bound hB hC) =
      operator K hB0 hK hB - operator L hC0 hL hC := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [sub_apply, inner_sub_left, operator_inner, operator_inner, operator_inner]
  simp_rw [sub_mul]
  exact integral_sub (integrable_bilinear hK hB f g) (integrable_bilinear hL hC f g)
theorem negative_spectral_kernel_bounded_psd
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s : Finset ι) (hpos : ∀ i ∈ s, 0 < t i) (houtside : ∀ i ∉ s, t i ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      AEStronglyMeasurable
        (fun z : Ω × Ω => finiteSpectralKernel (μ := μ) b t s z.1 z.2 - K z.1 z.2) (μ.prod μ) ∧
      (∀ᵐ z : Ω × Ω ∂μ.prod μ,
        ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2 - K z.1 z.2‖ ≤ C) ∧
      ∀ f : Lp ℝ 2 μ,
        0 ≤ ∫ z : Ω × Ω,
          (finiteSpectralKernel (μ := μ) b t s z.1 z.2 - K z.1 z.2) * f z.2 * f z.1 ∂μ.prod μ := by
  let D := ∑ i ∈ s, ‖t i‖ * (B / t i) ^ 2
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hb (i : ι) (hi : i ∈ s) : ∀ᵐ x ∂μ, ‖b i x‖ ≤ B / t i := by
    simpa [b.orthonormal.norm_eq_one i, Real.norm_of_nonneg (hpos i hi).le] using
      eigenfunction_bound K hB0 hK hB (b i) (t i) (hpos i hi).ne' (heigen i)
  have hP := finiteSpectralKernel_measurable (μ := μ) b t s
  have hDP : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤ D :=
    finiteSpectralKernel_bound b t s (fun i => B / t i) hb
  refine ⟨D + B, add_nonneg hD0 hB0, hP.sub hK, kernel_sub_bound hDP hB, ?_⟩
  intro f
  rw [← operator_inner (fun x y => finiteSpectralKernel (μ := μ) b t s x y - K x y)
    (add_nonneg hD0 hB0) (hP.sub hK) (kernel_sub_bound hDP hB),
    operator_sub _ _ hD0 hB0 hP hK hDP hB,
    operator_finiteSpectralKernel b t s hD0 hP hDP]
  exact finiteSpectralOperator_sub_nonneg b (operator K hB0 hK hB)
    (operator_symmetric K hB0 hK hB hsym) t heigen s houtside f
theorem indicator_quadratic_eq (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (s : Set Ω) (hs : MeasurableSet s) :
    ⟪operator K hB0 hK hB (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)),
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)⟫ =
      ∫ z in s ×ˢ s, K z.1 z.2 ∂μ.prod μ := by
  rw [operator_inner, ← integral_indicator (hs.prod hs)]
  have hf : ⇑(indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) =ᵐ[μ]
      s.indicator (fun _ => 1) := indicatorConstLp_coeFn
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hf] with z hfst hsnd
  simp only [Function.comp_apply] at hfst hsnd
  rw [hfst, hsnd]
  by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ s <;> simp [hx, hy]
end Erdos1017.KernelOperator
end
end
-- KernelInjectivity
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem operator_eq_of_hilbertBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (T S : E →L[ℝ] E)
    (h : ∀ i, T (b i) = S (b i)) : T = S := by
  let L := T - S
  have hspan : Submodule.span ℝ (Set.range b) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change T (b i) - S (b i) = 0
    rw [h, sub_self]
  have htop : (⊤ : Submodule ℝ E) ≤ L.ker := by
    rw [← b.dense_span]
    exact (Submodule.span ℝ (Set.range b)).topologicalClosure_minimal hspan L.isClosed_ker
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp (htop (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ E)))
theorem kernel_ae_zero_of_operator_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hzero : operator K hB0 hK hB = 0) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = 0 := by
  have hcol (i : ι) : ∀ᵐ x ∂μ, applyKernel (μ := μ) K (b i) x = 0 := by
    have h := (onL2_coe K hK hB (b i)).symm
    have hz : onL2 K hK hB (b i) = 0 := by
      change operator K hB0 hK hB (b i) = 0
      rw [hzero]
      rfl
    rw [hz] at h
    exact h.trans (Lp.coeFn_zero ℝ 2 μ)
  have hall : ∀ᵐ x ∂μ, ∀ i, applyKernel (μ := μ) K (b i) x = 0 := ae_all_iff.mpr hcol
  have hrows : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 := by
    filter_upwards [ae_memLp_row hK hB, hall] with x hx hi
    have hz : hx.toLp (K x) = 0 := by
      apply b.repr.injective
      apply lp.ext
      funext i
      rw [b.repr_apply_apply]
      have heq := hi i
      rw [applyKernel_eq_inner hx] at heq
      simpa using heq
    have hc := hx.coeFn_toLp.symm
    rw [hz] at hc
    exact hc.trans (Lp.coeFn_zero ℝ 2 μ)
  have hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ) :=
    (show MemLp (fun z : Ω × Ω => K z.1 z.2) 1 (μ.prod μ) from
      MemLp.of_bound hK B hB).integrable le_rfl
  have hnorm : (∫ z : Ω × Ω, ‖K z.1 z.2‖ ∂μ.prod μ) = 0 := by
    rw [integral_prod _ hint.norm]
    apply integral_eq_zero_of_ae
    filter_upwards [hrows] with x hx
    apply integral_eq_zero_of_ae
    exact hx.mono (fun y hy => by simp [hy])
  have hz := (integral_eq_zero_iff_of_nonneg (fun z : Ω × Ω => norm_nonneg (K z.1 z.2)) hint.norm).mp hnorm
  exact hz.mono (fun z hz => norm_eq_zero.mp hz)
end Erdos1017.KernelOperator
end
end
-- SetIntegralNormBound
section
noncomputable section
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem ae_norm_le_of_setIntegral_norm_le
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {f : Ω → E} (hf : Integrable f μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s, MeasurableSet s → ‖∫ x in s, f x ∂μ‖ ≤ C * μ.real s) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have hv (v : E) : ∀ᵐ x ∂μ, ⟪v, f x⟫ ≤ C * ‖v‖ := by
    apply ae_le_of_forall_setIntegral_le (hf.const_inner v) (integrable_const _)
    intro s hs _
    rw [integral_inner hf.integrableOn, setIntegral_const, smul_eq_mul]
    calc
      ⟪v, ∫ x in s, f x ∂μ⟫ ≤ ‖v‖ * ‖∫ x in s, f x ∂μ‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (C * μ.real s) := mul_le_mul_of_nonneg_left (hbound s hs) (norm_nonneg _)
      _ = μ.real s * (C * ‖v‖) := by ring
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, ⟪denseSeq E n, f x⟫ ≤ C * ‖denseSeq E n‖ :=
    ae_all_iff.mpr (fun n => hv (denseSeq E n))
  filter_upwards [hall] with x hx
  have hevery (v : E) : ⟪v, f x⟫ ≤ C * ‖v‖ := by
    exact (denseRange_denseSeq E).induction_on v
      (isClosed_le (continuous_id.inner continuous_const) (continuous_const.mul continuous_norm)) hx
  have hself := hevery (f x)
  rw [real_inner_self_eq_norm_sq] at hself
  nlinarith [norm_nonneg (f x)]
end Erdos1017.KernelOperator
end
end
-- FiniteEnergyBound
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
theorem ae_sum_sq_le_of_setIntegral_sum_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s, MeasurableSet s →
      (∑ i, (∫ x in s, f i x ∂μ) ^ 2) ≤ C ^ 2 * (μ.real s) ^ 2) :
    ∀ᵐ x ∂μ, ∑ i, (f i x) ^ 2 ≤ C ^ 2 := by
  let e := EuclideanSpace.basisFun ι ℝ
  let F : Ω → EuclideanSpace ℝ ι := fun x => ∑ i, f i x • e i
  have hF : Integrable F μ := integrable_finsetSum _ (fun i _ => (hf i).smul_const (e i))
  have hnorm (a : ι → ℝ) : ‖∑ i, a i • e i‖ ^ 2 = ∑ i, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
    simp [pow_two]
  have hset (s : Set Ω) (hs : MeasurableSet s) : ‖∫ x in s, F x ∂μ‖ ≤ C * μ.real s := by
    have hi : (∫ x in s, F x ∂μ) = ∑ i, (∫ x in s, f i x ∂μ) • e i := by
      rw [show F = (fun x => ∑ i, f i x • e i) from rfl,
        integral_finsetSum _ (fun i _ => ((hf i).smul_const (e i)).integrableOn)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_smul_const _ _
    rw [hi]
    have hsq := hbound s hs
    rw [← hnorm] at hsq
    nlinarith [norm_nonneg (∑ i, (∫ x in s, f i x ∂μ) • e i),
      mul_nonneg hC (measureReal_nonneg (μ := μ) (s := s))]
  filter_upwards [ae_norm_le_of_setIntegral_norm_le hF C hC hset] with x hx
  rw [show F x = ∑ i, f i x • e i from rfl] at hx
  rw [← hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2
theorem ae_weighted_sum_sq_le_of_setIntegral_sum_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ s, MeasurableSet s →
      (∑ i, w i * (∫ x in s, f i x ∂μ) ^ 2) ≤ D * (μ.real s) ^ 2) :
    ∀ᵐ x ∂μ, ∑ i, w i * (f i x) ^ 2 ≤ D := by
  let g : ι → Ω → ℝ := fun i x => Real.sqrt (w i) * f i x
  have hconv (a : ι → ℝ) : (∑ i, (Real.sqrt (w i) * a i) ^ 2) =
      ∑ i, w i * (a i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hg (i : ι) : Integrable (g i) μ := (hf i).const_mul _
  have h := ae_sum_sq_le_of_setIntegral_sum_sq_le g hg (Real.sqrt D) (Real.sqrt_nonneg D) (by
    intro s hs
    simp only [g, integral_const_mul]
    rw [hconv, Real.sq_sqrt hD]
    exact hbound s hs)
  simpa only [g, hconv, Real.sq_sqrt hD] using h
end Erdos1017.KernelOperator
end
end
-- CountableHilbertFeature
section
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def l2Feature (f : ι → Ω → ℝ) (x : Ω) : lp (fun _ : ι => ℝ) 2 := by
  classical
  exact if h : Memℓp (fun i => f i x) 2 then ⟨fun i => f i x, h⟩ else 0
theorem memℓp_of_summable_sq (a : ι → ℝ) (ha : Summable (fun i => (a i) ^ 2)) :
    Memℓp a 2 := by
  apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
  simpa using ha
omit [MeasurableSpace Ω] in
theorem l2Feature_apply (f : ι → Ω → ℝ) (x : Ω)
    (hx : Summable (fun i => (f i x) ^ 2)) (i : ι) : l2Feature f x i = f i x := by
  classical
  simp [l2Feature, memℓp_of_summable_sq _ hx]
theorem l2Feature_aestronglyMeasurable [Countable ι]
    (f : ι → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hsum : ∀ᵐ x ∂μ, Summable (fun i => (f i x) ^ 2)) :
    AEStronglyMeasurable (l2Feature f) μ := by
  classical
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (f := fun s x => ∑ i ∈ s, lp.single 2 i (f i x))
  · intro s
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ι => ℝ) 2 i).continuous.comp_aestronglyMeasurable (hf i)
  · filter_upwards [hsum] with x hx
    have h := lp.hasSum_single (p := 2) (by norm_num) (l2Feature f x)
    simpa only [HasSum, SummationFilter.unconditional, l2Feature_apply f x hx] using h
omit [MeasurableSpace Ω] in
theorem l2Feature_norm_sq (f : ι → Ω → ℝ) (x : Ω)
    (hx : Summable (fun i => (f i x) ^ 2)) :
    ‖l2Feature f x‖ ^ 2 = ∑' i, (f i x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply, conj_trivial, l2Feature_apply f x hx, ← pow_two]
theorem exists_weighted_l2Feature [Countable ι]
    (f : ι → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (D : ℝ)
    (henergy : ∀ᵐ x ∂μ, Summable (fun i => w i * (f i x) ^ 2) ∧
      (∑' i, w i * (f i x) ^ 2) ≤ D) :
    ∃ F : Ω → lp (fun _ : ι => ℝ) 2, AEStronglyMeasurable F μ ∧
      (∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt (w i) * f i x) ∧
      ∀ᵐ x ∂μ, ‖F x‖ ^ 2 ≤ D := by
  let g : ι → Ω → ℝ := fun i x => Real.sqrt (w i) * f i x
  have heq (x : Ω) : (fun i => (g i x) ^ 2) = (fun i => w i * (f i x) ^ 2) := by
    funext i
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hsum : ∀ᵐ x ∂μ, Summable (fun i => (g i x) ^ 2) := by
    filter_upwards [henergy] with x hx
    rw [heq]
    exact hx.1
  refine ⟨l2Feature g, l2Feature_aestronglyMeasurable g (fun i => (hf i).const_mul _) hsum, ?_, ?_⟩
  · filter_upwards [hsum] with x hx
    exact fun i => l2Feature_apply g x hx i
  · filter_upwards [hsum, henergy] with x hx he
    rw [l2Feature_norm_sq g x hx, heq]
    exact he.2
end Erdos1017.KernelOperator
end
end
-- SignedHilbertFeature
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {ι : Type*}
def signChange (t : ι → ℝ) (f : lp (fun _ : ι => ℝ) 2) : lp (fun _ : ι => ℝ) 2 :=
  ⟨fun i => if t i < 0 then -f i else f i,
    (lp.memℓp f).mono' (fun i => by split_ifs <;> simp)⟩
theorem signChange_norm (t : ι → ℝ) (f : lp (fun _ : ι => ℝ) 2) :
    ‖signChange t f‖ = ‖f‖ := by
  apply le_antisymm
  · apply lp.norm_mono (by norm_num)
    intro i
    change ‖if t i < 0 then -f i else f i‖ ≤ ‖f i‖
    split_ifs <;> simp
  · apply lp.norm_mono (by norm_num)
    intro i
    change ‖f i‖ ≤ ‖if t i < 0 then -f i else f i‖
    split_ifs <;> simp
def spectralSign (t : ι → ℝ) :
    lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2 where
  toFun := signChange t
  map_add' f g := by
    apply lp.ext
    funext i
    change (if t i < 0 then -(f i + g i) else f i + g i) =
      (if t i < 0 then -f i else f i) + (if t i < 0 then -g i else g i)
    by_cases hi : t i < 0 <;> simp [hi, add_comm]
  map_smul' c f := by
    apply lp.ext
    funext i
    change (if t i < 0 then -(c * f i) else c * f i) =
      c * (if t i < 0 then -f i else f i)
    by_cases hi : t i < 0 <;> simp [hi]
  norm_map' := signChange_norm t
theorem spectralSign_self_adjoint (t : ι → ℝ) (f g : lp (fun _ : ι => ℝ) 2) :
    ⟪spectralSign t f, g⟫ = ⟪f, spectralSign t g⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  by_cases hi : t i < 0 <;> simp [spectralSign, signChange, hi, RCLike.inner_apply]
theorem signed_sqrt_mul (t a b : ℝ) :
    (if t < 0 then -(Real.sqrt |t| * a) else Real.sqrt |t| * a) *
      (Real.sqrt |t| * b) = t * a * b := by
  have hs := Real.sq_sqrt (abs_nonneg t)
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    calc
      -(Real.sqrt |t| * a) * (Real.sqrt |t| * b) = -(Real.sqrt |t|) ^ 2 * a * b := by ring
      _ = t * a * b := by rw [hs, abs_of_neg ht]; ring
  · rw [ite_eq_right ht]
    calc
      (Real.sqrt |t| * a) * (Real.sqrt |t| * b) = (Real.sqrt |t|) ^ 2 * a * b := by ring
      _ = t * a * b := by rw [hs, abs_of_nonneg (le_of_not_gt ht)]
theorem spectralSign_inner_eq_tsum (t a b : ι → ℝ)
    (F G : lp (fun _ : ι => ℝ) 2)
    (hF : ∀ i, F i = Real.sqrt |t i| * a i)
    (hG : ∀ i, G i = Real.sqrt |t i| * b i) :
    ⟪spectralSign t F, G⟫ = ∑' i, t i * a i * b i := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change inner ℝ (if t i < 0 then -F i else F i) (G i) = _
  rw [RCLike.inner_apply]
  simp only [conj_trivial, hF, hG]
  rw [mul_comm]
  exact signed_sqrt_mul _ _ _
end Erdos1017.KernelOperator
end
end
-- FeatureKernel
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem feature_smul_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Ω → E) (hF : AEStronglyMeasurable F μ) {R : ℝ}
    (hR : ∀ᵐ x ∂μ, ‖F x‖ ≤ R) (f : Lp ℝ 2 μ) :
    Integrable (fun x => f x • F x) μ := by
  have hfi := (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  apply (hfi.norm.const_mul R).mono' ((Lp.memLp f).aestronglyMeasurable.smul hF)
  filter_upwards [hR] with x hx
  change ‖f x • F x‖ ≤ R * ‖f x‖
  rw [norm_smul, mul_comm R]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
theorem feature_basis_integral [DecidableEq ι] (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (F : Ω → lp (fun _ : ι => ℝ) 2) (hF : AEStronglyMeasurable F μ) {R : ℝ}
    (hR : ∀ᵐ x ∂μ, ‖F x‖ ≤ R)
    (hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x) (j : ι) :
    (∫ x, b j x • F x ∂μ) = lp.single (E := fun _ : ι => ℝ) 2 j (Real.sqrt |t j|) := by
  classical
  have hi := feature_smul_integrable F hF hR (b j)
  apply lp.ext
  funext i
  change (lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i) (∫ x, b j x • F x ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  have heq : (∫ x, (lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i) (b j x • F x) ∂μ) =
      Real.sqrt |t i| * ⟪b i, b j⟫ := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hcoord] with x hx
    change b j x * F x i = _
    rw [hx i, RCLike.inner_apply]
    simp only [conj_trivial]
    ring
  rw [heq, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hij : i = j <;> simp [lp.single_apply, hij]
def featureKernel (t : ι → ℝ) (F : Ω → lp (fun _ : ι => ℝ) 2) (x y : Ω) : ℝ :=
  ⟪spectralSign t (F x), F y⟫
theorem featureKernel_measurable (t : ι → ℝ) (F : Ω → lp (fun _ : ι => ℝ) 2)
    (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun z : Ω × Ω => featureKernel t F z.1 z.2) (μ.prod μ) :=
  ((spectralSign t).continuous.comp_aestronglyMeasurable hF.comp_fst).inner hF.comp_snd
theorem featureKernel_bound (t : ι → ℝ) (F : Ω → lp (fun _ : ι => ℝ) 2)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖F x‖ ≤ R) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖featureKernel t F z.1 z.2‖ ≤ R ^ 2 := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hR,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hR] with z hx hy
  calc
    ‖featureKernel t F z.1 z.2‖ ≤ ‖spectralSign t (F z.1)‖ * ‖F z.2‖ := norm_inner_le_norm _ _
    _ = ‖F z.1‖ * ‖F z.2‖ := by rw [(spectralSign t).norm_map]
    _ ≤ R * R := mul_le_mul hx hy (norm_nonneg _) hR0
    _ = R ^ 2 := by ring
theorem apply_featureKernel_basis (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (F : Ω → lp (fun _ : ι => ℝ) 2) (hF : AEStronglyMeasurable F μ) {R : ℝ}
    (hR : ∀ᵐ x ∂μ, ‖F x‖ ≤ R)
    (hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x) (j : ι) :
    ∀ᵐ x ∂μ, applyKernel (μ := μ) (featureKernel t F) (b j) x = t j * b j x := by
  classical
  have hi := feature_smul_integrable F hF hR (b j)
  filter_upwards [hcoord] with x hx
  calc
    applyKernel (μ := μ) (featureKernel t F) (b j) x =
        ∫ y, ⟪spectralSign t (F x), b j y • F y⟫ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        simp only [featureKernel, inner_smul_right]; ring)
    _ = ⟪spectralSign t (F x), ∫ y, b j y • F y ∂μ⟫ := integral_inner hi _
    _ = ⟪spectralSign t (F x), lp.single 2 j (Real.sqrt |t j|)⟫ := by
      rw [feature_basis_integral b t F hF hR hcoord j]
    _ = t j * b j x := by
      rw [lp.inner_single_right, RCLike.inner_apply]
      change Real.sqrt |t j| * (if t j < 0 then -F x j else F x j) = _
      rw [hx j, mul_comm]
      simpa only [mul_one] using signed_sqrt_mul (t j) (b j x) 1
theorem featureKernel_represents [Countable ι]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (F : Ω → lp (fun _ : ι => ℝ) 2) (hF : AEStronglyMeasurable F μ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖F x‖ ≤ R)
    (hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ⟪spectralSign t (F z.1), F z.2⟫ := by
  let L := featureKernel t F
  have hL := featureKernel_measurable t F hF
  have hLB := featureKernel_bound t F hR0 hR
  have hLeigen (j : ι) : operator L (sq_nonneg R) hL hLB (b j) = t j • b j := by
    apply Lp.ext
    filter_upwards [onL2_coe L hL hLB (b j), apply_featureKernel_basis b t F hF hR hcoord j,
      Lp.coeFn_smul (t j) (b j)] with x hx heq hs
    change onL2 L hL hLB (b j) x = _
    rw [hx, heq, hs]
    rfl
  have hops : operator K hB0 hK hB = operator L (sq_nonneg R) hL hLB := by
    apply operator_eq_of_hilbertBasis b
    intro i
    rw [heigen i, hLeigen i]
  have hzero : operator (μ := μ) (fun x y => K x y - L x y)
      (add_nonneg hB0 (sq_nonneg R)) (hK.sub hL) (kernel_sub_bound hB hLB) = 0 := by
    rw [operator_sub K L hB0 (sq_nonneg R) hK hL hB hLB, hops, sub_self]
  have hz := kernel_ae_zero_of_operator_eq_zero b (fun x y => K x y - L x y)
    (add_nonneg hB0 (sq_nonneg R)) (hK.sub hL) (kernel_sub_bound hB hLB) hzero
  exact hz.mono (fun z hz => sub_eq_zero.mp hz)
end Erdos1017.KernelOperator
end
end
