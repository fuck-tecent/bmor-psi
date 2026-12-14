import Conjectures.Erdos.P1017.Part006
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Probability.Kernel.WithDensity

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CappedLimitValue
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem capValue_error_bound (n r : ℕ) (hnr : n + 2 ≤ r) (d : ℝ)
    (hd : d ∈ Set.Icc 0 (1 / 2)) :
    0 ≤ capValue Ω μ r d - FractionalGraph.densityLimit d ∧
      capValue Ω μ r d - FractionalGraph.densityLimit d ≤
        1 / (2 * ((n : ℝ) + 1)) := by
  have hr : 2 ≤ r := by omega
  have hlow := densityLimit_le_capValue (μ := μ) r d hd
  have hupp := capValue_le_densityLimit_add_error (μ := μ) r hr d hd
  refine ⟨sub_nonneg.mpr hlow, ?_⟩
  have hnrreal : (n : ℝ) + 2 ≤ r := by exact_mod_cast hnr
  have hnreal : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hchoose : (n : ℝ) + 1 ≤ (r.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    have hproduct : 0 ≤ ((r : ℝ) - 2) * ((r : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiv := div_le_div_of_nonneg_left hd.1 hden hchoose
  have hsmall := div_le_div_of_nonneg_right hd.2 hden.le
  have heq : (1 / 2 : ℝ) / ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) := by
    rw [div_div]
  linarith
theorem capValue_tendsto (d : ℝ) (hd : d ∈ Set.Icc 0 (1 / 2)) :
    Tendsto (fun n : ℕ => capValue Ω μ (n + 2) d) atTop
      (𝓝 (FractionalGraph.densityLimit d)) := by
  have herror : Tendsto (fun n : ℕ => capValue Ω μ (n + 2) d -
      FractionalGraph.densityLimit d) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => (capValue_error_bound (μ := μ) n (n + 2) le_rfl d hd).1)
      (fun n => (capValue_error_bound (μ := μ) n (n + 2) le_rfl d hd).2)
    simpa [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  simpa only [sub_add_cancel, zero_add] using herror.add_const (FractionalGraph.densityLimit d)
theorem exists_fullFeasible_at_density (d : ℝ) (hd : d ∈ Set.Icc 0 (1 / 2)) :
    ∃ W : Model Ω μ, FullFeasible W ∧ density W = d ∧
      objective W = FractionalGraph.densityLimit d := by
  choose W hW hdW hoW _ using fun n : ℕ =>
    exists_fixedMeasureMaximizer (μ := μ) (n + 2) d hd
  have hr : StrictMono (fun n : ℕ => n + 2) :=
    fun i j hij => Nat.add_lt_add_right hij 2
  obtain ⟨V, φ, hφ, hV, _, hdensity, hobjective⟩ :=
    exists_fullFeasible_growing_limit W (fun n => n + 2) hr.tendsto_atTop hW
  have hdV : density V = d := by
    have h : Tendsto (fun _ : ℕ => d) atTop (𝓝 (density V)) := by
      simpa only [hdW] using hdensity
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hvalues : Tendsto (fun n : ℕ => objective (W n)) atTop
      (𝓝 (FractionalGraph.densityLimit d)) := by
    simpa only [hoW] using capValue_tendsto (μ := μ) d hd
  exact ⟨V, hV, hdV, tendsto_nhds_unique hobjective (hvalues.comp hφ.tendsto_atTop)⟩
theorem exists_full_maximizer (d : ℝ) (hd : d ∈ Set.Icc 0 (1 / 2)) :
    ∃ W : Model Ω μ, FullFeasible W ∧ density W = d ∧
      objective W = FractionalGraph.densityLimit d ∧
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
        FullFeasible V → density V = d → objective V ≤ objective W := by
  obtain ⟨W, hW, hdW, hoW⟩ := exists_fullFeasible_at_density (μ := μ) d hd
  refine ⟨W, hW, hdW, hoW, ?_⟩
  intro ν _ V hV hdV
  simpa only [hdV, hoW] using fullFeasible_objective_le_densityLimit V hV
end Erdos1017.CappedModel
end
end
-- CappedKernelOperator
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def adjacencyKernel (W : Model Ω μ) (x y : Ω) : ℝ := W.moment CappedColor.adjacency (x, y)
def chargeKernel (W : Model Ω μ) (x y : Ω) : ℝ := W.moment CappedColor.charge (x, y)
theorem adjacencyKernel_measurable (W : Model Ω μ) :
    AEStronglyMeasurable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) :=
  (W.stronglyMeasurable_moment CappedColor.continuous_adjacency.measurable.stronglyMeasurable).aestronglyMeasurable
theorem chargeKernel_measurable (W : Model Ω μ) :
    AEStronglyMeasurable (fun p : Ω × Ω => chargeKernel W p.1 p.2) (μ.prod μ) :=
  (W.stronglyMeasurable_moment CappedColor.continuous_charge.measurable.stronglyMeasurable).aestronglyMeasurable
theorem adjacencyKernel_bound (W : Model Ω μ) :
    ∀ᵐ p ∂μ.prod μ, ‖adjacencyKernel W p.1 p.2‖ ≤ 1 := by
  filter_upwards with p
  change ‖W.moment CappedColor.adjacency p‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W p).1]
  exact (adjacency_moment_mem W p).2
theorem chargeKernel_bound (W : Model Ω μ) :
    ∀ᵐ p ∂μ.prod μ, ‖chargeKernel W p.1 p.2‖ ≤ 3 := by
  filter_upwards with p
  have h := norm_integral_le_of_norm_le_const (μ := W.kernel p) (C := 3)
    (Filter.Eventually.of_forall (fun c : CappedColor => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩))
  simpa only [chargeKernel, DecoratedKernel.moment, probReal_univ, mul_one] using h
theorem adjacencyKernel_symm (W : Model Ω μ) :
    ∀ᵐ p ∂μ.prod μ, adjacencyKernel W p.1 p.2 = adjacencyKernel W p.2 p.1 := by
  filter_upwards [W.moment_symm CappedColor.adjacency] with p hp
  exact hp.symm
theorem chargeKernel_symm (W : Model Ω μ) :
    ∀ᵐ p ∂μ.prod μ, chargeKernel W p.1 p.2 = chargeKernel W p.2 p.1 := by
  filter_upwards [W.moment_symm CappedColor.charge] with p hp
  exact hp.symm
variable [IsProbabilityMeasure μ]
def adjacencyOperator (W : Model Ω μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  KernelOperator.operator (adjacencyKernel W) (by norm_num : (0 : ℝ) ≤ 1)
    (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
def chargeOperator (W : Model Ω μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  KernelOperator.operator (chargeKernel W) (by norm_num : (0 : ℝ) ≤ 3)
    (chargeKernel_measurable W) (chargeKernel_bound W)
theorem adjacencyOperator_symmetric (W : Model Ω μ) :
    (adjacencyOperator W).toLinearMap.IsSymmetric :=
  KernelOperator.operator_symmetric _ _ _ _ (adjacencyKernel_symm W)
theorem chargeOperator_symmetric (W : Model Ω μ) : (chargeOperator W).toLinearMap.IsSymmetric :=
  KernelOperator.operator_symmetric _ _ _ _ (chargeKernel_symm W)
theorem weighted_adjacency_eq (W : Model Ω μ) (f : Lp ℝ 2 μ) :
    Variation.weightedPairIntegral (adjacencyKernel W) f = ⟪adjacencyOperator W f, f⟫ :=
  Variation.weightedPairIntegral_eq _ _ _ _ f
theorem weighted_charge_eq (W : Model Ω μ) (f : Lp ℝ 2 μ) :
    Variation.weightedPairIntegral (chargeKernel W) f = ⟪chargeOperator W f, f⟫ :=
  Variation.weightedPairIntegral_eq _ _ _ _ f
theorem exists_regular_multiplier [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0) :
    ∃ m ν : ℝ,
      Variation.weightFirstVariation (chargeOperator W) = m • Variation.weightFirstVariation (adjacencyOperator W) ∧
      (chargeOperator W - m • adjacencyOperator W) (Lp.const 2 μ (1 : ℝ)) = ν • Lp.const 2 μ (1 : ℝ) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (chargeOperator W - m • adjacencyOperator W)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (chargeOperator W - m • adjacencyOperator W)) ≤ 2 := by
  apply Variation.exists_stationary_shift_of_weight_local_max
    (adjacencyOperator W) (chargeOperator W)
    (KernelOperator.operator_isCompact _ _ _ _) (KernelOperator.operator_isCompact _ _ _ _)
    (adjacencyOperator_symmetric W) (chargeOperator_symmetric W)
    (KernelOperator.operator_range_bounded _ _ _ _) (KernelOperator.operator_range_bounded _ _ _ _)
    hregular 1 (by norm_num) le_rfl
  intro f hf hd
  have hd' : Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) =
      Variation.weightedPairIntegral (adjacencyKernel W) (Lp.const 2 μ (1 : ℝ)) := by
    simpa only [weighted_adjacency_eq, Variation.vertexWeight] using hd
  have hc := weight_local_max W hW f hf hd'
  change Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight f) ≤
    Variation.weightedPairIntegral (chargeKernel W) (Lp.const 2 μ (1 : ℝ)) at hc
  simpa only [weighted_charge_eq, Variation.vertexWeight] using hc
end Erdos1017.CappedModel
end
end
-- WeightRegularity
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem weightFirstVariation_eq_zero_iff
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hrow : T (Lp.const 2 μ (1 : ℝ)) ∈ KernelOperator.boundedL2Submodule μ) :
    weightFirstVariation T = 0 ↔
      ∃ c : ℝ, T (Lp.const 2 μ (1 : ℝ)) = c • Lp.const 2 μ (1 : ℝ) := by
  constructor
  · intro hz
    refine ⟨∫ x, T (Lp.const 2 μ (1 : ℝ)) x ∂μ, ?_⟩
    apply bounded_row_constant_of_annihilates_directions _ hrow
    intro f
    have h := LinearMap.congr_fun hz f
    change 2 * ⟪T (Lp.const 2 μ (1 : ℝ)), directionToL2 f⟫ = 0 at h
    linarith
  · rintro ⟨c, hc⟩
    apply LinearMap.ext
    intro f
    change 2 * ⟪T (Lp.const 2 μ (1 : ℝ)), directionToL2 f⟫ = 0
    rw [hc, real_inner_smul_left, KernelOperator.inner_constant_one, direction_integral_zero]
    ring
theorem kernel_weightFirstVariation_eq_zero_iff
    (A : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hA : AEStronglyMeasurable (fun z : Ω × Ω => A z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖A z.1 z.2‖ ≤ B) :
    weightFirstVariation (KernelOperator.operator A hB0 hA hB) = 0 ↔
      ∃ c : ℝ, ∀ᵐ x ∂μ, (∫ y, A x y ∂μ) = c := by
  rw [weightFirstVariation_eq_zero_iff _
    (KernelOperator.operator_range_bounded A hB0 hA hB (Lp.const 2 μ (1 : ℝ)))]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, KernelOperator.stationary_of_constant_one_eigenvector A hB0 hA hB c hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, KernelOperator.constant_one_eigenvector_of_stationary A hB0 hA hB c hc⟩
end Erdos1017.Variation
end
end
-- SingularWeightStationarity
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.Variation
theorem linear_eq_zero_of_eventual_quadratic_bound (l q r : ℝ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), l * t + q * t ^ 2 ≤ r * t ^ 2) : l = 0 := by
  have hmax : IsLocalMax (fun t : ℝ => l * t + (q - r) * t ^ 2) 0 := by
    filter_upwards [h] with t ht
    simp only [mul_zero, zero_pow (by omega : 2 ≠ 0), add_zero]
    nlinarith
  apply hmax.hasDerivAt_eq_zero
  convert (HasDerivAt.const_mul l (hasDerivAt_id (0 : ℝ))).add
    (HasDerivAt.const_mul (q - r) ((hasDerivAt_id (0 : ℝ)).pow 2)) using 1 <;> first | rfl | simp
theorem linear_eq_zero_of_local_quadratic_domination
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →ₗ[ℝ] ℝ) (A B : LinearMap.BilinForm ℝ E)
    (L ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ x : E, ‖x‖ < ε → C x + B x x ≤ L * |A x x|) : C = 0 := by
  apply LinearMap.ext
  intro v
  change C v = 0
  apply linear_eq_zero_of_eventual_quadratic_bound (C v) (B v v) (L * |A v v|)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • v‖ < ε := by
    have hc : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall] with t ht
  have h := hbound (t • v) ht
  have hA : A (t • v) (t • v) = t ^ 2 * A v v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hB : B (t • v) (t • v) = t ^ 2 * B v v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hA, hB, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg t)] at h
  nlinarith
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem stationary_of_singular_weight_comparison
    (A Y : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA : A.toLinearMap.IsSymmetric) (hY : Y.toLinearMap.IsSymmetric)
    (hYrow : Y (Lp.const 2 μ (1 : ℝ)) ∈ KernelOperator.boundedL2Submodule μ)
    (hsingular : weightFirstVariation A = 0)
    (L ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ f : WeightDirections μ, ‖f‖ < ε →
      ⟪Y (vertexWeight f), vertexWeight f⟫ - ⟪Y (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ ≤
        L * |⟪A (vertexWeight f), vertexWeight f⟫ -
          ⟪A (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫|) :
    ∃ c : ℝ, Y (Lp.const 2 μ (1 : ℝ)) = c • Lp.const 2 μ (1 : ℝ) := by
  apply (weightFirstVariation_eq_zero_iff Y hYrow).mp
  apply linear_eq_zero_of_local_quadratic_domination
    (weightFirstVariation Y) (weightSecondVariation A) (weightSecondVariation Y) L ε hε
  intro f hf
  have h := hbound f hf
  change _ - _ ≤ L * |_ - _| at h
  rw [show vertexWeight f = Lp.const 2 μ (1 : ℝ) + directionToL2 f from rfl,
    weighted_quadratic_expansion Y hY f, weighted_quadratic_expansion A hA f,
    hsingular, LinearMap.zero_apply] at h
  have ha (a b : ℝ) : a + 0 + b - a = b := by ring
  rw [ha] at h
  linarith
theorem stationary_kernel_of_constant_degree_comparison
    (A Y : Ω → Ω → ℝ) {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hA : AEStronglyMeasurable (fun z : Ω × Ω => A z.1 z.2) (μ.prod μ))
    (hY : AEStronglyMeasurable (fun z : Ω × Ω => Y z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖A z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖Y z.1 z.2‖ ≤ C)
    (hAsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, A z.1 z.2 = A z.2 z.1)
    (hYsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, Y z.1 z.2 = Y z.2 z.1)
    (hsingular : ∃ c : ℝ, ∀ᵐ x ∂μ, (∫ y, A x y ∂μ) = c)
    (L ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ f : WeightDirections μ, ‖f‖ < ε →
      weightedPairIntegral Y (vertexWeight f) - weightedPairIntegral Y (Lp.const 2 μ (1 : ℝ)) ≤
        L * |weightedPairIntegral A (vertexWeight f) -
          weightedPairIntegral A (Lp.const 2 μ (1 : ℝ))|) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, (∫ y, Y x y ∂μ) = c := by
  have hs := (kernel_weightFirstVariation_eq_zero_iff A hB0 hA hB).mpr hsingular
  obtain ⟨c, hc⟩ := stationary_of_singular_weight_comparison
    (KernelOperator.operator A hB0 hA hB) (KernelOperator.operator Y hC0 hY hC)
    (KernelOperator.operator_symmetric A hB0 hA hB hAsym)
    (KernelOperator.operator_symmetric Y hC0 hY hC hYsym)
    (KernelOperator.operator_range_bounded Y hC0 hY hC (Lp.const 2 μ (1 : ℝ)))
    hs L ε hε (by
      simpa only [weightedPairIntegral_eq A hB0 hA hB, weightedPairIntegral_eq Y hC0 hY hC]
        using hbound)
  exact ⟨c, KernelOperator.stationary_of_constant_one_eigenvector Y hC0 hY hC c hc⟩
end Erdos1017.Variation
end
end
-- QuadraticJointRange
section
noncomputable section
namespace Erdos1017.Variation
theorem exists_quadratic_rotation (d e : ℝ) :
    ∃ t : ℝ, d * (1 - t ^ 2) + e * t = 0 := by
  by_cases hd : d = 0
  · exact ⟨0, by simp [hd]⟩
  let r := Real.sqrt (e ^ 2 + 4 * d ^ 2)
  have hr : r ^ 2 = e ^ 2 + 4 * d ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨(e + r) / (2 * d), ?_⟩
  field_simp
  nlinarith
private theorem positive_parallel_component_fst
    (a b s : ℝ × ℝ) (k : ℝ) (hk : 0 < k) (hs : s.1 ≠ 0)
    (hadd : a + b = k • s) (hdet : a.1 * s.2 = a.2 * s.1) :
    ∃ r : ℝ, 0 < r ∧ (a = r • s ∨ b = r • s) := by
  let r := a.1 / s.1
  have ha : a = r • s := by
    apply Prod.ext
    · change a.1 = a.1 / s.1 * s.1
      rw [div_mul_cancel₀ _ hs]
    · change a.2 = a.1 / s.1 * s.2
      field_simp
      nlinarith [hdet]
  have hb : b = (k - r) • s := by
    rw [ha] at hadd
    apply Prod.ext
    · have h := congrArg Prod.fst hadd
      change r * s.1 + b.1 = k * s.1 at h
      change b.1 = (k - r) * s.1
      linarith
    · have h := congrArg Prod.snd hadd
      change r * s.2 + b.2 = k * s.2 at h
      change b.2 = (k - r) * s.2
      linarith
  by_cases hr : 0 < r
  · exact ⟨r, hr, Or.inl ha⟩
  · exact ⟨k - r, by linarith, Or.inr hb⟩
theorem positive_parallel_component
    (a b s : ℝ × ℝ) (k : ℝ) (hk : 0 < k) (hs : s ≠ 0)
    (hadd : a + b = k • s) (hdet : a.1 * s.2 = a.2 * s.1) :
    ∃ r : ℝ, 0 < r ∧ (a = r • s ∨ b = r • s) := by
  by_cases hfirst : s.1 ≠ 0
  · exact positive_parallel_component_fst a b s k hk hfirst hadd hdet
  have hzero : s.1 = 0 := not_ne_iff.mp hfirst
  have hsecond : s.2 ≠ 0 := by
    intro h
    apply hs
    exact Prod.ext hzero h
  have hadd' : a.swap + b.swap = k • s.swap := by
    exact congrArg Prod.swap hadd
  have hdet' : a.swap.1 * s.swap.2 = a.swap.2 * s.swap.1 := hdet.symm
  obtain ⟨r, hr, ha | hb⟩ := positive_parallel_component_fst
    a.swap b.swap s.swap k hk hsecond hadd' hdet'
  · exact ⟨r, hr, Or.inl (congrArg Prod.swap ha)⟩
  · exact ⟨r, hr, Or.inr (congrArg Prod.swap hb)⟩
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def jointQuadratic (A B : LinearMap.BilinForm ℝ E) (x : E) : ℝ × ℝ :=
  (A x x, B x x)
theorem jointQuadratic_smul (A B : LinearMap.BilinForm ℝ E) (c : ℝ) (x : E) :
    jointQuadratic A B (c • x) = c ^ 2 • jointQuadratic A B x := by
  apply Prod.ext <;> simp only [jointQuadratic, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;> ring
theorem jointQuadratic_add_mem_range (A B : LinearMap.BilinForm ℝ E) (u v : E) :
    jointQuadratic A B u + jointQuadratic A B v ∈ Set.range (jointQuadratic A B) := by
  let s := jointQuadratic A B u + jointQuadratic A B v
  by_cases hs : s = 0
  · refine ⟨0, ?_⟩
    change jointQuadratic A B 0 = s
    rw [hs]
    simp [jointQuadratic]
  let d := A u u * B v v - B u u * A v v
  let e := (A u v + A v u) * (B u u + B v v) - (B u v + B v u) * (A u u + A v v)
  obtain ⟨t, ht⟩ := exists_quadratic_rotation d e
  let w := u + t • v
  let z := t • u - v
  have hadd : jointQuadratic A B w + jointQuadratic A B z = (1 + t ^ 2) • s := by
    apply Prod.ext <;>
      simp only [jointQuadratic, w, z, s, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, map_add, map_sub, map_smul,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] <;> ring
  have hdet : (jointQuadratic A B w).1 * s.2 = (jointQuadratic A B w).2 * s.1 := by
    have heq : (jointQuadratic A B w).1 * s.2 - (jointQuadratic A B w).2 * s.1 =
        d * (1 - t ^ 2) + e * t := by
      simp only [jointQuadratic, w, s, d, e, Prod.fst_add, Prod.snd_add,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    exact sub_eq_zero.mp (heq.trans ht)
  obtain ⟨r, hr, hw | hz⟩ := positive_parallel_component
    (jointQuadratic A B w) (jointQuadratic A B z) s (1 + t ^ 2) (by positivity) hs hadd hdet
  · refine ⟨Real.sqrt r⁻¹ • w, ?_⟩
    rw [jointQuadratic_smul, Real.sq_sqrt (inv_nonneg.mpr hr.le), hw, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  · refine ⟨Real.sqrt r⁻¹ • z, ?_⟩
    rw [jointQuadratic_smul, Real.sq_sqrt (inv_nonneg.mpr hr.le), hz, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
theorem jointQuadratic_nonneg_smul_mem_range (A B : LinearMap.BilinForm ℝ E)
    (c : ℝ) (hc : 0 ≤ c) {x : ℝ × ℝ} (hx : x ∈ Set.range (jointQuadratic A B)) :
    c • x ∈ Set.range (jointQuadratic A B) := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨Real.sqrt c • u, ?_⟩
  rw [jointQuadratic_smul, Real.sq_sqrt hc]
theorem jointQuadratic_range_convex (A B : LinearMap.BilinForm ℝ E) :
    Convex ℝ (Set.range (jointQuadratic A B)) := by
  intro x hx y hy a b ha hb _
  obtain ⟨u, hu⟩ := jointQuadratic_nonneg_smul_mem_range A B a ha hx
  obtain ⟨v, hv⟩ := jointQuadratic_nonneg_smul_mem_range A B b hb hy
  rw [← hu, ← hv]
  exact jointQuadratic_add_mem_range A B u v
end Erdos1017.Variation
end
end
-- QuadraticSeparation
section
noncomputable section
namespace Erdos1017.Variation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem quadratic_multiplier_slopes_le (A B : LinearMap.BilinForm ℝ E)
    (L : ℝ) (hbound : ∀ x, B x x ≤ L * |A x x|)
    (u v : E) (hu : A u u < 0) (hv : 0 < A v v) :
    B u u / (-A u u) ≤ (-B v v) / A v v := by
  have hqu : jointQuadratic A B u ∈ Set.range (jointQuadratic A B) := ⟨u, rfl⟩
  have hqv : jointQuadratic A B v ∈ Set.range (jointQuadratic A B) := ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := jointQuadratic_nonneg_smul_mem_range A B (A v v) hv.le hqu
  obtain ⟨z, hz⟩ := jointQuadratic_nonneg_smul_mem_range A B (-A u u) (by linarith) hqv
  obtain ⟨x, hx⟩ := jointQuadratic_add_mem_range A B w z
  rw [hw, hz] at hx
  have hAx := congrArg Prod.fst hx
  have hBx := congrArg Prod.snd hx
  change A x x = A v v * A u u + (-A u u) * A v v at hAx
  change B x x = A v v * B u u + (-A u u) * B v v at hBx
  have hzero : A x x = 0 := by nlinarith [hAx]
  have h := hbound x
  rw [hzero, abs_zero, mul_zero] at h
  apply (div_le_div_iff₀ (by linarith : 0 < -A u u) hv).mpr
  nlinarith [hBx]
theorem exists_bounded_quadratic_multiplier (A B : LinearMap.BilinForm ℝ E)
    (L : ℝ) (hL : 0 ≤ L) (hbound : ∀ x, B x x ≤ L * |A x x|) :
    ∃ m : ℝ, -L ≤ m ∧ m ≤ L ∧ ∀ x, B x x + m * A x x ≤ 0 := by
  let S : Set ℝ := {-L} ∪ {r | ∃ x : E, A x x < 0 ∧ r = B x x / (-A x x)}
  have hbase : -L ∈ S := Or.inl rfl
  have hne : S.Nonempty := ⟨-L, hbase⟩
  have hupper : ∀ r ∈ S, r ≤ L := by
    intro r hr
    rcases hr with hr | ⟨x, hx, rfl⟩
    · have he : r = -L := hr
      rw [he]
      linarith
    · apply (div_le_iff₀ (by linarith : 0 < -A x x)).mpr
      simpa only [abs_of_neg hx] using hbound x
  have hbdd : BddAbove S := ⟨L, hupper⟩
  refine ⟨sSup S, le_csSup hbdd hbase, csSup_le hne hupper, ?_⟩
  intro x
  rcases lt_trichotomy (A x x) 0 with hx | hx | hx
  · have hmem : B x x / (-A x x) ∈ S := Or.inr ⟨x, hx, rfl⟩
    have h := (div_le_iff₀ (by linarith : 0 < -A x x)).mp (le_csSup hbdd hmem)
    nlinarith
  · have h := hbound x
    simpa [hx] using h
  · have hsup : sSup S ≤ (-B x x) / A x x := by
      apply csSup_le hne
      intro r hr
      rcases hr with hr | ⟨u, hu, rfl⟩
      · have he : r = -L := hr
        rw [he]
        apply (le_div_iff₀ hx).mpr
        have h := hbound x
        rw [abs_of_pos hx] at h
        nlinarith
      · exact quadratic_multiplier_slopes_le A B L hbound u x hu hx
    have h := (le_div_iff₀ hx).mp hsup
    linarith
end Erdos1017.Variation
end
end
-- KernelScalarPerturbation
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem kernel_add_smul_bound {A Y : Ω → Ω → ℝ} {B C : ℝ}
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖A z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖Y z.1 z.2‖ ≤ C) (m : ℝ) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖Y z.1 z.2 + m * A z.1 z.2‖ ≤ C + ‖m‖ * B := by
  filter_upwards [hB, hC] with z hb hc
  exact (norm_add_le _ _).trans (add_le_add hc
    (by simpa only [norm_mul] using mul_le_mul_of_nonneg_left hb (norm_nonneg m)))
theorem operator_add_smul_kernel (A Y : Ω → Ω → ℝ) {B C : ℝ}
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hA : AEStronglyMeasurable (fun z : Ω × Ω => A z.1 z.2) (μ.prod μ))
    (hY : AEStronglyMeasurable (fun z : Ω × Ω => Y z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖A z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖Y z.1 z.2‖ ≤ C) (m : ℝ) :
    operator (fun x y => Y x y + m * A x y)
      (add_nonneg hC0 (mul_nonneg (norm_nonneg m) hB0))
      (hY.add (hA.const_mul m)) (kernel_add_smul_bound hB hC m) =
      operator Y hC0 hY hC + m • operator A hB0 hA hB := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [add_apply, smul_apply, inner_add_left, real_inner_smul_left,
    operator_inner, operator_inner, operator_inner]
  simp_rw [add_mul]
  rw [integral_add (integrable_bilinear hY hC f g)
    (integrable_bilinear (K := fun x y => m * A x y)
      (hA.const_mul m) (kernel_smul_bound hB m) f g)]
  congr 1
  simp_rw [mul_assoc]
  exact integral_const_mul m _
end Erdos1017.KernelOperator
end
end
-- FullModelVariation
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem fullFeasible_reweight (W : Model Ω μ) (hW : FullFeasible W)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    FullFeasible (reweight W f hf) :=
  fun r => feasible_reweight W (hW r) f hf
theorem full_weight_local_max (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1)
    (hd : Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) =
      Variation.weightedPairIntegral (adjacencyKernel W) (Lp.const 2 μ (1 : ℝ))) :
    Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight f) ≤
      Variation.weightedPairIntegral (chargeKernel W) (Lp.const 2 μ (1 : ℝ)) := by
  have : IsProbabilityMeasure (weightedMeasure (μ := μ) (Variation.vertexWeight f)) :=
    weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  have hfull := fullFeasible_reweight W hW f hf
  have hbound := fullFeasible_objective_le_densityLimit (reweight W f hf) hfull
  have hd' : density (reweight W f hf) = density W := by
    rw [density_reweight W f hf]
    change Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) / 2 =
      density W
    rw [hd, weightedPairIntegral_one]
    rfl
  have hc : objective W = Variation.weightedPairIntegral (chargeKernel W)
      (Lp.const 2 μ (1 : ℝ)) / 2 := by
    rw [weightedPairIntegral_one]
    rfl
  rw [hd', ← hopt, objective_reweight W f hf] at hbound
  change Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight f) / 2 ≤
    objective W at hbound
  rw [hc] at hbound
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp hbound
theorem full_weight_lipschitz_max (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight f) -
      Variation.weightedPairIntegral (chargeKernel W) (Lp.const 2 μ (1 : ℝ)) ≤
      3 * |Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) -
        Variation.weightedPairIntegral (adjacencyKernel W) (Lp.const 2 μ (1 : ℝ))| := by
  have : IsProbabilityMeasure (weightedMeasure (μ := μ) (Variation.vertexWeight f)) :=
    weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  have hfull := fullFeasible_reweight W hW f hf
  have hbound := fullFeasible_objective_le_densityLimit (reweight W f hf) hfull
  have hlip := FractionalGraph.densityLimit_le_add
    (density (reweight W f hf)) (density W)
  have hd : density W = Variation.weightedPairIntegral (adjacencyKernel W)
      (Lp.const 2 μ (1 : ℝ)) / 2 := by
    rw [weightedPairIntegral_one]
    rfl
  have hc : objective W = Variation.weightedPairIntegral (chargeKernel W)
      (Lp.const 2 μ (1 : ℝ)) / 2 := by
    rw [weightedPairIntegral_one]
    rfl
  rw [density_reweight W f hf] at hbound hlip
  rw [objective_reweight W f hf] at hbound
  change Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight f) / 2 ≤
    FractionalGraph.densityLimit
      (Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) / 2) at hbound
  change FractionalGraph.densityLimit
      (Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) / 2) ≤
    FractionalGraph.densityLimit (density W) +
      3 * |Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) / 2 -
        density W| at hlip
  rw [← hopt, hd, hc, ← sub_div, abs_div] at hlip
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlip
  linarith
theorem exists_full_regular_multiplier [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0) :
    ∃ m ν : ℝ,
      Variation.weightFirstVariation (chargeOperator W) =
        m • Variation.weightFirstVariation (adjacencyOperator W) ∧
      (chargeOperator W - m • adjacencyOperator W) (Lp.const 2 μ (1 : ℝ)) =
        ν • Lp.const 2 μ (1 : ℝ) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace
        (chargeOperator W - m • adjacencyOperator W)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace
        (chargeOperator W - m • adjacencyOperator W)) ≤ 2 := by
  apply Variation.exists_stationary_shift_of_weight_local_max
    (adjacencyOperator W) (chargeOperator W)
    (KernelOperator.operator_isCompact _ _ _ _) (KernelOperator.operator_isCompact _ _ _ _)
    (adjacencyOperator_symmetric W) (chargeOperator_symmetric W)
    (KernelOperator.operator_range_bounded _ _ _ _) (KernelOperator.operator_range_bounded _ _ _ _)
    hregular 1 (by norm_num) le_rfl
  intro f hf hd
  have hd' : Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) =
      Variation.weightedPairIntegral (adjacencyKernel W) (Lp.const 2 μ (1 : ℝ)) := by
    simpa only [weighted_adjacency_eq, Variation.vertexWeight] using hd
  have hc := full_weight_local_max W hW hopt f hf hd'
  simpa only [weighted_charge_eq, Variation.vertexWeight] using hc
theorem full_singular_charge_firstVariation_zero
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hsingular : ∃ c : ℝ, ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = c) :
    Variation.weightFirstVariation (chargeOperator W) = 0 := by
  apply (Variation.kernel_weightFirstVariation_eq_zero_iff
    (chargeKernel W) (by norm_num) (chargeKernel_measurable W) (chargeKernel_bound W)).mpr
  apply Variation.stationary_kernel_of_constant_degree_comparison
    (adjacencyKernel W) (chargeKernel W) (by norm_num) (by norm_num)
    (adjacencyKernel_measurable W) (chargeKernel_measurable W)
    (adjacencyKernel_bound W) (chargeKernel_bound W)
    (adjacencyKernel_symm W) (chargeKernel_symm W)
    hsingular 3 1 (by norm_num)
  intro f hf
  exact full_weight_lipschitz_max W hW hopt f hf
end Erdos1017.CappedModel
end
end
-- DecoratedAbsoluteContinuity
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.DecoratedKernel
variable {C : Type*} [MeasurableSpace C]
theorem pi_fin_absolutelyContinuous (n : ℕ) :
    ∀ (ρ σ : Fin n → Measure C) [∀ i, IsProbabilityMeasure (ρ i)]
      [∀ i, IsProbabilityMeasure (σ i)],
      (∀ i, ρ i ≪ σ i) → Measure.pi ρ ≪ Measure.pi σ := by
  induction n with
  | zero =>
    intro ρ σ _ _ _
    rw [Measure.pi_of_empty _ (fun i : Fin 0 => Fin.elim0 i),
      Measure.pi_of_empty _ (fun i : Fin 0 => Fin.elim0 i)]
  | succ n ih =>
    intro ρ σ _ _ hac
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => C) 0).symm
    have hprod := (hac 0).prod (ih (fun i => ρ i.succ) (fun i => σ i.succ) (fun i => hac i.succ))
    have h := hprod.map e.measurable
    have hρ := (measurePreserving_piFinSuccAbove ρ 0).symm
    have hσ := (measurePreserving_piFinSuccAbove σ 0).symm
    rw [← hρ.map_eq, ← hσ.map_eq]
    exact h
theorem pi_absolutelyContinuous_of_coordinates {ι : Type*} [Fintype ι]
    (ρ σ : ι → Measure C) [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsProbabilityMeasure (σ i)]
    (hac : ∀ i, ρ i ≪ σ i) : Measure.pi ρ ≪ Measure.pi σ := by
  let e := (Fintype.equivFin ι).symm
  have h := (pi_fin_absolutelyContinuous (Fintype.card ι)
    (fun i => ρ (e i)) (fun i => σ (e i)) (fun i => hac (e i))).map
      (MeasurableEquiv.piCongrLeft (fun _ : ι => C) e).measurable
  rw [(measurePreserving_piCongrLeft ρ e).map_eq,
    (measurePreserving_piCongrLeft σ e).map_eq] at h
  exact h
end Erdos1017.DecoratedKernel
end
end
-- CappedSupportInsertion
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open scoped Classical in
def presentFactor (a : ℝ) (t : unitInterval) : ℝ :=
  if 0 < a then (a + (t : ℝ) * (1 - a)) / a else 1
open scoped Classical in
def absentFactor (a : ℝ) (t : unitInterval) : ℝ :=
  if 0 < a then 1 - (t : ℝ) else 1
def supportWeight (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) (c : CappedColor) : ℝ :=
  presentFactor (W.moment CappedColor.adjacency p) t * CappedColor.adjacency c +
    absentFactor (W.moment CappedColor.adjacency p) t * (1 - CappedColor.adjacency c)
theorem measurable_supportWeight (W : Model Ω μ) (t : unitInterval) :
    Measurable (Function.uncurry (supportWeight W t)) := by
  have hA := (W.stronglyMeasurable_moment
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
  have hprod : Measurable (fun z : (Ω × Ω) × CappedColor =>
      W.moment CappedColor.adjacency z.1) := hA.comp measurable_fst
  unfold supportWeight presentFactor absentFactor Function.uncurry
  exact (((hprod.add (measurable_const.mul (measurable_const.sub hprod))).div hprod).ite
    (measurableSet_lt measurable_const hprod) measurable_const).mul
      (CappedColor.continuous_adjacency.measurable.comp measurable_snd) |>.add
    ((measurable_const.ite (measurableSet_lt measurable_const hprod) measurable_const).mul
      (measurable_const.sub (CappedColor.continuous_adjacency.measurable.comp measurable_snd)))
theorem presentFactor_nonneg (a : ℝ) (ha : a ∈ Icc 0 1) (t : unitInterval) :
    0 ≤ presentFactor a t := by
  unfold presentFactor
  split_ifs with h
  · exact div_nonneg (add_nonneg ha.1 (mul_nonneg t.property.1 (sub_nonneg.mpr ha.2))) h.le
  · norm_num
theorem absentFactor_nonneg (a : ℝ) (t : unitInterval) : 0 ≤ absentFactor a t := by
  unfold absentFactor
  split_ifs
  · exact sub_nonneg.mpr t.property.2
  · norm_num
theorem supportWeight_nonneg (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) (c : CappedColor) :
    0 ≤ supportWeight W t p c := by
  exact add_nonneg
    (mul_nonneg (presentFactor_nonneg _ (adjacency_moment_mem W p) t) (CappedColor.adjacency_mem c).1)
    (mul_nonneg (absentFactor_nonneg _ t) (sub_nonneg.mpr (CappedColor.adjacency_mem c).2))
theorem integrable_color_adjacency (W : Model Ω μ) (p : Ω × Ω) :
    Integrable CappedColor.adjacency (W.kernel p) :=
  Integrable.of_bound CappedColor.continuous_adjacency.measurable.stronglyMeasurable.aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2))
theorem integrable_supportWeight (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    Integrable (supportWeight W t p) (W.kernel p) := by
  exact ((integrable_color_adjacency W p).const_mul _).add
    (((integrable_const 1).sub (integrable_color_adjacency W p)).const_mul _)
theorem integral_supportWeight (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (∫ c, supportWeight W t p c ∂W.kernel p) = 1 := by
  unfold supportWeight
  have ha := integrable_color_adjacency W p
  rw [integral_add
    (f := fun c => presentFactor (W.moment CappedColor.adjacency p) t * CappedColor.adjacency c)
    (g := fun c => absentFactor (W.moment CappedColor.adjacency p) t * (1 - CappedColor.adjacency c))
    (ha.const_mul _) (((integrable_const 1).sub ha).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (f := fun _ => (1 : ℝ)) (g := CappedColor.adjacency) (integrable_const 1) ha]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change presentFactor (W.moment CappedColor.adjacency p) t * W.moment CappedColor.adjacency p +
    absentFactor (W.moment CappedColor.adjacency p) t * (1 - W.moment CappedColor.adjacency p) = 1
  unfold presentFactor absentFactor
  split_ifs with h
  · rw [div_mul_cancel₀ _ h.ne']
    ring
  · ring
def supportInsert (W : Model Ω μ) (t : unitInterval) : Model Ω μ where
  kernel := W.kernel.withDensity (fun p c => ENNReal.ofReal (supportWeight W t p c))
  markov := by
    constructor
    intro p
    rw [ProbabilityTheory.Kernel.withDensity_apply _
      (measurable_supportWeight W t).ennreal_ofReal]
    exact weightedMeasure_probability (integrable_supportWeight W t p)
      (Filter.Eventually.of_forall (supportWeight_nonneg W t p)) (integral_supportWeight W t p)
  symm := by
    filter_upwards [W.symm, W.moment_symm CappedColor.adjacency] with p hp hA
    rw [ProbabilityTheory.Kernel.withDensity_apply _ (measurable_supportWeight W t).ennreal_ofReal,
      ProbabilityTheory.Kernel.withDensity_apply _ (measurable_supportWeight W t).ennreal_ofReal, hp]
    congr 1
    funext c
    simp only [supportWeight, hA]
theorem supportInsert_absolutelyContinuous (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (supportInsert W t).kernel p ≪ W.kernel p :=
  ProbabilityTheory.Kernel.withDensity_absolutelyContinuous _ p
theorem feasible_supportInsert (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) (t : unitInterval) :
    Feasible r (supportInsert W t) := by
  intro n hn hnr
  filter_upwards [hW n hn hnr] with x hx
  exact (DecoratedKernel.pi_absolutelyContinuous_of_coordinates
    (fun p : CliquePair n => (supportInsert W t).kernel (x p.val.1, x p.val.2))
    (fun p : CliquePair n => W.kernel (x p.val.1, x p.val.2))
    (fun p => supportInsert_absolutelyContinuous W t (x p.val.1, x p.val.2))).ae_le hx
theorem moment_supportInsert (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω)
    (h : CappedColor → ℝ) :
    (supportInsert W t).moment h p = ∫ c, supportWeight W t p c * h c ∂W.kernel p := by
  change (∫ c, h c ∂(W.kernel.withDensity (fun p c =>
    ENNReal.ofReal (supportWeight W t p c))) p) = _
  rw [ProbabilityTheory.Kernel.withDensity_apply _ (measurable_supportWeight W t).ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun c => ENNReal.ofReal (supportWeight W t p c))
      (measurable_supportWeight W t).of_uncurry_left.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with c
  rw [ENNReal.toReal_ofReal (supportWeight_nonneg W t p c), smul_eq_mul]
theorem moment_supportInsert_of_absent_zero (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω)
    (h : CappedColor → ℝ) (hzero : h CappedColor.absent = 0) :
    (supportInsert W t).moment h p =
      presentFactor (W.moment CappedColor.adjacency p) t * W.moment h p := by
  rw [moment_supportInsert]
  have hpoint (c : CappedColor) : supportWeight W t p c * h c =
      presentFactor (W.moment CappedColor.adjacency p) t * h c := by
    by_cases hc : CappedColor.adjacency c = 1
    · simp [supportWeight, hc]
    · rw [color_eq_absent_of_not_present c hc]
      simp [supportWeight, hzero]
  simp_rw [hpoint]
  exact integral_const_mul _ _
theorem adjacency_moment_supportInsert (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (supportInsert W t).moment CappedColor.adjacency p =
      if 0 < W.moment CappedColor.adjacency p then
        W.moment CappedColor.adjacency p + (t : ℝ) * (1 - W.moment CappedColor.adjacency p)
      else W.moment CappedColor.adjacency p := by
  rw [moment_supportInsert_of_absent_zero W t p _ CappedColor.adjacency_absent]
  unfold presentFactor
  split_ifs with h
  · exact div_mul_cancel₀ _ h.ne'
  · simp
theorem charge_moment_supportInsert (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (supportInsert W t).moment CappedColor.charge p =
      presentFactor (W.moment CappedColor.adjacency p) t * W.moment CappedColor.charge p :=
  moment_supportInsert_of_absent_zero W t p _ CappedColor.charge_absent
theorem supportInsert_kernel_of_zero (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω)
    (hA : W.moment CappedColor.adjacency p = 0) :
    (supportInsert W t).kernel p = W.kernel p := by
  change W.kernel.withDensity (fun p c => ENNReal.ofReal (supportWeight W t p c)) p = _
  rw [ProbabilityTheory.Kernel.withDensity_apply _ (measurable_supportWeight W t).ennreal_ofReal]
  have heq : (fun c => ENNReal.ofReal (supportWeight W t p c)) = fun _ => 1 := by
    funext c
    simp [supportWeight, hA, presentFactor, absentFactor]
  rw [heq]
  simp
theorem supportInsert_kernel_of_one (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω)
    (hA : W.moment CappedColor.adjacency p = 1) :
    (supportInsert W t).kernel p = W.kernel p := by
  have ha := integrable_color_adjacency W p
  have hz : (∫ c, 1 - CappedColor.adjacency c ∂W.kernel p) = 0 := by
    rw [integral_sub (f := fun _ => (1 : ℝ)) (g := CappedColor.adjacency) (integrable_const 1) ha]
    change (∫ _c, (1 : ℝ) ∂W.kernel p) - W.moment CappedColor.adjacency p = 0
    simp [hA]
  have haone : ∀ᵐ c ∂W.kernel p, CappedColor.adjacency c = 1 := by
    have he := (integral_eq_zero_iff_of_nonneg
      (fun c => sub_nonneg.mpr (CappedColor.adjacency_mem c).2) ((integrable_const 1).sub ha)).mp hz
    filter_upwards [he] with c hc
    change 1 - CappedColor.adjacency c = 0 at hc
    linarith
  change W.kernel.withDensity (fun p c => ENNReal.ofReal (supportWeight W t p c)) p = _
  rw [ProbabilityTheory.Kernel.withDensity_apply _ (measurable_supportWeight W t).ennreal_ofReal]
  have heq : (fun c => ENNReal.ofReal (supportWeight W t p c)) =ᵐ[W.kernel p] fun _ => 1 := by
    filter_upwards [haone] with c hc
    simp [supportWeight, hA, hc, presentFactor, absentFactor]
  rw [withDensity_congr_ae heq]
  simp
end Erdos1017.CappedModel
end
end
-- CappedConditionalCharge
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem integrable_color_charge (W : Model Ω μ) (p : Ω × Ω) :
    Integrable CappedColor.charge (W.kernel p) :=
  Integrable.of_bound CappedColor.continuous_charge.measurable.stronglyMeasurable.aestronglyMeasurable
    3 (Filter.Eventually.of_forall (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩))
theorem neg_three_adjacency_le_charge (c : CappedColor) :
    -3 * CappedColor.adjacency c ≤ CappedColor.charge c := by
  change -3 * c.val.1 ≤ c.val.2
  rcases c.property with h | h
  · have h0 : c.val.1 = 0 := h.1
    have hy0 : c.val.2 = 0 := h.2
    simp [h0, hy0]
  · have h1 : c.val.1 = 1 := h.1
    simpa [h1] using h.2.1
theorem neg_three_adjacency_moment_le_charge (W : Model Ω μ) (p : Ω × Ω) :
    -3 * W.moment CappedColor.adjacency p ≤ W.moment CappedColor.charge p := by
  have h := integral_mono ((integrable_color_adjacency W p).const_mul (-3))
    (integrable_color_charge W p) neg_three_adjacency_le_charge
  rw [integral_const_mul] at h
  exact h
theorem charge_moment_of_adjacency_zero (W : Model Ω μ) (p : Ω × Ω)
    (hA : W.moment CappedColor.adjacency p = 0) : W.moment CappedColor.charge p = 0 := by
  have hlo := neg_three_adjacency_moment_le_charge W p
  have hhi := charge_moment_le_adjacency W p
  rw [hA] at hlo hhi
  linarith
def conditionalCharge (W : Model Ω μ) (p : Ω × Ω) : ℝ :=
  W.moment CappedColor.charge p / W.moment CappedColor.adjacency p
theorem measurable_conditionalCharge (W : Model Ω μ) : Measurable (conditionalCharge W) :=
  (W.stronglyMeasurable_moment CappedColor.continuous_charge.measurable.stronglyMeasurable).measurable.div
    (W.stronglyMeasurable_moment CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
theorem conditionalCharge_mem (W : Model Ω μ) (p : Ω × Ω) :
    conditionalCharge W p ∈ Icc (-3) 1 := by
  by_cases hA : W.moment CappedColor.adjacency p = 0
  · simp [conditionalCharge, hA]
  · have hpos : 0 < W.moment CappedColor.adjacency p :=
      lt_of_le_of_ne (adjacency_moment_mem W p).1 (Ne.symm hA)
    exact ⟨(le_div_iff₀ hpos).mpr (neg_three_adjacency_moment_le_charge W p),
      (div_le_iff₀ hpos).mpr (by simpa using charge_moment_le_adjacency W p)⟩
theorem charge_eq_conditionalCharge_mul (W : Model Ω μ) (p : Ω × Ω) :
    W.moment CappedColor.charge p =
      conditionalCharge W p * W.moment CappedColor.adjacency p := by
  by_cases hA : W.moment CappedColor.adjacency p = 0
  · simp [hA, charge_moment_of_adjacency_zero W p hA]
  · exact (div_mul_cancel₀ _ hA).symm
theorem conditionalCharge_symm (W : Model Ω μ) :
    ∀ᵐ p ∂μ.prod μ, conditionalCharge W p.swap = conditionalCharge W p := by
  filter_upwards [W.moment_symm CappedColor.charge, W.moment_symm CappedColor.adjacency] with p hY hA
  simp only [conditionalCharge, hY, hA]
theorem charge_moment_supportInsert_linear (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (supportInsert W t).moment CappedColor.charge p = W.moment CappedColor.charge p +
      (t : ℝ) * (1 - W.moment CappedColor.adjacency p) * conditionalCharge W p := by
  rw [charge_moment_supportInsert]
  by_cases hA : 0 < W.moment CappedColor.adjacency p
  · simp only [presentFactor, hA, ↓reduceIte, conditionalCharge]
    field_simp
  · have hzero := le_antisymm (not_lt.mp hA) (adjacency_moment_mem W p).1
    simp [presentFactor, conditionalCharge, hzero]
end Erdos1017.CappedModel
end
end
-- CappedMaskedDeletion
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open scoped Classical in
def maskedCoinDelete (s : Set (Ω × Ω)) (z : (Ω × Ω) × (CappedColor × Bool)) : CappedColor :=
  if z.1 ∈ s ∧ z.2.2 = true then CappedColor.absent else z.2.1
theorem measurable_maskedCoinDelete (s : Set (Ω × Ω)) (hs : MeasurableSet s) :
    Measurable (maskedCoinDelete s) :=
  measurable_const.ite ((hs.preimage measurable_fst).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const))
    (measurable_fst.comp measurable_snd)
def maskedThin (W : Model Ω μ) (t : unitInterval) (s : Set (Ω × Ω)) (hs : MeasurableSet s)
    (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s) : Model Ω μ :=
  (W.couple (bernoulliMeasure true false t)).edit (maskedCoinDelete s) (measurable_maskedCoinDelete s hs)
    (by
      classical
      filter_upwards [hsym] with p hp
      intro c
      by_cases hps : p ∈ s
      · have hswap : p.swap ∈ s := hp.mpr hps
        simp only [maskedCoinDelete, hps, hswap, true_and]
      · have hswap : p.swap ∉ s := fun h => hps (hp.mp h)
        simp only [maskedCoinDelete, hps, hswap, false_and, ↓reduceIte])
theorem feasible_maskedThin (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) (t : unitInterval)
    (s : Set (Ω × Ω)) (hs : MeasurableSet s)
    (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s) : Feasible r (maskedThin W t s hs hsym) := by
  apply feasible_random_deletion W hW
  intro p c u
  classical
  by_cases h : p ∈ s ∧ u = true <;> simp [maskedCoinDelete, h]
open scoped Classical in
theorem moment_maskedThin (W : Model Ω μ) (t : unitInterval) (s : Set (Ω × Ω))
    (hs : MeasurableSet s) (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s)
    (p : Ω × Ω) (h : CappedColor → ℝ) (hh : StronglyMeasurable h)
    (hzero : h CappedColor.absent = 0) (B : ℝ) (hB : ∀ c, ‖h c‖ ≤ B) :
    (maskedThin W t s hs hsym).moment h p =
      if p ∈ s then (1 - (t : ℝ)) * W.moment h p else W.moment h p := by
  change (∫ c, h c ∂(W.couple (bernoulliMeasure true false t)).editKernel (maskedCoinDelete s) p) = _
  rw [DecoratedKernel.editKernel_apply _ _ (measurable_maskedCoinDelete s hs),
    integral_map_of_stronglyMeasurable (φ := fun c : CappedColor × Bool => maskedCoinDelete s (p, c))
      ((measurable_maskedCoinDelete s hs).comp measurable_prodMk_left) hh]
  simp only [DecoratedKernel.couple, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.const_apply]
  have hint : Integrable (fun q : CappedColor × Bool => h (maskedCoinDelete s (p, q)))
      ((W.kernel p).prod (bernoulliMeasure true false t)) :=
    Integrable.of_bound (hh.comp_measurable
      ((measurable_maskedCoinDelete s hs).comp measurable_prodMk_left)).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun q => hB _))
  rw [integral_prod _ hint]
  by_cases hp : p ∈ s
  · simp only [maskedCoinDelete, hp, true_and, integral_bernoulliMeasure,
      ↓reduceIte, hzero, smul_eq_mul, mul_zero, zero_add]
    exact integral_const_mul _ _
  · simp only [maskedCoinDelete, hp, false_and, ↓reduceIte, integral_const,
      probReal_univ, one_smul]
    rfl
theorem moment_maskedThin_affine (W : Model Ω μ) (t : unitInterval) (s : Set (Ω × Ω))
    (hs : MeasurableSet s) (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s)
    (p : Ω × Ω) (h : CappedColor → ℝ) (hh : StronglyMeasurable h)
    (hzero : h CappedColor.absent = 0) (B : ℝ) (hB : ∀ c, ‖h c‖ ≤ B) :
    (maskedThin W t s hs hsym).moment h p = W.moment h p +
      (t : ℝ) * ((maskedThin W 1 s hs hsym).moment h p - W.moment h p) := by
  classical
  rw [moment_maskedThin W t s hs hsym p h hh hzero B hB,
    moment_maskedThin W 1 s hs hsym p h hh hzero B hB]
  split_ifs
  · norm_num
    ring
  · ring
end Erdos1017.CappedModel
end
end
-- CappedAffineEdit
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
structure AffineEdit (W : Model Ω μ) where
  model : unitInterval → Model Ω μ
  feasible : ∀ r, Feasible r W → ∀ t, Feasible r (model t)
  adjacency : ∀ t p, (model t).moment CappedColor.adjacency p =
    W.moment CappedColor.adjacency p + (t : ℝ) *
      ((model 1).moment CappedColor.adjacency p - W.moment CappedColor.adjacency p)
  charge : ∀ t p, (model t).moment CappedColor.charge p =
    W.moment CappedColor.charge p + (t : ℝ) *
      ((model 1).moment CappedColor.charge p - W.moment CappedColor.charge p)
def thinningEdit (W : Model Ω μ) : AffineEdit W where
  model := thin W
  feasible := fun _ hW t => feasible_thin W hW t
  adjacency := by
    intro t p
    rw [moment_thin W t p _ CappedColor.continuous_adjacency.measurable.stronglyMeasurable
      CappedColor.adjacency_absent 1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2),
      moment_thin W 1 p _ CappedColor.continuous_adjacency.measurable.stronglyMeasurable
        CappedColor.adjacency_absent 1 (fun c => by
          rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
          exact (CappedColor.adjacency_mem c).2)]
    norm_num
    ring
  charge := by
    intro t p
    have hb (c : CappedColor) : ‖CappedColor.charge c‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1, (CappedColor.charge_mem c).2.trans (by norm_num)⟩
    rw [moment_thin W t p _ CappedColor.continuous_charge.measurable.stronglyMeasurable
      CappedColor.charge_absent 3 hb,
      moment_thin W 1 p _ CappedColor.continuous_charge.measurable.stronglyMeasurable
        CappedColor.charge_absent 3 hb]
    norm_num
    ring
def sprinklingEdit (W : Model Ω μ) : AffineEdit W where
  model := sprinkle W
  feasible := fun _ hW t => feasible_sprinkle W hW t
  adjacency := by
    intro t p
    rw [adjacency_moment_sprinkle, adjacency_moment_sprinkle]
    norm_num
    ring
  charge := by
    intro t p
    rw [charge_moment_sprinkle, charge_moment_sprinkle]
    norm_num
    ring
theorem presentFactor_affine (a : ℝ) (t : unitInterval) :
    presentFactor a t = 1 + (t : ℝ) * (presentFactor a 1 - 1) := by
  unfold presentFactor
  split_ifs with h
  · norm_num
    field_simp
  · simp
def supportInsertionEdit (W : Model Ω μ) : AffineEdit W where
  model := supportInsert W
  feasible := fun _ hW t => feasible_supportInsert W hW t
  adjacency := by
    intro t p
    rw [moment_supportInsert_of_absent_zero W t p _ CappedColor.adjacency_absent,
      moment_supportInsert_of_absent_zero W 1 p _ CappedColor.adjacency_absent, presentFactor_affine]
    ring
  charge := by
    intro t p
    rw [moment_supportInsert_of_absent_zero W t p _ CappedColor.charge_absent,
      moment_supportInsert_of_absent_zero W 1 p _ CappedColor.charge_absent, presentFactor_affine]
    ring
def maskedThinningEdit (W : Model Ω μ) (s : Set (Ω × Ω)) (hs : MeasurableSet s)
    (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s) : AffineEdit W where
  model := fun t => maskedThin W t s hs hsym
  feasible := fun _ hW t => feasible_maskedThin W hW t s hs hsym
  adjacency := by
    intro t p
    exact moment_maskedThin_affine W t s hs hsym p _
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable CappedColor.adjacency_absent 1
      (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2)
  charge := by
    intro t p
    exact moment_maskedThin_affine W t s hs hsym p _
      CappedColor.continuous_charge.measurable.stronglyMeasurable CappedColor.charge_absent 3
      (fun c => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
          (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
theorem bilinear_pairIntegral_affine
    (K₀ K₁ Kt : Ω → Ω → ℝ) {B C : ℝ}
    (hK₀ : AEStronglyMeasurable (fun p : Ω × Ω => K₀ p.1 p.2) (μ.prod μ))
    (hK₁ : AEStronglyMeasurable (fun p : Ω × Ω => K₁ p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K₀ p.1 p.2‖ ≤ B)
    (hC : ∀ᵐ p ∂μ.prod μ, ‖K₁ p.1 p.2‖ ≤ C)
    (t : ℝ) (hKt : ∀ x y, Kt x y = K₀ x y + t * (K₁ x y - K₀ x y))
    (f g : Lp ℝ 2 μ) :
    (∫ p : Ω × Ω, Kt p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ) =
      (∫ p : Ω × Ω, K₀ p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ) +
        t * ((∫ p : Ω × Ω, K₁ p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ) -
          ∫ p : Ω × Ω, K₀ p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ) := by
  have h₀ := KernelOperator.integrable_bilinear hK₀ hB f g
  have h₁ := KernelOperator.integrable_bilinear hK₁ hC f g
  calc
    _ = ∫ p : Ω × Ω, K₀ p.1 p.2 * f p.2 * g p.1 +
        t * (K₁ p.1 p.2 * f p.2 * g p.1 - K₀ p.1 p.2 * f p.2 * g p.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [hKt]
      ring
    _ = _ := by
      rw [integral_add (f := fun p : Ω × Ω => K₀ p.1 p.2 * f p.2 * g p.1)
        (g := fun p : Ω × Ω => t * (K₁ p.1 p.2 * f p.2 * g p.1 - K₀ p.1 p.2 * f p.2 * g p.1))
        h₀ ((h₁.sub h₀).const_mul t), integral_const_mul, integral_sub h₁ h₀]
theorem adjacencyOperator_affine (W : Model Ω μ) (E : AffineEdit W) (t : unitInterval) :
    adjacencyOperator (E.model t) = adjacencyOperator W +
      (t : ℝ) • (adjacencyOperator (E.model 1) - adjacencyOperator W) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  simp only [adjacencyOperator, add_apply, smul_apply,
    sub_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
    KernelOperator.operator_inner]
  exact bilinear_pairIntegral_affine (adjacencyKernel W) (adjacencyKernel (E.model 1))
    (adjacencyKernel (E.model t)) (adjacencyKernel_measurable W) (adjacencyKernel_measurable (E.model 1))
    (adjacencyKernel_bound W) (adjacencyKernel_bound (E.model 1)) t (fun x y => E.adjacency t (x, y)) f g
theorem chargeOperator_affine (W : Model Ω μ) (E : AffineEdit W) (t : unitInterval) :
    chargeOperator (E.model t) = chargeOperator W +
      (t : ℝ) • (chargeOperator (E.model 1) - chargeOperator W) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  simp only [chargeOperator, add_apply, smul_apply,
    sub_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
    KernelOperator.operator_inner]
  exact bilinear_pairIntegral_affine (chargeKernel W) (chargeKernel (E.model 1))
    (chargeKernel (E.model t)) (chargeKernel_measurable W) (chargeKernel_measurable (E.model 1))
    (chargeKernel_bound W) (chargeKernel_bound (E.model 1)) t (fun x y => E.charge t (x, y)) f g
end Erdos1017.CappedModel
end
end
-- CappedEditEnvelope
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem map_prod_bernoulli {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]
    (ν : Measure C) [IsProbabilityMeasure ν] (f : C × Bool → D) (hf : Measurable f)
    (t : unitInterval) :
    (ν.prod (bernoulliMeasure true false t)).map f =
      unitInterval.toNNReal t • ν.map (fun c => f (c, true)) +
        unitInterval.toNNReal (unitInterval.symm t) • ν.map (fun c => f (c, false)) := by
  rw [bernoulliMeasure_def, Measure.prod_add, Measure.prod_smul_right,
    Measure.prod_smul_right, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.prod_dirac, Measure.prod_dirac,
    Measure.map_map hf measurable_prodMk_right, Measure.map_map hf measurable_prodMk_right]
  rfl
theorem thin_kernel (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (thin W t).kernel p = unitInterval.toNNReal t • Measure.dirac CappedColor.absent +
      unitInterval.toNNReal (unitInterval.symm t) • W.kernel p := by
  change (W.couple (bernoulliMeasure true false t)).editKernel coinDelete p = _
  rw [DecoratedKernel.editKernel_apply _ _ measurable_coinDelete]
  simp only [DecoratedKernel.couple, Kernel.prod_apply, Kernel.const_apply]
  rw [map_prod_bernoulli (W.kernel p) (fun c => coinDelete (p, c))
    (measurable_coinDelete.comp measurable_prodMk_left) t]
  simp [coinDelete]
theorem sprinkle_kernel (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (sprinkle W t).kernel p = unitInterval.toNNReal t • (insertAbsent W).kernel p +
      unitInterval.toNNReal (unitInterval.symm t) • W.kernel p := by
  change (W.couple (bernoulliMeasure true false t)).editKernel insertCoin p = _
  rw [DecoratedKernel.editKernel_apply _ _ measurable_insertCoin]
  simp only [DecoratedKernel.couple, Kernel.prod_apply, Kernel.const_apply]
  rw [map_prod_bernoulli (W.kernel p) (fun c => insertCoin (p, c))
    (measurable_insertCoin.comp measurable_prodMk_left) t]
  have htrue : (fun c : CappedColor => insertCoin (p, (c, true))) = insertColor := by
    funext c
    simp [insertCoin, insertColor]
  have hfalse : (fun c : CappedColor => insertCoin (p, (c, false))) = id := by
    funext c
    simp [insertCoin]
  rw [htrue, hfalse, Measure.map_id]
  simp only [insertAbsent, DecoratedKernel.map, Kernel.map_apply _ measurable_insertColor]
def editHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
theorem editHalf_coeff_ne_zero : unitInterval.toNNReal editHalf ≠ 0 := by
  intro h
  have heq := congrArg (fun a : NNReal => (a : ℝ)) h
  norm_num [editHalf] at heq
theorem editHalf_symm : unitInterval.symm editHalf = editHalf := by
  apply Subtype.ext
  norm_num [unitInterval.coe_symm_eq, editHalf]
theorem ac_positive_nnreal_smul {C : Type*} [MeasurableSpace C] (ν : Measure C)
    (q : NNReal) (hq : q ≠ 0) : ν ≪ q • ν := by
  change ν ≪ (q : ENNReal) • ν
  exact Measure.absolutelyContinuous_smul (by exact_mod_cast hq)
theorem old_absolutelyContinuous_thin_half (W : Model Ω μ) (p : Ω × Ω) :
    W.kernel p ≪ (thin W editHalf).kernel p := by
  rw [thin_kernel, editHalf_symm]
  exact (ac_positive_nnreal_smul _ _ editHalf_coeff_ne_zero).add_right' _
theorem absent_absolutelyContinuous_thin_half (W : Model Ω μ) (p : Ω × Ω) :
    Measure.dirac CappedColor.absent ≪ (thin W editHalf).kernel p := by
  rw [thin_kernel]
  exact (ac_positive_nnreal_smul _ _ editHalf_coeff_ne_zero).add_right _
theorem old_absolutelyContinuous_sprinkle_half (W : Model Ω μ) (p : Ω × Ω) :
    W.kernel p ≪ (sprinkle W editHalf).kernel p := by
  rw [sprinkle_kernel, editHalf_symm]
  exact (ac_positive_nnreal_smul _ _ editHalf_coeff_ne_zero).add_right' _
theorem inserted_absolutelyContinuous_sprinkle_half (W : Model Ω μ) (p : Ω × Ω) :
    (insertAbsent W).kernel p ≪ (sprinkle W editHalf).kernel p := by
  rw [sprinkle_kernel]
  exact (ac_positive_nnreal_smul _ _ editHalf_coeff_ne_zero).add_right _
def editEnvelope (W : Model Ω μ) : Model Ω μ := sprinkle (thin W editHalf) editHalf
theorem feasible_editEnvelope [IsProbabilityMeasure μ] (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) :
    Feasible r (editEnvelope W) := feasible_sprinkle _ (feasible_thin W hW _) _
theorem old_absolutelyContinuous_editEnvelope (W : Model Ω μ) (p : Ω × Ω) :
    W.kernel p ≪ (editEnvelope W).kernel p :=
  (old_absolutelyContinuous_thin_half W p).trans (old_absolutelyContinuous_sprinkle_half _ p)
theorem absent_absolutelyContinuous_editEnvelope (W : Model Ω μ) (p : Ω × Ω) :
    Measure.dirac CappedColor.absent ≪ (editEnvelope W).kernel p :=
  (absent_absolutelyContinuous_thin_half W p).trans (old_absolutelyContinuous_sprinkle_half _ p)
theorem negativeThree_absolutelyContinuous_editEnvelope (W : Model Ω μ) (p : Ω × Ω) :
    Measure.dirac negativeThree ≪ (editEnvelope W).kernel p := by
  have h := (absent_absolutelyContinuous_thin_half W p).map measurable_insertColor
  have hleft : (Measure.dirac CappedColor.absent).map insertColor = Measure.dirac negativeThree := by
    rw [Measure.map_dirac' measurable_insertColor]
    simp [insertColor]
  rw [hleft] at h
  have hright : ((thin W editHalf).kernel p).map insertColor = (insertAbsent (thin W editHalf)).kernel p := by
    simp only [insertAbsent, DecoratedKernel.map, Kernel.map_apply _ measurable_insertColor]
  rw [hright] at h
  exact h.trans (inserted_absolutelyContinuous_sprinkle_half _ p)
theorem inserted_absolutelyContinuous_editEnvelope (W : Model Ω μ) (p : Ω × Ω) :
    (insertAbsent W).kernel p ≪ (editEnvelope W).kernel p := by
  have h := (old_absolutelyContinuous_thin_half W p).map measurable_insertColor
  have h' : (insertAbsent W).kernel p ≪ (insertAbsent (thin W editHalf)).kernel p := by
    simpa only [insertAbsent, DecoratedKernel.map, Kernel.map_apply _ measurable_insertColor] using h
  exact h'.trans (inserted_absolutelyContinuous_sprinkle_half _ p)
theorem thin_absolutelyContinuous_editEnvelope (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (thin W t).kernel p ≪ (editEnvelope W).kernel p := by
  rw [thin_kernel]
  exact ((absent_absolutelyContinuous_editEnvelope W p).smul_left _).add_left
    ((old_absolutelyContinuous_editEnvelope W p).smul_left _)
theorem sprinkle_absolutelyContinuous_editEnvelope (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (sprinkle W t).kernel p ≪ (editEnvelope W).kernel p := by
  rw [sprinkle_kernel]
  exact ((inserted_absolutelyContinuous_editEnvelope W p).smul_left _).add_left
    ((old_absolutelyContinuous_editEnvelope W p).smul_left _)
open scoped Classical in
theorem maskedThin_kernel (W : Model Ω μ) (t : unitInterval) (s : Set (Ω × Ω))
    (hs : MeasurableSet s) (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s) (p : Ω × Ω) :
    (maskedThin W t s hs hsym).kernel p = if p ∈ s then (thin W t).kernel p else W.kernel p := by
  change (W.couple (bernoulliMeasure true false t)).editKernel (maskedCoinDelete s) p = _
  rw [DecoratedKernel.editKernel_apply _ _ (measurable_maskedCoinDelete s hs)]
  simp only [DecoratedKernel.couple, Kernel.prod_apply, Kernel.const_apply]
  rw [map_prod_bernoulli (W.kernel p) (fun c => maskedCoinDelete s (p, c))
    ((measurable_maskedCoinDelete s hs).comp measurable_prodMk_left) t]
  by_cases hp : p ∈ s
  · simp [maskedCoinDelete, hp, thin_kernel]
  · simp [maskedCoinDelete, hp, ← add_smul]
theorem maskedThin_absolutelyContinuous_editEnvelope (W : Model Ω μ) (t : unitInterval)
    (s : Set (Ω × Ω)) (hs : MeasurableSet s)
    (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s) (p : Ω × Ω) :
    (maskedThin W t s hs hsym).kernel p ≪ (editEnvelope W).kernel p := by
  classical
  rw [maskedThin_kernel]
  split_ifs
  · exact thin_absolutelyContinuous_editEnvelope W t p
  · exact old_absolutelyContinuous_editEnvelope W p
theorem supportInsert_absolutelyContinuous_editEnvelope (W : Model Ω μ) (t : unitInterval) (p : Ω × Ω) :
    (supportInsert W t).kernel p ≪ (editEnvelope W).kernel p :=
  (supportInsert_absolutelyContinuous W t p).trans (old_absolutelyContinuous_editEnvelope W p)
theorem feasible_of_pair_absolutelyContinuous (W V : Model Ω μ) {r : ℕ}
    (hW : Feasible r W) (hVW : ∀ p, V.kernel p ≪ W.kernel p) : Feasible r V := by
  intro n hn hnr
  filter_upwards [hW n hn hnr] with x hx
  exact (DecoratedKernel.pi_absolutelyContinuous_of_coordinates
    (fun p : CliquePair n => V.kernel (x p.val.1, x p.val.2))
    (fun p : CliquePair n => W.kernel (x p.val.1, x p.val.2))
    (fun p => hVW (x p.val.1, x p.val.2))).ae_le hx
end Erdos1017.CappedModel
end
end
-- CappedEditMixture
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
def editMixtureKernel (W : Model Ω μ) (V : ι → Model Ω μ) (w : ι → NNReal) :
    Kernel (Ω × Ω) CappedColor where
  toFun p := (1 - ∑ i, w i) • W.kernel p + ∑ i, w i • (V i).kernel p
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply]
    exact (measurable_const.mul ((Measure.measurable_coe hs).comp W.kernel.measurable)).add
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul
        ((Measure.measurable_coe hs).comp (V i).kernel.measurable)))
def editMixture (W : Model Ω μ) (V : ι → Model Ω μ) (w : ι → NNReal)
    (hw : ∑ i, w i ≤ 1) : Model Ω μ where
  kernel := editMixtureKernel W V w
  markov := ⟨fun p => ⟨by
    change ((1 - ∑ i, w i) • W.kernel p + ∑ i, w i • (V i).kernel p) Set.univ = 1
    simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply,
      measure_univ, ENNReal.smul_one]
    exact_mod_cast tsub_add_cancel_of_le hw⟩⟩
  symm := by
    have hV : ∀ᵐ p ∂μ.prod μ, ∀ i, (V i).kernel p.swap = (V i).kernel p :=
      ae_all_iff.mpr (fun i => (V i).symm)
    filter_upwards [W.symm, hV] with p hp hV
    change (1 - ∑ i, w i) • W.kernel p.swap + ∑ i, w i • (V i).kernel p.swap = _
    simp only [hp, hV]
    rfl
theorem editMixture_absolutelyContinuous (W : Model Ω μ) (V : ι → Model Ω μ)
    (w : ι → NNReal) (hw : ∑ i, w i ≤ 1)
    (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p) (p : Ω × Ω) :
    (editMixture W V w hw).kernel p ≪ (editEnvelope W).kernel p := by
  change (1 - ∑ i, w i) • W.kernel p + ∑ i, w i • (V i).kernel p ≪ _
  apply ((old_absolutelyContinuous_editEnvelope W p).smul_left _).add_left
  exact Finset.sum_induction (fun i => w i • (V i).kernel p)
    (fun ν => ν ≪ (editEnvelope W).kernel p)
    (fun _ _ hν hη => hν.add_left hη) (Measure.AbsolutelyContinuous.zero _)
    (fun i _ => (hV i p).smul_left _)
theorem feasible_editMixture [IsProbabilityMeasure μ] (W : Model Ω μ) (V : ι → Model Ω μ)
    (w : ι → NNReal) (hw : ∑ i, w i ≤ 1)
    (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p)
    {r : ℕ} (hW : Feasible r W) : Feasible r (editMixture W V w hw) :=
  feasible_of_pair_absolutelyContinuous _ _ (feasible_editEnvelope W hW)
    (editMixture_absolutelyContinuous W V w hw hV)
theorem moment_editMixture (W : Model Ω μ) (V : ι → Model Ω μ) (w : ι → NNReal)
    (hw : ∑ i, w i ≤ 1) (p : Ω × Ω) (h : CappedColor → ℝ)
    (hh : StronglyMeasurable h) (B : ℝ) (hB : ∀ c, ‖h c‖ ≤ B) :
    (editMixture W V w hw).moment h p =
      (1 - ∑ i, (w i : ℝ)) * W.moment h p + ∑ i, (w i : ℝ) * (V i).moment h p := by
  have hint (U : Model Ω μ) : Integrable h (U.kernel p) :=
    Integrable.of_bound hh.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  change (∫ c, h c ∂((1 - ∑ i, w i) • W.kernel p + ∑ i, w i • (V i).kernel p)) = _
  have hsum : Integrable h (∑ i, w i • (V i).kernel p) :=
    integrable_finsetSum_measure.mpr (fun i _ => (hint (V i)).smul_measure_nnreal)
  rw [integral_add_measure (hint W).smul_measure_nnreal hsum,
    integral_finsetSum_measure (fun i _ => (hint (V i)).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_sub hw, NNReal.coe_one, NNReal.coe_sum]
  rfl
def editAmplitudeWeights (a : ι → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) : ι → NNReal :=
  fun i => ⟨τ * (a i) ^ 2, mul_nonneg hτ (sq_nonneg _)⟩
theorem editAmplitudeWeights_mass (a : ι → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hmass : τ * ∑ i, (a i) ^ 2 ≤ 1) : ∑ i, editAmplitudeWeights a τ hτ i ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum]
  change (∑ i, τ * (a i) ^ 2) ≤ 1
  simpa only [Finset.mul_sum] using hmass
def squaredEditMixture (W : Model Ω μ) (V : ι → Model Ω μ) (a : ι → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (hmass : τ * ∑ i, (a i) ^ 2 ≤ 1) : Model Ω μ :=
  editMixture W V (editAmplitudeWeights a τ hτ) (editAmplitudeWeights_mass a τ hτ hmass)
theorem feasible_squaredEditMixture [IsProbabilityMeasure μ] (W : Model Ω μ)
    (V : ι → Model Ω μ) (a : ι → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hmass : τ * ∑ i, (a i) ^ 2 ≤ 1)
    (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p)
    {r : ℕ} (hW : Feasible r W) : Feasible r (squaredEditMixture W V a τ hτ hmass) :=
  feasible_editMixture W V _ _ hV hW
theorem moment_squaredEditMixture (W : Model Ω μ) (V : ι → Model Ω μ) (a : ι → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (hmass : τ * ∑ i, (a i) ^ 2 ≤ 1)
    (p : Ω × Ω) (h : CappedColor → ℝ) (hh : StronglyMeasurable h)
    (B : ℝ) (hB : ∀ c, ‖h c‖ ≤ B) :
    (squaredEditMixture W V a τ hτ hmass).moment h p = W.moment h p +
      τ * ∑ i, (a i) ^ 2 * ((V i).moment h p - W.moment h p) := by
  rw [squaredEditMixture, moment_editMixture W V _ _ p h hh B hB]
  have hc (i : ι) : (editAmplitudeWeights a τ hτ i : ℝ) = τ * (a i) ^ 2 := rfl
  simp only [hc]
  rw [sub_mul, one_mul, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  ring
end Erdos1017.CappedModel
end
end
-- QuadraticEditCorrection
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
def editCorrectionFactor (a b c d e t : ℝ) : ℝ :=
  correctionFactor a (b + c * t ^ 2) 0 (d + e * t ^ 2) t
set_option maxHeartbeats 1600000 in
theorem editCorrectionFactor_continuousAt_zero (a b c d e : ℝ) (hb : 0 < b) :
    ContinuousAt (editCorrectionFactor a b c d e) 0 := by
  let z := fun t : ℝ => b+c*t^2+2*0*t +
    Real.sqrt ((b+c*t^2+2*0*t)^2-4*(d+e*t^2)*a*t^2)
  have hc : ContinuousAt z 0 := by unfold z; fun_prop
  have hn : z 0 ≠ 0 := by
    simp only [z,mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq hb.le]
    linarith
  exact (continuousAt_const (y := -2*a)).div hc hn
theorem editCorrectionFactor_solves_eventually (a b c d e : ℝ) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      a * t ^ 2 + (b + c * t ^ 2) * (t ^ 2 * editCorrectionFactor a b c d e t) +
        (d + e * t ^ 2) * (t ^ 2 * editCorrectionFactor a b c d e t) ^ 2 = 0 := by
  have hdisc : Continuous (fun t : ℝ =>
      (b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2) := by fun_prop
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < (b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2 :=
    hdisc.continuousAt.eventually (lt_mem_nhds (by simpa using sq_pos_of_pos hb))
  have hden : Continuous (fun t : ℝ => b + c * t ^ 2 +
      Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2)) := by fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), b + c * t ^ 2 +
      Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2) ≠ 0 := by
    apply hden.continuousAt.eventually_ne
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      sub_zero, Real.sqrt_sq hb.le]
    linarith
  filter_upwards [hd, hn] with t ht hne
  have hs := Real.sq_sqrt ht.le
  dsimp only [editCorrectionFactor, correctionFactor]
  simp only [mul_zero, zero_mul, add_zero]
  generalize hr : Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * (d + e * t ^ 2) * a * t ^ 2) = r at hs hne ⊢
  generalize hq : b + c * t ^ 2 = q at hs hne ⊢
  generalize hv : d + e * t ^ 2 = v at hs hne ⊢
  field_simp [hne]
  linear_combination a * t ^ 2 * hs
theorem edit_sign_of_local_max
    (a b c d e A B C D E m : ℝ) (hb : 0 < b) (hB : B = m * b)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ τ s : ℝ, 0 ≤ τ → τ < ε → |s| < ε →
      a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 = 0 →
      A * τ + (B + C * τ) * s + (D + E * τ) * s ^ 2 ≤ 0) : A - m * a ≤ 0 := by
  let q := editCorrectionFactor a b c d e
  have hq : ContinuousAt q 0 := editCorrectionFactor_continuousAt_zero a b c d e hb
  have hτ : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * q t) 0 := by fun_prop
  have hsmallτ : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 < ε :=
    hτ.eventually (gt_mem_nhds (by simpa using hε))
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * q t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  let H : ℝ → ℝ := fun t => (A - m * a) + (C - m * c) * t ^ 2 * q t +
    (D - m * d) * t ^ 2 * (q t) ^ 2 + (E - m * e) * t ^ 4 * (q t) ^ 2
  have hH : ContinuousAt H 0 := by dsimp only [H]; fun_prop
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 (A - m * a)) := by
    simpa [H] using hH.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    hsmallτ.filter_mono nhdsWithin_le_nhds, hsmalls.filter_mono nhdsWithin_le_nhds,
    (editCorrectionFactor_solves_eventually a b c d e hb).filter_mono nhdsWithin_le_nhds]
    with t ht hsmallτ hsmalls hroot
  have hcost := hmax (t ^ 2) (t ^ 2 * q t) (sq_nonneg t) hsmallτ hsmalls hroot
  have hmul : t ^ 2 * H t ≤ 0 := by
    dsimp only [H]
    rw [hB] at hcost
    linear_combination hcost - m * hroot
  exact nonpos_of_mul_nonpos_right hmul (sq_pos_of_pos ht)
end Erdos1017.Variation
end
end
-- CappedEditMultiplier
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem weight_curve_expansion (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : T.toLinearMap.IsSymmetric) (u : WeightDirections μ) (s : ℝ) :
    ⟪T (vertexWeight (s • u)), vertexWeight (s • u)⟫ =
      ⟪T (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ +
        weightFirstVariation T u * s + weightSecondVariation T u u * s ^ 2 := by
  change ⟪T (Lp.const 2 μ (1 : ℝ) + directionToL2 (s • u)),
    Lp.const 2 μ (1 : ℝ) + directionToL2 (s • u)⟫ = _
  rw [weighted_quadratic_expansion T hT]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem affine_weight_curve_expansion (T₀ T₁ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT₀ : T₀.toLinearMap.IsSymmetric) (hT₁ : T₁.toLinearMap.IsSymmetric)
    (u : WeightDirections μ) (τ s : ℝ) :
    ⟪(T₀ + τ • (T₁ - T₀)) (vertexWeight (s • u)), vertexWeight (s • u)⟫ -
        ⟪T₀ (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ =
      (⟪T₁ (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ -
        ⟪T₀ (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) * τ +
      (weightFirstVariation T₀ u + (weightFirstVariation T₁ u - weightFirstVariation T₀ u) * τ) * s +
      (weightSecondVariation T₀ u u +
        (weightSecondVariation T₁ u u - weightSecondVariation T₀ u u) * τ) * s ^ 2 := by
  simp only [add_apply, smul_apply, sub_apply, inner_add_left, inner_sub_left, real_inner_smul_left]
  rw [weight_curve_expansion T₀ hT₀, weight_curve_expansion T₁ hT₁]
  ring
end Erdos1017.Variation
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem adjacency_constant_inner (W : Model Ω μ) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ = 2 * density W := by
  rw [← weighted_adjacency_eq, weightedPairIntegral_one]
  unfold density adjacencyKernel
  ring
theorem charge_constant_inner (W : Model Ω μ) :
    ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ = 2 * objective W := by
  rw [← weighted_charge_eq, weightedPairIntegral_one]
  unfold objective chargeKernel
  ring
theorem affine_edit_sign (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (E : AffineEdit W) (m : ℝ)
    (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0) :
    objective (E.model 1) - objective W - m * (density (E.model 1) - density W) ≤ 0 := by
  have hex : ∃ u, 0 < Variation.weightFirstVariation (adjacencyOperator W) u := by
    have hn : ∃ u, Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hregular (LinearMap.ext h)
    obtain ⟨u, hu⟩ := hn
    rcases lt_or_gt_of_ne hu with hu | hu
    · exact ⟨-u, by simpa using neg_pos.mpr hu⟩
    · exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hex
  let T₀ := adjacencyOperator W
  let T₁ := adjacencyOperator (E.model 1)
  let S₀ := chargeOperator W
  let S₁ := chargeOperator (E.model 1)
  let one := Lp.const 2 μ (1 : ℝ)
  let a := ⟪T₁ one, one⟫ - ⟪T₀ one, one⟫
  let b := Variation.weightFirstVariation T₀ u
  let c := Variation.weightFirstVariation T₁ u - Variation.weightFirstVariation T₀ u
  let d := Variation.weightSecondVariation T₀ u u
  let e := Variation.weightSecondVariation T₁ u u - Variation.weightSecondVariation T₀ u u
  let A := ⟪S₁ one, one⟫ - ⟪S₀ one, one⟫
  let B := Variation.weightFirstVariation S₀ u
  let C := Variation.weightFirstVariation S₁ u - Variation.weightFirstVariation S₀ u
  let D := Variation.weightSecondVariation S₀ u u
  let F := Variation.weightSecondVariation S₁ u u - Variation.weightSecondVariation S₀ u u
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεone : ε ≤ 1 := (div_le_one (by positivity : 0 < ‖u‖ + 1)).mpr (by linarith [norm_nonneg u])
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity : ‖u‖ + 1 ≠ 0)
  have hB : B = m * b := by
    have h := LinearMap.congr_fun hm u
    simpa only [LinearMap.smul_apply, smul_eq_mul] using h
  have hsign : A - m * a ≤ 0 := by
    apply Variation.edit_sign_of_local_max a b c d e A B C D F m hu hB ε hε
    intro τ s hτ hτε hs hroot
    let t : unitInterval := ⟨τ, hτ, (hτε.trans_le hεone).le⟩
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      have hpos := mul_pos hε (by norm_num : (0 : ℝ) < 1)
      nlinarith
    have hden := Variation.affine_weight_curve_expansion T₀ T₁
      (adjacencyOperator_symmetric W) (adjacencyOperator_symmetric (E.model 1)) u τ s
    have hcost := Variation.affine_weight_curve_expansion S₀ S₁
      (chargeOperator_symmetric W) (chargeOperator_symmetric (E.model 1)) u τ s
    have hden0 : ⟪adjacencyOperator (E.model t) (Variation.vertexWeight (s • u)),
        Variation.vertexWeight (s • u)⟫ = ⟪T₀ one, one⟫ := by
      rw [adjacencyOperator_affine]
      change ⟪(T₀ + τ • (T₁ - T₀)) (Variation.vertexWeight (s • u)),
        Variation.vertexWeight (s • u)⟫ = _
      change a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 = 0 at hroot
      change _ = a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 at hden
      linarith
    have := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative (s • u) hnorm) (Variation.vertexWeight_integral (s • u))
    have hfeas := feasible_reweight (E.model t) (E.feasible r hW.1 t) (s • u) hnorm
    have hd : density (reweight (E.model t) (s • u) hnorm) = density W := by
      have h := density_reweight (E.model t) (s • u) hnorm
      change density (reweight (E.model t) (s • u) hnorm) =
        Variation.weightedPairIntegral (adjacencyKernel (E.model t)) (Variation.vertexWeight (s • u)) / 2 at h
      rw [weighted_adjacency_eq, hden0] at h
      change _ = ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ / 2 at h
      rw [adjacency_constant_inner] at h
      linarith
    have hmax := hW.2 (weightedMeasure (μ := μ) (Variation.vertexWeight (s • u)))
      (withDensity_absolutelyContinuous _ _) (reweight (E.model t) (s • u) hnorm) hfeas hd
    have hc := objective_reweight (E.model t) (s • u) hnorm
    change objective (reweight (E.model t) (s • u) hnorm) =
      Variation.weightedPairIntegral (chargeKernel (E.model t)) (Variation.vertexWeight (s • u)) / 2 at hc
    rw [weighted_charge_eq, chargeOperator_affine] at hc
    change _ = ⟪(S₀ + τ • (S₁ - S₀)) (Variation.vertexWeight (s • u)),
      Variation.vertexWeight (s • u)⟫ / 2 at hc
    have hbase : ⟪S₀ one, one⟫ = 2 * objective W := charge_constant_inner W
    change _ = A * τ + (B + C * τ) * s + (D + F * τ) * s ^ 2 at hcost
    linarith
  change (⟪chargeOperator (E.model 1) (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ -
    ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) -
      m * (⟪adjacencyOperator (E.model 1) (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ -
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) ≤ 0 at hsign
  rw [charge_constant_inner, charge_constant_inner, adjacency_constant_inner, adjacency_constant_inner] at hsign
  nlinarith
end Erdos1017.CappedModel
end
end
-- CappedMixtureOperator
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
theorem bilinear_pairIntegral_mixture
    (K₀ : Ω → Ω → ℝ) (K : ι → Ω → Ω → ℝ) (Kt : Ω → Ω → ℝ) {B : ℝ}
    (hK₀ : AEStronglyMeasurable (fun p : Ω × Ω => K₀ p.1 p.2) (μ.prod μ))
    (hK : ∀ i, AEStronglyMeasurable (fun p : Ω × Ω => K i p.1 p.2) (μ.prod μ))
    (hB₀ : ∀ᵐ p ∂μ.prod μ, ‖K₀ p.1 p.2‖ ≤ B)
    (hB : ∀ i, ∀ᵐ p ∂μ.prod μ, ‖K i p.1 p.2‖ ≤ B)
    (c₀ : ℝ) (c : ι → ℝ) (hKt : ∀ x y, Kt x y = c₀ * K₀ x y + ∑ i, c i * K i x y)
    (f g : Lp ℝ 2 μ) :
    (∫ p : Ω × Ω, Kt p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ) =
      c₀ * (∫ p : Ω × Ω, K₀ p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ) +
        ∑ i, c i * (∫ p : Ω × Ω, K i p.1 p.2 * f p.2 * g p.1 ∂μ.prod μ) := by
  have h₀ := KernelOperator.integrable_bilinear hK₀ hB₀ f g
  have hi (i : ι) := KernelOperator.integrable_bilinear (hK i) (hB i) f g
  calc
    _ = ∫ p : Ω × Ω, c₀ * (K₀ p.1 p.2 * f p.2 * g p.1) +
        ∑ i, c i * (K i p.1 p.2 * f p.2 * g p.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [hKt]
      simp only [add_mul, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [integral_add (h₀.const_mul c₀) (integrable_finsetSum _ (fun i _ => (hi i).const_mul _)),
        integral_const_mul, integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
      simp only [integral_const_mul]
theorem adjacencyOperator_editMixture (W : Model Ω μ) (V : ι → Model Ω μ) (w : ι → NNReal)
    (hw : ∑ i, w i ≤ 1) :
    adjacencyOperator (editMixture W V w hw) =
      (1 - ∑ i, (w i : ℝ)) • adjacencyOperator W + ∑ i, (w i : ℝ) • adjacencyOperator (V i) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  simp only [adjacencyOperator, add_apply, sum_apply, smul_apply, inner_add_left,
    sum_inner, real_inner_smul_left, KernelOperator.operator_inner]
  apply bilinear_pairIntegral_mixture (adjacencyKernel W) (fun i => adjacencyKernel (V i))
    (adjacencyKernel (editMixture W V w hw)) (adjacencyKernel_measurable W)
    (fun i => adjacencyKernel_measurable (V i)) (adjacencyKernel_bound W)
    (fun i => adjacencyKernel_bound (V i))
  intro x y
  exact moment_editMixture W V w hw (x, y) _
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
theorem chargeOperator_editMixture (W : Model Ω μ) (V : ι → Model Ω μ) (w : ι → NNReal)
    (hw : ∑ i, w i ≤ 1) :
    chargeOperator (editMixture W V w hw) =
      (1 - ∑ i, (w i : ℝ)) • chargeOperator W + ∑ i, (w i : ℝ) • chargeOperator (V i) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  simp only [chargeOperator, add_apply, sum_apply, smul_apply, inner_add_left,
    sum_inner, real_inner_smul_left, KernelOperator.operator_inner]
  apply bilinear_pairIntegral_mixture (chargeKernel W) (fun i => chargeKernel (V i))
    (chargeKernel (editMixture W V w hw)) (chargeKernel_measurable W)
    (fun i => chargeKernel_measurable (V i)) (chargeKernel_bound W)
    (fun i => chargeKernel_bound (V i))
  intro x y
  exact moment_editMixture W V w hw (x, y) _
    CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
theorem weighted_competitor_lipschitz (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (V : Model Ω μ) (hV : Feasible r V) (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    ⟪chargeOperator V (Variation.vertexWeight f), Variation.vertexWeight f⟫ -
        ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ ≤
      3 * |⟪adjacencyOperator V (Variation.vertexWeight f), Variation.vertexWeight f⟫ -
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫| := by
  have := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  have he := objective_le_max_add_three_density W hW
    (weightedMeasure (μ := μ) (Variation.vertexWeight f)) (withDensity_absolutelyContinuous _ _)
    (reweight V f hf) (feasible_reweight V hV f hf)
  have hd := density_reweight V f hf
  have hc := objective_reweight V f hf
  change density (reweight V f hf) =
    Variation.weightedPairIntegral (adjacencyKernel V) (Variation.vertexWeight f) / 2 at hd
  change objective (reweight V f hf) =
    Variation.weightedPairIntegral (chargeKernel V) (Variation.vertexWeight f) / 2 at hc
  rw [weighted_adjacency_eq] at hd
  rw [weighted_charge_eq] at hc
  rw [hd, hc] at he
  have hden : density W = ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ / 2 := by
    rw [adjacency_constant_inner]
    ring
  have hcost : objective W = ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ / 2 := by
    rw [charge_constant_inner]
    ring
  rw [hden, hcost, ← sub_div, abs_div] at he
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  linarith
end Erdos1017.CappedModel
end
end
-- QuadraticMixtureLimit
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.Variation
variable {ι : Type*} [Fintype ι]
theorem finite_mixture_curve_identity (a b l q : ι → ℝ) (B Q t : ℝ) :
    (1 - ∑ i, t ^ 2 * (a i) ^ 2) * (B + Q * t ^ 2) +
        (∑ i, t ^ 2 * (a i) ^ 2 * (b i + l i * t + q i * t ^ 2)) - B =
      t ^ 2 * (Q + ∑ i, (a i) ^ 2 * ((b i - B) + l i * t + (q i - Q) * t ^ 2)) := by
  have hi (i : ι) : b i + l i * t + q i * t ^ 2 =
      (B + Q * t ^ 2) + ((b i - B) + l i * t + (q i - Q) * t ^ 2) := by ring
  have hsum : (∑ i, t ^ 2 * (a i) ^ 2 * (b i + l i * t + q i * t ^ 2)) =
      (∑ i, t ^ 2 * (a i) ^ 2) * (B + Q * t ^ 2) +
        t ^ 2 * ∑ i, (a i) ^ 2 * ((b i - B) + l i * t + (q i - Q) * t ^ 2) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hi]
    ring
  rw [hsum]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def mixtureCurveQuotient (T₀ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (T : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (f : WeightDirections μ) (a : ι → ℝ) (t : ℝ) : ℝ :=
  weightSecondVariation T₀ f f + ∑ i, (a i) ^ 2 *
    ((⟪T i (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ -
      ⟪T₀ (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) +
      weightFirstVariation (T i) f * t +
      (weightSecondVariation (T i) f f - weightSecondVariation T₀ f f) * t ^ 2)
theorem mixtureCurveQuotient_continuous (T₀ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (T : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (f : WeightDirections μ) (a : ι → ℝ) :
    Continuous (mixtureCurveQuotient T₀ T f a) := by
  unfold mixtureCurveQuotient
  fun_prop
theorem mixture_weight_curve_expansion (T₀ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (T : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT₀ : T₀.toLinearMap.IsSymmetric) (hT : ∀ i, (T i).toLinearMap.IsSymmetric)
    (hfirst : weightFirstVariation T₀ = 0) (f : WeightDirections μ) (a : ι → ℝ) (t : ℝ) :
    ⟪((1 - ∑ i, t ^ 2 * (a i) ^ 2) • T₀ + ∑ i, (t ^ 2 * (a i) ^ 2) • T i)
        (vertexWeight (t • f)), vertexWeight (t • f)⟫ -
        ⟪T₀ (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ =
      t ^ 2 * mixtureCurveQuotient T₀ T f a t := by
  simp only [add_apply, sum_apply, smul_apply, inner_add_left, sum_inner, real_inner_smul_left]
  simp_rw [weight_curve_expansion T₀ hT₀, fun i => weight_curve_expansion (T i) (hT i),
    hfirst, LinearMap.zero_apply, zero_mul, add_zero]
  exact finite_mixture_curve_identity a
    (fun i => ⟪T i (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫)
    (fun i => weightFirstVariation (T i) f) (fun i => weightSecondVariation (T i) f f)
    _ _ t
end Erdos1017.Variation
end
end
-- QuadraticEditDirections
section
noncomputable section
namespace Erdos1017.Variation
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
def editDiagonal (a : ι → ℝ) : LinearMap.BilinForm ℝ (ι →₀ ℝ) :=
  Finsupp.lsum ℝ (fun i => LinearMap.toSpanSingleton ℝ ((ι →₀ ℝ) →ₗ[ℝ] ℝ)
    (a i • (Finsupp.lapply i : (ι →₀ ℝ) →ₗ[ℝ] ℝ)))
theorem editDiagonal_apply (a : ι → ℝ) (r s : ι →₀ ℝ) :
    editDiagonal a r s = r.sum (fun i t => a i * t * s i) := by
  classical
  simp only [editDiagonal, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
def withEditDirections (A : LinearMap.BilinForm ℝ E) (a : ι → ℝ) :
    LinearMap.BilinForm ℝ (E × (ι →₀ ℝ)) :=
  A.compl₁₂ (LinearMap.fst ℝ E (ι →₀ ℝ)) (LinearMap.fst ℝ E (ι →₀ ℝ)) +
    (editDiagonal a).compl₁₂ (LinearMap.snd ℝ E (ι →₀ ℝ)) (LinearMap.snd ℝ E (ι →₀ ℝ))
theorem withEditDirections_self (A : LinearMap.BilinForm ℝ E) (a : ι → ℝ)
    (x : E) (r : ι →₀ ℝ) :
    withEditDirections A a (x, r) (x, r) = A x x + r.sum (fun i t => a i * t ^ 2) := by
  change A x x + editDiagonal a r r = _
  rw [editDiagonal_apply]
  congr 1
  apply Finsupp.sum_congr
  intro i _
  ring
theorem exists_multiplier_with_edits
    (A B : LinearMap.BilinForm ℝ E) (a b : ι → ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ (x : E) (r : ι →₀ ℝ),
      B x x + r.sum (fun i t => b i * t ^ 2) ≤
        L * |A x x + r.sum (fun i t => a i * t ^ 2)|) :
    ∃ m : ℝ, -L ≤ m ∧ m ≤ L ∧
      (∀ x, B x x + m * A x x ≤ 0) ∧ (∀ i, b i + m * a i ≤ 0) := by
  have h : ∀ z : E × (ι →₀ ℝ),
      withEditDirections B b z z ≤ L * |withEditDirections A a z z| := by
    rintro ⟨x, r⟩
    simpa only [withEditDirections_self] using hbound x r
  obtain ⟨m, hmlo, hmhi, hm⟩ := exists_bounded_quadratic_multiplier
    (withEditDirections A a) (withEditDirections B b) L hL h
  refine ⟨m, hmlo, hmhi, ?_, ?_⟩
  · intro x
    have h := hm (x, 0)
    simpa [withEditDirections_self] using h
  · intro i
    have h := hm (0, Finsupp.single i 1)
    simpa [withEditDirections_self, Finsupp.sum_single_index] using h
end Erdos1017.Variation
end
end
-- CappedSingularMixedVariation
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem singular_charge_firstVariation_zero (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0) :
    Variation.weightFirstVariation (chargeOperator W) = 0 := by
  apply (Variation.weightFirstVariation_eq_zero_iff _
    (KernelOperator.operator_range_bounded _ _ _ _ (Lp.const 2 μ (1 : ℝ)))).mpr
  apply Variation.stationary_of_singular_weight_comparison (adjacencyOperator W) (chargeOperator W)
    (adjacencyOperator_symmetric W) (chargeOperator_symmetric W)
    (KernelOperator.operator_range_bounded _ _ _ _ (Lp.const 2 μ (1 : ℝ))) hsingular 3 1 (by norm_num)
  intro f hf
  have h := weight_lipschitz_max W hW f hf
  change Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight f) -
      Variation.weightedPairIntegral (chargeKernel W) (Lp.const 2 μ (1 : ℝ)) ≤
    3 * |Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight f) -
      Variation.weightedPairIntegral (adjacencyKernel W) (Lp.const 2 μ (1 : ℝ))| at h
  simpa only [weighted_charge_eq, weighted_adjacency_eq] using h
variable [Fintype ι]
theorem singular_finite_edit_bound (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0)
    (V : ι → Model Ω μ) (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p)
    (f : Variation.WeightDirections μ) (a : ι → ℝ) :
    Variation.weightSecondVariation (chargeOperator W) f f +
        ∑ i, (a i) ^ 2 * (2 * (objective (V i) - objective W)) ≤
      3 * |Variation.weightSecondVariation (adjacencyOperator W) f f +
        ∑ i, (a i) ^ 2 * (2 * (density (V i) - density W))| := by
  let TA := adjacencyOperator W
  let TY := chargeOperator W
  let A := fun i => adjacencyOperator (V i)
  let Y := fun i => chargeOperator (V i)
  let D := Variation.mixtureCurveQuotient TA A f a
  let C := Variation.mixtureCurveQuotient TY Y f a
  have hyzero := singular_charge_firstVariation_zero W hW hsingular
  have hD := Variation.mixtureCurveQuotient_continuous TA A f a
  have hC := Variation.mixtureCurveQuotient_continuous TY Y f a
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • f‖ < 1 := by
    have hc : ContinuousAt (fun t : ℝ => ‖t • f‖) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by norm_num))
  have hmass : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 * ∑ i, (a i) ^ 2 < 1 := by
    have hc : ContinuousAt (fun t : ℝ => t ^ 2 * ∑ i, (a i) ^ 2) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by norm_num))
  have hlim : Tendsto (fun t => C t - 3 * |D t|) (𝓝[>] (0 : ℝ)) (𝓝 (C 0 - 3 * |D 0|)) :=
    (hC.continuousAt.sub (continuousAt_const.mul hD.continuousAt.abs)).tendsto.mono_left nhdsWithin_le_nhds
  have hle : C 0 - 3 * |D 0| ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds,
      hmass.filter_mono nhdsWithin_le_nhds] with t ht hnorm hmass
    let E := squaredEditMixture W V a (t ^ 2) (sq_nonneg t) hmass.le
    have hfeas := feasible_squaredEditMixture W V a (t ^ 2) (sq_nonneg t) hmass.le hV hW.1
    have hcomp := weighted_competitor_lipschitz W hW E hfeas (t • f) hnorm
    have hc (i : ι) : (editAmplitudeWeights a (t ^ 2) (sq_nonneg t) i : ℝ) = t ^ 2 * (a i) ^ 2 := rfl
    have hAop : adjacencyOperator E =
        (1 - ∑ i, t ^ 2 * (a i) ^ 2) • TA + ∑ i, (t ^ 2 * (a i) ^ 2) • A i := by
      rw [show E = editMixture W V _ _ from rfl, adjacencyOperator_editMixture]
      simp only [hc]
      rfl
    have hYop : chargeOperator E =
        (1 - ∑ i, t ^ 2 * (a i) ^ 2) • TY + ∑ i, (t ^ 2 * (a i) ^ 2) • Y i := by
      rw [show E = editMixture W V _ _ from rfl, chargeOperator_editMixture]
      simp only [hc]
      rfl
    rw [hAop, hYop,
      Variation.mixture_weight_curve_expansion TY Y (chargeOperator_symmetric W)
        (fun i => chargeOperator_symmetric (V i)) hyzero,
      Variation.mixture_weight_curve_expansion TA A (adjacencyOperator_symmetric W)
        (fun i => adjacencyOperator_symmetric (V i)) hsingular] at hcomp
    change t ^ 2 * C t ≤ 3 * |t ^ 2 * D t| at hcomp
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at hcomp
    have hcancel : C t ≤ 3 * |D t| := (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp (by
      nlinarith [hcomp] : t ^ 2 * C t ≤ t ^ 2 * (3 * |D t|))
    linarith
  dsimp only [C, D, Variation.mixtureCurveQuotient, TA, TY, A, Y] at hle
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    charge_constant_inner, adjacency_constant_inner] at hle
  simpa only [← mul_sub] using sub_nonpos.mp hle
omit [Fintype ι] in
theorem singular_finsupp_edit_bound (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0)
    (V : ι → Model Ω μ) (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p)
    (f : Variation.WeightDirections μ) (a : ι →₀ ℝ) :
    Variation.weightSecondVariation (chargeOperator W) f f +
        a.sum (fun i t => (2 * (objective (V i) - objective W)) * t ^ 2) ≤
      3 * |Variation.weightSecondVariation (adjacencyOperator W) f f +
        a.sum (fun i t => (2 * (density (V i) - density W)) * t ^ 2)| := by
  classical
  have h := singular_finite_edit_bound W hW hsingular
    (fun i : a.support => V i) (fun i => hV i) f (fun i : a.support => a i)
  rw [Finset.sum_coe_sort a.support (fun i => (a i) ^ 2 * (2 * (objective (V i) - objective W))),
    Finset.sum_coe_sort a.support (fun i => (a i) ^ 2 * (2 * (density (V i) - density W)))] at h
  simpa only [Finsupp.sum, mul_comm] using h
omit [Fintype ι] in
theorem exists_singular_multiplier_with_edits (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0)
    (V : ι → Model Ω μ) (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p) :
    ∃ m : ℝ, -3 ≤ m ∧ m ≤ 3 ∧
      (∀ f : Variation.WeightDirections μ,
        Variation.weightSecondVariation (chargeOperator W) f f -
          m * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ 0) ∧
      (∀ i, objective (V i) - objective W - m * (density (V i) - density W) ≤ 0) := by
  obtain ⟨ell, hlo, hhi, hweight, hedit⟩ := Variation.exists_multiplier_with_edits
    (Variation.weightSecondVariation (adjacencyOperator W))
    (Variation.weightSecondVariation (chargeOperator W))
    (fun i => 2 * (density (V i) - density W))
    (fun i => 2 * (objective (V i) - objective W)) 3 (by norm_num)
    (singular_finsupp_edit_bound W hW hsingular V hV)
  refine ⟨-ell, by linarith, by linarith, ?_, ?_⟩
  · intro f
    have h := hweight f
    nlinarith
  · intro i
    have h := hedit i
    nlinarith
end Erdos1017.CappedModel
end
end
-- CappedShiftedMoment
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def shiftedColor (m : ℝ) (c : CappedColor) : ℝ :=
  CappedColor.charge c - m * CappedColor.adjacency c
theorem continuous_shiftedColor (m : ℝ) : Continuous (shiftedColor m) := by
  unfold shiftedColor CappedColor.adjacency CappedColor.charge
  fun_prop
@[simp] theorem shiftedColor_absent (m : ℝ) : shiftedColor m CappedColor.absent = 0 := by
  simp [shiftedColor]
theorem shiftedColor_norm_le (m : ℝ) (c : CappedColor) : ‖shiftedColor m c‖ ≤ 3 + ‖m‖ := by
  have hy : ‖CappedColor.charge c‖ ≤ 3 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(CappedColor.charge_mem c).1, (CappedColor.charge_mem c).2.trans (by norm_num)⟩
  have ha : ‖CappedColor.adjacency c‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
    exact (CappedColor.adjacency_mem c).2
  exact (norm_sub_le _ _).trans (by
    rw [norm_mul]
    nlinarith [norm_nonneg m])
def shiftedMoment (W : Model Ω μ) (m : ℝ) : Ω × Ω → ℝ := W.moment (shiftedColor m)
theorem shiftedMoment_eq (W : Model Ω μ) (m : ℝ) (p : Ω × Ω) :
    shiftedMoment W m p = W.moment CappedColor.charge p - m * W.moment CappedColor.adjacency p := by
  unfold shiftedMoment DecoratedKernel.moment shiftedColor
  rw [integral_sub (f := CappedColor.charge) (g := fun c => m * CappedColor.adjacency c)
    (integrable_color_charge W p) ((integrable_color_adjacency W p).const_mul m), integral_const_mul]
theorem shiftedMoment_symm (W : Model Ω μ) (m : ℝ) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p.swap = shiftedMoment W m p :=
  W.moment_symm (shiftedColor m)
theorem shiftedMoment_supportInsert (W : Model Ω μ) (m : ℝ) (t : unitInterval) (p : Ω × Ω) :
    shiftedMoment (supportInsert W t) m p =
      presentFactor (W.moment CappedColor.adjacency p) t * shiftedMoment W m p :=
  moment_supportInsert_of_absent_zero W t p _ (shiftedColor_absent m)
open scoped Classical in
theorem shiftedMoment_maskedThin (W : Model Ω μ) (m : ℝ) (t : unitInterval) (s : Set (Ω × Ω))
    (hs : MeasurableSet s) (hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s) (p : Ω × Ω) :
    shiftedMoment (maskedThin W t s hs hsym) m p =
      if p ∈ s then (1 - (t : ℝ)) * shiftedMoment W m p else shiftedMoment W m p :=
  moment_maskedThin W t s hs hsym p _ (continuous_shiftedColor m).measurable.stronglyMeasurable
    (shiftedColor_absent m) (3 + ‖m‖) (shiftedColor_norm_le m)
variable [IsProbabilityMeasure μ]
theorem integrable_shiftedMoment (W : Model Ω μ) (m : ℝ) :
    Integrable (shiftedMoment W m) (μ.prod μ) :=
  integrable_bounded_moment W _ (continuous_shiftedColor m).measurable.stronglyMeasurable
    (3 + ‖m‖) (shiftedColor_norm_le m)
theorem integral_shiftedMoment (W : Model Ω μ) (m : ℝ) :
    (∫ p, shiftedMoment W m p ∂μ.prod μ) = 2 * (objective W - m * density W) := by
  have hy := integrable_bounded_moment W CappedColor.charge
    CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1, (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
  have ha := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  simp_rw [shiftedMoment_eq]
  rw [integral_sub (f := W.moment CappedColor.charge)
    (g := fun p => m * W.moment CappedColor.adjacency p) hy (ha.const_mul m), integral_const_mul]
  unfold objective density
  ring
theorem shifted_gain_eq_integral (W V : Model Ω μ) (m : ℝ) :
    objective V - objective W - m * (density V - density W) =
      (∫ p, shiftedMoment V m p - shiftedMoment W m p ∂μ.prod μ) / 2 := by
  rw [integral_sub (integrable_shiftedMoment V m) (integrable_shiftedMoment W m),
    integral_shiftedMoment, integral_shiftedMoment]
  ring
end Erdos1017.CappedModel
end
end
-- CappedRegularEdgeSigns
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem regular_shiftedMoment_nonnegative (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p := by
  classical
  let s := {p : Ω × Ω | shiftedMoment W m p < 0}
  have hs : MeasurableSet s := measurableSet_lt
    (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
    measurable_const
  have hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    change shiftedMoment W m p.swap < 0 ↔ shiftedMoment W m p < 0
    rw [hp]
  have hg := affine_edit_sign W hW (maskedThinningEdit W s hs hsym) m hm hregular
  change objective (maskedThin W 1 s hs hsym) - objective W -
    m * (density (maskedThin W 1 s hs hsym) - density W) ≤ 0 at hg
  rw [shifted_gain_eq_integral] at hg
  have hdiff (p : Ω × Ω) :
      shiftedMoment (maskedThin W 1 s hs hsym) m p - shiftedMoment W m p =
        -s.indicator (shiftedMoment W m) p := by
    rw [shiftedMoment_maskedThin]
    by_cases hp : p ∈ s <;> simp [hp]
  have heq : (∫ p, shiftedMoment (maskedThin W 1 s hs hsym) m p - shiftedMoment W m p ∂μ.prod μ) =
      -(∫ p, s.indicator (shiftedMoment W m) p ∂μ.prod μ) := by
    simp_rw [hdiff]
    exact integral_neg _
  rw [heq] at hg
  have hnonneg : 0 ≤ ∫ p, s.indicator (shiftedMoment W m) p ∂μ.prod μ := by linarith
  have hpoint (p : Ω × Ω) : s.indicator (shiftedMoment W m) p ≤ 0 := by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp]
      exact le_of_lt hp
    · rw [Set.indicator_of_notMem hp]
  have hzint : (∫ p, s.indicator (shiftedMoment W m) p ∂μ.prod μ) = 0 :=
    le_antisymm (integral_nonpos hpoint) hnonneg
  have hz : ∀ᵐ p ∂μ.prod μ, -s.indicator (shiftedMoment W m) p = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun p => neg_nonneg.mpr (hpoint p))
      ((integrable_shiftedMoment W m).indicator hs).neg).mp
    rw [integral_neg, hzint, neg_zero]
  filter_upwards [hz] with p hp
  by_contra hneg
  have hmem : p ∈ s := lt_of_not_ge hneg
  rw [Set.indicator_of_mem hmem] at hp
  linarith
theorem presentFactor_one_ge_one (a : ℝ) (ha : a ∈ Icc 0 1) : 1 ≤ presentFactor a 1 := by
  unfold presentFactor
  split_ifs with h
  · norm_num
    simpa only [one_div] using (one_le_div h).mpr ha.2
  · norm_num
theorem regular_shiftedMoment_complementary (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0) :
    ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0 := by
  have hg := affine_edit_sign W hW (supportInsertionEdit W) m hm hregular
  change objective (supportInsert W 1) - objective W -
    m * (density (supportInsert W 1) - density W) ≤ 0 at hg
  rw [shifted_gain_eq_integral] at hg
  have hnonpos : (∫ p, shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p ∂μ.prod μ) ≤ 0 := by
    linarith
  have hdelta : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p := by
    filter_upwards [regular_shiftedMoment_nonnegative W hW m hm hregular] with p hp
    rw [shiftedMoment_supportInsert]
    have hf := presentFactor_one_ge_one _ (adjacency_moment_mem W p)
    nlinarith
  have hzint : (∫ p, shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p ∂μ.prod μ) = 0 :=
    le_antisymm hnonpos (integral_nonneg_of_ae hdelta)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hdelta
    ((integrable_shiftedMoment (supportInsert W 1) m).sub (integrable_shiftedMoment W m))).mp hzint
  filter_upwards [hz] with p hp
  change shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p = 0 at hp
  rw [shiftedMoment_supportInsert] at hp
  by_cases hA : 0 < W.moment CappedColor.adjacency p
  · have hf : presentFactor (W.moment CappedColor.adjacency p) 1 *
        W.moment CappedColor.adjacency p = 1 := by
      simp only [presentFactor, hA, ↓reduceIte]
      change ((W.moment CappedColor.adjacency p + 1 * (1 - W.moment CappedColor.adjacency p)) /
        W.moment CappedColor.adjacency p) * W.moment CappedColor.adjacency p = 1
      rw [div_mul_cancel₀ _ hA.ne']
      ring
    calc
      _ = W.moment CappedColor.adjacency p *
          (presentFactor (W.moment CappedColor.adjacency p) 1 * shiftedMoment W m p - shiftedMoment W m p) := by
        rw [mul_sub]
        have heq : W.moment CappedColor.adjacency p *
            (presentFactor (W.moment CappedColor.adjacency p) 1 * shiftedMoment W m p) = shiftedMoment W m p := by
          calc
            _ = (presentFactor (W.moment CappedColor.adjacency p) 1 * W.moment CappedColor.adjacency p) *
                shiftedMoment W m p := by ring
            _ = _ := by rw [hf, one_mul]
        rw [heq]
        ring
      _ = 0 := by rw [hp, mul_zero]
  · have hzero := le_antisymm (not_lt.mp hA) (adjacency_moment_mem W p).1
    rw [shiftedMoment_eq, charge_moment_of_adjacency_zero W p hzero, hzero]
    ring
theorem regular_multiplier_bounds (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) : -3 ≤ m ∧ m ≤ 1 := by
  have hdel := affine_edit_sign W hW (thinningEdit W) m hm hregular
  change objective (thin W 1) - objective W - m * (density (thin W 1) - density W) ≤ 0 at hdel
  rw [objective_thin, density_thin] at hdel
  norm_num at hdel
  have hins := affine_edit_sign W hW (sprinklingEdit W) m hm hregular
  change objective (sprinkle W 1) - objective W - m * (density (sprinkle W 1) - density W) ≤ 0 at hins
  rw [objective_sprinkle, density_sprinkle] at hins
  norm_num at hins
  constructor
  · by_contra h
    have hmneg : m + 3 < 0 := by linarith
    have hp := mul_neg_of_neg_of_pos hmneg (sub_pos.mpr hdhalf)
    nlinarith
  · by_contra h
    have hmpos : 0 < m - 1 := by linarith
    have hp := mul_pos hmpos hd0
    nlinarith [objective_le_density W]
end Erdos1017.CappedModel
end
end
-- CappedEdgeSignConsequences
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
def HasEditSigns {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (W : Model Ω μ) (m : ℝ) : Prop :=
  ∀ V : Model Ω μ, (∀ p, V.kernel p ≪ (editEnvelope W).kernel p) →
    objective V - objective W - m * (density V - density W) ≤ 0
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem shiftedMoment_nonnegative_of_editSigns (W : Model Ω μ) (m : ℝ) (hsigns : HasEditSigns W m) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p := by
  classical
  let s := {p : Ω × Ω | shiftedMoment W m p < 0}
  have hs : MeasurableSet s := measurableSet_lt
    (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
    measurable_const
  have hsym : ∀ᵐ p ∂μ.prod μ, p.swap ∈ s ↔ p ∈ s := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    change shiftedMoment W m p.swap < 0 ↔ shiftedMoment W m p < 0
    rw [hp]
  have hg := hsigns (maskedThin W 1 s hs hsym)
    (maskedThin_absolutelyContinuous_editEnvelope W 1 s hs hsym)
  change objective (maskedThin W 1 s hs hsym) - objective W -
    m * (density (maskedThin W 1 s hs hsym) - density W) ≤ 0 at hg
  rw [shifted_gain_eq_integral] at hg
  have hdiff (p : Ω × Ω) :
      shiftedMoment (maskedThin W 1 s hs hsym) m p - shiftedMoment W m p =
        -s.indicator (shiftedMoment W m) p := by
    rw [shiftedMoment_maskedThin]
    by_cases hp : p ∈ s <;> simp [hp]
  have heq : (∫ p, shiftedMoment (maskedThin W 1 s hs hsym) m p - shiftedMoment W m p ∂μ.prod μ) =
      -(∫ p, s.indicator (shiftedMoment W m) p ∂μ.prod μ) := by
    simp_rw [hdiff]
    exact integral_neg _
  rw [heq] at hg
  have hnonneg : 0 ≤ ∫ p, s.indicator (shiftedMoment W m) p ∂μ.prod μ := by linarith
  have hpoint (p : Ω × Ω) : s.indicator (shiftedMoment W m) p ≤ 0 := by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp]
      exact le_of_lt hp
    · rw [Set.indicator_of_notMem hp]
  have hzint : (∫ p, s.indicator (shiftedMoment W m) p ∂μ.prod μ) = 0 :=
    le_antisymm (integral_nonpos hpoint) hnonneg
  have hz : ∀ᵐ p ∂μ.prod μ, -s.indicator (shiftedMoment W m) p = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun p => neg_nonneg.mpr (hpoint p))
      ((integrable_shiftedMoment W m).indicator hs).neg).mp
    rw [integral_neg, hzint, neg_zero]
  filter_upwards [hz] with p hp
  by_contra hneg
  have hmem : p ∈ s := lt_of_not_ge hneg
  rw [Set.indicator_of_mem hmem] at hp
  linarith
theorem shiftedMoment_complementary_of_editSigns (W : Model Ω μ) (m : ℝ) (hsigns : HasEditSigns W m) :
    ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0 := by
  have hg := hsigns (supportInsert W 1) (supportInsert_absolutelyContinuous_editEnvelope W 1)
  change objective (supportInsert W 1) - objective W -
    m * (density (supportInsert W 1) - density W) ≤ 0 at hg
  rw [shifted_gain_eq_integral] at hg
  have hnonpos : (∫ p, shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p ∂μ.prod μ) ≤ 0 := by
    linarith
  have hdelta : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p := by
    filter_upwards [shiftedMoment_nonnegative_of_editSigns W m hsigns] with p hp
    rw [shiftedMoment_supportInsert]
    have hf := presentFactor_one_ge_one _ (adjacency_moment_mem W p)
    nlinarith
  have hzint : (∫ p, shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p ∂μ.prod μ) = 0 :=
    le_antisymm hnonpos (integral_nonneg_of_ae hdelta)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hdelta
    ((integrable_shiftedMoment (supportInsert W 1) m).sub (integrable_shiftedMoment W m))).mp hzint
  filter_upwards [hz] with p hp
  change shiftedMoment (supportInsert W 1) m p - shiftedMoment W m p = 0 at hp
  rw [shiftedMoment_supportInsert] at hp
  by_cases hA : 0 < W.moment CappedColor.adjacency p
  · have hf : presentFactor (W.moment CappedColor.adjacency p) 1 *
        W.moment CappedColor.adjacency p = 1 := by
      simp only [presentFactor, hA, ↓reduceIte]
      change ((W.moment CappedColor.adjacency p + 1 * (1 - W.moment CappedColor.adjacency p)) /
        W.moment CappedColor.adjacency p) * W.moment CappedColor.adjacency p = 1
      rw [div_mul_cancel₀ _ hA.ne']
      ring
    calc
      _ = W.moment CappedColor.adjacency p *
          (presentFactor (W.moment CappedColor.adjacency p) 1 * shiftedMoment W m p - shiftedMoment W m p) := by
        rw [mul_sub]
        have heq : W.moment CappedColor.adjacency p *
            (presentFactor (W.moment CappedColor.adjacency p) 1 * shiftedMoment W m p) = shiftedMoment W m p := by
          calc
            _ = (presentFactor (W.moment CappedColor.adjacency p) 1 * W.moment CappedColor.adjacency p) *
                shiftedMoment W m p := by ring
            _ = _ := by rw [hf, one_mul]
        rw [heq]
        ring
      _ = 0 := by rw [hp, mul_zero]
  · have hzero := le_antisymm (not_lt.mp hA) (adjacency_moment_mem W p).1
    rw [shiftedMoment_eq, charge_moment_of_adjacency_zero W p hzero, hzero]
    ring
theorem multiplier_bounds_of_editSigns (W : Model Ω μ) (m : ℝ) (hsigns : HasEditSigns W m)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) : -3 ≤ m ∧ m ≤ 1 := by
  have hdel := hsigns (thin W 1) (thin_absolutelyContinuous_editEnvelope W 1)
  change objective (thin W 1) - objective W - m * (density (thin W 1) - density W) ≤ 0 at hdel
  rw [objective_thin, density_thin] at hdel
  norm_num at hdel
  have hins := hsigns (sprinkle W 1) (sprinkle_absolutelyContinuous_editEnvelope W 1)
  change objective (sprinkle W 1) - objective W - m * (density (sprinkle W 1) - density W) ≤ 0 at hins
  rw [objective_sprinkle, density_sprinkle] at hins
  norm_num at hins
  constructor
  · by_contra h
    have hmneg : m + 3 < 0 := by linarith
    have hp := mul_neg_of_neg_of_pos hmneg (sub_pos.mpr hdhalf)
    nlinarith
  · by_contra h
    have hmpos : 0 < m - 1 := by linarith
    have hp := mul_pos hmpos hd0
    nlinarith [objective_le_density W]
end Erdos1017.CappedModel
end
end
-- CappedMultilinearMoments
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def colorPolynomial (c : ι → CappedColor) : ℝ :=
  ((∑ i, CappedColor.charge (c i)) - 1) * ∏ i, CappedColor.adjacency (c i)
def colorViolation (c : ι → CappedColor) : ℝ :=
  max ((∑ i, CappedColor.charge (c i)) - 1) 0 * ∏ i, CappedColor.adjacency (c i)
open scoped Classical in
def mixedProduct (i : ι) (c : ι → CappedColor) : ℝ :=
  ∏ j, if j = i then CappedColor.charge (c j) else CappedColor.adjacency (c j)
omit [DecidableEq ι] in
theorem continuous_colorPolynomial : Continuous (colorPolynomial : (ι → CappedColor) → ℝ) := by
  unfold colorPolynomial CappedColor.adjacency CappedColor.charge
  fun_prop
omit [DecidableEq ι] in
theorem continuous_colorViolation : Continuous (colorViolation : (ι → CappedColor) → ℝ) := by
  unfold colorViolation CappedColor.adjacency CappedColor.charge
  fun_prop
theorem continuous_mixedProduct (i : ι) : Continuous (mixedProduct i : (ι → CappedColor) → ℝ) := by
  classical
  unfold mixedProduct CappedColor.adjacency CappedColor.charge
  apply continuous_finsetProd
  intro j _
  by_cases hji : j = i <;> simp only [hji, ↓reduceIte] <;> fun_prop
theorem charge_mul_adjacency (c : CappedColor) :
    CappedColor.charge c * CappedColor.adjacency c = CappedColor.charge c := by
  by_cases hc : CappedColor.adjacency c = 1
  · simp [hc]
  · rw [color_eq_absent_of_not_present c hc]
    simp
theorem prod_replace_one (a b : ι → ℝ) (i : ι) :
    (∏ j, if j = i then b j else a j) = b i * ∏ j ∈ Finset.univ.erase i, a j := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then b j else a j) (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]
theorem colorPolynomial_eq (c : ι → CappedColor) :
    colorPolynomial c = (∑ i, mixedProduct i c) - ∏ i, CappedColor.adjacency (c i) := by
  classical
  unfold colorPolynomial
  rw [sub_mul, Finset.sum_mul, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mixedProduct, prod_replace_one]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => CappedColor.adjacency (c j)) (Finset.mem_univ i)]
  rw [← mul_assoc, charge_mul_adjacency]
theorem integral_mixedProduct (ρ : ι → Measure CappedColor) [∀ i, IsProbabilityMeasure (ρ i)] (i : ι) :
    (∫ c, mixedProduct i c ∂Measure.pi ρ) =
      (∫ c, CappedColor.charge c ∂ρ i) *
        ∏ j ∈ Finset.univ.erase i, ∫ c, CappedColor.adjacency c ∂ρ j := by
  classical
  unfold mixedProduct
  rw [integral_fintype_prod_eq_prod (fun j (c : CappedColor) =>
    if j = i then CappedColor.charge c else CappedColor.adjacency c)]
  have hpoint (j : ι) : (∫ c, (if j = i then CappedColor.charge c else CappedColor.adjacency c) ∂ρ j) =
      if j = i then (∫ c, CappedColor.charge c ∂ρ j) else ∫ c, CappedColor.adjacency c ∂ρ j := by
    by_cases hji : j = i <;> simp [hji]
  simp_rw [hpoint]
  exact prod_replace_one _ _ i
theorem integral_colorPolynomial (ρ : ι → Measure CappedColor) [∀ i, IsProbabilityMeasure (ρ i)] :
    (∫ c, colorPolynomial c ∂Measure.pi ρ) =
      (∑ i, (∫ c, CappedColor.charge c ∂ρ i) *
        ∏ j ∈ Finset.univ.erase i, ∫ c, CappedColor.adjacency c ∂ρ j) -
      ∏ i, ∫ c, CappedColor.adjacency c ∂ρ i := by
  classical
  have hm (i : ι) : Integrable (mixedProduct i) (Measure.pi ρ) :=
    (continuous_mixedProduct i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : Integrable (fun c : ι → CappedColor => ∏ i, CappedColor.adjacency (c i)) (Measure.pi ρ) := by
    have hcont : Continuous (fun c : ι → CappedColor => ∏ i, CappedColor.adjacency (c i)) := by unfold CappedColor.adjacency; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [colorPolynomial_eq]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => hm i)) ha,
    integral_finsetSum _ (fun i _ => hm i)]
  simp_rw [integral_mixedProduct]
  rw [integral_fintype_prod_eq_prod]
omit [DecidableEq ι] in
theorem colorPolynomial_le_violation (c : ι → CappedColor) : colorPolynomial c ≤ colorViolation c :=
  mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.prod_nonneg (fun i _ => (CappedColor.adjacency_mem (c i)).1))
omit [DecidableEq ι] in
theorem integral_colorPolynomial_nonpos (ρ : ι → Measure CappedColor)
    [∀ i, IsProbabilityMeasure (ρ i)] (hρ : ∀ᵐ c ∂Measure.pi ρ, colorViolation c = 0) :
    (∫ c, colorPolynomial c ∂Measure.pi ρ) ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [hρ] with c hc
  exact (colorPolynomial_le_violation c).trans_eq hc
omit [DecidableEq ι] in
theorem deterministic_color_expressions (c : ι → CappedColor) (z : ι → ℝ)
    (hc : ∀ i, CappedColor.charge (c i) = z i * CappedColor.adjacency (c i)) :
    colorPolynomial c = ((∑ i, z i) - 1) * ∏ i, CappedColor.adjacency (c i) ∧
      colorViolation c = max ((∑ i, z i) - 1) 0 * ∏ i, CappedColor.adjacency (c i) := by
  classical
  by_cases hz : ∃ i, CappedColor.adjacency (c i) = 0
  · obtain ⟨i, hi⟩ := hz
    have hp : (∏ j, CappedColor.adjacency (c j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp only [colorPolynomial, colorViolation, hp, mul_zero, and_self]
  · have ha (i : ι) : CappedColor.adjacency (c i) = 1 :=
      (CappedColor.adjacency_eq_zero_or_one (c i)).resolve_left (fun hi => hz ⟨i, hi⟩)
    have hy (i : ι) : CappedColor.charge (c i) = z i := by rw [hc i, ha i, mul_one]
    simp only [colorPolynomial, colorViolation, hy, and_self]
theorem ae_colorViolation_zero_of_moments
    (ρ σ : ι → Measure CappedColor) [∀ i, IsProbabilityMeasure (ρ i)]
    [∀ i, IsProbabilityMeasure (σ i)]
    (hρ : ∀ᵐ c ∂Measure.pi ρ, colorViolation c = 0)
    (hA : ∀ i, (∫ c, CappedColor.adjacency c ∂σ i) = ∫ c, CappedColor.adjacency c ∂ρ i)
    (hY : ∀ i, (∫ c, CappedColor.charge c ∂σ i) = ∫ c, CappedColor.charge c ∂ρ i)
    (z : ι → ℝ) (hdet : ∀ i, ∀ᵐ c ∂σ i, CappedColor.charge c = z i * CappedColor.adjacency c) :
    ∀ᵐ c ∂Measure.pi σ, colorViolation c = 0 := by
  have hae : ∀ᵐ c ∂Measure.pi σ,
      ∀ i, CappedColor.charge (c i) = z i * CappedColor.adjacency (c i) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval σ i).quasiMeasurePreserving.ae (hdet i)
  have hpoly : (∫ c, colorPolynomial c ∂Measure.pi σ) =
      ((∑ i, z i) - 1) * ∏ i, ∫ c, CappedColor.adjacency c ∂σ i := by
    calc
      _ = ∫ c, ((∑ i, z i) - 1) * ∏ i, CappedColor.adjacency (c i) ∂Measure.pi σ :=
        integral_congr_ae (hae.mono (fun c hc => (deterministic_color_expressions c z hc).1))
      _ = _ := by rw [integral_const_mul, integral_fintype_prod_eq_prod]
  have hviol : (∫ c, colorViolation c ∂Measure.pi σ) =
      max ((∑ i, z i) - 1) 0 * ∏ i, ∫ c, CappedColor.adjacency c ∂σ i := by
    calc
      _ = ∫ c, max ((∑ i, z i) - 1) 0 * ∏ i, CappedColor.adjacency (c i) ∂Measure.pi σ :=
        integral_congr_ae (hae.mono (fun c hc => (deterministic_color_expressions c z hc).2))
      _ = _ := by rw [integral_const_mul, integral_fintype_prod_eq_prod]
  have hnonpos : (∫ c, colorPolynomial c ∂Measure.pi σ) ≤ 0 := by
    rw [integral_colorPolynomial]
    simp_rw [hA, hY]
    rw [← integral_colorPolynomial]
    exact integral_colorPolynomial_nonpos ρ hρ
  rw [hpoly] at hnonpos
  have hprod : 0 ≤ ∏ i, ∫ c, CappedColor.adjacency c ∂σ i :=
    Finset.prod_nonneg (fun i _ => integral_nonneg (fun c => (CappedColor.adjacency_mem c).1))
  have hzero : (∫ c, colorViolation c ∂Measure.pi σ) = 0 := by
    rw [hviol]
    by_cases hz : (∑ i, z i) - 1 ≤ 0
    · simp [max_eq_right hz]
    · have hpzero : (∏ i, ∫ c, CappedColor.adjacency c ∂σ i) = 0 := by
        have hzpos : 0 < (∑ i, z i) - 1 := lt_of_not_ge hz
        nlinarith
      simp [hpzero]
  apply (integral_eq_zero_iff_of_nonneg (fun c =>
    mul_nonneg (le_max_right _ _) (Finset.prod_nonneg (fun i _ => (CappedColor.adjacency_mem (c i)).1)))
    (continuous_colorViolation.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
  exact hzero
end Erdos1017.CappedModel
end
end
