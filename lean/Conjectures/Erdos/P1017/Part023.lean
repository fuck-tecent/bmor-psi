import Conjectures.Erdos.P1017.Part022

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedStrictGapModel
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.selected_tangent_null_vector_rigidity_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0)
    (henergy : ⟪shiftedOperator W m f, f⟫ = 0) :
    ⟪adjacencyOperator W f, f⟫ = 0 ∧ shiftedOperator W m f = 0 := by
  have hstructure := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmeanw, hσ, heigen⟩ := hstructure.positive_eigenvector
  exact hW.selected_tangent_null_vector_rigidity_of_positive_eigenvector
    ⟨by linarith [hd.1], hd.2⟩ hmin hstructure.regular
    w hw hmeanw σ hσ heigen f hf hmean hdegree henergy
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_selected_strict_gap_model
    (hfailure : ∃ d ∈ Set.Icc (0 : ℝ) (1 / 2),
      benchmark d < FractionalGraph.densityLimit d) :
    ∃ (d : ℝ) (W : Model Ω μ) (m : ℝ), d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) ∧
      FullStationaryClass d (FractionalGraph.densityLimit d) W m ∧
      0 < objective W - benchmark (density W) ∧
      (∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
        FullFeasible V → objective V - benchmark (density V) ≤
          objective W - benchmark (density W)) ∧
      (∀ (V : Model Ω μ) (n : ℝ),
        FullStationaryClass d (FractionalGraph.densityLimit d) V n → m ≤ n) ∧
      (∀ V : Model Ω μ, FullStationaryClass d (FractionalGraph.densityLimit d) V m →
        stationaryEnergy V m ≤ stationaryEnergy W m) ∧
      FullStrictGapStructure W m (2 * (FractionalGraph.densityLimit d - m * d)) ∧
      ∀ f : Lp ℝ 2 μ, f ∈ KernelOperator.boundedL2Submodule μ →
        (∫ x, f x ∂μ) = 0 →
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0 →
        ⟪shiftedOperator W m f, f⟫ = 0 →
        ⟪adjacencyOperator W f, f⟫ = 0 ∧ shiftedOperator W m f = 0 := by
  obtain ⟨d, W, m, hd, hW, hpositive, hglobal, hmin, hmax⟩ :=
    exists_selected_full_positive_global_excess (Ω := Ω) (μ := μ) hfailure
  have hgap : benchmark d < FractionalGraph.densityLimit d := by
    rw [hW.objective_eq, hW.density_eq] at hpositive
    linarith
  refine ⟨d, W, m, hd, hW, hpositive, hglobal, hmin, hmax,
    hW.strict_gap_structure hd hgap, ?_⟩
  exact hW.selected_tangent_null_vector_rigidity_of_strict_gap hd hgap hmin
end Erdos1017.CappedModel
end
end
-- WholeRowDegreeSeparation
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def wholeRowDegree (r : Lp ℝ 2 μ) : ℝ :=
  ∫ y, (if 0 < r y then 1 else 0 : ℝ) ∂μ
theorem wholeRowFiber_degree (W : Model Ω μ) (m : ℝ)
    (R : Ω → Lp ℝ 2 μ) (r : Lp ℝ 2 μ)
    (hr : KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) 4 m R r) :
    ∀ᵐ x ∂μ.restrict {x | R x = r},
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = wholeRowDegree r := by
  filter_upwards [hr.rows, ae_restrict_of_ae
    (KernelOperator.onL2_coe (adjacencyKernel W) (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ)))] with x hx hop
  change KernelOperator.onL2 (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ)) x = _
  rw [hop, KernelOperator.applyKernel, wholeRowDegree]
  apply integral_congr_ae
  filter_upwards [hx.2.1, Lp.coeFn_const 2 μ (1 : ℝ)] with y hy hone
  simp only [hy, hone, Function.const_apply, mul_one]
theorem shiftedKernel_zero_of_adjacency_zero (W : Model Ω μ) (m : ℝ)
    (hmem : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Icc (0 : ℝ) 4)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (s t : Set Ω)
    (hzero : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), adjacencyKernel W p.1 p.2 = 0) :
    ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), shiftedKernel W m p.1 p.2 = 0 := by
  have hle : (μ.restrict s).prod (μ.restrict t) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [hzero, ae_mono hle hmem, ae_mono hle hsupport] with p hp hm hs
  change shiftedMoment W m p = 0
  change W.moment CappedColor.adjacency p = 0 at hp
  have hn : ¬0 < shiftedMoment W m p := by
    intro hpos
    rw [ite_eq_left hpos] at hs
    linarith
  exact le_antisymm (le_of_not_gt hn) hm.1
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.wholeRowDegree_ne_of_independent_nonadjacent
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (R : Ω → Lp ℝ 2 μ) (r u : Lp ℝ 2 μ) (hru : r ≠ u)
    (hrmeas : MeasurableSet {x | R x = r}) (humeas : MeasurableSet {x | R x = u})
    (hrpos : 0 < μ {x | R x = r}) (hupos : 0 < μ {x | R x = u})
    (hr : KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) 4 m R r)
    (hu : KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) 4 m R u)
    (hrr : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = r}),
      adjacencyKernel W p.1 p.2 = 0)
    (huu : ∀ᵐ p ∂(μ.restrict {x | R x = u}).prod (μ.restrict {x | R x = u}),
      adjacencyKernel W p.1 p.2 = 0)
    (hruzero : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
      adjacencyKernel W p.1 p.2 = 0) :
    wholeRowDegree r ≠ wholeRowDegree u := by
  have hsupport := (hW.strict_gap_structure hd hgap).strict_support
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  apply KernelOperator.degree_ne_of_homogeneous_zero_blocks
    (shiftedKernel W m) (by positivity) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) hsym (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)))
    (fun f hf hmean hdegree henergy =>
      (hW.selected_tangent_null_vector_rigidity_of_strict_gap hd hgap hmin
        f hf hmean hdegree henergy).2)
    _ _ hrmeas humeas hrpos hupos r u hru
    (hr.rows.mono (fun _ h => h.1)) (hu.rows.mono (fun _ h => h.1))
    (shiftedKernel_zero_of_adjacency_zero W m hW.moment_mem hsupport _ _ hrr)
    (shiftedKernel_zero_of_adjacency_zero W m hW.moment_mem hsupport _ _ huu)
    (shiftedKernel_zero_of_adjacency_zero W m hW.moment_mem hsupport _ _ hruzero)
    _ _ (wholeRowFiber_degree W m R r hr) (wholeRowFiber_degree W m R u hu)
end Erdos1017.CappedModel
end
end
-- NormalizedSetKernelEnergy
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem normalizedSetL2_coe (s : Set Ω) (hs : MeasurableSet s) :
    (normalizedSetL2 (μ := μ) s hs : Ω → ℝ) =ᵐ[μ]
      fun x => (μ.real s)⁻¹ * s.indicator (fun _ => (1 : ℝ)) x := by
  filter_upwards [Lp.coeFn_smul (μ.real s)⁻¹
    (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)),
    show ⇑(indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) =ᵐ[μ]
      s.indicator (fun _ => 1) from indicatorConstLp_coeFn] with x hx hi
  change ((μ.real s)⁻¹ • indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) x = _
  simp only [hx, Pi.smul_apply, smul_eq_mul, hi]
theorem normalizedSetL2_nonnegative (s : Set Ω) (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, 0 ≤ normalizedSetL2 (μ := μ) s hs x := by
  filter_upwards [normalizedSetL2_coe s hs] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs, measureReal_nonneg]
theorem operator_inner_normalizedSetL2
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ⟪operator K hB0 hK hB (normalizedSetL2 t ht), normalizedSetL2 s hs⟫ =
      ((μ.real s)⁻¹ * (μ.real t)⁻¹) *
        ∫ p : Ω × Ω, K p.1 p.2 ∂(μ.restrict s).prod (μ.restrict t) := by
  rw [operator_inner, Measure.prod_restrict, ← integral_indicator (hs.prod ht),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (normalizedSetL2_coe s hs),
    Measure.quasiMeasurePreserving_snd.ae (normalizedSetL2_coe t ht)] with p hp hq
  rw [hp, hq]
  by_cases hps : p.1 ∈ s <;> by_cases hpt : p.2 ∈ t <;>
    simp [hps, hpt, mul_comm, mul_left_comm]
theorem operator_inner_normalizedSetL2_eq_zero
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hzero : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), K p.1 p.2 = 0) :
    ⟪operator K hB0 hK hB (normalizedSetL2 t ht), normalizedSetL2 s hs⟫ = 0 := by
  rw [operator_inner_normalizedSetL2, integral_congr_ae hzero, integral_zero, mul_zero]
theorem operator_inner_normalizedSetL2_pos
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hspos : 0 < μ s) (htpos : 0 < μ t)
    (hpos : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), 0 < K p.1 p.2) :
    0 < ⟪operator K hB0 hK hB (normalizedSetL2 t ht), normalizedSetL2 s hs⟫ := by
  have hle : (μ.restrict s).prod (μ.restrict t) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hi : Integrable (fun p : Ω × Ω => K p.1 p.2) ((μ.restrict s).prod (μ.restrict t)) :=
    ((integrable_const B).mono' hK hB).mono_measure hle
  have hn := hpos.mono (fun _ hp => hp.le)
  have hpositive : 0 < ∫ p : Ω × Ω, K p.1 p.2 ∂(μ.restrict s).prod (μ.restrict t) := by
    by_contra hnot
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
      (le_antisymm (le_of_not_gt hnot) (integral_nonneg_of_ae hn))
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne'
      (Measure.ae_ae_of_ae_prod (hpos.and hz))
    obtain ⟨y, _, hy, hyzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae htpos.ne' hx
    exact (ne_of_gt hy) hyzero
  rw [operator_inner_normalizedSetL2]
  exact mul_pos (mul_pos (inv_pos.mpr (ENNReal.toReal_pos hspos.ne' (measure_ne_top μ s)))
    (inv_pos.mpr (ENNReal.toReal_pos htpos.ne' (measure_ne_top μ t)))) hpositive
end Erdos1017.KernelOperator
end
end
-- DegreeStraddle
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem operator_inner_nonneg_of_nonnegative
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hpos : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (f g : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    0 ≤ ⟪operator K hB0 hK hB f, g⟫ := by
  rw [operator_inner]
  apply integral_nonneg_of_ae
  filter_upwards [hpos, Measure.quasiMeasurePreserving_snd.ae hf,
    Measure.quasiMeasurePreserving_fst.ae hg] with p hp hf hg
  exact mul_nonneg (mul_nonneg hp hf) hg
theorem exists_positive_tangent_of_degree_straddle
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hsym : T.toLinearMap.IsSymmetric)
    (g b l u : Lp ℝ 2 μ)
    (hb : b ∈ boundedL2Submodule μ) (hl : l ∈ boundedL2Submodule μ)
    (hu : u ∈ boundedL2Submodule μ)
    (hbm : (∫ x, b x ∂μ) = 1) (hlm : (∫ x, l x ∂μ) = 1)
    (hum : (∫ x, u x ∂μ) = 1)
    (hbb : ⟪T b, b⟫ = 0) (hbl : ⟪T b, l⟫ = 0) (hbu : ⟪T b, u⟫ = 0)
    (hll : 0 ≤ ⟪T l, l⟫) (huu : 0 ≤ ⟪T u, u⟫) (hlu : 0 < ⟪T l, u⟫)
    (hlower : ⟪g, l⟫ < ⟪g, b⟫) (hupper : ⟪g, b⟫ < ⟪g, u⟫) :
    ∃ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ ∧ (∫ x, f x ∂μ) = 0 ∧
      ⟪g, f⟫ = 0 ∧ 0 < ⟪T f, f⟫ := by
  let α := (⟪g, u⟫ - ⟪g, b⟫) / (⟪g, u⟫ - ⟪g, l⟫)
  let β := (⟪g, b⟫ - ⟪g, l⟫) / (⟪g, u⟫ - ⟪g, l⟫)
  have hden : 0 < ⟪g, u⟫ - ⟪g, l⟫ := by linarith
  have hα : 0 < α := div_pos (sub_pos.mpr hupper) hden
  have hβ : 0 < β := div_pos (sub_pos.mpr hlower) hden
  have hsum : α + β = 1 := by
    dsimp only [α, β]
    field_simp
    ring
  have hdegree : α * ⟪g, l⟫ + β * ⟪g, u⟫ = ⟪g, b⟫ := by
    dsimp only [α, β]
    field_simp
    ring
  have hswap (v w : Lp ℝ 2 μ) : ⟪T v, w⟫ = ⟪T w, v⟫ := by
    calc
      _ = ⟪v, T w⟫ := hsym v w
      _ = _ := real_inner_comm _ _
  have hlb : ⟪T l, b⟫ = 0 := (hswap l b).trans hbl
  have hub : ⟪T u, b⟫ = 0 := (hswap u b).trans hbu
  have hul : ⟪T u, l⟫ = ⟪T l, u⟫ := hswap u l
  let f := α • l + β • u - b
  refine ⟨f, (boundedL2Submodule μ).sub_mem ((boundedL2Submodule μ).add_mem
    ((boundedL2Submodule μ).smul_mem α hl) ((boundedL2Submodule μ).smul_mem β hu)) hb, ?_, ?_, ?_⟩
  · rw [← inner_constant_one]
    simp only [f, inner_sub_right, inner_add_right, real_inner_smul_right,
      inner_constant_one, hlm, hum, hbm, mul_one]
    linarith
  · simp only [f, inner_sub_right, inner_add_right, real_inner_smul_right]
    linarith
  · have hexp : ⟪T f, f⟫ = α ^ 2 * ⟪T l, l⟫ + β ^ 2 * ⟪T u, u⟫ +
        2 * α * β * ⟪T l, u⟫ := by
      simp only [f, map_sub, map_add, map_smul, inner_sub_left, inner_sub_right,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hbb, hbl, hbu, hlb, hub, hul]
      ring
    rw [hexp]
    have hcross : 0 < 2 * α * β * ⟪T l, u⟫ := by positivity
    have hleft := mul_nonneg (sq_nonneg α) hll
    have hright := mul_nonneg (sq_nonneg β) huu
    linarith
set_option maxHeartbeats 600000 in
theorem not_degree_straddle
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ (p : Ω × Ω) ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ (p : Ω × Ω) ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hpos : ∀ᵐ (p : Ω × Ω) ∂μ.prod μ, 0 ≤ K p.1 p.2) (g b l u : Lp ℝ 2 μ)
    (hnonpos : ∀ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ →
      (∫ x, f x ∂μ) = 0 → ⟪g, f⟫ = 0 → ⟪operator K hB0 hK hB f, f⟫ ≤ 0)
    (hb : b ∈ boundedL2Submodule μ) (hl : l ∈ boundedL2Submodule μ)
    (hu : u ∈ boundedL2Submodule μ)
    (hlpos : ∀ᵐ x ∂μ, 0 ≤ l x) (hupos : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hbm : (∫ x, b x ∂μ) = 1) (hlm : (∫ x, l x ∂μ) = 1)
    (hum : (∫ x, u x ∂μ) = 1)
    (hbb : ⟪operator K hB0 hK hB b, b⟫ = 0)
    (hbl : ⟪operator K hB0 hK hB b, l⟫ = 0)
    (hbu : ⟪operator K hB0 hK hB b, u⟫ = 0)
    (hlu : 0 < ⟪operator K hB0 hK hB l, u⟫) :
    ¬(⟪g, l⟫ < ⟪g, b⟫ ∧ ⟪g, b⟫ < ⟪g, u⟫) := by
  rintro ⟨hlower, hupper⟩
  obtain ⟨f, hf, hm, hd, he⟩ := exists_positive_tangent_of_degree_straddle
    (operator K hB0 hK hB) (operator_symmetric K hB0 hK hB hsym)
    g b l u hb hl hu hbm hlm hum hbb hbl hbu
    (operator_inner_nonneg_of_nonnegative K hB0 hK hB hpos l l hlpos hlpos)
    (operator_inner_nonneg_of_nonnegative K hB0 hK hB hpos u u hupos hupos)
    hlu hlower hupper
  exact (not_le_of_gt he) (hnonpos f hf hm hd)
theorem degree_ne_of_positive_energy
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hsym : T.toLinearMap.IsSymmetric)
    (g b e : Lp ℝ 2 μ)
    (hnonpos : ∀ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ →
      (∫ x, f x ∂μ) = 0 → ⟪g, f⟫ = 0 → ⟪T f, f⟫ ≤ 0)
    (hb : b ∈ boundedL2Submodule μ) (he : e ∈ boundedL2Submodule μ)
    (hbm : (∫ x, b x ∂μ) = 1) (hem : (∫ x, e x ∂μ) = 1)
    (hbb : ⟪T b, b⟫ = 0) (hbe : ⟪T b, e⟫ = 0) (hee : 0 < ⟪T e, e⟫) :
    ⟪g, e⟫ ≠ ⟪g, b⟫ := by
  intro hdegree
  have heb : ⟪T e, b⟫ = 0 := by
    calc
      _ = ⟪e, T b⟫ := hsym e b
      _ = ⟪T b, e⟫ := real_inner_comm _ _
      _ = 0 := hbe
  have hmean : (∫ x, (e - b) x ∂μ) = 0 := by
    rw [← inner_constant_one, inner_sub_right, inner_constant_one,
      inner_constant_one, hem, hbm, sub_self]
  have hd : ⟪g, e - b⟫ = 0 := by rw [inner_sub_right, hdegree, sub_self]
  have hn := hnonpos (e - b) ((boundedL2Submodule μ).sub_mem he hb) hmean hd
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hbe, heb, hbb] at hn
  linarith
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem FullStationaryClass.bounded_tangent_nonpositive
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0) :
    ⟪shiftedOperator W m f, f⟫ ≤ 0 := by
  obtain ⟨v, hv⟩ := Variation.exists_direction_of_bounded_mean_zero f hf hmean
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hd : Variation.weightFirstVariation (adjacencyOperator W) v = 0 := by
    change 2 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 v⟫ = 0
    rw [hv, hdegree, mul_zero]
  have h := full_regular_tangent_nonpositive W hW.full hopt m
    (shiftedFirstVariation_zero_of_stationary W m _ hW.stationary) hregular v hd
  change ⟪shiftedOperator W m (Variation.directionToL2 v), Variation.directionToL2 v⟫ ≤ 0 at h
  rwa [hv] at h
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.not_degree_straddle_sets
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (b l u : Set Ω) (hb : MeasurableSet b) (hl : MeasurableSet l) (hu : MeasurableSet u)
    (hbpos : 0 < μ b) (hlpos : 0 < μ l) (hupos : 0 < μ u)
    (hbb : ∀ᵐ p ∂(μ.restrict b).prod (μ.restrict b), shiftedKernel W m p.1 p.2 = 0)
    (hbl : ∀ᵐ p ∂(μ.restrict b).prod (μ.restrict l), shiftedKernel W m p.1 p.2 = 0)
    (hbu : ∀ᵐ p ∂(μ.restrict b).prod (μ.restrict u), shiftedKernel W m p.1 p.2 = 0)
    (hlu : ∀ᵐ p ∂(μ.restrict l).prod (μ.restrict u), 0 < shiftedKernel W m p.1 p.2) :
    ¬(⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 l hl⟫ <
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 b hb⟫ ∧
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 b hb⟫ <
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 u hu⟫) := by
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hswap (v w : Lp ℝ 2 μ) : ⟪shiftedOperator W m v, w⟫ = ⟪shiftedOperator W m w, v⟫ := by
    calc
      _ = ⟪v, shiftedOperator W m w⟫ :=
        KernelOperator.operator_symmetric _ _ _ _ hsym v w
      _ = _ := real_inner_comm _ _
  apply KernelOperator.not_degree_straddle (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    (hW.moment_mem.mono (fun _ hp => hp.1))
    (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)))
    (KernelOperator.normalizedSetL2 b hb) (KernelOperator.normalizedSetL2 l hl)
    (KernelOperator.normalizedSetL2 u hu)
    (hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular)
    (KernelOperator.normalizedSetL2_bounded b hb) (KernelOperator.normalizedSetL2_bounded l hl)
    (KernelOperator.normalizedSetL2_bounded u hu)
    (KernelOperator.normalizedSetL2_nonnegative l hl) (KernelOperator.normalizedSetL2_nonnegative u hu)
    (KernelOperator.normalizedSetL2_integral b hb hbpos)
    (KernelOperator.normalizedSetL2_integral l hl hlpos)
    (KernelOperator.normalizedSetL2_integral u hu hupos)
  · exact KernelOperator.operator_inner_normalizedSetL2_eq_zero _ _ _ _ b b hb hb hbb
  · change ⟪shiftedOperator W m _, _⟫ = 0
    rw [hswap]
    exact KernelOperator.operator_inner_normalizedSetL2_eq_zero _ _ _ _ b l hb hl hbl
  · change ⟪shiftedOperator W m _, _⟫ = 0
    rw [hswap]
    exact KernelOperator.operator_inner_normalizedSetL2_eq_zero _ _ _ _ b u hb hu hbu
  · change 0 < ⟪shiftedOperator W m _, _⟫
    rw [hswap]
    exact KernelOperator.operator_inner_normalizedSetL2_pos _ _ _ _ l u hl hu hlpos hupos hlu
theorem FullStationaryClass.degree_ne_of_positive_missing_set
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (b e : Set Ω) (hb : MeasurableSet b) (he : MeasurableSet e)
    (hbpos : 0 < μ b) (hepos : 0 < μ e)
    (hbb : ∀ᵐ p ∂(μ.restrict b).prod (μ.restrict b), shiftedKernel W m p.1 p.2 = 0)
    (hbe : ∀ᵐ p ∂(μ.restrict e).prod (μ.restrict b), shiftedKernel W m p.1 p.2 = 0)
    (hee : ∀ᵐ p ∂(μ.restrict e).prod (μ.restrict e), 0 < shiftedKernel W m p.1 p.2) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 e he⟫ ≠
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 b hb⟫ := by
  have hsym : (shiftedOperator W m).toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  exact KernelOperator.degree_ne_of_positive_energy (shiftedOperator W m) hsym
    (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)))
    (KernelOperator.normalizedSetL2 b hb) (KernelOperator.normalizedSetL2 e he)
    (hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular)
    (KernelOperator.normalizedSetL2_bounded b hb) (KernelOperator.normalizedSetL2_bounded e he)
    (KernelOperator.normalizedSetL2_integral b hb hbpos)
    (KernelOperator.normalizedSetL2_integral e he hepos)
    (KernelOperator.operator_inner_normalizedSetL2_eq_zero _ _ _ _ b b hb hb hbb)
    (KernelOperator.operator_inner_normalizedSetL2_eq_zero _ _ _ _ e b he hb hbe)
    (KernelOperator.operator_inner_normalizedSetL2_pos _ _ _ _ e e he he hepos hepos hee)
end Erdos1017.CappedModel
end
end
-- DegreeSetAverages
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem normalizedSetL2_inner_lt_of_ae_lt
    (s : Set Ω) (hs : MeasurableSet s) (hspos : 0 < μ s)
    (g : Lp ℝ 2 μ) (a : ℝ) (hg : ∀ᵐ x ∂μ.restrict s, g x < a) :
    ⟪g, normalizedSetL2 (μ := μ) s hs⟫ < a := by
  have hconst : Integrable (fun _ : Ω => a) (μ.restrict s) := integrable_const a
  have hgint : Integrable (fun x => g x) (μ.restrict s) :=
    ((Lp.memLp g).integrable (by norm_num)).integrableOn
  have hint : Integrable (fun x => a - g x) (μ.restrict s) := hconst.sub hgint
  have hnonneg : ∀ᵐ x ∂μ.restrict s, 0 ≤ a - g x :=
    hg.mono (fun _ hx => (sub_pos.mpr hx).le)
  have hpositive : 0 < ∫ x in s, a - g x ∂μ := by
    by_contra hnot
    have hzero : (∫ x in s, a - g x ∂μ) = 0 :=
      le_antisymm (le_of_not_gt hnot) (integral_nonneg_of_ae hnonneg)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
    obtain ⟨x, _, hx, hzx⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hspos.ne' (hg.and hz)
    exact (ne_of_gt (sub_pos.mpr hx)) hzx
  have hmass : 0 < μ.real s := ENNReal.toReal_pos hspos.ne' (measure_ne_top μ s)
  have hset : (∫ x in s, g x ∂μ) < a * μ.real s := by
    rw [integral_sub hconst hgint, setIntegral_const] at hpositive
    simp only [smul_eq_mul, mul_comm] at hpositive
    linarith
  calc
    ⟪g, normalizedSetL2 (μ := μ) s hs⟫ =
        (μ.real s)⁻¹ * ∫ x in s, g x ∂μ := by
      rw [real_inner_comm]
      exact normalizedSetL2_inner s hs g
    _ < (μ.real s)⁻¹ * (a * μ.real s) :=
      mul_lt_mul_of_pos_left hset (inv_pos.mpr hmass)
    _ = a := by field_simp
theorem normalizedSetL2_inner_eq_of_ae_eq
    (s : Set Ω) (hs : MeasurableSet s) (hspos : 0 < μ s)
    (g : Lp ℝ 2 μ) (a : ℝ) (hg : ∀ᵐ x ∂μ.restrict s, g x = a) :
    ⟪g, normalizedSetL2 (μ := μ) s hs⟫ = a := by
  rw [real_inner_comm]
  exact normalizedSetL2_inner_of_constant s hs hspos g a hg
theorem normalizedSetL2_inner_gt_of_ae_gt
    (s : Set Ω) (hs : MeasurableSet s) (hspos : 0 < μ s)
    (g : Lp ℝ 2 μ) (a : ℝ) (hg : ∀ᵐ x ∂μ.restrict s, a < g x) :
    a < ⟪g, normalizedSetL2 (μ := μ) s hs⟫ := by
  have hneg : ∀ᵐ x ∂μ.restrict s, (-g) x < -a := by
    filter_upwards [hg, ae_restrict_of_ae (Lp.coeFn_neg g)] with x hx hcoe
    rw [hcoe]
    exact neg_lt_neg hx
  have hlt := normalizedSetL2_inner_lt_of_ae_lt s hs hspos (-g) (-a) hneg
  rw [inner_neg_left] at hlt
  linarith
end Erdos1017.KernelOperator
end
end
-- DegreeNeighborhoodOrder
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem ae_pair_restrict_of_subset
    (s t s' t' : Set Ω) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (P : Ω × Ω → Prop)
    (hP : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict t), P p) :
    ∀ᵐ p ∂(μ.restrict s').prod (μ.restrict t'), P p :=
  ae_mono (Measure.prod_mono (μ.restrict_mono_set hs) (μ.restrict_mono_set ht)) hP
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.equal_degree_missing_null
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (B N : Set Ω) (hB : MeasurableSet B) (hN : MeasurableSet N)
    (hBpos : 0 < μ B) (a : ℝ)
    (hdegreeB : ∀ᵐ x ∂μ.restrict B,
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = a)
    (hBB : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict B),
      shiftedKernel W m p.1 p.2 = 0)
    (hBN : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict N),
      shiftedKernel W m p.1 p.2 = 0)
    (hEE : ∀ᵐ p ∂(μ.restrict
      (N ∩ {x | adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = a})).prod
        (μ.restrict (N ∩ {x | adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = a})),
      0 < shiftedKernel W m p.1 p.2) :
    μ (N ∩ {x | adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = a}) = 0 := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let E := N ∩ {x | g x = a}
  have hgmeas : Measurable (fun x => g x) := (Lp.stronglyMeasurable g).measurable
  have hE : MeasurableSet E := hN.inter (measurableSet_eq_fun hgmeas measurable_const)
  by_contra hEzero
  have hEpos : 0 < μ E := pos_iff_ne_zero.mpr hEzero
  have hEsub : E ⊆ N := fun _ hx => hx.1
  have hBE : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict E),
      shiftedKernel W m p.1 p.2 = 0 :=
    ae_pair_restrict_of_subset B N B E Subset.rfl hEsub _ hBN
  have hEBswap := (Measure.measurePreserving_swap (μ := μ.restrict E)
    (ν := μ.restrict B)).quasiMeasurePreserving.ae hBE
  have hsym : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict B),
      shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      (by
        filter_upwards [shiftedMoment_symm W m] with p hp
        exact hp.symm)
  have hEB : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict B),
      shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hEBswap, hsym] with p hp hs
    exact hs.trans hp
  have hdegreeE : ∀ᵐ x ∂μ.restrict E, g x = a :=
    (ae_restrict_iff' hE).mpr (by
      filter_upwards with x hx
      exact hx.2)
  have hne := hW.degree_ne_of_positive_missing_set hd hgap B E hB hE
    hBpos hEpos hBB hEB hEE
  have hBavg := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq
    B hB hBpos g a hdegreeB
  have hEavg := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq
    E hE hEpos g a hdegreeE
  exact hne (hEavg.trans hBavg.symm)
theorem FullStationaryClass.neighborhood_degree_one_side
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (B N : Set Ω) (hB : MeasurableSet B) (hN : MeasurableSet N)
    (hBpos : 0 < μ B) (a : ℝ)
    (hdegreeB : ∀ᵐ x ∂μ.restrict B,
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = a)
    (hBB : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict B),
      shiftedKernel W m p.1 p.2 = 0)
    (hBN : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict N),
      shiftedKernel W m p.1 p.2 = 0)
    (hUnequal : ∀ᵐ p ∂(μ.restrict N).prod (μ.restrict N),
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 ≠
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 →
          0 < shiftedKernel W m p.1 p.2)
    (hEqual : ∀ᵐ p ∂(μ.restrict
      (N ∩ {x | adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = a})).prod
        (μ.restrict (N ∩ {x | adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = a})),
      0 < shiftedKernel W m p.1 p.2) :
    (∀ᵐ x ∂μ.restrict N,
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x < a) ∨
    (∀ᵐ x ∂μ.restrict N,
      a < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let E := N ∩ {x | g x = a}
  let L := N ∩ {x | g x < a}
  let U := N ∩ {x | a < g x}
  have hgmeas : Measurable (fun x => g x) := (Lp.stronglyMeasurable g).measurable
  have hE : MeasurableSet E := hN.inter (measurableSet_eq_fun hgmeas measurable_const)
  have hL : MeasurableSet L := hN.inter (measurableSet_lt hgmeas measurable_const)
  have hU : MeasurableSet U := hN.inter (measurableSet_lt measurable_const hgmeas)
  have hEzero : μ E = 0 :=
    hW.equal_degree_missing_null hd hgap B N hB hN hBpos a hdegreeB hBB hBN hEqual
  have hnotE : ∀ᵐ x ∂μ.restrict N, x ∉ E :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hEzero)
  by_cases hLzero : μ L = 0
  · right
    have hnotL : ∀ᵐ x ∂μ.restrict N, x ∉ L :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hLzero)
    filter_upwards [ae_restrict_mem hN, hnotE, hnotL] with x hx he hl
    rcases lt_trichotomy (g x) a with hlt | heq | hgt
    · exact (hl ⟨hx, hlt⟩).elim
    · exact (he ⟨hx, heq⟩).elim
    · exact hgt
  · have hLpos : 0 < μ L := pos_iff_ne_zero.mpr hLzero
    by_cases hUzero : μ U = 0
    · left
      have hnotU : ∀ᵐ x ∂μ.restrict N, x ∉ U :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hUzero)
      filter_upwards [ae_restrict_mem hN, hnotE, hnotU] with x hx he hu
      rcases lt_trichotomy (g x) a with hlt | heq | hgt
      · exact hlt
      · exact (he ⟨hx, heq⟩).elim
      · exact (hu ⟨hx, hgt⟩).elim
    · have hUpos : 0 < μ U := pos_iff_ne_zero.mpr hUzero
      have hLsub : L ⊆ N := fun _ hx => hx.1
      have hUsub : U ⊆ N := fun _ hx => hx.1
      have hBL : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict L),
          shiftedKernel W m p.1 p.2 = 0 :=
        ae_pair_restrict_of_subset B N B L Subset.rfl hLsub _ hBN
      have hBU : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict U),
          shiftedKernel W m p.1 p.2 = 0 :=
        ae_pair_restrict_of_subset B N B U Subset.rfl hUsub _ hBN
      have hLUraw : ∀ᵐ p ∂(μ.restrict L).prod (μ.restrict U),
          g p.1 ≠ g p.2 → 0 < shiftedKernel W m p.1 p.2 :=
        ae_pair_restrict_of_subset N N L U hLsub hUsub _ hUnequal
      have hLU : ∀ᵐ p ∂(μ.restrict L).prod (μ.restrict U),
          0 < shiftedKernel W m p.1 p.2 := by
        filter_upwards [hLUraw,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hL),
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU)] with p hp hl hu
        exact hp (ne_of_lt (hl.2.trans hu.2))
      have hLdegree : ∀ᵐ x ∂μ.restrict L, g x < a :=
        ae_restrict_of_forall_mem hL (fun _ hx => hx.2)
      have hUdegree : ∀ᵐ x ∂μ.restrict U, a < g x :=
        ae_restrict_of_forall_mem hU (fun _ hx => hx.2)
      have hLavg := KernelOperator.normalizedSetL2_inner_lt_of_ae_lt
        L hL hLpos g a hLdegree
      have hBavg := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq
        B hB hBpos g a hdegreeB
      have hUavg := KernelOperator.normalizedSetL2_inner_gt_of_ae_gt
        U hU hUpos g a hUdegree
      exact False.elim ((hW.not_degree_straddle_sets hd hgap B L U hB hL hU
        hBpos hLpos hUpos hBB hBL hBU hLU)
        ⟨hLavg.trans_eq hBavg.symm, hBavg.trans_lt hUavg⟩)
end Erdos1017.CappedModel
end
end
-- WholeFiberMissingGeometry
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def wholeFiberMissingSet (R : Ω → Lp ℝ 2 μ) (r : Lp ℝ 2 μ) : Set Ω :=
  {x | R x ≠ r ∧ r x ≤ 0}
theorem measurableSet_wholeFiberMissingSet
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (r : Lp ℝ 2 μ) :
    MeasurableSet (wholeFiberMissingSet R r) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  exact (hR.measurable (measurableSet_singleton r)).compl.inter
    (measurableSet_le (Lp.stronglyMeasurable r).measurable measurable_const)
variable [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem ae_zero_fiber_prod_missingSet
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (r : Lp ℝ 2 μ)
    (hrows : ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ))
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2) :
    ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict (wholeFiberMissingSet R r)),
      K p.1 p.2 = 0 := by
  let s := {x | R x = r}
  let N := wholeFiberMissingSet R r
  have hN : MeasurableSet N := measurableSet_wholeFiberMissingSet R hR r
  have hle : (μ.restrict s).prod (μ.restrict N) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hnonneg : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict N), 0 ≤ K p.1 p.2 :=
    ae_mono hle hK0
  have hzero : ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂μ.restrict N, K x y = 0 := by
    filter_upwards [hrows, Measure.ae_ae_of_ae_prod hnonneg] with x hx hk
    filter_upwards [ae_restrict_of_ae hx, hk, ae_restrict_mem hN] with y hy hky hNy
    exact le_antisymm (hy.trans_le hNy.2) hky
  have hm : AEMeasurable (fun p : Ω × Ω => ENNReal.ofReal (K p.1 p.2))
      ((μ.restrict s).prod (μ.restrict N)) :=
    (hK.mono_measure hle).aemeasurable.ennreal_ofReal
  have hi : (∫⁻ p : Ω × Ω, ENNReal.ofReal (K p.1 p.2)
      ∂(μ.restrict s).prod (μ.restrict N)) = 0 := by
    rw [lintegral_prod _ hm]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hzero] with x hx
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hx] with y hy
    simp only [hy, ENNReal.ofReal_zero, Pi.zero_apply]
  filter_upwards [(lintegral_eq_zero_iff' hm).mp hi, hnonneg] with p hp hk
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hp) hk
theorem opposite_cut_sides_of_positive_missingSet
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (r : Lp ℝ 2 μ)
    (hrpos : 0 < μ {x | R x = r}) (hNpos : 0 < μ (wholeFiberMissingSet R r))
    (hrows : ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ))
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (B : Set Ω)
    (hcross : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → R p.1 ≠ R p.2 →
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B)) :
    ((∀ᵐ x ∂μ.restrict {x | R x = r}, x ∈ B) ∧
      (∀ᵐ y ∂μ.restrict (wholeFiberMissingSet R r), y ∉ B)) ∨
    ((∀ᵐ x ∂μ.restrict {x | R x = r}, x ∉ B) ∧
      (∀ᵐ y ∂μ.restrict (wholeFiberMissingSet R r), y ∈ B)) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let s := {x | R x = r}
  let N := wholeFiberMissingSet R r
  have hs : MeasurableSet s := hR.measurable (measurableSet_singleton r)
  have hN : MeasurableSet N := measurableSet_wholeFiberMissingSet R hR r
  have hle : (μ.restrict s).prod (μ.restrict N) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hrect : ∀ᵐ p ∂(μ.restrict s).prod (μ.restrict N),
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B) := by
    filter_upwards [ae_zero_fiber_prod_missingSet K R hR r hrows hK hK0,
      ae_mono hle hcross, Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hN)] with p hp hc hx hy
    exact hc hp (fun he => hy.1 (he.symm.trans hx))
  have hsections := Measure.ae_ae_of_ae_prod hrect
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hrpos.ne' hsections
  by_cases hxB : x ∈ B
  · have hNside : ∀ᵐ y ∂μ.restrict N, y ∉ B := by
      filter_upwards [hx] with y hy
      exact hy.elim (fun h => h.2) (fun h => False.elim (h.2 hxB))
    refine Or.inl ⟨?_, hNside⟩
    filter_upwards [hsections] with z hz
    obtain ⟨y, _, hy, hyB⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hNpos.ne'
      (hz.and hNside)
    exact hy.elim (fun h => h.1) (fun h => False.elim (hyB h.1))
  · have hNside : ∀ᵐ y ∂μ.restrict N, y ∈ B := by
      filter_upwards [hx] with y hy
      exact hy.elim (fun h => False.elim (hxB h.1)) (fun h => h.1)
    refine Or.inr ⟨?_, hNside⟩
    filter_upwards [hsections] with z hz
    obtain ⟨y, _, hy, hyB⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hNpos.ne'
      (hz.and hNside)
    exact hy.elim (fun h => False.elim (h.2 hyB)) (fun h => h.2)
theorem ae_zero_same_row_on_missingSet
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (r : Lp ℝ 2 μ)
    (hrpos : 0 < μ {x | R x = r}) (hNpos : 0 < μ (wholeFiberMissingSet R r))
    (hrows : ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ))
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (B : Set Ω)
    (hcross : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → R p.1 ≠ R p.2 →
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B)) :
    ∀ᵐ p ∂(μ.restrict (wholeFiberMissingSet R r)).prod
      (μ.restrict (wholeFiberMissingSet R r)), K p.1 p.2 = 0 → R p.1 = R p.2 := by
  let N := wholeFiberMissingSet R r
  have hle : (μ.restrict N).prod (μ.restrict N) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hc := ae_mono hle hcross
  rcases opposite_cut_sides_of_positive_missingSet K R hR r hrpos hNpos hrows hK hK0 B hcross
    with ⟨_, hside⟩ | ⟨_, hside⟩
  · filter_upwards [hc, Measure.quasiMeasurePreserving_fst.ae hside,
      Measure.quasiMeasurePreserving_snd.ae hside] with p hp hx hy hzero
    by_contra hne
    exact (hp hzero hne).elim (fun h => hx h.1) (fun h => hy h.1)
  · filter_upwards [hc, Measure.quasiMeasurePreserving_fst.ae hside,
      Measure.quasiMeasurePreserving_snd.ae hside] with p hp hx hy hzero
    by_contra hne
    exact (hp hzero hne).elim (fun h => h.2 hy) (fun h => h.2 hx)
theorem ae_positive_of_degree_ne_on_missingSet
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (r : Lp ℝ 2 μ)
    (hrpos : 0 < μ {x | R x = r}) (hNpos : 0 < μ (wholeFiberMissingSet R r))
    (hrows : ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ))
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (B : Set Ω)
    (hcross : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → R p.1 ≠ R p.2 →
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B))
    (g : Ω → ℝ)
    (hdegree : ∀ᵐ p ∂μ.prod μ, R p.1 = R p.2 → g p.1 = g p.2) :
    ∀ᵐ p ∂(μ.restrict (wholeFiberMissingSet R r)).prod
      (μ.restrict (wholeFiberMissingSet R r)), g p.1 ≠ g p.2 → 0 < K p.1 p.2 := by
  have hle : (μ.restrict (wholeFiberMissingSet R r)).prod
      (μ.restrict (wholeFiberMissingSet R r)) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_zero_same_row_on_missingSet K R hR r hrpos hNpos hrows hK hK0 B hcross,
    ae_mono hle hdegree, ae_mono hle hK0] with p hz hg hk hne
  have hnz : K p.1 p.2 ≠ 0 := fun he => hne (hg (hz he))
  exact lt_of_le_of_ne hk hnz.symm
end Erdos1017.KernelOperator
end
end
-- WholeRowDegreeFactorization
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_degree_eq_wholeRowDegree (W : Model Ω μ) (m : ℝ) (R : Ω → Lp ℝ 2 μ)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    ∀ᵐ x ∂μ, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = wholeRowDegree (R x) := by
  filter_upwards [hrow, Measure.ae_ae_of_ae_prod hsupport,
    KernelOperator.onL2_coe (adjacencyKernel W) (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ))] with x hr hs hop
  change KernelOperator.onL2 (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ)) x = _
  rw [hop, KernelOperator.applyKernel, wholeRowDegree]
  apply integral_congr_ae
  filter_upwards [hr, hs, Lp.coeFn_const 2 μ (1 : ℝ)] with y hry hsy hone
  rw [hone]
  simp only [Function.const_apply, mul_one]
  change W.moment CappedColor.adjacency (x, y) = _
  rw [hsy]
  change (if 0 < shiftedKernel W m x y then (1 : ℝ) else 0) = _
  rw [hry]
theorem ae_row_eq_imp_degree_eq (W : Model Ω μ) (m : ℝ) (R : Ω → Lp ℝ 2 μ)
    (hrow : ∀ᵐ x ∂μ, (R x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    ∀ᵐ p ∂μ.prod μ, R p.1 = R p.2 →
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 =
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
  have hdegree := ae_degree_eq_wholeRowDegree W m R hrow hsupport
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hdegree,
    Measure.quasiMeasurePreserving_snd.ae hdegree] with p hx hy heq
  rw [hx, hy, heq]
end Erdos1017.CappedModel
end
end
-- WholeAtomDegreeOrder
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.ae_equal_degree_missing_mem_remainder
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D : Set Ω)
    (hI : I.Countable)
    (hfibers : ∀ u ∈ I, MeasurableSet {x | ρ x = u} ∧ 0 < μ {x | ρ x = u} ∧
      (∀ᵐ p ∂(μ.restrict {x | ρ x = u}).prod (μ.restrict {x | ρ x = u}),
        adjacencyKernel W p.1 p.2 = 0) ∧
      KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
        (adjacencyKernel W) (chargeKernel W) 4 m ρ u)
    (hDeq : D = (⋃ u ∈ I, {x | ρ x = u})ᶜ)
    (r : Lp ℝ 2 μ) (hr : r ∈ I)
    (N : Set Ω)
    (hNoutside : ∀ x ∈ N, ρ x ≠ r)
    (hNnonpos : ∀ x ∈ N, r x ≤ 0) :
    ∀ᵐ x ∂μ,
      x ∈ N ∩ {x | adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = wholeRowDegree r} →
        x ∈ D := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let E := N ∩ {x | g x = wholeRowDegree r}
  have hrowr := hfibers r hr
  have hsym : ∀ᵐ p ∂μ.prod μ,
      shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hnotfiber (u : Lp ℝ 2 μ) (hu : u ∈ I) :
      μ (E ∩ {x | ρ x = u}) = 0 := by
    by_contra hzero
    have hmeet : 0 < μ (E ∩ {x | ρ x = u}) := pos_iff_ne_zero.mpr hzero
    have hru : r ≠ u := by
      intro heq
      have hempty : E ∩ {x | ρ x = u} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hNoutside x hx.1.1 (hx.2.trans heq.symm)
      rw [hempty, measure_empty] at hmeet
      exact (lt_irrefl _ hmeet).elim
    have hrowu := hfibers u hu
    have hmiss : 0 < μ ({x | ρ x = u} ∩ {x | r x ≤ 0}) := by
      apply lt_of_lt_of_le hmeet
      apply measure_mono
      intro x hx
      exact ⟨hx.2, hNnonpos x hx.1.1⟩
    obtain ⟨_, _, hcross⟩ := KernelOperator.whole_row_cross_block_zero_of_positive_nonpositive
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m ρ r u
      hrowr.2.1 hrowu.2.1 hrowr.2.2.2 hrowu.2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
      (chargeKernel_measurable W) hsym hW.moment_mem hrowu.1 hmiss
    have hdegrees := hW.wholeRowDegree_ne_of_independent_nonadjacent hd hgap hmin
      ρ r u hru hrowr.1 hrowu.1 hrowr.2.1 hrowu.2.1
      hrowr.2.2.2 hrowu.2.2.2 hrowr.2.2.1 hrowu.2.2.1
      (hcross.mono (fun _ hp => hp.2.1))
    have hdegreeu : ∀ᵐ x ∂μ.restrict {x | ρ x = u}, g x = wholeRowDegree u :=
      wholeRowFiber_degree W m ρ u hrowu.2.2.2
    have hdegreeMeet : ∀ᵐ x ∂μ.restrict (E ∩ {x | ρ x = u}),
        g x = wholeRowDegree u :=
      ae_mono (μ.restrict_mono_set (Set.inter_subset_right (s := E) (t := {x | ρ x = u}))) hdegreeu
    obtain ⟨x, hx, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hmeet.ne' hdegreeMeet
    exact hdegrees (hx.1.2.symm.trans hg)
  have havoid : ∀ᵐ x ∂μ, ∀ u ∈ I, x ∈ E → x ∉ {x | ρ x = u} := by
    apply (ae_ball_iff hI).mpr
    intro u hu
    have hnot : ∀ᵐ x ∂μ, x ∉ E ∩ {x | ρ x = u} :=
      compl_mem_ae_iff.mpr (hnotfiber u hu)
    exact hnot.mono (fun _ hx heq hxu => hx ⟨heq, hxu⟩)
  filter_upwards [havoid] with x hx hxE
  rw [hDeq]
  intro hmem
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨huI, hxu⟩ := Set.mem_iUnion.mp hu
  exact hx u huI hxE hxu
theorem FullStationaryClass.whole_atom_missing_degree_one_side
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D Bcut : Set Ω)
    (hρ : StronglyMeasurable ρ)
    (hrow : ∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x)
    (hI : I.Countable)
    (hfibers : ∀ u ∈ I, MeasurableSet {x | ρ x = u} ∧ 0 < μ {x | ρ x = u} ∧
      (∀ᵐ p ∂(μ.restrict {x | ρ x = u}).prod (μ.restrict {x | ρ x = u}),
        adjacencyKernel W p.1 p.2 = 0) ∧
      KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
        (adjacencyKernel W) (chargeKernel W) 4 m ρ u)
    (hDeq : D = (⋃ u ∈ I, {x | ρ x = u})ᶜ)
    (hDcomplete : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      W.moment CappedColor.adjacency p = 1)
    (hcross : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
      (p.1 ∈ Bcut ∧ p.2 ∉ Bcut) ∨ (p.2 ∈ Bcut ∧ p.1 ∉ Bcut))
    (r : Lp ℝ 2 μ) (hr : r ∈ I) :
    (∀ᵐ x ∂μ.restrict (KernelOperator.wholeFiberMissingSet ρ r),
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x < wholeRowDegree r) ∨
    (∀ᵐ x ∂μ.restrict (KernelOperator.wholeFiberMissingSet ρ r),
      wholeRowDegree r < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let Br := {x | ρ x = r}
  let N := KernelOperator.wholeFiberMissingSet ρ r
  let E := N ∩ {x | g x = wholeRowDegree r}
  have hs := hW.strict_gap_structure hd hgap
  have hBr := hfibers r hr
  have hN : MeasurableSet N := KernelOperator.measurableSet_wholeFiberMissingSet ρ hρ r
  have hE : MeasurableSet E := hN.inter
    (measurableSet_eq_fun (Lp.stronglyMeasurable g).measurable measurable_const)
  have hEsubD : ∀ᵐ x ∂μ, x ∈ E → x ∈ D :=
    hW.ae_equal_degree_missing_mem_remainder hd hgap hmin ρ I D hI hfibers
      hDeq r hr N (fun x hx => hx.1) (fun x hx => hx.2)
  have hED : ∀ᵐ x ∂μ.restrict E, x ∈ D := by
    filter_upwards [ae_restrict_of_ae hEsubD, ae_restrict_mem hE] with x hx he
    exact hx he
  have hleE : (μ.restrict E).prod (μ.restrict E) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hEE : ∀ᵐ p ∂(μ.restrict E).prod (μ.restrict E),
      0 < shiftedKernel W m p.1 p.2 := by
    filter_upwards [ae_mono hleE hDcomplete, ae_mono hleE hs.strict_support,
      Measure.quasiMeasurePreserving_fst.ae hED,
      Measure.quasiMeasurePreserving_snd.ae hED] with p hp hs hx hy
    have hG : W.moment CappedColor.adjacency p = 1 := hp hx hy
    rw [hG] at hs
    by_contra hnot
    have hzero : ¬0 < shiftedMoment W m p := hnot
    simp only [hzero, ↓reduceIte] at hs
    norm_num at hs
  have hBB : ∀ᵐ p ∂(μ.restrict Br).prod (μ.restrict Br),
      shiftedKernel W m p.1 p.2 = 0 :=
    shiftedKernel_zero_of_adjacency_zero W m hW.moment_mem hs.strict_support Br Br hBr.2.2.1
  have hBN : ∀ᵐ p ∂(μ.restrict Br).prod (μ.restrict N),
      shiftedKernel W m p.1 p.2 = 0 :=
    KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m) ρ hρ r
      (hBr.2.2.2.rows.mono (fun _ hx => hx.1))
      (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hx => hx.1))
  by_cases hNzero : μ N = 0
  · left
    rw [Measure.restrict_zero_set hNzero]
    simp
  · have hNpos : 0 < μ N := pos_iff_ne_zero.mpr hNzero
    have hdegree := ae_row_eq_imp_degree_eq W m ρ hrow hs.strict_support
    have hUnequal : ∀ᵐ p ∂(μ.restrict N).prod (μ.restrict N),
        g p.1 ≠ g p.2 → 0 < shiftedKernel W m p.1 p.2 :=
      KernelOperator.ae_positive_of_degree_ne_on_missingSet
        (shiftedKernel W m) ρ hρ r hBr.2.1 hNpos
        (hBr.2.2.2.rows.mono (fun _ hx => hx.1))
        (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hx => hx.1))
        Bcut hcross (fun x => g x) hdegree
    exact hW.neighborhood_degree_one_side hd hgap Br N hBr.1 hN hBr.2.1
      (wholeRowDegree r) (wholeRowFiber_degree W m ρ r hBr.2.2.2)
      hBB hBN hUnequal hEE
end Erdos1017.CappedModel
end
end
-- GeneralDegreeStraddle
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_positive_tangent_of_degree_straddle_nonnegative_base
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hsym : T.toLinearMap.IsSymmetric)
    (g b l u : Lp ℝ 2 μ)
    (hb : b ∈ boundedL2Submodule μ) (hl : l ∈ boundedL2Submodule μ)
    (hu : u ∈ boundedL2Submodule μ)
    (hbm : (∫ x, b x ∂μ) = 1) (hlm : (∫ x, l x ∂μ) = 1)
    (hum : (∫ x, u x ∂μ) = 1)
    (hbb : 0 ≤ ⟪T b, b⟫) (hbl : ⟪T b, l⟫ = 0) (hbu : ⟪T b, u⟫ = 0)
    (hll : 0 ≤ ⟪T l, l⟫) (huu : 0 ≤ ⟪T u, u⟫) (hlu : 0 < ⟪T l, u⟫)
    (hlower : ⟪g, l⟫ < ⟪g, b⟫) (hupper : ⟪g, b⟫ < ⟪g, u⟫) :
    ∃ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ ∧ (∫ x, f x ∂μ) = 0 ∧
      ⟪g, f⟫ = 0 ∧ 0 < ⟪T f, f⟫ := by
  let α := (⟪g, u⟫ - ⟪g, b⟫) / (⟪g, u⟫ - ⟪g, l⟫)
  let β := (⟪g, b⟫ - ⟪g, l⟫) / (⟪g, u⟫ - ⟪g, l⟫)
  have hden : 0 < ⟪g, u⟫ - ⟪g, l⟫ := by linarith
  have hα : 0 < α := div_pos (sub_pos.mpr hupper) hden
  have hβ : 0 < β := div_pos (sub_pos.mpr hlower) hden
  have hsum : α + β = 1 := by
    dsimp only [α, β]
    field_simp
    ring
  have hdegree : α * ⟪g, l⟫ + β * ⟪g, u⟫ = ⟪g, b⟫ := by
    dsimp only [α, β]
    field_simp
    ring
  have hswap (v w : Lp ℝ 2 μ) : ⟪T v, w⟫ = ⟪T w, v⟫ := by
    calc
      _ = ⟪v, T w⟫ := hsym v w
      _ = _ := real_inner_comm _ _
  have hlb : ⟪T l, b⟫ = 0 := (hswap l b).trans hbl
  have hub : ⟪T u, b⟫ = 0 := (hswap u b).trans hbu
  have hul : ⟪T u, l⟫ = ⟪T l, u⟫ := hswap u l
  let f := α • l + β • u - b
  refine ⟨f, (boundedL2Submodule μ).sub_mem ((boundedL2Submodule μ).add_mem
    ((boundedL2Submodule μ).smul_mem α hl) ((boundedL2Submodule μ).smul_mem β hu)) hb, ?_, ?_, ?_⟩
  · rw [← inner_constant_one]
    simp only [f, inner_sub_right, inner_add_right, real_inner_smul_right,
      inner_constant_one, hlm, hum, hbm, mul_one]
    linarith
  · simp only [f, inner_sub_right, inner_add_right, real_inner_smul_right]
    linarith
  · have hexp : ⟪T f, f⟫ = α ^ 2 * ⟪T l, l⟫ + β ^ 2 * ⟪T u, u⟫ +
        2 * α * β * ⟪T l, u⟫ + ⟪T b, b⟫ := by
      simp only [f, map_sub, map_add, map_smul, inner_sub_left, inner_sub_right,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hbl, hbu, hlb, hub, hul]
      ring
    rw [hexp]
    have hcross : 0 < 2 * α * β * ⟪T l, u⟫ + ⟪T b, b⟫ := by positivity
    have hleft := mul_nonneg (sq_nonneg α) hll
    have hright := mul_nonneg (sq_nonneg β) huu
    linarith
theorem not_degree_straddle_nonnegative_base
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (hpos : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2) (g b l u : Lp ℝ 2 μ)
    (hnonpos : ∀ f : Lp ℝ 2 μ, f ∈ boundedL2Submodule μ →
      (∫ x, f x ∂μ) = 0 → ⟪g, f⟫ = 0 → ⟪operator K hB0 hK hB f, f⟫ ≤ 0)
    (hb : b ∈ boundedL2Submodule μ) (hl : l ∈ boundedL2Submodule μ)
    (hu : u ∈ boundedL2Submodule μ)
    (hbpos : ∀ᵐ x ∂μ, 0 ≤ b x) (hlpos : ∀ᵐ x ∂μ, 0 ≤ l x) (hupos : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hbm : (∫ x, b x ∂μ) = 1) (hlm : (∫ x, l x ∂μ) = 1)
    (hum : (∫ x, u x ∂μ) = 1)
    (hbl : ⟪operator K hB0 hK hB b, l⟫ = 0)
    (hbu : ⟪operator K hB0 hK hB b, u⟫ = 0)
    (hlu : 0 < ⟪operator K hB0 hK hB l, u⟫) :
    ¬(⟪g, l⟫ < ⟪g, b⟫ ∧ ⟪g, b⟫ < ⟪g, u⟫) := by
  rintro ⟨hlower, hupper⟩
  obtain ⟨f, hf, hm, hd, he⟩ := exists_positive_tangent_of_degree_straddle_nonnegative_base
    (operator K hB0 hK hB) (operator_symmetric K hB0 hK hB hsym)
    g b l u hb hl hu hbm hlm hum
    (operator_inner_nonneg_of_nonnegative K hB0 hK hB hpos b b hbpos hbpos) hbl hbu
    (operator_inner_nonneg_of_nonnegative K hB0 hK hB hpos l l hlpos hlpos)
    (operator_inner_nonneg_of_nonnegative K hB0 hK hB hpos u u hupos hupos)
    hlu hlower hupper
  exact (not_le_of_gt he) (hnonpos f hf hm hd)
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.not_degree_straddle_sets_nonnegative_base
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (b l u : Set Ω) (hb : MeasurableSet b) (hl : MeasurableSet l) (hu : MeasurableSet u)
    (hbpos : 0 < μ b) (hlpos : 0 < μ l) (hupos : 0 < μ u)
    (hbl : ∀ᵐ p ∂(μ.restrict b).prod (μ.restrict l), shiftedKernel W m p.1 p.2 = 0)
    (hbu : ∀ᵐ p ∂(μ.restrict b).prod (μ.restrict u), shiftedKernel W m p.1 p.2 = 0)
    (hlu : ∀ᵐ p ∂(μ.restrict l).prod (μ.restrict u), 0 < shiftedKernel W m p.1 p.2) :
    ¬(⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 l hl⟫ <
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 b hb⟫ ∧
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 b hb⟫ <
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), KernelOperator.normalizedSetL2 u hu⟫) := by
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hswap (v w : Lp ℝ 2 μ) : ⟪shiftedOperator W m v, w⟫ = ⟪shiftedOperator W m w, v⟫ := by
    calc
      _ = ⟪v, shiftedOperator W m w⟫ :=
        KernelOperator.operator_symmetric _ _ _ _ hsym v w
      _ = _ := real_inner_comm _ _
  apply KernelOperator.not_degree_straddle_nonnegative_base (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
    (hW.moment_mem.mono (fun _ hp => hp.1))
    (adjacencyOperator W (Lp.const 2 μ (1 : ℝ)))
    (KernelOperator.normalizedSetL2 b hb) (KernelOperator.normalizedSetL2 l hl)
    (KernelOperator.normalizedSetL2 u hu)
    (hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular)
    (KernelOperator.normalizedSetL2_bounded b hb) (KernelOperator.normalizedSetL2_bounded l hl)
    (KernelOperator.normalizedSetL2_bounded u hu)
    (KernelOperator.normalizedSetL2_nonnegative b hb)
    (KernelOperator.normalizedSetL2_nonnegative l hl) (KernelOperator.normalizedSetL2_nonnegative u hu)
    (KernelOperator.normalizedSetL2_integral b hb hbpos)
    (KernelOperator.normalizedSetL2_integral l hl hlpos)
    (KernelOperator.normalizedSetL2_integral u hu hupos)
  · change ⟪shiftedOperator W m _, _⟫ = 0
    rw [hswap]
    exact KernelOperator.operator_inner_normalizedSetL2_eq_zero _ _ _ _ b l hb hl hbl
  · change ⟪shiftedOperator W m _, _⟫ = 0
    rw [hswap]
    exact KernelOperator.operator_inner_normalizedSetL2_eq_zero _ _ _ _ b u hb hu hbu
  · change 0 < ⟪shiftedOperator W m _, _⟫
    rw [hswap]
    exact KernelOperator.operator_inner_normalizedSetL2_pos _ _ _ _ l u hl hu hlpos hupos hlu
end Erdos1017.CappedModel
end
end
-- DiffuseDegreeOrder
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
private theorem positive_cross_of_common_missing
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R)
    (r u : Lp ℝ 2 μ) (hru : r ≠ u)
    (hrpos : 0 < μ {x | R x = r}) (hupos : 0 < μ {x | R x = u})
    (hrrows : ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ))
    (hurows : ∀ᵐ x ∂μ.restrict {x | R x = u}, K x =ᵐ[μ] (u : Ω → ℝ))
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (B : Set Ω)
    (hcut : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → R p.1 ≠ R p.2 →
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B))
    (S : Set Ω) (hSpos : 0 < μ S)
    (hSr : S ⊆ wholeFiberMissingSet R r)
    (hSu : S ⊆ wholeFiberMissingSet R u) :
    ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
      0 < K p.1 p.2 := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hrmeas : MeasurableSet {x | R x = r} := hR.measurable (measurableSet_singleton r)
  have humeas : MeasurableSet {x | R x = u} := hR.measurable (measurableSet_singleton u)
  have hNrpos : 0 < μ (wholeFiberMissingSet R r) :=
    lt_of_lt_of_le hSpos (measure_mono hSr)
  have hNupos : 0 < μ (wholeFiberMissingSet R u) :=
    lt_of_lt_of_le hSpos (measure_mono hSu)
  have hrside := opposite_cut_sides_of_positive_missingSet K R hR r hrpos hNrpos
    hrrows hK hK0 B hcut
  have huside := opposite_cut_sides_of_positive_missingSet K R hR u hupos hNupos
    hurows hK hK0 B hcut
  have hsame :
      ((∀ᵐ x ∂μ.restrict {x | R x = r}, x ∈ B) ∧
        (∀ᵐ x ∂μ.restrict {x | R x = u}, x ∈ B)) ∨
      ((∀ᵐ x ∂μ.restrict {x | R x = r}, x ∉ B) ∧
        (∀ᵐ x ∂μ.restrict {x | R x = u}, x ∉ B)) := by
    rcases hrside with ⟨hrB, hNrnotB⟩ | ⟨hrnotB, hNrB⟩ <;>
      rcases huside with ⟨huB, hNunotB⟩ | ⟨hunotB, hNuB⟩
    · exact Or.inl ⟨hrB, huB⟩
    · have hSnotB : ∀ᵐ x ∂μ.restrict S, x ∉ B :=
        ae_mono (μ.restrict_mono_set hSr) hNrnotB
      have hSB : ∀ᵐ x ∂μ.restrict S, x ∈ B :=
        ae_mono (μ.restrict_mono_set hSu) hNuB
      obtain ⟨x, _, hx, hy⟩ :=
        Measure.exists_mem_of_measure_ne_zero_of_ae hSpos.ne' (hSnotB.and hSB)
      exact (hx hy).elim
    · have hSB : ∀ᵐ x ∂μ.restrict S, x ∈ B :=
        ae_mono (μ.restrict_mono_set hSr) hNrB
      have hSnotB : ∀ᵐ x ∂μ.restrict S, x ∉ B :=
        ae_mono (μ.restrict_mono_set hSu) hNunotB
      obtain ⟨x, _, hx, hy⟩ :=
        Measure.exists_mem_of_measure_ne_zero_of_ae hSpos.ne' (hSB.and hSnotB)
      exact (hy hx).elim
    · exact Or.inr ⟨hrnotB, hunotB⟩
  have hle : (μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hcut' : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
      K p.1 p.2 = 0 → R p.1 ≠ R p.2 →
        (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B) := ae_mono hle hcut
  have hK0' : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
      0 ≤ K p.1 p.2 := ae_mono hle hK0
  have hrmem : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
      R p.1 = r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hrmeas)
  have humem : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict {x | R x = u}),
      R p.2 = u :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem humeas)
  rcases hsame with ⟨hrB, huB⟩ | ⟨hrnotB, hunotB⟩
  · filter_upwards [hcut', hK0', hrmem, humem,
      Measure.quasiMeasurePreserving_fst.ae hrB,
      Measure.quasiMeasurePreserving_snd.ae huB] with p hc hk hx hy hb hcB
    have hne : R p.1 ≠ R p.2 := by rw [hx, hy]; exact hru
    have hnz : K p.1 p.2 ≠ 0 := by
      intro hz
      exact (hc hz hne).elim (fun h => h.2 hcB) (fun h => h.2 hb)
    exact lt_of_le_of_ne hk hnz.symm
  · filter_upwards [hcut', hK0', hrmem, humem,
      Measure.quasiMeasurePreserving_fst.ae hrnotB,
      Measure.quasiMeasurePreserving_snd.ae hunotB] with p hc hk hx hy hb hcB
    have hne : R p.1 ≠ R p.2 := by rw [hx, hy]; exact hru
    have hnz : K p.1 p.2 ≠ 0 := by
      intro hz
      exact (hc hz hne).elim (fun h => hb h.1) (fun h => hcB h.1)
    exact lt_of_le_of_ne hk hnz.symm
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.no_diffuse_degree_straddle_between_whole_rows
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (B : Set Ω)
    (hcut : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → R p.1 ≠ R p.2 →
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B))
    (r u : Lp ℝ 2 μ) (hru : r ≠ u)
    (hrpos : 0 < μ {x | R x = r}) (hupos : 0 < μ {x | R x = u})
    (hr : KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) 4 m R r)
    (hu : KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) 4 m R u)
    (S : Set Ω) (hS : MeasurableSet S) (hSpos : 0 < μ S)
    (hSr : S ⊆ KernelOperator.wholeFiberMissingSet R r)
    (hSu : S ⊆ KernelOperator.wholeFiberMissingSet R u)
    (hdegree : ∀ᵐ x ∂μ.restrict S,
      wholeRowDegree r < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x ∧
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x < wholeRowDegree u) :
    False := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hrmeas : MeasurableSet {x | R x = r} := hR.measurable (measurableSet_singleton r)
  have humeas : MeasurableSet {x | R x = u} := hR.measurable (measurableSet_singleton u)
  have hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedKernel W m p.1 p.2 :=
    hW.moment_mem.mono (fun _ hp => hp.1)
  have hrzero : ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod (μ.restrict S),
      shiftedKernel W m p.1 p.2 = 0 :=
    ae_mono (Measure.prod_mono le_rfl (μ.restrict_mono_set hSr))
      (KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m) R hR r
        (hr.rows.mono (fun _ h => h.1)) (shiftedKernel_measurable W m) hK0)
  have huzero : ∀ᵐ p ∂(μ.restrict {x | R x = u}).prod (μ.restrict S),
      shiftedKernel W m p.1 p.2 = 0 :=
    ae_mono (Measure.prod_mono le_rfl (μ.restrict_mono_set hSu))
      (KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m) R hR u
        (hu.rows.mono (fun _ h => h.1)) (shiftedKernel_measurable W m) hK0)
  have hSrz := (Measure.measurePreserving_swap (μ := μ.restrict S)
    (ν := μ.restrict {x | R x = r})).quasiMeasurePreserving.ae hrzero
  have hSuz := (Measure.measurePreserving_swap (μ := μ.restrict S)
    (ν := μ.restrict {x | R x = u})).quasiMeasurePreserving.ae huzero
  have hSrzero : ∀ᵐ p ∂(μ.restrict S).prod (μ.restrict {x | R x = r}),
      shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hSrz, ae_mono (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self) (shiftedMoment_symm W m)] with p hp hs
    exact hs.symm.trans hp
  have hSuzero : ∀ᵐ p ∂(μ.restrict S).prod (μ.restrict {x | R x = u}),
      shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hSuz, ae_mono (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self) (shiftedMoment_symm W m)] with p hp hs
    exact hs.symm.trans hp
  have hruPos := KernelOperator.positive_cross_of_common_missing
    (shiftedKernel W m) R hR r u hru hrpos hupos
    (hr.rows.mono (fun _ h => h.1)) (hu.rows.mono (fun _ h => h.1))
    (shiftedKernel_measurable W m) hK0 B hcut S hSpos hSr hSu
  have hrdegree := wholeRowFiber_degree W m R r hr
  have hudegree := wholeRowFiber_degree W m R u hu
  have hravg := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq
    {x | R x = r} hrmeas hrpos g (wholeRowDegree r) hrdegree
  have huavg := KernelOperator.normalizedSetL2_inner_eq_of_ae_eq
    {x | R x = u} humeas hupos g (wholeRowDegree u) hudegree
  have hSabove := KernelOperator.normalizedSetL2_inner_gt_of_ae_gt
    S hS hSpos g (wholeRowDegree r) (hdegree.mono (fun _ h => h.1))
  have hSbelow := KernelOperator.normalizedSetL2_inner_lt_of_ae_lt
    S hS hSpos g (wholeRowDegree u) (hdegree.mono (fun _ h => h.2))
  exact (hW.not_degree_straddle_sets_nonnegative_base hd hgap
    S {x | R x = r} {x | R x = u} hS hrmeas humeas hSpos hrpos hupos
    hSrzero hSuzero hruPos)
    ⟨hravg.trans_lt hSabove, hSbelow.trans_eq huavg.symm⟩
theorem FullStationaryClass.ae_diffuse_no_degree_straddle
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (R : Ω → Lp ℝ 2 μ) (hR : StronglyMeasurable R) (B : Set Ω)
    (hcut : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → R p.1 ≠ R p.2 →
      (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B))
    (I : Set (Lp ℝ 2 μ)) (hI : I.Countable)
    (hfibers : ∀ r ∈ I,
      0 < μ {x | R x = r} ∧
        KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
          (adjacencyKernel W) (chargeKernel W) 4 m R r)
    (D : Set Ω) (hD : MeasurableSet D)
    (hDeq : D = (⋃ r ∈ I, {x | R x = r})ᶜ) :
    ∀ᵐ x ∂μ.restrict D, ¬∃ r ∈ I, ∃ u ∈ I,
      r ≠ u ∧ r x ≤ 0 ∧ u x ≤ 0 ∧
        wholeRowDegree r < adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x ∧
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x < wholeRowDegree u := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let : Countable I := hI.to_subtype
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hgmeas : Measurable (fun x => g x) := (Lp.stronglyMeasurable g).measurable
  have hDnot (x : Ω) (hx : x ∈ D) (r : Lp ℝ 2 μ) (hr : r ∈ I) : R x ≠ r := by
    rw [hDeq] at hx
    intro heq
    exact hx (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr, heq⟩⟩)
  have hpair (r u : I) : ∀ᵐ x ∂μ.restrict D,
      ¬(r.val ≠ u.val ∧ r.val x ≤ 0 ∧ u.val x ≤ 0 ∧
        wholeRowDegree r.val < g x ∧ g x < wholeRowDegree u.val) := by
    by_cases hru : r.val ≠ u.val
    · let S : Set Ω := {x | x ∈ D ∧ r.val x ≤ 0 ∧ u.val x ≤ 0 ∧
        wholeRowDegree r.val < g x ∧ g x < wholeRowDegree u.val}
      have hrmeas : Measurable (fun x => (r.val : Ω → ℝ) x) :=
        (Lp.stronglyMeasurable r.val).measurable
      have humeas : Measurable (fun x => (u.val : Ω → ℝ) x) :=
        (Lp.stronglyMeasurable u.val).measurable
      have hS : MeasurableSet S := by
        dsimp only [S]
        exact hD.inter ((measurableSet_le hrmeas measurable_const).inter
          ((measurableSet_le humeas measurable_const).inter
            ((measurableSet_lt measurable_const hgmeas).inter
              (measurableSet_lt hgmeas measurable_const))))
      have hSzero : μ S = 0 := by
        by_contra hnz
        have hSpos : 0 < μ S := pos_iff_ne_zero.mpr hnz
        obtain ⟨hrpos, hrdata⟩ := hfibers r.val r.property
        obtain ⟨hupos, hudata⟩ := hfibers u.val u.property
        have hSr : S ⊆ KernelOperator.wholeFiberMissingSet R r.val := by
          intro x hx
          change x ∈ D ∧ r.val x ≤ 0 ∧ u.val x ≤ 0 ∧
            wholeRowDegree r.val < g x ∧ g x < wholeRowDegree u.val at hx
          exact ⟨hDnot x hx.1 r.val r.property, hx.2.1⟩
        have hSu : S ⊆ KernelOperator.wholeFiberMissingSet R u.val := by
          intro x hx
          change x ∈ D ∧ r.val x ≤ 0 ∧ u.val x ≤ 0 ∧
            wholeRowDegree r.val < g x ∧ g x < wholeRowDegree u.val at hx
          exact ⟨hDnot x hx.1 u.val u.property, hx.2.2.1⟩
        have hdegree : ∀ᵐ x ∂μ.restrict S,
            wholeRowDegree r.val < g x ∧ g x < wholeRowDegree u.val :=
          ae_restrict_of_forall_mem hS (fun x hx => by
            change x ∈ D ∧ r.val x ≤ 0 ∧ u.val x ≤ 0 ∧
              wholeRowDegree r.val < g x ∧ g x < wholeRowDegree u.val at hx
            exact hx.2.2.2)
        exact hW.no_diffuse_degree_straddle_between_whole_rows hd hgap R hR B hcut
          r.val u.val hru hrpos hupos hrdata hudata S hS hSpos hSr hSu hdegree
      have hnotS : ∀ᵐ x ∂μ.restrict D, x ∉ S :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hSzero)
      filter_upwards [ae_restrict_mem hD, hnotS] with x hxD hxS hx
      rcases hx with ⟨_, hrx, hux, hlo, hhi⟩
      exact hxS ⟨hxD, hrx, hux, hlo, hhi⟩
    · exact Filter.Eventually.of_forall (fun _ hx => hru hx.1)
  have hall : ∀ᵐ x ∂μ.restrict D, ∀ r u : I,
      ¬(r.val ≠ u.val ∧ r.val x ≤ 0 ∧ u.val x ≤ 0 ∧
        wholeRowDegree r.val < g x ∧ g x < wholeRowDegree u.val) :=
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun u => hpair r u))
  filter_upwards [hall] with x hx hbad
  obtain ⟨r, hr, u, hu, hru, hrx, hux, hlo, hhi⟩ := hbad
  exact hx ⟨r, hr⟩ ⟨u, hu⟩ ⟨hru, hrx, hux, hlo, hhi⟩
end Erdos1017.CappedModel
end
end
-- SelectedHighLowClassification
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
def actualZeroRelation (W : Model Ω μ) (m : ℝ) (ρ : Ω → Lp ℝ 2 μ) :
    Set (Ω × Ω) :=
  {p | shiftedKernel W m p.1 p.2 = 0 ∧ ρ p.1 ≠ ρ p.2}
omit [IsProbabilityMeasure μ] in
theorem measurableSet_actualZeroRelation (W : Model Ω μ) (m : ℝ)
    (ρ : Ω → Lp ℝ 2 μ) (hρ : StronglyMeasurable ρ) :
    MeasurableSet (actualZeroRelation W m ρ) := by
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hK : Measurable (fun p : Ω × Ω => shiftedKernel W m p.1 p.2) :=
    (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
  have hneq : MeasurableSet {p : Ω × Ω | ρ p.1 ≠ ρ p.2} :=
    (measurableSet_eq_fun (hρ.measurable.comp measurable_fst)
      (hρ.measurable.comp measurable_snd)).compl
  exact (measurableSet_eq_fun hK measurable_const).inter hneq
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem actualZeroRelation_symm (W : Model Ω μ) (m : ℝ) (ρ : Ω → Lp ℝ 2 μ) :
    ∀ᵐ p ∂μ.prod μ, p ∈ actualZeroRelation W m ρ ↔
      p.swap ∈ actualZeroRelation W m ρ := by
  filter_upwards [shiftedMoment_symm W m] with p hp
  change (shiftedMoment W m p = 0 ∧ ρ p.1 ≠ ρ p.2) ↔
    (shiftedMoment W m p.swap = 0 ∧ ρ p.2 ≠ ρ p.1)
  rw [hp]
  simp only [ne_comm]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_columns_of_homogeneous_rows
    (K : Ω → Ω → ℝ)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (s : Set Ω) (r : Ω → ℝ) (hr : StronglyMeasurable r)
    (hrows : ∀ᵐ x ∂μ.restrict s, K x =ᵐ[μ] r) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ.restrict s, K x y = r x := by
  have hle : (μ.restrict s).prod μ ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hm := hK.mono_measure hle
  have hgood : ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂μ,
      hm.mk (fun p : Ω × Ω => K p.1 p.2) (x, y) = r y := by
    filter_upwards [hrows, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with x hx heq
    filter_upwards [hx, heq] with y hy hz
    exact hz.symm.trans hy
  have hprod : ∀ᵐ p ∂(μ.restrict s).prod μ, K p.1 p.2 = r p.2 := by
    apply hm.ae_eq_mk.trans
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm.stronglyMeasurable_mk.measurable
      (hr.comp_measurable measurable_snd).measurable)).mpr hgood
  have hswap :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ.restrict s)).quasiMeasurePreserving.ae hprod
  have hsym' : ∀ᵐ p ∂μ.prod (μ.restrict s), K p.1 p.2 = K p.2 p.1 :=
    ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hsym
  apply Measure.ae_ae_of_ae_prod (p := fun p : Ω × Ω => K p.1 p.2 = r p.1)
  filter_upwards [hswap, hsym'] with p hp hq
  exact hq.trans hp
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem exists_positive_fiber_of_ae_cover {ι : Type*} [Countable ι]
    (S : Set Ω) (T : ι → Set Ω) (hSpos : 0 < μ S)
    (hcover : ∀ᵐ x ∂μ, x ∈ S → ∃ i, x ∈ T i) :
    ∃ i, 0 < μ (S ∩ T i) := by
  have heq : μ S = μ (⋃ i, S ∩ T i) := by
    apply measure_congr
    filter_upwards [hcover] with x hx

    constructor
    · intro h
      obtain ⟨i, hi⟩ := hx h
      exact mem_iUnion.mpr ⟨i, ⟨h, hi⟩⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hi.1
  apply exists_measure_pos_of_not_measure_iUnion_null
  rw [← heq]
  exact hSpos.ne'
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem exists_common_fiber_witness
    (R : Ω → Lp ℝ 2 μ) (r : Lp ℝ 2 μ) (S : Set Ω)
    (K : Ω → Ω → ℝ) (g : Ω → ℝ) (x : Ω)
    (hpos : 0 < μ (S ∩ {y | R y = r}))
    (hcol : ∀ᵐ y ∂μ.restrict {y | R y = r}, K x y = r x)
    (hdegree : ∀ᵐ y ∂μ.restrict {y | R y = r},
      g y = Erdos1017.CappedModel.wholeRowDegree r) :
    ∃ y ∈ S, K x y = r x ∧
      g y = Erdos1017.CappedModel.wholeRowDegree r := by
  have hsub : S ∩ {y | R y = r} ⊆ {y | R y = r} := fun _ hy => hy.2
  have hc : ∀ᵐ y ∂μ.restrict (S ∩ {y | R y = r}), K x y = r x :=
    ae_mono (μ.restrict_mono_set hsub) hcol
  have hd : ∀ᵐ y ∂μ.restrict (S ∩ {y | R y = r}),
      g y = Erdos1017.CappedModel.wholeRowDegree r :=
    ae_mono (μ.restrict_mono_set hsub) hdegree
  obtain ⟨y, hy, hcy, hdy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (hc.and hd)
  exact ⟨y, hy.1, hcy, hdy⟩
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem lower_fiber_of_positive_section
    (R : Ω → Lp ℝ 2 μ) (r : Lp ℝ 2 μ) (S : Set Ω)
    (K : Ω → Ω → ℝ) (g : Ω → ℝ) (x : Ω)
    (hpos : 0 < μ (S ∩ {y | R y = r}))
    (hcol : ∀ᵐ y ∂μ.restrict {y | R y = r}, K x y = r x)
    (hdegree : ∀ᵐ y ∂μ.restrict {y | R y = r},
      g y = Erdos1017.CappedModel.wholeRowDegree r)
    (hS : ∀ y ∈ S, K x y = 0 ∧ g y < g x) :
    r x = 0 ∧ Erdos1017.CappedModel.wholeRowDegree r < g x := by
  obtain ⟨y, hy, hcy, hdy⟩ :=
    exists_common_fiber_witness R r S K g x hpos hcol hdegree
  obtain ⟨hzero, hlt⟩ := hS y hy
  exact ⟨hcy.symm.trans hzero, hdy ▸ hlt⟩
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem upper_fiber_of_positive_section
    (R : Ω → Lp ℝ 2 μ) (r : Lp ℝ 2 μ) (S : Set Ω)
    (K : Ω → Ω → ℝ) (g : Ω → ℝ) (x : Ω)
    (hpos : 0 < μ (S ∩ {y | R y = r}))
    (hcol : ∀ᵐ y ∂μ.restrict {y | R y = r}, K x y = r x)
    (hdegree : ∀ᵐ y ∂μ.restrict {y | R y = r},
      g y = Erdos1017.CappedModel.wholeRowDegree r)
    (hS : ∀ y ∈ S, K x y = 0 ∧ g x < g y) :
    r x = 0 ∧ g x < Erdos1017.CappedModel.wholeRowDegree r := by
  obtain ⟨y, hy, hcy, hdy⟩ :=
    exists_common_fiber_witness R r S K g x hpos hcol hdegree
  obtain ⟨hzero, hlt⟩ := hS y hy
  exact ⟨hcy.symm.trans hzero, hdy ▸ hlt⟩
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_no_both_of_homogeneous_sections
    (Z : Set (Ω × Ω)) (g : Ω → ℝ) (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (s N : Set Ω) (a : ℝ)
    (hdegree : g =ᵐ[μ.restrict s] fun _ => a)
    (hsections : ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂μ, (x, y) ∈ Z ↔ y ∈ N)
    (hside : (∀ᵐ y ∂μ.restrict N, g y < a) ∨
      (∀ᵐ y ∂μ.restrict N, a < g y))
    (hN : MeasurableSet N) :
    ∀ᵐ x ∂μ.restrict s,
      OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
        OrderedZeroRelation.rightNeighborMass μ Z g x = 0 := by
  have hsym' := ae_restrict_of_ae (s := s) (Measure.ae_ae_of_ae_prod hsym)
  rcases hside with hlo | hhi
  · have hlo' := (ae_restrict_iff' hN).mp hlo
    filter_upwards [hdegree, hsections, hsym'] with x hx hs hz
    right
    have hno : ∀ᵐ y ∂μ, ¬((x, y) ∈ Z ∧ g x < g y) := by
      filter_upwards [hs, hlo'] with y hy hly
      rintro ⟨hxy, hlt⟩
      exact (not_lt_of_ge (le_of_lt (hly (hy.mp hxy)))) (hx ▸ hlt)
    simpa only [OrderedZeroRelation.rightNeighborMass, ae_iff, not_not,
      Set.ofPred_mem_eq] using hno
  · have hhi' := (ae_restrict_iff' hN).mp hhi
    filter_upwards [hdegree, hsections, hsym'] with x hx hs hz
    left
    have hno : ∀ᵐ y ∂μ, ¬((y, x) ∈ Z ∧ g y < g x) := by
      filter_upwards [hs, hhi', hz] with y hy hhy hzy
      rintro ⟨hyx, hlt⟩
      exact (not_lt_of_ge (le_of_lt (hhy (hy.mp (hzy.mpr hyx))))) (hx ▸ hlt)
    simpa only [OrderedZeroRelation.leftNeighborMass, ae_iff, not_not,
      Set.ofPred_mem_eq] using hno
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_relation_section_of_homogeneous_rows
    (K : Ω → Ω → ℝ) (R : Ω → Lp ℝ 2 μ)
    (r : Lp ℝ 2 μ)
    (hrows : ∀ᵐ x ∂μ.restrict {x | R x = r}, K x =ᵐ[μ] (r : Ω → ℝ))
    (hmem : ∀ᵐ x ∂μ.restrict {x | R x = r}, R x = r) :
    ∀ᵐ x ∂μ.restrict {x | R x = r}, ∀ᵐ y ∂μ,
      (K x y = 0 ∧ R x ≠ R y) ↔ (r y = 0 ∧ R y ≠ r) := by
  filter_upwards [hrows, hmem] with x hx hxr
  filter_upwards [hx] with y hxy
  rw [hxy, hxr]
  simp only [ne_comm]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_no_both_of_diffuse_cover
    (K : Ω → Ω → ℝ) (g : Ω → ℝ) (R : Ω → Lp ℝ 2 μ)
    (I : Set (Lp ℝ 2 μ)) (D : Set Ω) (hD : MeasurableSet D)
    (hI : I.Countable)
    (hDeq : D = (⋃ r ∈ I, {x | R x = r})ᶜ)
    (Z : Set (Ω × Ω))
    (hzero : ∀ p ∈ Z, K p.1 p.2 = 0)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (hnoDD : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → p ∉ Z)
    (hcolumns : ∀ r ∈ I, ∀ᵐ x ∂μ,
      ∀ᵐ y ∂μ.restrict {y | R y = r}, K x y = r x)
    (hdegrees : ∀ r ∈ I, g =ᵐ[μ.restrict {y | R y = r}]
      fun _ => wholeRowDegree r)
    (hnostraddle : ∀ᵐ x ∂μ.restrict D, ¬∃ r ∈ I, ∃ u ∈ I,
      r ≠ u ∧ r x ≤ 0 ∧ u x ≤ 0 ∧
        wholeRowDegree r < g x ∧ g x < wholeRowDegree u) :
    ∀ᵐ x ∂μ.restrict D,
      OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
        OrderedZeroRelation.rightNeighborMass μ Z g x = 0 := by
  let : Countable I := hI.to_subtype
  let Slo (x : Ω) := {y | (x, y) ∈ Z ∧ g y < g x}
  let Shi (x : Ω) := {y | (x, y) ∈ Z ∧ g x < g y}
  have hcolumnsAll : ∀ᵐ x ∂μ, ∀ r ∈ I,
      ∀ᵐ y ∂μ.restrict {y | R y = r}, K x y = r x := by
    apply (ae_ball_iff hI).mpr
    intro r hr
    exact hcolumns r hr
  have hsymSections := Measure.ae_ae_of_ae_prod hsym
  have hnoDDSections := Measure.ae_ae_of_ae_prod hnoDD
  have hcover (x : Ω) (hxD : x ∈ D)
      (hx : ∀ᵐ y ∂μ, x ∈ D → y ∈ D → (x, y) ∉ Z)
      (S : Set Ω) (hS : ∀ y ∈ S, (x, y) ∈ Z) :
      ∀ᵐ y ∂μ, y ∈ S → ∃ r : I, R y = r.val := by
    filter_upwards [hx] with y hy hyS
    have hyNotD : y ∉ D := fun hyD => hy hxD hyD (hS y hyS)
    have hyU : y ∈ ⋃ r ∈ I, {x | R x = r} := by
      simpa only [hDeq, mem_compl_iff, not_not] using hyNotD
    obtain ⟨r, hr⟩ := mem_iUnion.mp hyU
    obtain ⟨hrI, hyr⟩ := mem_iUnion.mp hr
    exact ⟨⟨r, hrI⟩, hyr⟩
  have hglobal : ∀ᵐ x ∂μ,
      x ∈ D → ¬∃ r ∈ I, ∃ u ∈ I,
        r ≠ u ∧ r x ≤ 0 ∧ u x ≤ 0 ∧
          wholeRowDegree r < g x ∧ g x < wholeRowDegree u :=
    (ae_restrict_iff' hD).mp hnostraddle
  have hresult : ∀ᵐ x ∂μ, x ∈ D →
      OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
        OrderedZeroRelation.rightNeighborMass μ Z g x = 0 := by
    filter_upwards [hsymSections, hnoDDSections, hcolumnsAll, hglobal]
      with x hxsym hxnoDD hxcol hnostr hxD
    by_cases hleft : OrderedZeroRelation.leftNeighborMass μ Z g x = 0
    · exact Or.inl hleft
    right
    by_contra hright
    have hleftEq : OrderedZeroRelation.leftNeighborMass μ Z g x = μ (Slo x) := by
      apply measure_congr
      filter_upwards [hxsym] with y hy

      change ((y, x) ∈ Z ∧ g y < g x) ↔ ((x, y) ∈ Z ∧ g y < g x)
      simpa only [Prod.swap_prod_mk] using and_congr hy.symm Iff.rfl
    have hloPos : 0 < μ (Slo x) := by
      rw [← hleftEq]
      exact pos_iff_ne_zero.mpr hleft
    have hhiPos : 0 < μ (Shi x) := pos_iff_ne_zero.mpr hright
    obtain ⟨r, hrpos⟩ := exists_positive_fiber_of_ae_cover (μ := μ)
      (Slo x) (fun r : I => {y | R y = r.val}) hloPos
      (hcover x hxD hxnoDD (Slo x) (fun _ hy => hy.1))
    obtain ⟨u, hupos⟩ := exists_positive_fiber_of_ae_cover (μ := μ)
      (Shi x) (fun r : I => {y | R y = r.val}) hhiPos
      (hcover x hxD hxnoDD (Shi x) (fun _ hy => hy.1))
    have hr := lower_fiber_of_positive_section R r.val (Slo x) K g x
      hrpos (hxcol r.val r.property) (hdegrees r.val r.property)
      (fun y hy => ⟨hzero (x, y) hy.1, hy.2⟩)
    have hu := upper_fiber_of_positive_section R u.val (Shi x) K g x
      hupos (hxcol u.val u.property) (hdegrees u.val u.property)
      (fun y hy => ⟨hzero (x, y) hy.1, hy.2⟩)
    have hru : r.val ≠ u.val := by
      intro heq
      rw [heq] at hr
      exact (not_lt_of_ge (le_of_lt hr.2)) hu.2
    exact hnostr hxD ⟨r.val, r.property, u.val, u.property,
      hru, hr.1.le, hu.1.le, hr.2, hu.2⟩
  exact (ae_restrict_iff' hD).mpr hresult
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem FullStationaryClass.ae_actual_zero_relation_degree_ne
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D Bcut : Set Ω)
    (hρ : StronglyMeasurable ρ)
    (hrow : ∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x)
    (hI : I.Countable)
    (hfibers : ∀ r ∈ I, MeasurableSet {x | ρ x = r} ∧ 0 < μ {x | ρ x = r} ∧
      (∀ᵐ p ∂(μ.restrict {x | ρ x = r}).prod (μ.restrict {x | ρ x = r}),
        adjacencyKernel W p.1 p.2 = 0) ∧
      KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
        (adjacencyKernel W) (chargeKernel W) 4 m ρ r)
    (hDeq : D = (⋃ r ∈ I, {x | ρ x = r})ᶜ)
    (hDcomplete : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      W.moment CappedColor.adjacency p = 1)
    (hcross : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
      (p.1 ∈ Bcut ∧ p.2 ∉ Bcut) ∨ (p.2 ∈ Bcut ∧ p.1 ∉ Bcut)) :
    ∀ᵐ p ∂μ.prod μ, p ∈ actualZeroRelation W m ρ →
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 ≠
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let Z := actualZeroRelation W m ρ
  have hZ : MeasurableSet Z := measurableSet_actualZeroRelation W m ρ hρ
  have hg : Measurable (fun x => g x) := (Lp.stronglyMeasurable g).measurable
  have hdegreeNe : MeasurableSet {p : Ω × Ω | g p.1 ≠ g p.2} :=
    (measurableSet_eq_fun (hg.comp measurable_fst) (hg.comp measurable_snd)).compl
  have hs := hW.strict_gap_structure hd hgap
  have hAtom (r : Lp ℝ 2 μ) (hr : r ∈ I) :
      ∀ᵐ p ∂μ.prod μ, ρ p.1 = r → p ∈ Z → g p.1 ≠ g p.2 := by
    let Br := {x | ρ x = r}
    let N := KernelOperator.wholeFiberMissingSet ρ r
    have hBr := hfibers r hr
    have hN : MeasurableSet N := KernelOperator.measurableSet_wholeFiberMissingSet ρ hρ r
    have hside := hW.whole_atom_missing_degree_one_side hd hgap hmin
      ρ I D Bcut hρ hrow hI hfibers hDeq hDcomplete hcross r hr
    have hsideGlobal : ∀ᵐ y ∂μ, y ∈ N → g y ≠ wholeRowDegree r := by
      rcases hside with hlo | hhi
      · exact ((ae_restrict_iff' hN).mp hlo).mono (fun _ hy hN hyEq =>
          (ne_of_lt (hy hN)) hyEq)
      · exact ((ae_restrict_iff' hN).mp hhi).mono (fun _ hy hN hyEq =>
          (ne_of_gt (hy hN)) hyEq)
    have hdegree := wholeRowFiber_degree W m ρ r hBr.2.2.2
    have hrows := hBr.2.2.2.rows.mono (fun _ hx => hx.1)
    have hsection : ∀ᵐ x ∂μ, ρ x = r → ∀ᵐ y ∂μ,
        (x, y) ∈ Z → g x ≠ g y := by
      have hBr' := (ae_restrict_iff' hBr.1).mp (hdegree.and hrows)
      filter_upwards [hBr'] with x hx hxr
      obtain ⟨hxdegree, hxrow⟩ := hx hxr
      filter_upwards [hxrow, hsideGlobal] with y hxy hside hZxy
      have hyN : y ∈ N := by
        have hρne : ρ y ≠ r := fun heq => hZxy.2 (hxr.trans heq.symm)
        exact ⟨hρne, by rw [← hxy, hZxy.1]⟩
      exact fun hgeq => hside hyN (hxdegree ▸ hgeq.symm)
    have hP : MeasurableSet {p : Ω × Ω | ρ p.1 = r → p ∈ Z → g p.1 ≠ g p.2} :=
      ((hBr.1.preimage measurable_fst).imp (hZ.imp hdegreeNe))
    apply (Measure.ae_prod_iff_ae_ae hP).mpr
    filter_upwards [hsection] with x hx
    by_cases hxr : ρ x = r
    · filter_upwards [hx hxr] with y hy
      exact fun _ hZxy => hy hZxy
    · exact Filter.Eventually.of_forall (fun _ h => (hxr h).elim)
  have hAtoms : ∀ᵐ p ∂μ.prod μ, ∀ r ∈ I,
      ρ p.1 = r → p ∈ Z → g p.1 ≠ g p.2 := by
    apply (ae_ball_iff hI).mpr
    intro r hr
    exact hAtom r hr
  have hAtomsSwap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hAtoms
  have hZsym := actualZeroRelation_symm W m ρ
  have hnoDD : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → p ∉ Z := by
    filter_upwards [hDcomplete, hs.strict_support] with p hc hs hx hy hZp
    have hG := hc hx hy
    have hzero : shiftedMoment W m p = 0 := hZp.1
    rw [hzero] at hs
    simp only [lt_irrefl, ↓reduceIte] at hs
    linarith
  have hAtomOfNotD (x : Ω) (hx : x ∉ D) : ∃ r ∈ I, ρ x = r := by
    have hxu : x ∈ ⋃ r ∈ I, {x | ρ x = r} := by simpa only [hDeq, mem_compl_iff, not_not] using hx
    obtain ⟨r, hr⟩ := mem_iUnion.mp hxu
    obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
    exact ⟨r, hrI, hxr⟩
  filter_upwards [hAtoms, hAtomsSwap, hZsym, hnoDD] with p hl hr hz hdd hZp
  by_cases hfirst : p.1 ∈ D
  · by_cases hsecond : p.2 ∈ D
    · exact (hdd hfirst hsecond hZp).elim
    · obtain ⟨r, hrI, hpr⟩ := hAtomOfNotD p.2 hsecond
      exact (hr r hrI hpr (hz.mp hZp)).symm
  · obtain ⟨r, hrI, hpr⟩ := hAtomOfNotD p.1 hfirst
    exact hl r hrI hpr hZp
theorem FullStationaryClass.ae_actual_zero_relation_no_both
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D Bcut : Set Ω)
    (hρ : StronglyMeasurable ρ)
    (hrow : ∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x)
    (hI : I.Countable)
    (hfibers : ∀ r ∈ I, MeasurableSet {x | ρ x = r} ∧ 0 < μ {x | ρ x = r} ∧
      (∀ᵐ p ∂(μ.restrict {x | ρ x = r}).prod (μ.restrict {x | ρ x = r}),
        adjacencyKernel W p.1 p.2 = 0) ∧
      KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
        (adjacencyKernel W) (chargeKernel W) 4 m ρ r)
    (hDeq : D = (⋃ r ∈ I, {x | ρ x = r})ᶜ)
    (hD : MeasurableSet D)
    (hDcomplete : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      W.moment CappedColor.adjacency p = 1)
    (hcross : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
      (p.1 ∈ Bcut ∧ p.2 ∉ Bcut) ∨ (p.2 ∈ Bcut ∧ p.1 ∉ Bcut)) :
    ∀ᵐ x ∂μ,
      OrderedZeroRelation.leftNeighborMass μ (actualZeroRelation W m ρ)
          (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) x = 0 ∨
        OrderedZeroRelation.rightNeighborMass μ (actualZeroRelation W m ρ)
          (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) x = 0 := by
  let K := shiftedKernel W m
  let g : Ω → ℝ := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let Z := actualZeroRelation W m ρ
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hZsym := actualZeroRelation_symm W m ρ
  have hnoDD : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → p ∉ Z := by
    filter_upwards [hDcomplete, (hW.strict_gap_structure hd hgap).strict_support]
      with p hc hs hx hy hZp
    have hG := hc hx hy
    have hzero : shiftedMoment W m p = 0 := hZp.1
    rw [hzero] at hs
    simp only [lt_irrefl, ↓reduceIte] at hs
    linarith
  have hKsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hKmeas : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2)
      (μ.prod μ) := shiftedKernel_measurable W m
  have hAtom (r : Lp ℝ 2 μ) (hr : r ∈ I) :
      ∀ᵐ x ∂μ.restrict {x | ρ x = r},
        OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
          OrderedZeroRelation.rightNeighborMass μ Z g x = 0 := by
    let Br := {x | ρ x = r}
    let N := KernelOperator.wholeFiberMissingSet ρ r
    let T := {y | r y = 0 ∧ ρ y ≠ r}
    have hBr := hfibers r hr
    have hT : MeasurableSet T :=
      (measurableSet_eq_fun (Lp.stronglyMeasurable r).measurable measurable_const).inter
        (hρ.measurable (measurableSet_singleton r)).compl
    have hTN : T ⊆ N := fun _ hy => ⟨hy.2, hy.1.le⟩
    have hrows := hBr.2.2.2.rows.mono (fun _ hx => hx.1)
    have hsection := ae_relation_section_of_homogeneous_rows K ρ r hrows
      (ae_restrict_mem hBr.1)
    have hdegree := wholeRowFiber_degree W m ρ r hBr.2.2.2
    have hside := hW.whole_atom_missing_degree_one_side hd hgap hmin
      ρ I D Bcut hρ hrow hI hfibers hDeq hDcomplete hcross r hr
    have hsideT : (∀ᵐ y ∂μ.restrict T, g y < wholeRowDegree r) ∨
        (∀ᵐ y ∂μ.restrict T, wholeRowDegree r < g y) := by
      rcases hside with h | h
      · exact Or.inl (ae_mono (μ.restrict_mono_set hTN) h)
      · exact Or.inr (ae_mono (μ.restrict_mono_set hTN) h)
    exact ae_no_both_of_homogeneous_sections Z g hZsym Br T
      (wholeRowDegree r) hdegree hsection hsideT hT
  have hAtoms : ∀ᵐ x ∂μ, ∀ r ∈ I, ρ x = r →
      OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
        OrderedZeroRelation.rightNeighborMass μ Z g x = 0 := by
    apply (ae_ball_iff hI).mpr
    intro r hr
    exact (ae_restrict_iff' (hfibers r hr).1).mp (hAtom r hr)
  have hcolumns (r : Lp ℝ 2 μ) (hr : r ∈ I) : ∀ᵐ x ∂μ,
      ∀ᵐ y ∂μ.restrict {y | ρ y = r}, K x y = r x :=
    ae_columns_of_homogeneous_rows K hKmeas hKsym _ _
      (Lp.stronglyMeasurable r) ((hfibers r hr).2.2.2.rows.mono (fun _ hx => hx.1))
  have hdegrees (r : Lp ℝ 2 μ) (hr : r ∈ I) :
      g =ᵐ[μ.restrict {y | ρ y = r}] fun _ => wholeRowDegree r :=
    wholeRowFiber_degree W m ρ r (hfibers r hr).2.2.2
  have hnostraddle := hW.ae_diffuse_no_degree_straddle hd hgap
    ρ hρ Bcut hcross I hI
    (fun r hr => ⟨(hfibers r hr).2.1, (hfibers r hr).2.2.2⟩) D hD hDeq
  have hDiffuse := ae_no_both_of_diffuse_cover K g ρ I D hD hI hDeq Z
    (fun _ hp => hp.1) hZsym hnoDD hcolumns hdegrees hnostraddle
  have hDiffuse' := (ae_restrict_iff' hD).mp hDiffuse
  filter_upwards [hAtoms, hDiffuse'] with x ha hdiff
  by_cases hxD : x ∈ D
  · exact hdiff hxD
  · have hxU : x ∈ ⋃ r ∈ I, {x | ρ x = r} := by
      simpa only [hDeq, mem_compl_iff, not_not] using hxD
    obtain ⟨r, hr⟩ := mem_iUnion.mp hxU
    obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
    exact ha r hrI hxr
theorem FullStationaryClass.ae_shifted_zero_same_fiber_or_relation
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (ρ : Ω → Lp ℝ 2 μ) (I : Set (Lp ℝ 2 μ)) (D : Set Ω)
    (hDeq : D = (⋃ r ∈ I, {x | ρ x = r})ᶜ)
    (hDcomplete : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      W.moment CappedColor.adjacency p = 1) :
    ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 →
      (∃ r ∈ I, ρ p.1 = r ∧ ρ p.2 = r) ∨ p ∈ actualZeroRelation W m ρ := by
  filter_upwards [hDcomplete, (hW.strict_gap_structure hd hgap).strict_support]
    with p hc hs hzero
  by_cases hne : ρ p.1 ≠ ρ p.2
  · exact Or.inr ⟨hzero, hne⟩
  · have heq : ρ p.1 = ρ p.2 := not_ne_iff.mp hne
    by_cases hr : ∃ r ∈ I, ρ p.1 = r
    · obtain ⟨r, hrI, hpr⟩ := hr
      exact Or.inl ⟨r, hrI, hpr, heq.symm ▸ hpr⟩
    · have hxD : p.1 ∈ D := by
        rw [hDeq]
        intro hx
        obtain ⟨r, hrr⟩ := mem_iUnion.mp hx
        obtain ⟨hrI, hpr⟩ := mem_iUnion.mp hrr
        exact hr ⟨r, hrI, hpr⟩
      have hyD : p.2 ∈ D := by
        rw [hDeq]
        intro hy
        obtain ⟨r, hrr⟩ := mem_iUnion.mp hy
        obtain ⟨hrI, hpr⟩ := mem_iUnion.mp hrr
        exact hr ⟨r, hrI, heq.trans hpr⟩
      have hG := hc hxD hyD
      change shiftedMoment W m p = 0 at hzero
      rw [hzero] at hs
      simp only [lt_irrefl, ↓reduceIte] at hs
      linarith
structure SelectedHighLowStructure (W : Model Ω μ) (m : ℝ) where
  ρ : Ω → Lp ℝ 2 μ
  I : Set (Lp ℝ 2 μ)
  D : Set Ω
  Bcut : Set Ω
  H : Set Ω
  L : Set Ω
  N : Set Ω
  hρ : StronglyMeasurable ρ
  hrow : ∀ᵐ x ∂μ, (ρ x : Ω → ℝ) =ᵐ[μ] shiftedKernel W m x
  hI : I.Countable
  hfibers : ∀ r ∈ I, MeasurableSet {x | ρ x = r} ∧ 0 < μ {x | ρ x = r} ∧
    (∀ᵐ p ∂(μ.restrict {x | ρ x = r}).prod (μ.restrict {x | ρ x = r}),
      adjacencyKernel W p.1 p.2 = 0) ∧
    KernelOperator.WholeRowFiberData μ (shiftedKernel W m)
      (adjacencyKernel W) (chargeKernel W) 4 m ρ r
  hdisjoint : I.Pairwise (fun r t => Disjoint {x | ρ x = r} {x | ρ x = t})
  hDeq : D = (⋃ r ∈ I, {x | ρ x = r})ᶜ
  hD : MeasurableSet D
  hDcomplete : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
    W.moment CappedColor.adjacency p = 1
  hBcut : MeasurableSet Bcut
  hcross : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 → ρ p.1 ≠ ρ p.2 →
    (p.1 ∈ Bcut ∧ p.2 ∉ Bcut) ∨ (p.2 ∈ Bcut ∧ p.1 ∉ Bcut)
  hfiberSide : ∀ r : Lp ℝ 2 μ, 0 < μ {x | ρ x = r} →
    (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ Bcut) ∨
      (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∉ Bcut)
  hH : H = OrderedZeroRelation.highClass μ (actualZeroRelation W m ρ)
    (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x)
  hL : L = OrderedZeroRelation.lowClass μ (actualZeroRelation W m ρ)
    (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x)
  hN : N = OrderedZeroRelation.neutralClass μ (actualZeroRelation W m ρ)
    (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x)
  hpartition : MeasurableSet H ∧ MeasurableSet L ∧ MeasurableSet N ∧
    H ∪ L ∪ N = univ ∧ Disjoint H L ∧ Disjoint H N ∧ Disjoint L N
  hdegreeNe : ∀ᵐ p ∂μ.prod μ, p ∈ actualZeroRelation W m ρ →
    adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 ≠
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2
  hnoBoth : ∀ᵐ x ∂μ,
    OrderedZeroRelation.leftNeighborMass μ (actualZeroRelation W m ρ)
        (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) x = 0 ∨
      OrderedZeroRelation.rightNeighborMass μ (actualZeroRelation W m ρ)
        (fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x) x = 0
  hrelation : ∀ᵐ p ∂μ.prod μ, p ∈ actualZeroRelation W m ρ →
    (p.1 ∈ H ∧ p.2 ∈ L ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1) ∨
    (p.2 ∈ H ∧ p.1 ∈ L ∧
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 <
        adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2)
  hneutral : ∀ᵐ x ∂μ, x ∈ N → μ {y | (x, y) ∈ actualZeroRelation W m ρ} = 0
  hfiberClass : ∀ r ∈ I,
    (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ H) ∨
    (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ L) ∨
    (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ N)
  hcoverage : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = 0 →
    (∃ r ∈ I, ρ p.1 = r ∧ ρ p.2 = r) ∨ p ∈ actualZeroRelation W m ρ
theorem FullStationaryClass.exists_selected_high_low_structure
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    Nonempty (SelectedHighLowStructure W m) := by
  obtain ⟨ρ, I, D, Bcut, hρ, hrow, hI, hfibers, hdisjoint, hDeq, hD,
    hDcomplete, hBcut, hcross, hfiberSide⟩ :=
    hW.exists_whole_row_structure hd hgap hmax
  let K := shiftedKernel W m
  let g : Ω → ℝ := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let Z := actualZeroRelation W m ρ
  let H := OrderedZeroRelation.highClass μ Z g
  let L := OrderedZeroRelation.lowClass μ Z g
  let N := OrderedZeroRelation.neutralClass μ Z g
  have hZ : MeasurableSet Z := measurableSet_actualZeroRelation W m ρ hρ
  have hg : Measurable g := (Lp.stronglyMeasurable _).measurable
  have hZsym := actualZeroRelation_symm W m ρ
  have hdegreeNe := hW.ae_actual_zero_relation_degree_ne hd hgap hmin
    ρ I D Bcut hρ hrow hI hfibers hDeq hDcomplete hcross
  have hnoBoth := hW.ae_actual_zero_relation_no_both hd hgap hmin
    ρ I D Bcut hρ hrow hI hfibers hDeq hD hDcomplete hcross
  have hpartition := OrderedZeroRelation.measurable_high_low_neutral_partition (μ := μ) Z hZ g hg
  have hrelation := OrderedZeroRelation.ae_relation_crosses_high_low (μ := μ)
    Z hZ g hg hZsym hdegreeNe hnoBoth
  have hneutral := OrderedZeroRelation.ae_neutral_section_null (μ := μ)
    Z hZ g hg hZsym hdegreeNe hnoBoth
  have hfiberClass (r : Lp ℝ 2 μ) (hr : r ∈ I) :
      (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ H) ∨
      (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ L) ∨
      (∀ᵐ x ∂μ.restrict {x | ρ x = r}, x ∈ N) := by
    let Br := {x | ρ x = r}
    let T := {y | r y = 0 ∧ ρ y ≠ r}
    have hBr := hfibers r hr
    have hrows := hBr.2.2.2.rows.mono (fun _ hx => hx.1)
    have hsection := ae_relation_section_of_homogeneous_rows K ρ r hrows
      (ae_restrict_mem hBr.1)
    have hdegree := wholeRowFiber_degree W m ρ r hBr.2.2.2
    exact OrderedZeroRelation.ae_one_class_of_homogeneous_sections (μ := μ) Z g hZsym
      Br T (wholeRowDegree r) hdegree hsection
  have hcoverage := hW.ae_shifted_zero_same_fiber_or_relation hd hgap
    ρ I D hDeq hDcomplete
  exact ⟨{
    ρ := ρ
    I := I
    D := D
    Bcut := Bcut
    H := H
    L := L
    N := N
    hρ := hρ
    hrow := hrow
    hI := hI
    hfibers := hfibers
    hdisjoint := hdisjoint
    hDeq := hDeq
    hD := hD
    hDcomplete := hDcomplete
    hBcut := hBcut
    hcross := hcross
    hfiberSide := hfiberSide
    hH := rfl
    hL := rfl
    hN := rfl
    hpartition := hpartition
    hdegreeNe := hdegreeNe
    hnoBoth := hnoBoth
    hrelation := hrelation
    hneutral := hneutral
    hfiberClass := hfiberClass
    hcoverage := hcoverage
  }⟩
end Erdos1017.CappedModel
end
end
-- MissingFlowDensity
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def receipt (μ : Measure Ω) (q : Ω × Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, q (x, y) ∂μ
def supply (μ : Measure Ω) (q : Ω × Ω → ℝ) (y : Ω) : ℝ :=
  ∫ x, q (x, y) ∂μ
def direction (μ : Measure Ω) (q : Ω × Ω → ℝ) (x : Ω) : ℝ :=
  receipt μ q x - supply μ q x
theorem integrable_marginals {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ)) :
    Integrable (receipt μ q) μ ∧ Integrable (supply μ q) μ :=
  ⟨hq.integral_prod_left, hq.integral_prod_right⟩
theorem integrable_direction {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ)) :
    Integrable (direction μ q) μ :=
  (integrable_marginals hq).1.sub (integrable_marginals hq).2
theorem integral_marginals {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ)) :
    (∫ x, receipt μ q x ∂μ) = (∫ p, q p ∂μ.prod μ) ∧
      (∫ x, supply μ q x ∂μ) = (∫ p, q p ∂μ.prod μ) :=
  ⟨(integral_prod q hq).symm, (integral_prod_symm q hq).symm⟩
theorem integral_direction {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ)) :
    (∫ x, direction μ q x ∂μ) = 0 := by
  change (∫ x, receipt μ q x - supply μ q x ∂μ) = 0
  rw [integral_sub (integrable_marginals hq).1 (integrable_marginals hq).2,
    (integral_marginals hq).1, (integral_marginals hq).2, sub_self]
theorem nonnegative_marginals {q : Ω × Ω → ℝ}
    (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) :
    (∀ᵐ x ∂μ, 0 ≤ receipt μ q x) ∧ (∀ᵐ x ∂μ, 0 ≤ supply μ q x) := by
  constructor
  · filter_upwards [Measure.ae_ae_of_ae_prod hq] with x hx
    exact integral_nonneg_of_ae hx
  · have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hq
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
    exact integral_nonneg_of_ae hx
theorem direction_ge_neg_one {q : Ω × Ω → ℝ}
    (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hsupply : ∀ᵐ x ∂μ, supply μ q x ≤ 1) :
    ∀ᵐ x ∂μ, -1 ≤ direction μ q x := by
  filter_upwards [(nonnegative_marginals hq).1, hsupply] with x hx hs
  dsimp only [direction]
  linarith
theorem degree_pairing {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ))
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g μ)
    {B : ℝ} (hgBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) :
    (∫ x, g x * direction μ q x ∂μ) =
      ∫ p : Ω × Ω, (g p.1 - g p.2) * q p ∂μ.prod μ := by
  have hfirst : Integrable (fun p : Ω × Ω => g p.1 * q p) (μ.prod μ) :=
    hq.bdd_mul hg.comp_fst (Measure.quasiMeasurePreserving_fst.ae hgBound)
  have hsecond : Integrable (fun p : Ω × Ω => g p.2 * q p) (μ.prod μ) :=
    hq.bdd_mul hg.comp_snd (Measure.quasiMeasurePreserving_snd.ae hgBound)
  have hr : Integrable (fun x => g x * receipt μ q x) μ :=
    (integrable_marginals hq).1.bdd_mul hg hgBound
  have hs : Integrable (fun x => g x * supply μ q x) μ :=
    (integrable_marginals hq).2.bdd_mul hg hgBound
  have her : (∫ x, g x * receipt μ q x ∂μ) =
      ∫ p : Ω × Ω, g p.1 * q p ∂μ.prod μ := by
    rw [integral_prod _ hfirst]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => (integral_const_mul _ _).symm)
  have hes : (∫ x, g x * supply μ q x ∂μ) =
      ∫ p : Ω × Ω, g p.2 * q p ∂μ.prod μ := by
    rw [integral_prod_symm _ hsecond]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => (integral_const_mul _ _).symm)
  have heq : (fun x => g x * direction μ q x) =
      (fun x => g x * receipt μ q x - g x * supply μ q x) := by
    funext x
    exact mul_sub _ _ _
  rw [heq, integral_sub hr hs, her, hes, ← integral_sub hfirst hsecond]
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => (sub_mul _ _ _).symm)
theorem degree_pairing_pos {q : Ω × Ω → ℝ} (hq : Integrable q (μ.prod μ))
    (hqNonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (hqMass : 0 < ∫ p, q p ∂μ.prod μ)
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g μ)
    {B : ℝ} (hgBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ B)
    (horder : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → g p.2 < g p.1) :
    0 < ∫ x, g x * direction μ q x ∂μ := by
  rw [degree_pairing hq g hg hgBound]
  have hi : Integrable (fun p : Ω × Ω => (g p.1 - g p.2) * q p) (μ.prod μ) :=
    hq.bdd_mul (hg.comp_fst.sub hg.comp_snd) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgBound,
        Measure.quasiMeasurePreserving_snd.ae hgBound] with p hp hq
      exact (norm_sub_le _ _).trans (add_le_add hp hq))
  have hn : ∀ᵐ p ∂μ.prod μ, 0 ≤ (g p.1 - g p.2) * q p := by
    filter_upwards [hqNonneg, horder] with p hp ho
    by_cases hz : q p = 0
    · simp only [hz, mul_zero, le_refl]
    · exact mul_nonneg (sub_pos.mpr (ho hz)).le hp
  by_contra hnot
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm (le_of_not_gt hnot) (integral_nonneg_of_ae hn))
  have hqZero : q =ᵐ[μ.prod μ] 0 := by
    filter_upwards [hz, horder] with p hp ho
    by_contra hne
    exact (mul_ne_zero (sub_pos.mpr (ho hne)).ne' hne) hp
  have : (∫ p, q p ∂μ.prod μ) = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hqZero
  linarith
theorem direction_add {q r : Ω × Ω → ℝ}
    (hq : Integrable q (μ.prod μ)) (hr : Integrable r (μ.prod μ)) :
    direction μ (q + r) =ᵐ[μ] direction μ q + direction μ r := by
  filter_upwards [hq.prod_right_ae, hr.prod_right_ae, hq.prod_left_ae, hr.prod_left_ae]
    with x hqx hrx hqy hry
  dsimp only [direction, receipt, supply, Pi.add_apply]
  rw [integral_add hqx hrx, integral_add hqy hry]
  ring
omit [IsFiniteMeasure μ] in
theorem direction_const_mul (q : Ω × Ω → ℝ) (a : ℝ) :
    direction μ (fun p => a * q p) = fun x => a * direction μ q x := by
  funext x
  dsimp only [direction, receipt, supply]
  rw [integral_const_mul, integral_const_mul]
  ring
end Erdos1017.MissingFlow
end
end
-- NormalizedRelationFlow
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def columnMass (μ : Measure Ω) (Z : Set (Ω × Ω)) (y : Ω) : ℝ :=
  μ.real {x | (x, y) ∈ Z}
def positiveSources (μ : Measure Ω) (Z : Set (Ω × Ω)) : Set Ω :=
  {y | 0 < columnMass μ Z y}
def normalizedDensity (μ : Measure Ω) (Z : Set (Ω × Ω)) : Ω × Ω → ℝ :=
  Z.indicator (fun p => (columnMass μ Z p.2)⁻¹)
theorem measurable_columnMass (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) :
    Measurable (columnMass μ Z) :=
  (measurable_measure_prodMk_right (μ := μ) hZ).ennreal_toReal
theorem measurableSet_positiveSources (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) :
    MeasurableSet (positiveSources μ Z) :=
  measurableSet_lt measurable_const (measurable_columnMass Z hZ)
theorem measurable_normalizedDensity (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) :
    Measurable (normalizedDensity μ Z) :=
  ((measurable_columnMass Z hZ).comp measurable_snd).inv.indicator hZ
omit [IsFiniteMeasure μ] in
theorem normalizedDensity_nonneg (Z : Set (Ω × Ω)) (p : Ω × Ω) :
    0 ≤ normalizedDensity μ Z p := by
  by_cases hp : p ∈ Z
  · rw [normalizedDensity, indicator_of_mem hp]
    exact inv_nonneg.mpr measureReal_nonneg
  · rw [normalizedDensity, indicator_of_notMem hp]
omit [IsFiniteMeasure μ] in
theorem normalizedDensity_eq_zero_of_notMem (Z : Set (Ω × Ω)) (p : Ω × Ω)
    (hp : p ∉ Z) : normalizedDensity μ Z p = 0 :=
  indicator_of_notMem hp _
theorem integrable_normalizedDensity_column (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (y : Ω) : Integrable (fun x => normalizedDensity μ Z (x, y)) μ := by
  change Integrable ({x | (x, y) ∈ Z}.indicator (fun _ => (columnMass μ Z y)⁻¹)) μ
  exact (integrable_const _).indicator (measurable_prodMk_right hZ)
omit [IsFiniteMeasure μ] in
theorem supply_normalizedDensity (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) :
    supply μ (normalizedDensity μ Z) = (positiveSources μ Z).indicator (fun _ => 1) := by
  funext y
  have hsec : MeasurableSet {x | (x, y) ∈ Z} := measurable_prodMk_right hZ
  change (∫ x, {x | (x, y) ∈ Z}.indicator (fun _ => (columnMass μ Z y)⁻¹) x ∂μ) = _
  rw [integral_indicator hsec, setIntegral_const]
  change columnMass μ Z y * (columnMass μ Z y)⁻¹ = _
  by_cases hy : y ∈ positiveSources μ Z
  · rw [indicator_of_mem hy]
    exact mul_inv_cancel₀ (ne_of_gt hy)
  · have hzero : columnMass μ Z y = 0 :=
      le_antisymm (le_of_not_gt hy) measureReal_nonneg
    rw [indicator_of_notMem hy, hzero]
    simp
theorem integrable_normalizedDensity (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) :
    Integrable (normalizedDensity μ Z) (μ.prod μ) := by
  apply (integrable_prod_iff' (measurable_normalizedDensity Z hZ).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (integrable_normalizedDensity_column Z hZ), ?_⟩
  have heq : (fun y => ∫ x, ‖normalizedDensity μ Z (x, y)‖ ∂μ) =
      (positiveSources μ Z).indicator (fun _ => 1) := by
    calc
      _ = supply μ (normalizedDensity μ Z) := by
        funext y
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => Real.norm_of_nonneg (normalizedDensity_nonneg Z (x, y)))
      _ = _ := supply_normalizedDensity Z hZ
  rw [heq]
  exact (integrable_const 1).indicator (measurableSet_positiveSources Z hZ)
theorem integral_normalizedDensity (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) :
    (∫ p, normalizedDensity μ Z p ∂μ.prod μ) = μ.real (positiveSources μ Z) := by
  rw [← (integral_marginals (integrable_normalizedDensity Z hZ)).2,
    supply_normalizedDensity Z hZ, integral_indicator (measurableSet_positiveSources Z hZ),
    setIntegral_const]
  simp
omit [IsFiniteMeasure μ] in
theorem supply_normalizedDensity_le_one (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (x : Ω) : supply μ (normalizedDensity μ Z) x ≤ 1 := by
  rw [supply_normalizedDensity Z hZ]
  by_cases hx : x ∈ positiveSources μ Z
  · simp only [indicator_of_mem hx, le_refl]
  · simp only [indicator_of_notMem hx, zero_le_one]
theorem normalized_direction_properties (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) :
    Integrable (direction μ (normalizedDensity μ Z)) μ ∧
      (∫ x, direction μ (normalizedDensity μ Z) x ∂μ) = 0 ∧
      ∀ᵐ x ∂μ, -1 ≤ direction μ (normalizedDensity μ Z) x := by
  refine ⟨integrable_direction (integrable_normalizedDensity Z hZ),
    integral_direction (integrable_normalizedDensity Z hZ), ?_⟩
  exact direction_ge_neg_one (Eventually.of_forall (normalizedDensity_nonneg Z))
    (Eventually.of_forall (supply_normalizedDensity_le_one Z hZ))
omit [IsFiniteMeasure μ] in
theorem receipt_normalizedDensity_eq_zero (Z : Set (Ω × Ω)) (R : Set Ω)
    (hR : ∀ p ∈ Z, p.1 ∈ R) (x : Ω) (hx : x ∉ R) :
    receipt μ (normalizedDensity μ Z) x = 0 := by
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall (fun y => normalizedDensity_eq_zero_of_notMem Z (x, y)
    (fun hxy => hx (hR (x, y) hxy)))
omit [IsFiniteMeasure μ] in
theorem normalized_endpoint_eq_zero (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (R : Set Ω) (hR : ∀ p ∈ Z, p.1 ∈ R)
    (x : Ω) (hx : x ∈ positiveSources μ Z) (hxR : x ∉ R) :
    1 + direction μ (normalizedDensity μ Z) x = 0 := by
  dsimp only [direction]
  rw [receipt_normalizedDensity_eq_zero Z R hR x hxR,
    supply_normalizedDensity Z hZ, indicator_of_mem hx]
  ring
theorem normalized_degree_pairing_pos (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (hsource : 0 < μ (positiveSources μ Z))
    (g : Ω → ℝ) (hg : AEStronglyMeasurable g μ)
    {B : ℝ} (hgBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ B)
    (horder : ∀ᵐ p ∂μ.prod μ, p ∈ Z → g p.2 < g p.1) :
    0 < ∫ x, g x * direction μ (normalizedDensity μ Z) x ∂μ := by
  apply degree_pairing_pos (integrable_normalizedDensity Z hZ)
    (Eventually.of_forall (normalizedDensity_nonneg Z))
    (by rw [integral_normalizedDensity Z hZ]
        exact ENNReal.toReal_pos hsource.ne' (measure_ne_top μ _)) g hg hgBound
  filter_upwards [horder] with p hp hne
  apply hp
  by_contra hnot
  exact hne (normalizedDensity_eq_zero_of_notMem Z p hnot)
end Erdos1017.MissingFlow
end
end
-- ClassifiedRelationFlow
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
def forwardRelation (Z : Set (Ω × Ω)) (g : Ω → ℝ) : Set (Ω × Ω) :=
  {p | p.swap ∈ Z ∧ g p.2 < g p.1}
def reverseRelation (Z : Set (Ω × Ω)) (g : Ω → ℝ) : Set (Ω × Ω) :=
  {p | p ∈ Z ∧ g p.1 < g p.2}
theorem measurableSet_oriented_relations (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (g : Ω → ℝ) (hg : Measurable g) :
    MeasurableSet (forwardRelation Z g) ∧ MeasurableSet (reverseRelation Z g) := by
  exact ⟨(hZ.preimage measurable_swap).inter
    (measurableSet_lt (hg.comp measurable_snd) (hg.comp measurable_fst)),
    hZ.inter (measurableSet_lt (hg.comp measurable_fst) (hg.comp measurable_snd))⟩
theorem positiveSources_forwardRelation (Z : Set (Ω × Ω)) (g : Ω → ℝ) :
    positiveSources μ (forwardRelation Z g) = OrderedZeroRelation.leftSide μ Z g := by
  ext y
  change (0 < (μ {x | (y, x) ∈ Z ∧ g y < g x}).toReal) ↔
    0 < μ {x | (y, x) ∈ Z ∧ g y < g x}
  constructor
  · intro h
    apply pos_iff_ne_zero.mpr
    intro hz
    simp only [hz, ENNReal.toReal_zero, lt_self_iff_false] at h
  · intro h
    exact ENNReal.toReal_pos h.ne' (measure_ne_top μ _)
theorem positiveSources_reverseRelation (Z : Set (Ω × Ω)) (g : Ω → ℝ) :
    positiveSources μ (reverseRelation Z g) = OrderedZeroRelation.highClass μ Z g := by
  ext y
  change (0 < (μ {x | (x, y) ∈ Z ∧ g x < g y}).toReal) ↔
    0 < μ {x | (x, y) ∈ Z ∧ g x < g y}
  constructor
  · intro h
    apply pos_iff_ne_zero.mpr
    intro hz
    simp only [hz, ENNReal.toReal_zero, lt_self_iff_false] at h
  · intro h
    exact ENNReal.toReal_pos h.ne' (measure_ne_top μ _)
theorem ae_positiveSources_forward_eq_low (Z : Set (Ω × Ω)) (g : Ω → ℝ)
    (hnoBoth : ∀ᵐ x ∂μ, OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
      OrderedZeroRelation.rightNeighborMass μ Z g x = 0) :
    positiveSources μ (forwardRelation Z g) =ᵐ[μ] OrderedZeroRelation.lowClass μ Z g := by
  rw [positiveSources_forwardRelation]
  have hnull := OrderedZeroRelation.side_intersection_null Z g hnoBoth
  have hnot : ∀ᵐ x ∂μ,
      x ∉ OrderedZeroRelation.leftSide μ Z g ∩ OrderedZeroRelation.rightSide μ Z g := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hnot] with x hx

  change x ∈ OrderedZeroRelation.leftSide μ Z g ↔
    x ∈ OrderedZeroRelation.leftSide μ Z g ∧ x ∉ OrderedZeroRelation.rightSide μ Z g
  exact ⟨fun h => ⟨h, fun hr => hx ⟨h, hr⟩⟩, And.left⟩
theorem ae_receipt_eq_zero_outside {q : Ω × Ω → ℝ} (R : Set Ω)
    (hR : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → p.1 ∈ R) :
    ∀ᵐ x ∂μ, x ∉ R → receipt μ q x = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hR] with x hx hnot
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with y hy
  by_contra hne
  exact hnot (hy hne)
theorem ae_oriented_recipient_classes
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (g : Ω → ℝ) (hg : Measurable g)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (hunequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → g p.1 ≠ g p.2)
    (hnoBoth : ∀ᵐ x ∂μ, OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
      OrderedZeroRelation.rightNeighborMass μ Z g x = 0) :
    (∀ᵐ p ∂μ.prod μ, normalizedDensity μ (forwardRelation Z g) p ≠ 0 →
      p.1 ∈ OrderedZeroRelation.highClass μ Z g) ∧
    (∀ᵐ p ∂μ.prod μ, normalizedDensity μ (reverseRelation Z g) p ≠ 0 →
      p.1 ∈ OrderedZeroRelation.lowClass μ Z g) := by
  have hcross := OrderedZeroRelation.ae_relation_crosses_high_low Z hZ g hg hsym hunequal hnoBoth
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hcross
  constructor
  · filter_upwards [hswap] with p hp hne
    have hmem : p ∈ forwardRelation Z g := by
      by_contra hn
      exact hne (normalizedDensity_eq_zero_of_notMem _ _ hn)
    rcases hp hmem.1 with h | h
    · exact False.elim ((not_lt_of_ge hmem.2.le) h.2.2)
    · exact h.1
  · filter_upwards [hcross] with p hp hne
    have hmem : p ∈ reverseRelation Z g := by
      by_contra hn
      exact hne (normalizedDensity_eq_zero_of_notMem _ _ hn)
    rcases hp hmem.1 with h | h
    · exact False.elim ((not_lt_of_ge hmem.2.le) h.2.2)
    · exact h.2.1
theorem ae_oriented_endpoints_remove_sources
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (g : Ω → ℝ) (hg : Measurable g)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (hunequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → g p.1 ≠ g p.2)
    (hnoBoth : ∀ᵐ x ∂μ, OrderedZeroRelation.leftNeighborMass μ Z g x = 0 ∨
      OrderedZeroRelation.rightNeighborMass μ Z g x = 0) :
    (∀ᵐ x ∂μ, x ∈ OrderedZeroRelation.lowClass μ Z g →
      1 + direction μ (normalizedDensity μ (forwardRelation Z g)) x = 0) ∧
    (∀ᵐ x ∂μ, x ∈ OrderedZeroRelation.highClass μ Z g →
      1 + direction μ (normalizedDensity μ (reverseRelation Z g)) x = 0) := by
  have hmeas := measurableSet_oriented_relations Z hZ g hg
  have hrec := ae_oriented_recipient_classes Z hZ g hg hsym hunequal hnoBoth
  have hdisjoint : Disjoint (OrderedZeroRelation.highClass μ Z g)
      (OrderedZeroRelation.lowClass μ Z g) :=
    (OrderedZeroRelation.measurable_high_low_neutral_partition Z hZ g hg).2.2.2.2.1
  constructor
  · filter_upwards [ae_receipt_eq_zero_outside _ hrec.1] with x hx hlow
    have hhigh : x ∉ OrderedZeroRelation.highClass μ Z g :=
      fun hh => Set.disjoint_left.mp hdisjoint hh hlow
    have hleft : x ∈ positiveSources μ (forwardRelation Z g) := by
      rw [positiveSources_forwardRelation]
      exact hlow.1
    dsimp only [direction]
    rw [hx hhigh, supply_normalizedDensity _ hmeas.1, indicator_of_mem hleft]
    ring
  · filter_upwards [ae_receipt_eq_zero_outside _ hrec.2] with x hx hhigh
    have hlow : x ∉ OrderedZeroRelation.lowClass μ Z g :=
      fun hl => Set.disjoint_left.mp hdisjoint hhigh hl
    have hsource : x ∈ positiveSources μ (reverseRelation Z g) := by
      rw [positiveSources_reverseRelation]
      exact hhigh
    dsimp only [direction]
    rw [hx hlow, supply_normalizedDensity _ hmeas.2, indicator_of_mem hsource]
    ring
end Erdos1017.MissingFlow
end
end
-- IntegrableRealClips
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.KernelOperator
def realClip (n : ℕ) (a : ℝ) : ℝ := max (-(n : ℝ)) (min a n)
theorem realClip_norm_le (n : ℕ) (a : ℝ) : ‖realClip n a‖ ≤ n := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)
theorem realClip_norm_le_self (n : ℕ) (a : ℝ) : ‖realClip n a‖ ≤ ‖a‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor
  · exact (le_min (neg_abs_le a)
      (by linarith [abs_nonneg a, Nat.cast_nonneg (α := ℝ) n])).trans (le_max_right _ _)
  · exact max_le (by linarith [abs_nonneg a, Nat.cast_nonneg (α := ℝ) n])
      ((min_le_left _ _).trans (le_abs_self a))
theorem realClip_eventually_eq (a : ℝ) : ∀ᶠ n : ℕ in atTop, realClip n a = a := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖a‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbound : ‖a‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have h := abs_le.mp (show |a| ≤ (n : ℝ) from hbound)
  simp only [realClip, min_eq_left h.2, max_eq_right h.1]
theorem realClip_tendsto (a : ℝ) : Tendsto (fun n => realClip n a) atTop (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [realClip_eventually_eq a] with n hn
  exact hn.symm
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem realClip_aestronglyMeasurable (n : ℕ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => realClip n (f x)) μ := by
  exact (continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable hf
theorem realClip_integrable (n : ℕ) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => realClip n (f x)) μ :=
  hf.norm.mono' (realClip_aestronglyMeasurable n hf.aestronglyMeasurable)
    (Eventually.of_forall (fun x => realClip_norm_le_self n (f x)))
theorem integral_realClip_tendsto {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, realClip n (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  exact tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => realClip_aestronglyMeasurable n hf.aestronglyMeasurable) hf.norm
    (fun n => Eventually.of_forall (fun x => realClip_norm_le_self n (f x)))
    (Eventually.of_forall (fun x => realClip_tendsto (f x)))
theorem integrable_bounded_mul {g f : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) (hf : Integrable f μ) :
    Integrable (fun x => g x * f x) μ := by
  apply (hf.norm.const_mul C).mono' (hg.mul hf.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))
theorem integral_mul_realClip_tendsto {g f : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, g x * realClip n (f x) ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖f x‖)
    (fun n => hg.mul (realClip_aestronglyMeasurable n hf.aestronglyMeasurable))
    (integrable_bounded_mul hg.norm (hbound.mono (fun _ hx => by simpa using hx)) hf.norm)
  · intro n
    apply Eventually.of_forall
    intro x
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (realClip_norm_le_self n (f x)) (norm_nonneg _)
  · exact Eventually.of_forall (fun x => tendsto_const_nhds.mul (realClip_tendsto (f x)))
end Erdos1017.KernelOperator
end
end
