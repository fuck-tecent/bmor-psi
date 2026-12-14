import Conjectures.Erdos.P1017.Part075

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedCuspRecoveryBounds
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator WholeSourceChild
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
private theorem cusp_value (k : ℕ) (hk : 4 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) :
    benchmark d = ((k : ℝ) - 1) / (k : ℝ) ^ 3 := by
  have hband : d ∈ Ioo (1 / 2 - Benchmark.epsilonStar) (1 / 2) := by
    rw [hdk]
    exact Benchmark.split_cusp_mem_band k (by omega)
  have hsqrt : Real.sqrt (1 - 2 * d) = 1 / (k : ℝ) := by
    rw [hdk]
    have he : 1 - 2 * ((1 - 1 / (k : ℝ) ^ 2) / 2) = (1 / (k : ℝ)) ^ 2 := by ring
    rw [he, Real.sqrt_sq (by positivity)]
  rw [(Benchmark.benchmark_split_eventually hband).eq_of_nhds, hsqrt]
  exact Benchmark.splitValue_reciprocal k (by omega)
theorem cusp_height_gt_reciprocal (R : S.ReverseRecovery) (k : ℕ) (hk : 4 ≤ k)
    (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    1 / (k : ℝ) < R.height := by
  obtain ⟨hd, hslope, _, _, _⟩ := hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton k hk hdk hW hgap hglobal
  by_contra hgt
  have hcap : R.height ≤ 1 / (k : ℝ) := le_of_not_gt hgt
  let ν := missingFlowEndpointLaw μ R.flow
  let := R.isFullReverseFlow.endpoint_probability
  let : NullSingletonClass ν := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmass : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = R.height :=
    (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  have hcost := MultipartiteClassMasses.objective_le_cusp_cap R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    r (hmass ▸ R.height_pos) (by
      intro j
      rw [hmass]
      exact R.classMass_le hW j) k hk (hmass ▸ hcap)
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have henergy := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hdrop := R.isFullReverseFlow.endpoint_density_lt hW hd hgap
  have hcredit := mul_pos (sub_pos.mpr hslope.1) (sub_pos.mpr hdrop)
  rw [cusp_value k hk hdk] at hgap
  rw [hdk] at hbudget hcredit
  nlinarith
theorem cuspSource_adjacency_integral (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    (∫ p in R.cuspSource ×ˢ R.cuspSource, adjacencyKernel W p.1 p.2 ∂μ.prod μ) =
      (μ.real R.cuspSource) ^ 2 - (S.originalAtomMass i) ^ 2 - R.cuspRemainderMissing i := by
  let ν := R.cuspPartialLaw
  let := R.cuspPartialLaw_probability
  let I := R.cuspSourcePeak i
  let J := R.cuspSourceRemainder i
  let f := I.indicator (fun _ => (1 : ℝ))
  let g := J.indicator (fun _ => (1 : ℝ))
  have hI := R.measurableSet_cuspSourcePeak i
  have hJ := R.measurableSet_cuspSourceRemainder i
  have hac := R.cuspPartialLaw_ac.prod R.cuspPartialLaw_ac
  have hz : kernelEnergy (μ := ν) (adjacencyKernel W) f = 0 := by
    have hzero : ∀ᵐ p ∂ν.prod ν, p.1 ∈ I → p.2 ∈ I → adjacencyKernel W p.1 p.2 = 0 := by
      filter_upwards [hac.ae_le (singleton_zero_II (S := S) i)] with p hp hx hy
      exact hp hx.2 hy.2
    have he := MissingFlow.OneCenter.pairing_eq_const_of_supported (μ := ν) (adjacencyKernel W) f f I I 0
      (Eventually.of_forall (fun _ hx => indicator_of_notMem hx _))
      (Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)) hzero
    simpa only [zero_mul, kernelEnergy, kernelPairing] using he
  have hcross : kernelPairing (μ := ν) (adjacencyKernel W) f g =
      S.originalAtomMass i * μ.real J := by
    rw [pairing_indicator _ J I hJ hI]
    exact R.cuspPartial_adjacency_cross_remainder_peak r i hW hd hgap hr hinside
  have hJJ : kernelEnergy (μ := ν) (adjacencyKernel W) g =
      (μ.real J) ^ 2 - R.cuspRemainderMissing i := by
    rw [MissingFlow.OneCenter.energy_indicator _ hJ]
    exact R.cuspPartial_adjacency_cross_remainder_remainder i
  have hsum : R.cuspSource.indicator (fun _ => (1 : ℝ)) = fun x => f x + g x := by
    funext x
    by_cases hc : x ∈ R.cuspSource <;> by_cases hi : S.ρ x = i.val <;>
      simp [I, J, f, g, cuspSourcePeak, cuspSourceRemainder, hc, hi]
  have he := kernelEnergy_sub_mul (adjacencyKernel W) ((adjacencyKernel_measurable W).mono_ac hac)
    (hac.ae_le (adjacencyKernel_bound W)) (hac.ae_le (adjacencyKernel_symm W)) f g
    ((integrable_const 1).indicator hI) ((integrable_const 1).indicator hJ) (-1)
  simp only [neg_mul, one_mul, sub_neg_eq_add, neg_sq, one_pow] at he
  rw [← hsum, hz, hcross, hJJ, MissingFlow.OneCenter.energy_indicator _ R.measurableSet_cuspSource] at he
  have hkeep : (∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂ν.prod ν) =
      ∫ p in R.cuspSource ×ˢ R.cuspSource, adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    rw [← Measure.prod_restrict, R.cuspPartialLaw_restrict_source, Measure.prod_restrict]
  rw [hkeep] at he
  have hmass := R.cuspSource_mass_decomposition i
  rw [R.cuspSourcePeak_mass_original i hinside] at hmass
  change S.originalAtomMass i + μ.real J = μ.real R.cuspSource at hmass
  rw [← hmass]
  nlinarith only [he]
theorem cuspEndpoint_missing_eq (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    1 - 2 * density R.isFullReverseFlow.endpoint = R.height ^ 2 + R.cuspOutsideSquares r i := by
  have hpartial := R.cuspPartialLaw_missing_density r i hW hd hgap hr hinside
  have hsource := R.cuspSource_adjacency_integral r i hW hd hgap hr hinside
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  rw [← hSource] at hg
  have hf : MissingFlow.sourceSlice R.cuspSource R.flow =ᵐ[μ.prod μ]
      MissingFlow.OneCenter.sourceDensity μ {x | S.ρ x = r.val} R.cuspSource := by
    filter_upwards [R.sourceSlice_singleton hW r hr] with p hp
    change MissingFlow.sourceSlice R.cuspSource R.flow p =
      MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} p.1 *
        R.cuspSource.indicator (fun _ => 1) p.2
    simpa only [hSource] using hp
  have hdrop : density R.cuspPartialModel - density R.isFullReverseFlow.endpoint =
      (∫ p in R.cuspSource ×ˢ R.cuspSource, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
    have he := R.isFullReverseFlow.endpoint_density_eq_retained_sub (C := R.cuspSource) hg hf
    change density R.isFullReverseFlow.endpoint = density R.cuspPartialModel - _ at he
    linarith
  rw [hsource] at hdrop
  have hheight := R.singleton_height_eq_mass_add_source r hr
  rw [← hSource] at hheight
  change R.height = S.originalAtomMass r + μ.real R.cuspSource at hheight
  rw [hheight]
  nlinarith only [hpartial, hdrop]
theorem cusp_endpoint_source_budget (R : S.ReverseRecovery) (r i : S.I)
    (k : ℕ) (hk : 4 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    c - ((k : ℝ) - 1) / (k : ℝ) ^ 3 +
        kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
        (-m - 1) * R.cuspOutsideSquares r i / 2 ≤
      (2 - 2 / (k : ℝ) + m) * (R.height ^ 2 - 1 / (k : ℝ) ^ 2) / 2 := by
  have hd := (hW.cusp_contact_parameters k (by omega) hdk hgap hglobal).1
  let ν := missingFlowEndpointLaw μ R.flow
  let := R.isFullReverseFlow.endpoint_probability
  let : NullSingletonClass ν := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmass : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = R.height :=
    (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  have hcost := MultipartiteClassMasses.objective_le_split_add_tail R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    r (hmass ▸ R.height_pos) (by
      intro j
      rw [hmass]
      exact R.classMass_le hW j)
  rw [hmass, R.cuspEndpoint_missing_eq r i hW hd hgap hr hinside] at hcost
  have hcurve := Benchmark.splitValue_le_reciprocal_mass_cap k (by omega)
    (R.cusp_height_gt_reciprocal k hk hdk hW hgap hglobal).le
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  rw [hdk, R.cuspEndpoint_missing_eq r i hW hd hgap hr hinside] at hbudget
  have hid : ((k : ℝ) - 1) / (k : ℝ) ^ 3 = (1 - 1 / (k : ℝ)) / (k : ℝ) ^ 2 := by
    field_simp
  rw [hid]
  linear_combination hcost + hcurve + hbudget / 2
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspWholeSourceInventory
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator WholeSourceChild
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def cuspWholeOutsideSquares (R : S.ReverseRecovery) (r : S.I) : ℝ :=
  ∑' j : S.I, (R.cuspPartialLaw.real ((S.collapsedPartLabel ⁻¹' {some j}) \
    ({x | S.ρ x = r.val} ∪ R.cuspSource))) ^ 2
theorem cuspOutsideSquares_eq_whole (R : S.ReverseRecovery) (r i : S.I) :
    R.cuspOutsideSquares r i = R.cuspWholeOutsideSquares r := by
  apply tsum_congr
  intro j
  congr 2
  ext x
  simp only [outsideClass, Set.mem_sdiff, mem_preimage, mem_singleton_iff, mem_union,
    cuspSourcePeak, cuspSourceRemainder, mem_inter_iff, mem_ofPred_eq]
  tauto
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem cuspEndpoint_restrict_outside (R : S.ReverseRecovery) (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hr : R.plateau = {r}) :
    (missingFlowEndpointLaw μ R.flow).restrict ({x | S.ρ x = r.val} ∪ R.cuspSource)ᶜ =
      R.cuspPartialLaw.restrict ({x | S.ρ x = r.val} ∪ R.cuspSource)ᶜ := by
  have hO : MeasurableSet ({x | S.ρ x = r.val} ∪ R.cuspSource)ᶜ :=
    ((S.hfibers r.val r.property).1.union R.measurableSet_cuspSource).compl
  change (μ.withDensity (fun x => ENNReal.ofReal (integrableTiltWeight
      (MissingFlow.direction μ R.flow) 1 x))).restrict _ =
    (μ.withDensity (fun x => ENNReal.ofReal (R.retainedWeight x))).restrict _
  rw [restrict_withDensity hO, restrict_withDensity hO]
  apply withDensity_congr_ae
  apply (ae_restrict_iff' hO).mpr
  have hd := MissingFlow.direction_sourceSlice_add_compl R.isFullReverseFlow.integrable R.measurableSet_cuspSource
  have hs := R.singleton_source_direction hW r hr
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hSource] at hs
  filter_upwards [hd, hs] with x hx hsx ho
  have hnP : x ∉ {x | S.ρ x = r.val} := fun h => ho (Or.inl h)
  have hnS : x ∉ R.cuspSource := fun h => ho (Or.inr h)
  have hzero : MissingFlow.direction μ (MissingFlow.sourceSlice R.cuspSource R.flow) x = 0 := by
    rw [hsx]
    simp only [MissingFlow.OneCenter.sourceDirection, MissingFlow.AtomicAssignment.recipientDensity,
      indicator_of_notMem hnP, indicator_of_notMem hnS, mul_zero, sub_self]
  simp only [Pi.add_apply] at hx
  rw [hzero, zero_add] at hx
  simp only [integrableTiltWeight, one_mul, retainedWeight]
  rw [hx]
  rfl
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem cuspEndpoint_source_null (R : S.ReverseRecovery) :
    (missingFlowEndpointLaw μ R.flow) R.cuspSource = 0 := by
  let := R.isFullReverseFlow.endpoint_probability
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply MissingFlow.endpoint_real_set_eq_zero R.flow R.isFullReverseFlow.integrable
    R.isFullReverseFlow.nonnegative R.isFullReverseFlow.supply_le_one _ R.measurableSet_cuspSource
  filter_upwards [R.isFullReverseFlow.endpoint_removes_high] with x hx hs
  exact hx hs.1
theorem cuspEndpoint_classMass_eq_outside (R : S.ReverseRecovery) (r j : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hr : R.plateau = {r}) (hjr : j ≠ r) :
    S.reverseClassMass R.flow j = R.cuspPartialLaw.real
      ((S.collapsedPartLabel ⁻¹' {some j}) \
        ({x | S.ρ x = r.val} ∪ R.cuspSource)) := by
  let C := S.collapsedPartLabel ⁻¹' {some j}
  let O := ({x | S.ρ x = r.val} ∪ R.cuspSource)ᶜ
  have hC : MeasurableSet C := S.measurable_collapsedPartLabel (measurableSet_singleton (some j))
  have hkeep := congrArg (fun ν : Measure Ω => ν.real C) (R.cuspEndpoint_restrict_outside r hW hr)
  rw [measureReal_restrict_apply hC, measureReal_restrict_apply hC] at hkeep
  have hcut : S.reverseClassMass R.flow j =
      (missingFlowEndpointLaw μ R.flow).real (C ∩ O) := by
    apply measureReal_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp R.cuspEndpoint_source_null] with x hx

    change (S.collapsedPartLabel x = some j) ↔ (S.collapsedPartLabel x = some j ∧ x ∈ O)
    constructor
    · intro hj
      refine ⟨hj, ?_⟩
      rintro (hp | hs)
      · have hf : x ∈ S.collapsedPartLabel ⁻¹' {some r} := by
          rw [S.collapsedPartLabel_fiber]
          exact hp
        exact hjr (Option.some_injective _ (hj.symm.trans hf))
      · exact hx hs
    · exact And.left
  rw [hcut]
  exact hkeep
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem cuspEndpoint_missing_eq_whole (R : S.ReverseRecovery) (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    1 - 2 * density R.isFullReverseFlow.endpoint = R.height ^ 2 + R.cuspWholeOutsideSquares r := by
  have hmissing := R.isFullReverseFlow.missing_density_eq_classMass_sq hW hd hgap
  have hsplit := R.isFullReverseFlow.classMass_sq_summable.tsum_eq_add_tsum_ite r
  have hhead := (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  rw [hmissing, hsplit, hhead]
  congr 1
  apply tsum_congr
  intro j
  by_cases hj : j = r
  · subst j
    rw [ite_eq_left rfl]
    have he : ((S.collapsedPartLabel ⁻¹' {some r}) \
        ({x | S.ρ x = r.val} ∪ R.cuspSource)) = ∅ := by
      rw [S.collapsedPartLabel_fiber]
      exact sdiff_eq_empty.mpr subset_union_left
    rw [he, measureReal_empty]
    norm_num
  · rw [ite_eq_right hj, R.cuspEndpoint_classMass_eq_outside r j hW hr hj]
theorem cusp_endpoint_source_budget_whole (R : S.ReverseRecovery) (r : S.I)
    {d c : ℝ} (k : ℕ) (hk : 4 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r}) :
    c - ((k : ℝ) - 1) / (k : ℝ) ^ 3 +
        kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
        (-m - 1) * R.cuspWholeOutsideSquares r / 2 ≤
      (2 - 2 / (k : ℝ) + m) * (R.height ^ 2 - 1 / (k : ℝ) ^ 2) / 2 := by
  have hd := (hW.cusp_contact_parameters k (by omega) hdk hgap hglobal).1
  let ν := missingFlowEndpointLaw μ R.flow
  let := R.isFullReverseFlow.endpoint_probability
  let : NullSingletonClass ν := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmass : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = R.height :=
    (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  have hcost := MultipartiteClassMasses.objective_le_split_add_tail R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    r (hmass ▸ R.height_pos) (by
      intro j
      rw [hmass]
      exact R.classMass_le hW j)
  rw [hmass, R.cuspEndpoint_missing_eq_whole r hW hd hgap hr] at hcost
  have hcurve := Benchmark.splitValue_le_reciprocal_mass_cap k (by omega)
    (R.cusp_height_gt_reciprocal k hk hdk hW hgap hglobal).le
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  rw [hdk, R.cuspEndpoint_missing_eq_whole r hW hd hgap hr] at hbudget
  have hid : ((k : ℝ) - 1) / (k : ℝ) ^ 3 = (1 - 1 / (k : ℝ)) / (k : ℝ) ^ 2 := by
    field_simp
  rw [hid]
  linear_combination hcost + hcurve + hbudget / 2
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- BenchmarkCuspFourReverseBound
section
noncomputable section
open Set
namespace Erdos1017.Benchmark
private theorem mixed_shifted_cap {s : ℝ} (hs : s ∈ Icc (1 : ℝ) (13 / 10)) :
    mixedValue s - mixedDensity s < 1 / 54 := by
  let t := (10 / 3 : ℝ) * (s - 1)
  have ht : 0 ≤ t := by dsimp [t]; linarith [hs.1]
  have hu : 0 ≤ 1 - t := by dsimp [t]; linarith [hs.2]
  have hp : 0 < 4 + 50 * s + 194 * s ^ 2 + 160 * s ^ 3 - 260 * s ^ 4 := by
    have he : 4 + 50 * s + 194 * s ^ 2 + 160 * s ^ 3 - 260 * s ^ 4 =
        1 + 147 * (1 - t) ^ 4 + 4 * (2757 / 20) * t * (1 - t) ^ 3 +
          6 * (11541 / 100) * t ^ 2 * (1 - t) ^ 2 +
          4 * (3687 / 50) * t ^ 3 * (1 - t) + (2397 / 500) * t ^ 4 := by
      dsimp [t]
      ring
    rw [he]
    positivity
  have hd := mixedDenominator_pos (show 0 ≤ s by linarith [hs.1])
  have he : 1 / 54 - (mixedValue s - mixedDensity s) =
      (4 + 50 * s + 194 * s ^ 2 + 160 * s ^ 3 - 260 * s ^ 4) /
        (54 * mixedDenominator s ^ 2) := by
    unfold mixedValue mixedDensity
    field_simp
    unfold mixedDenominator
    ring
  have hpos : 0 < 1 / 54 - (mixedValue s - mixedDensity s) := by
    rw [he]
    exact div_pos hp (mul_pos (by norm_num) (sq_pos_of_pos hd))
  linarith
private theorem twoHead_shifted_cap {z : ℝ} (hz : z ∈ Icc (2 / 3 : ℝ) (4 / 5)) :
    twoHeadValue z - twoHeadDensity z < 1 / 54 := by
  let t := (15 / 2 : ℝ) * (z - 2 / 3)
  have ht : 0 ≤ t := by dsimp [t]; linarith [hz.1]
  have hu : 0 ≤ 1 - t := by dsimp [t]; linarith [hz.2]
  have hp : 0 < 40 - 260 * z + 617 * z ^ 2 - 640 * z ^ 3 + 247 * z ^ 4 := by
    have he : 40 - 260 * z + 617 * z ^ 2 - 640 * z ^ 3 + 247 * z ^ 4 =
        (1 / 100 : ℝ) + (4 / 81 - 1 / 100) * (1 - t) ^ 4 +
          4 * (16 / 135 - 1 / 100) * t * (1 - t) ^ 3 +
          6 * (118 / 675 - 1 / 100) * t ^ 2 * (1 - t) ^ 2 +
          4 * (86 / 375 - 1 / 100) * t ^ 3 * (1 - t) +
          (232 / 625 - 1 / 100) * t ^ 4 := by
      dsimp [t]
      ring
    rw [he]
    positivity
  have hd := twoHeadDenominator_pos hz.1
  have he : 1 / 54 - (twoHeadValue z - twoHeadDensity z) =
      (40 - 260 * z + 617 * z ^ 2 - 640 * z ^ 3 + 247 * z ^ 4) /
        (216 * twoHeadDenominator z ^ 2) := by
    unfold twoHeadValue
    field_simp
    unfold twoHeadDenominator
    ring
  have hpos : 0 < 1 / 54 - (twoHeadValue z - twoHeadDensity z) := by
    rw [he]
    exact div_pos hp (mul_pos (by norm_num) (sq_pos_of_pos hd))
  linarith
private theorem split_shifted_cap {H0 H : ℝ}
    (h0 : H0 ∈ Icc (9 / 64 : ℝ) (25 / 144)) (hH : H ∈ Icc H0 1) :
    splitValue (Real.sqrt H) - H / 2 ≤ Real.sqrt H0 - 4 / 3 * H0 - 1 / 6 := by
  let r0 := Real.sqrt H0
  let r := Real.sqrt H
  have h0pos : 0 ≤ H0 := by linarith [h0.1]
  have hHpos : 0 ≤ H := h0pos.trans hH.1
  have hr0 := Real.sq_sqrt h0pos
  have hr := Real.sq_sqrt hHpos
  have hn0 := Real.sqrt_nonneg H0
  have hn := Real.sqrt_nonneg H
  have hlo : 3 / 8 ≤ r0 := by dsimp [r0]; nlinarith [h0.1]
  have hhi : r0 ≤ 5 / 12 := by dsimp [r0]; nlinarith [h0.2]
  have hrr : r0 ≤ r := Real.sqrt_le_sqrt hH.1
  have hcap : 1 / 54 ≤ r0 - 4 / 3 * H0 - 1 / 6 := by
    have hp := mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ 4 / 3 * (5 / 12 + r0) - 1 by linarith)
    change r0 ^ 2 = H0 at hr0
    nlinarith
  by_cases hhalf : r ≤ 1 / 2
  · have hcell : r ∈ Icc (1 / (((1 : ℕ) : ℝ) + 2)) (1 / (((1 : ℕ) : ℝ) + 1)) := by
      norm_num only [Nat.cast_one]
      constructor <;> linarith
    change splitValue r - H / 2 ≤ _
    rw [splitValue_on_cell 1 hcell]
    norm_num [splitPolynomial]
    have hp := mul_nonneg (sub_nonneg.mpr hrr)
      (show 0 ≤ 4 / 3 * (r + r0) - 1 by linarith)
    change r ^ 2 = H at hr
    change r0 ^ 2 = H0 at hr0
    change _ ≤ r0 - 4 / 3 * H0 - 1 / 6 + H / 2
    nlinarith
  · have hcell : r ∈ Icc (1 / (((0 : ℕ) : ℝ) + 2)) (1 / (((0 : ℕ) : ℝ) + 1)) := by
      norm_num only [Nat.cast_zero, zero_add, div_one]
      constructor
      · linarith
      · dsimp [r]
        exact (Real.sqrt_le_one).mpr hH.2
    change splitValue r - H / 2 ≤ _
    rw [splitValue_on_cell 0 hcell]
    norm_num [splitPolynomial]
    change r ^ 2 = H at hr
    change _ ≤ r0 - 4 / 3 * H0 - 1 / 6 + H / 2
    nlinarith [sq_nonneg (r - 1 / 2)]
theorem benchmark_shifted_half_le {H0 H : ℝ}
    (h0 : H0 ∈ Icc (9 / 64 : ℝ) (25 / 144)) (hH : H ∈ Icc H0 1) :
    benchmark ((1 - H) / 2) - H / 2 ≤ Real.sqrt H0 - 4 / 3 * H0 - 1 / 6 := by
  have h0pos : 0 ≤ H0 := by linarith [h0.1]
  have hHpos : 0 < H := by linarith [h0.1, hH.1]
  have hsq := Real.sq_sqrt h0pos
  have hn := Real.sqrt_nonneg H0
  have hlo : 3 / 8 ≤ Real.sqrt H0 := by nlinarith [h0.1]
  have hhi : Real.sqrt H0 ≤ 5 / 12 := by nlinarith [h0.2]
  have hcap : 1 / 54 ≤ Real.sqrt H0 - 4 / 3 * H0 - 1 / 6 := by
    have hp := mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ 4 / 3 * (5 / 12 + Real.sqrt H0) - 1 by linarith)
    nlinarith
  by_cases hquarter : (1 - H) / 2 ≤ 1 / 4
  · rw [benchmark_of_le_quarter hquarter]
    linarith
  · have hdhalf : (1 - H) / 2 < 1 / 2 := by linarith
    have he : H / 2 ∈ Ioo (0 : ℝ) (1 / 4) := by constructor <;> linarith
    have hsplit := split_shifted_cap h0 hH
    have hrad : Real.sqrt (2 * (H / 2)) = Real.sqrt H := by congr 1; ring
    have hm : mixedCurve (H / 2) - H / 2 ≤ Real.sqrt H0 - 4 / 3 * H0 - 1 / 6 := by
      unfold mixedCurve
      split_ifs with hS hD
      · simpa only [hrad] using hsplit
      · obtain ⟨hs, heq⟩ := mixedInverse_spec ⟨le_of_not_ge hS, hD⟩
        have hsHi : sigmaZero < 13 / 10 := by
          have hq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
          have hn := Real.sqrt_nonneg (21 : ℝ)
          unfold sigmaZero
          nlinarith
        have hbound := mixed_shifted_cap
          ⟨sigmaD_spec.1.1.trans hs.1, hs.2.trans hsHi.le⟩
        rw [heq] at hbound
        exact hbound.le.trans hcap
      · linarith
    have ht : twoHeadCurve (H / 2) - H / 2 ≤ Real.sqrt H0 - 4 / 3 * H0 - 1 / 6 := by
      unfold twoHeadCurve
      rw [ite_eq_right (ne_of_gt he.1)]
      split_ifs with hC
      · simpa only [hrad] using hsplit
      · obtain ⟨hz, heq⟩ := twoHeadInverse_spec ⟨(lt_of_not_ge hC).le, he.2.le⟩
        have hbound := twoHead_shifted_cap ⟨hz.1, hz.2.trans zC_spec.1.2⟩
        rw [heq] at hbound
        exact hbound.le.trans hcap
    simp only [benchmark, hquarter, ite_false, hdhalf, ite_true,
      show 1 / 2 - (1 - H) / 2 = H / 2 by ring]
    rcases le_total (mixedCurve (H / 2)) (twoHeadCurve (H / 2)) with h | h
    · rw [max_eq_right h]
      exact ht
    · rw [max_eq_left h]
      exact hm
theorem benchmark_lt_four_cusp_line {H : ℝ} (hH : H ∈ Icc (5 / 32 : ℝ) 1) :
    benchmark ((1 - H) / 2) < 3 / 64 + 11 / 20 * (H - 1 / 16) := by
  have hb := benchmark_shifted_half_le (H0 := 5 / 32) (by norm_num) hH
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 32)
  have hn := Real.sqrt_nonneg (5 / 32 : ℝ)
  have hroot : Real.sqrt (5 / 32 : ℝ) < 253 / 640 := by nlinarith
  nlinarith [hH.1]
theorem benchmark_shifted_half_le_one_fifty_fourth {H : ℝ}
    (hH : H ∈ Icc (25 / 144 : ℝ) 1) :
    benchmark ((1 - H) / 2) - H / 2 ≤ 1 / 54 := by
  have hb := benchmark_shifted_half_le (H0 := 25 / 144) (by norm_num) hH
  have hs : Real.sqrt (25 / 144 : ℝ) = 5 / 12 := by
    rw [show (25 / 144 : ℝ) = (5 / 12 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs] at hb
  norm_num at hb ⊢
  exact hb
end Erdos1017.Benchmark
end
end
-- SelectedCuspThreeEndpointBounds
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_three_plateau_singleton (R : S.ReverseRecovery) (hdk : d = 4 / 9)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c) (hell : 1 ≤ -m) :
    ∃ r : S.I, R.plateau = {r} := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  have hcard := R.card_lt_two_div_neg_multiplier hW hd hgap
  have hmul := (lt_div_iff₀ (by linarith : 0 < -m)).mp hcard
  have hprod := mul_le_mul_of_nonneg_left hell (Nat.cast_nonneg (α := ℝ) R.plateau.card)
  have hreal : (R.plateau.card : ℝ) < 2 := by linarith
  have hnat : R.plateau.card < 2 := by exact_mod_cast hreal
  exact Finset.card_eq_one.mp (by have := R.plateau_nonempty.card_pos; omega)
theorem cusp_three_height_gt_third (R : S.ReverseRecovery) (hdk : d = 4 / 9)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m) :
    1 / 3 < R.height := by
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, _, _, _, hmargin⟩ :=
    hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal
  obtain ⟨r, hr⟩ := R.cusp_three_plateau_singleton hdk hW hgap hell
  by_contra hn
  have hcap : R.height ≤ 1 / 3 := le_of_not_gt hn
  let ν := missingFlowEndpointLaw μ R.flow
  let := R.isFullReverseFlow.endpoint_probability
  let : NullSingletonClass ν := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmass : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = R.height :=
    (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  have hcost := MultipartiteClassMasses.objective_le_sharp_smallPart R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    r (hmass ▸ R.height_pos) (hmass ▸ hcap) (by
      intro j
      rw [hmass]
      exact R.classMass_le hW j)
  have hcost' := hcost.trans (min_le_right _ _)
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hdrop := R.isFullReverseFlow.endpoint_density_lt hW hd hgap
  have hproduct := mul_pos (show 0 < -m - 2 / 3 by linarith only [hell])
    (sub_pos.mpr hdrop)
  norm_num at hmargin
  rw [hdk] at hbudget hproduct hmargin
  nlinarith only [hcost', hbudget, hE, hmargin, hproduct]
theorem cusp_three_endpoint_bounds (R : S.ReverseRecovery) (hdk : d = 4 / 9)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m) :
    1 - 2 * density R.isFullReverseFlow.endpoint < 25 / 144 ∧
      1 / 3 < R.height ∧ R.height < 5 / 12 ∧
      objective R.isFullReverseFlow.endpoint ≤
        Benchmark.splitValue (Real.sqrt (1 - 2 * density R.isFullReverseFlow.endpoint)) := by
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, _, _, _, hmargin⟩ :=
    hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal
  have hheight := R.cusp_three_height_gt_third hdk hW hgap hglobal hell
  obtain ⟨r, hr⟩ := R.cusp_three_plateau_singleton hdk hW hgap hell
  let := R.isFullReverseFlow.endpoint_probability
  have hmem := density_mem R.isFullReverseFlow.endpoint
  have hcost := objective_le_benchmark_of_partition_support R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.atomicDustPartLabel
    (R.isFullReverseFlow.endpoint_partition_support hW hd hgap)
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hH : 1 - 2 * density R.isFullReverseFlow.endpoint < 25 / 144 := by
    by_contra hn
    have hcap := Benchmark.benchmark_shifted_half_le_one_fifty_fourth
      ⟨le_of_not_gt hn, by linarith only [hmem.1]⟩
    have hid : (1 - (1 - 2 * density R.isFullReverseFlow.endpoint)) / 2 =
        density R.isFullReverseFlow.endpoint := by ring
    rw [hid] at hcap
    have hproduct := mul_nonneg (show 0 ≤ -m - 1 by linarith only [hell])
      (show 0 ≤ 1 - 2 * density R.isFullReverseFlow.endpoint - 1 / 9 by linarith only [hn])
    norm_num at hmargin
    rw [hdk] at hmargin hbudget
    nlinarith only [hcost, hcap, hbudget, hE, hmargin, hproduct]
  have hinventory := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  have hQO : 0 ≤ R.cuspWholeOutsideSquares r := tsum_nonneg (fun _ => sq_nonneg _)
  have hheightCap : R.height < 5 / 12 := by
    nlinarith only [hH, hinventory, hQO, hheight]
  have hstar : 25 / 288 < Benchmark.epsilonStar := by
    unfold Benchmark.epsilonStar
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
    have hn := Real.sqrt_nonneg (21 : ℝ)
    nlinarith
  have hband : density R.isFullReverseFlow.endpoint ∈
      Ioo (1 / 2 - Benchmark.epsilonStar) (1 / 2) := by
    have hpositive : 0 < 1 - 2 * density R.isFullReverseFlow.endpoint := by
      nlinarith only [hinventory, hQO, hheight]
    constructor <;> linarith only [hH, hstar, hpositive]
  rw [(Benchmark.benchmark_split_eventually hband).eq_of_nhds] at hcost
  exact ⟨hH, hheight, hheightCap, hcost⟩
theorem cusp_three_endpoint_source_budget (R : S.ReverseRecovery) (r : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m)
    (hr : R.plateau = {r}) :
    c - 2 / 27 +
        kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
        (-m - 1) * R.cuspWholeOutsideSquares r / 2 ≤
      (4 / 3 + m) * (R.height ^ 2 - 1 / 9) / 2 := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  let ν := missingFlowEndpointLaw μ R.flow
  let := R.isFullReverseFlow.endpoint_probability
  let : NullSingletonClass ν := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmass : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = R.height :=
    (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  have hcost := MultipartiteClassMasses.objective_le_split_add_tail R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    r (hmass ▸ R.height_pos) (by
      intro j
      rw [hmass]
      exact R.classMass_le hW j)
  rw [hmass, R.cuspEndpoint_missing_eq_whole r hW hd hgap hr] at hcost
  have hcurve := Benchmark.splitValue_le_reciprocal_mass_cap 3 (by norm_num)
    (R.cusp_three_height_gt_third hdk hW hgap hglobal hell).le
  norm_num at hcurve
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  rw [hdk, R.cuspEndpoint_missing_eq_whole r hW hd hgap hr] at hbudget
  linear_combination hcost + hcurve + hbudget / 2
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspFourBounds
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_four_endpoint_bounds (R : S.ReverseRecovery) (hdk : d = 15 / 32)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    1 - 2 * density R.isFullReverseFlow.endpoint < 5 / 32 ∧
      1 / 4 < R.height ∧ R.height < 1 / 2 := by
  have hdk' : d = (1 - 1 / (4 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, hslope, _, _, hmargin⟩ :=
    hW.cusp_contact_parameters 4 (by norm_num) hdk' hgap hglobal
  have hell : 11 / 10 < -m := by norm_num at hslope; exact hslope.1
  have hc : 3 / 64 < c := by rw [hdk] at hmargin; norm_num at hmargin; linarith
  let := R.isFullReverseFlow.endpoint_probability
  have hmem := density_mem R.isFullReverseFlow.endpoint
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hMP := objective_le_benchmark_of_partition_support R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.atomicDustPartLabel
    (R.isFullReverseFlow.endpoint_partition_support hW hd hgap)
  have hH : 1 - 2 * density R.isFullReverseFlow.endpoint < 5 / 32 := by
    by_contra hn
    have hHlo : 5 / 32 ≤ 1 - 2 * density R.isFullReverseFlow.endpoint := le_of_not_gt hn
    have hbound := Benchmark.benchmark_lt_four_cusp_line
      ⟨hHlo, show 1 - 2 * density R.isFullReverseFlow.endpoint ≤ 1 by linarith [hmem.1]⟩
    rw [show (1 - (1 - 2 * density R.isFullReverseFlow.endpoint)) / 2 =
      density R.isFullReverseFlow.endpoint by ring] at hbound
    have hp := mul_pos (show 0 < -m - 11 / 10 by linarith only [hell])
      (show 0 < 1 - 2 * density R.isFullReverseFlow.endpoint - 1 / 16 by linarith only [hHlo])
    rw [hdk] at hbudget
    nlinarith only [hMP, hbound, hbudget, hE, hc, hp]
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton 4 (by norm_num) hdk' hW hgap hglobal
  have hinventory := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  have hQO : 0 ≤ R.cuspWholeOutsideSquares r := tsum_nonneg (fun _ => sq_nonneg _)
  have hlo := R.cusp_height_gt_reciprocal 4 (by norm_num) hdk' hW hgap hglobal
  norm_num only [Nat.cast_ofNat] at hlo
  exact ⟨hH, hlo, by nlinarith only [hH, hinventory, hQO, R.height_pos]⟩
theorem cusp_four_endpoint_split (R : S.ReverseRecovery) (hdk : d = 15 / 32)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    objective R.isFullReverseFlow.endpoint ≤
      Benchmark.splitValue (Real.sqrt (1 - 2 * density R.isFullReverseFlow.endpoint)) := by
  have hb := R.cusp_four_endpoint_bounds hdk hW hgap hglobal
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  let := R.isFullReverseFlow.endpoint_probability
  have hmem := density_mem R.isFullReverseFlow.endpoint
  have hMP := objective_le_benchmark_of_partition_support R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.atomicDustPartLabel
    (R.isFullReverseFlow.endpoint_partition_support hW hd hgap)
  rw [Benchmark.benchmark_eq_split_of_dense ⟨by linarith [hb.1], hmem.2⟩] at hMP
  exact hMP
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspSourceCredits
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def cuspFlowPeakMean (R : S.ReverseRecovery) (r : S.I) : ℝ :=
  kernelPairing (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
    ({x | S.ρ x = r.val}.indicator (fun _ => 1)) / S.originalAtomMass r
def cuspPeakCredit (R : S.ReverseRecovery) (r i : S.I) : ℝ :=
  R.cuspFlowPeakMean r -
    kernelPairing (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
      ((R.cuspSourcePeak i).indicator (fun _ => 1)) / S.originalAtomMass i
def cuspRemainderCredit (R : S.ReverseRecovery) (r i : S.I) : ℝ :=
  μ.real (R.cuspSourceRemainder i) * R.cuspFlowPeakMean r -
    kernelPairing (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
      ((R.cuspSourceRemainder i).indicator (fun _ => 1))
def cuspCrossEnergy (R : S.ReverseRecovery) (i : S.I) : ℝ :=
  WholeSourceChild.crossIntegral μ (shiftedKernel W m)
    (R.cuspSourceRemainder i) (R.cuspSourcePeak i) / S.originalAtomMass i
def cuspRemainderEnergy (R : S.ReverseRecovery) (i : S.I) : ℝ :=
  WholeSourceChild.crossIntegral μ (shiftedKernel W m)
    (R.cuspSourceRemainder i) (R.cuspSourceRemainder i)
private theorem pairing_congr_right (K : Ω → Ω → ℝ) (f : Ω → ℝ)
    {g h : Ω → ℝ} (he : g =ᵐ[μ] h) :
    kernelPairing (μ := μ) K f g = kernelPairing (μ := μ) K f h := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
  simp only [hp]
private theorem pairing_sourceDirection (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) (f : Ω → ℝ) (hf : Integrable f μ)
    (P T : Set Ω) (hP : MeasurableSet P) (hT : MeasurableSet T) :
    kernelPairing (μ := μ) K f (MissingFlow.OneCenter.sourceDirection μ P T) =
      μ.real T * (kernelPairing (μ := μ) K f (P.indicator (fun _ => 1)) / μ.real P) -
        kernelPairing (μ := μ) K f (T.indicator (fun _ => 1)) := by
  have he : (fun p : Ω × Ω => K p.1 p.2 * f p.2 *
      MissingFlow.OneCenter.sourceDirection μ P T p.1) =
      (fun p => (μ.real T / μ.real P) *
        (K p.1 p.2 * f p.2 * P.indicator (fun _ => 1) p.1) -
        K p.1 p.2 * f p.2 * T.indicator (fun _ => 1) p.1) := by
    funext p
    by_cases hp : p.1 ∈ P
    · simp only [MissingFlow.OneCenter.sourceDirection,
        MissingFlow.AtomicAssignment.recipientDensity, indicator_of_mem hp, mul_one]
      ring
    · simp [MissingFlow.OneCenter.sourceDirection,
        MissingFlow.AtomicAssignment.recipientDensity, hp]
  rw [kernelPairing, he, integral_sub
    ((integrable_kernel_bilinear hK hB hf ((integrable_const 1).indicator hP)).const_mul _)
    (integrable_kernel_bilinear hK hB hf ((integrable_const 1).indicator hT)), integral_const_mul]
  dsimp only [kernelPairing]
  ring
private theorem pairing_add_right (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) (f g h : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    kernelPairing (μ := μ) K f (fun x => g x + h x) =
      kernelPairing (μ := μ) K f g + kernelPairing (μ := μ) K f h := by
  have he : (fun p : Ω × Ω => K p.1 p.2 * f p.2 * (g p.1 + h p.1)) =
      (fun p => K p.1 p.2 * f p.2 * g p.1 + K p.1 p.2 * f p.2 * h p.1) := by
    funext p
    ring
  rw [kernelPairing, he, integral_add (integrable_kernel_bilinear hK hB hf hg)
    (integrable_kernel_bilinear hK hB hf hh)]
  rfl
private theorem integrable_partial_direction (R : S.ReverseRecovery) :
    Integrable (MissingFlow.direction μ R.cuspPartialFlow) μ :=
  MissingFlow.integrable_direction
    (MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable R.measurableSet_source.compl)
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem cusp_source_subset_direction (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r})
    (T : Set Ω) (hT : MeasurableSet T) (hTC : T ⊆ R.cuspSource) :
    MissingFlow.direction μ (MissingFlow.sourceSlice T R.flow) =ᵐ[μ]
      MissingFlow.OneCenter.sourceDirection μ {x | S.ρ x = r.val} T := by
  have hP := S.hfibers r.val r.property
  have hpos : 0 < μ.real {x | S.ρ x = r.val} :=
    ENNReal.toReal_pos hP.2.1.ne' (measure_ne_top μ _)
  apply MissingFlow.OneCenter.direction_sourceSlice hP.1 hpos hT
  have hfactor := R.sourceSlice_singleton hW r hr
  filter_upwards [hfactor] with p hp
  by_cases ht : p.2 ∈ T
  · have hc : p.2 ∈ S.reverseCompulsorySource {r} := by
      simpa only [cuspSource, hr] using hTC ht
    simpa only [MissingFlow.sourceSlice, ht, hc, ite_true,
      MissingFlow.OneCenter.sourceDensity, indicator_of_mem ht, indicator_of_mem hc] using hp
  · simp only [MissingFlow.sourceSlice, ht, ite_false, MissingFlow.OneCenter.sourceDensity,
      indicator_of_notMem ht, mul_zero]
theorem cusp_source_subset_pairing (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r})
    (T : Set Ω) (hT : MeasurableSet T) (hTC : T ⊆ R.cuspSource) :
    kernelPairing (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
        (MissingFlow.direction μ (MissingFlow.sourceSlice T R.flow)) =
      μ.real T * R.cuspFlowPeakMean r -
        kernelPairing (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
          (T.indicator (fun _ => 1)) := by
  rw [pairing_congr_right _ _ (R.cusp_source_subset_direction hW r hr T hT hTC)]
  exact pairing_sourceDirection _ (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    _ R.integrable_partial_direction _ _ (S.hfibers r.val r.property).1 hT
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem cusp_source_subset_credit_nonnegative (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r})
    (T : Set Ω) (hT : MeasurableSet T) (hTC : T ⊆ R.cuspSource) :
    0 ≤ μ.real T * R.cuspFlowPeakMean r -
      kernelPairing (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
        (T.indicator (fun _ => 1)) := by
  rw [← R.cusp_source_subset_pairing hW r hr T hT hTC]
  exact hW.reverse_missing_flow_pairing_nonnegative hd hgap _ _
    (MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable R.measurableSet_source.compl)
    (MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable hT)
    (MissingFlow.nonnegative_sourceSlice R.isFullReverseFlow.nonnegative _)
    (MissingFlow.nonnegative_sourceSlice R.isFullReverseFlow.nonnegative _)
    (R.isFullReverseFlow.sourceSlice_oriented_support _)
    (R.isFullReverseFlow.sourceSlice_oriented_support _)
theorem cuspPeakCredit_nonnegative (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r i : S.I) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    0 ≤ R.cuspPeakCredit r i := by
  have h := R.cusp_source_subset_credit_nonnegative hW hd hgap r hr
    (R.cuspSourcePeak i) (R.measurableSet_cuspSourcePeak i) inter_subset_left
  rw [R.cuspSourcePeak_mass_original i hinside] at h
  have hpos : 0 < S.originalAtomMass i :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  dsimp only [cuspPeakCredit]
  exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
theorem cuspRemainderCredit_nonnegative (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r i : S.I) (hr : R.plateau = {r}) :
    0 ≤ R.cuspRemainderCredit r i :=
  R.cusp_source_subset_credit_nonnegative hW hd hgap r hr
    (R.cuspSourceRemainder i) (R.measurableSet_cuspSourceRemainder i) sdiff_subset
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem cuspCrossEnergy_nonnegative (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (i : S.I) : 0 ≤ R.cuspCrossEnergy i := by
  apply div_nonneg _ (measureReal_nonneg : 0 ≤ S.originalAtomMass i)
  apply integral_nonneg_of_ae
  exact ae_restrict_of_ae (hW.moment_mem.mono (fun _ hx => hx.1))
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem cuspRemainderEnergy_nonnegative (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (i : S.I) : 0 ≤ R.cuspRemainderEnergy i := by
  apply integral_nonneg_of_ae
  exact ae_restrict_of_ae (hW.moment_mem.mono (fun _ hx => hx.1))
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem cusp_source_indicator (R : S.ReverseRecovery) (i : S.I) :
    R.cuspSource.indicator (fun _ => (1 : ℝ)) =
      fun x => (R.cuspSourcePeak i).indicator (fun _ => 1) x +
        (R.cuspSourceRemainder i).indicator (fun _ => 1) x := by
  funext x
  by_cases hx : x ∈ R.cuspSource <;> by_cases hi : S.ρ x = i.val <;>
    simp [cuspSourcePeak, cuspSourceRemainder, hx, hi]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem cusp_source_credit_decomposition (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r i : S.I) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    kernelPairing (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
        (MissingFlow.direction μ (MissingFlow.sourceSlice R.cuspSource R.flow)) =
      S.originalAtomMass i * R.cuspPeakCredit r i + R.cuspRemainderCredit r i := by
  rw [R.cusp_source_subset_pairing hW r hr _ R.measurableSet_cuspSource Subset.rfl,
    R.cusp_source_indicator i, pairing_add_right _ (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) _ _ _ R.integrable_partial_direction
      ((integrable_const 1).indicator (R.measurableSet_cuspSourcePeak i))
      ((integrable_const 1).indicator (R.measurableSet_cuspSourceRemainder i))]
  have hm := R.cuspSource_mass_decomposition i
  rw [R.cuspSourcePeak_mass_original i hinside] at hm
  have hpos : 0 < S.originalAtomMass i :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  rw [← hm]
  dsimp only [cuspPeakCredit, cuspRemainderCredit]
  field_simp
  ring
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem cusp_source_internal_energy (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (i : S.I) :
    WholeSourceChild.crossIntegral μ (shiftedKernel W m) R.cuspSource R.cuspSource =
      2 * S.originalAtomMass i * R.cuspCrossEnergy i + R.cuspRemainderEnergy i := by
  let K := shiftedKernel W m
  let f := (R.cuspSourcePeak i).indicator (fun _ => (1 : ℝ))
  let g := (R.cuspSourceRemainder i).indicator (fun _ => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const 1).indicator (R.measurableSet_cuspSourcePeak i)
  have hg : Integrable g μ :=
    (integrable_const 1).indicator (R.measurableSet_cuspSourceRemainder i)
  have hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hx => hx.symm)
  have hff : kernelEnergy (μ := μ) K f = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hW.complementary, singleton_zero_II (S := S) i] with p hc hz
    change K p.1 p.2 * f p.2 * f p.1 = 0
    by_cases hx : p.1 ∈ R.cuspSourcePeak i
    · by_cases hy : p.2 ∈ R.cuspSourcePeak i
      · have hzero : K p.1 p.2 = 0 := by
          change (1 - adjacencyKernel W p.1 p.2) * K p.1 p.2 = 0 at hc
          simpa only [hz hx.2 hy.2, sub_zero, one_mul] using hc
        simp only [hzero, zero_mul]
      · simp [f, hy]
    · simp [f, hx]
  have he := kernelEnergy_sub_mul K (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) hsym f g hf hg (-1)
  have hfg : (fun x => f x - -1 * g x) = R.cuspSource.indicator (fun _ => 1) := by
    rw [R.cusp_source_indicator i]
    funext x
    dsimp [f, g]
    ring
  dsimp only [g] at he
  rw [hfg, hff, MissingFlow.OneCenter.energy_indicator K R.measurableSet_cuspSource,
    MissingFlow.OneCenter.energy_indicator K (R.measurableSet_cuspSourceRemainder i)] at he
  have hcross := WholeSourceChild.pairing_indicator (ν := μ) K _ _
    (R.measurableSet_cuspSourceRemainder i) (R.measurableSet_cuspSourcePeak i)
  change kernelPairing (μ := μ) K f g = _ at hcross
  rw [hcross] at he
  have hpos : 0 < S.originalAtomMass i :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  change _ = 2 * S.originalAtomMass i * (_ / S.originalAtomMass i) + _
  have hc : S.originalAtomMass i *
      (WholeSourceChild.crossIntegral μ K (R.cuspSourceRemainder i) (R.cuspSourcePeak i) /
        S.originalAtomMass i) =
      WholeSourceChild.crossIntegral μ K (R.cuspSourceRemainder i) (R.cuspSourcePeak i) := by
    field_simp
  rw [mul_assoc, hc]
  dsimp only [WholeSourceChild.crossIntegral, cuspRemainderEnergy, K] at he ⊢
  linarith
theorem cusp_source_flow_energy (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r i : S.I) (hr : R.plateau = {r}) :
    kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.sourceSlice R.cuspSource R.flow)) =
      2 * S.originalAtomMass i * R.cuspCrossEnergy i + R.cuspRemainderEnergy i := by
  have h := R.singleton_source_energy hW hd hgap r hr
  have he : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← he] at h
  exact h.trans (R.cusp_source_internal_energy hW i)
theorem cusp_full_flow_energy (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r i : S.I) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) =
      kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow) +
        2 * (S.originalAtomMass i * R.cuspPeakCredit r i + R.cuspRemainderCredit r i) +
        2 * S.originalAtomMass i * R.cuspCrossEnergy i + R.cuspRemainderEnergy i := by
  let f := MissingFlow.direction μ R.cuspPartialFlow
  let g := MissingFlow.direction μ (MissingFlow.sourceSlice R.cuspSource R.flow)
  have hg : Integrable g μ := MissingFlow.integrable_direction
    (MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable R.measurableSet_cuspSource)
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hx => hx.symm)
  have hexpand := kernelEnergy_sub_mul (shiftedKernel W m) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) hsym f g R.integrable_partial_direction hg (-1)
  have he : kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) =
      kernelEnergy (μ := μ) (shiftedKernel W m) (fun x => f x - -1 * g x) := by
    apply integral_congr_ae
    have ha := MissingFlow.direction_sourceSlice_add_compl R.isFullReverseFlow.integrable
      R.measurableSet_cuspSource
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae ha] with p hp hq
    dsimp only [Pi.add_apply] at hp hq
    rw [hp, hq]
    dsimp [f, g, cuspPartialFlow]
    ring
  rw [he, hexpand]
  change _ = kernelEnergy (μ := μ) (shiftedKernel W m) f + _ + _ + _
  have hc := R.cusp_source_credit_decomposition hW r i hr hinside
  have hs := R.cusp_source_flow_energy hW hd hgap r i hr
  change kernelPairing (μ := μ) (shiftedKernel W m) f g = _ at hc
  change kernelEnergy (μ := μ) (shiftedKernel W m) g = _ at hs
  rw [hc, hs]
  ring
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspSourceBudget
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_source_budget_lt (R : S.ReverseRecovery) (r i : S.I)
    (k : ℕ) (hk : 4 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    S.originalAtomMass i * R.cuspPeakCredit r i + R.cuspRemainderCredit r i +
        S.originalAtomMass i * R.cuspCrossEnergy i + R.cuspRemainderEnergy i / 2 <
      (2 - 2 / (k : ℝ) + m) * (R.height ^ 2 - 1 / (k : ℝ) ^ 2) / 2 -
        (-m - 1) * R.cuspOutsideSquares r i / 2 := by
  have hparameters := hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  have hmargin := hparameters.2.2.2.2
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hid : 2 * (c - m * d) + m - (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 =
      2 * (c - ((k : ℝ) - 1) / (k : ℝ) ^ 3) := by
    rw [hdk]
    field_simp
    ring
  have hexcess : 0 < c - ((k : ℝ) - 1) / (k : ℝ) ^ 3 := by linarith
  have hbudget := R.cusp_endpoint_source_budget r i k hk hdk hW hgap hglobal hr hinside
  rw [R.cusp_full_flow_energy hW hparameters.1 hgap r i hr hinside] at hbudget
  have hpartial := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hparameters.1
    hgap R.measurableSet_source.compl
  change 0 ≤ kernelEnergy (μ := μ) (shiftedKernel W m)
    (MissingFlow.direction μ R.cuspPartialFlow) at hpartial
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspSourcePeakGuards
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_source_peak_mass_sq_le_missing (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    (S.originalAtomMass r + S.originalAtomMass i) ^ 2 ≤ 1 - 2 * d := by
  let P := {x | S.ρ x = r.val}
  let I := R.cuspSourcePeak i
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := R.measurableSet_cuspSourcePeak i
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  rw [← hSource] at hg
  have hPI : Disjoint P I := hg.disjoint_IC.mono_right inter_subset_left
  have hind : ∀ᵐ p ∂(μ.restrict (P ∪ I)).prod (μ.restrict (P ∪ I)),
      adjacencyKernel W p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' ((hP.union hI).prod (hP.union hI))).mpr
    filter_upwards [hg.zero_II, hg.zero_IC, singleton_zero_II (S := S) i,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      adjacencyKernel_symm W] with p hPP hPI hII hIP hs hp
    rcases hp.1 with hx | hx <;> rcases hp.2 with hy | hy
    · exact hPP hx hy
    · exact hPI hx hy.1
    · exact hs.trans (hIP hy hx.1)
    · exact hII hx.2 hy.2
  have hsquare := independent_set_mass_sq_le_missing_density W (P ∪ I) (hP.union hI) hind
  rw [measureReal_union hPI hI, hW.density_eq] at hsquare
  change (S.originalAtomMass r + μ.real (R.cuspSourcePeak i)) ^ 2 ≤ _ at hsquare
  rwa [R.cuspSourcePeak_mass_original i hinside] at hsquare
theorem cusp_source_peak_guards (R : S.ReverseRecovery) (r i : S.I)
    (k : ℕ) (hk : 4 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) :
    S.originalAtomMass r < S.originalAtomMass i ∧
      (S.originalAtomMass r + S.originalAtomMass i) ^ 2 ≤ 1 / (k : ℝ) ^ 2 ∧
      (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 <
        (2 + m) * (S.originalAtomMass i) ^ 2 := by
  obtain ⟨hd, _, hell, _, hmargin⟩ :=
    hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  have hri : r ≠ i := by
    intro heq
    subst i
    obtain ⟨x, hx, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers r.val r.property).2.1.ne' hinside
    have hdis : Disjoint {x | S.ρ x = r.val} R.cuspSource := by
      rw [cuspSource, hr]
      exact S.disjoint_singleton_fiber_source r
    exact Set.disjoint_left.mp hdis hx hs
  obtain ⟨hDelta, j, _, _, hj, hlargest, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have hQi : (S.originalAtomMass i) ^ 2 ≤ ∑' j, (S.originalAtomMass j) ^ 2 := by
    simpa only [Finset.sum_singleton] using Summable.sum_le_tsum (s := {i})
      (fun j _ => sq_nonneg (S.originalAtomMass j)) S.originalAtomMass_sq_summable
  have hweighted := mul_le_mul_of_nonneg_left hQi (show 0 ≤ -m by linarith [hell.1])
  have hmass := R.cusp_source_peak_mass_sq_le_missing r i hW hd hgap hr hinside
  rw [hdk] at hmass
  exact ⟨hlargest r hri, by linarith only [hmass], by nlinarith only [hmargin, hreserve, hweighted]⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspFourSourceGuards
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_source_original_hole_lower (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    (S.originalAtomMass r) ^ 2 + 2 * S.originalAtomMass r * μ.real R.cuspSource +
      (S.originalAtomMass i) ^ 2 ≤ 1 - 2 * d := by
  let P := {x | S.ρ x = r.val}
  let I := R.cuspSourcePeak i
  let J := R.cuspSourceRemainder i
  let B := P ∪ I
  let Z := (B ×ˢ B ∪ P ×ˢ J) ∪ J ×ˢ P
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := R.measurableSet_cuspSourcePeak i
  have hJ : MeasurableSet J := R.measurableSet_cuspSourceRemainder i
  have hB : MeasurableSet B := hP.union hI
  have hZ : MeasurableSet Z := ((hB.prod hB).union (hP.prod hJ)).union (hJ.prod hP)
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hc] at hg
  have hPI : Disjoint P I := hg.disjoint_IC.mono_right inter_subset_left
  have hPJ : Disjoint P J := hg.disjoint_IC.mono_right sdiff_subset
  have hIJ : Disjoint I J := R.cuspSource_disjoint_peak_remainder i
  have hBJ : Disjoint B J := hPJ.union_left hIJ
  have hdis₁ : Disjoint (B ×ˢ B) (P ×ˢ J) := Set.disjoint_left.mpr
    (fun _ hp hq => disjoint_left.mp hBJ hp.2 hq.2)
  have hdis₂ : Disjoint (B ×ˢ B ∪ P ×ˢ J) (J ×ˢ P) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hp.elim (fun h => disjoint_left.mp hBJ h.1 hq.1)
      (fun h => disjoint_left.mp hPJ h.1 hq.1)
  have hz : ∀ᵐ p ∂μ.prod μ, p ∈ Z → adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [hg.zero_II, hg.zero_IC, singleton_zero_II (S := S) i,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      adjacencyKernel_symm W] with p hpp hps hii hsp hsym hp
    rcases hp with (hp | hp) | hp
    · rcases hp.1 with hx | hx <;> rcases hp.2 with hy | hy
      · exact hpp hx hy
      · exact hps hx hy.1
      · exact hsym.trans (hsp hy hx.1)
      · exact hii hx.2 hy.2
    · exact hps hp.1 hp.2.1
    · exact hsym.trans (hsp hp.2 hp.1.1)
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using KernelOperator.integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hle : (μ.prod μ).real Z ≤ ∫ p, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    calc
      _ = ∫ p, Z.indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ := by
        rw [integral_indicator hZ, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ _ := integral_mono_ae ((integrable_const 1).indicator hZ)
        ((integrable_const 1).sub hG) (hz.mono (fun p hp => by
          change Z.indicator (fun _ => (1 : ℝ)) p ≤ 1 - adjacencyKernel W p.1 p.2
          by_cases hm : p ∈ Z
          · rw [indicator_of_mem hm, hp hm]
            norm_num
          · rw [indicator_of_notMem hm]
            exact sub_nonneg.mpr (adjacency_moment_mem W p).2))
  have hmass : (μ.prod μ).real Z =
      (S.originalAtomMass r + S.originalAtomMass i) ^ 2 +
        2 * S.originalAtomMass r * μ.real J := by
    rw [measureReal_union hdis₂ (hJ.prod hP), measureReal_union hdis₁ (hP.prod hJ),
      measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod,
      measureReal_union hPI hI, R.cuspSourcePeak_mass_original i hinside]
    change (S.originalAtomMass r + S.originalAtomMass i) *
      (S.originalAtomMass r + S.originalAtomMass i) + S.originalAtomMass r * μ.real J +
      μ.real J * S.originalAtomMass r = _
    ring
  rw [hmass, integral_sub (integrable_const 1) hG] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hdensity := hW.density_eq
  change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hdensity
  have hs := R.cuspSource_mass_decomposition i
  rw [R.cuspSourcePeak_mass_original i hinside] at hs
  change S.originalAtomMass i + μ.real J = μ.real R.cuspSource at hs
  rw [← hs]
  nlinarith only [hle, hdensity]
theorem cusp_four_source_normalized_guards (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 15 / 32) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) :
    let X := S.originalAtomMass i / R.height
    let t := μ.real (R.cuspSourceRemainder i) / R.height
    let y := (1 / 16 : ℝ) / R.height ^ 2
    let ρ := (3 / 2 + m) / (-m - 1)
    let q := R.cuspOutsideSquares r i / R.height ^ 2
    0 < X ∧ 0 < t ∧ X + t < 1 ∧ (1 - t) / 2 < X ∧
      y ∈ Ioo (2 / 5 : ℝ) 1 ∧ ρ ∈ Ioo (0 : ℝ) 4 ∧ 0 ≤ q ∧
      q < ρ * (1 - y) ∧ q < (5 / 2) * y - 1 ∧
      ρ * y < (1 + 2 * ρ) * X ^ 2 ∧ 1 - t ^ 2 - 2 * X * t ≤ y := by
  let T := R.height
  let A := S.originalAtomMass i
  let b := S.originalAtomMass r
  let z := μ.real (R.cuspSourceRemainder i)
  let Q := R.cuspOutsideSquares r i
  let ell := -m
  let δ := 3 / 2 - ell
  have hdk' : d = (1 - 1 / (4 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hp := hW.cusp_contact_parameters 4 (by norm_num) hdk' hgap hglobal
  have hd := hp.1
  have hell : ell ∈ Ioo (11 / 10 : ℝ) (3 / 2) := by
    have h := hp.2.1
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hE := R.cusp_source_edge_integral_pos 4 (by norm_num) hdk' hW hgap hglobal
  have hz : 0 < z := R.cuspSourceRemainder_mass_pos i hE
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ _)
  have hb : 0 < b := ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne'
    (measure_ne_top μ _)
  have hs : A + z = μ.real R.cuspSource := by
    have h := R.cuspSource_mass_decomposition i
    rwa [R.cuspSourcePeak_mass_original i hinside] at h
  have hT : T = b + A + z := by
    have h := R.singleton_height_eq_mass_add_source r hr
    change R.height = b + μ.real (S.reverseCompulsorySource {r}) at h
    have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
    rw [← hc, ← hs] at h
    exact h.trans (by ring)
  have hT0 : 0 < T := R.height_pos
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT0
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ => sq_nonneg _)
  obtain ⟨hcut, hTlo, _⟩ := R.cusp_four_endpoint_bounds hdk hW hgap hglobal
  have hH := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  rw [← R.cuspOutsideSquares_eq_whole r i] at hH
  have hcut' : T ^ 2 + Q < 5 / 32 := by linarith only [hcut, hH]
  obtain ⟨hba, _, hreserve⟩ :=
    R.cusp_source_peak_guards r i 4 (by norm_num) hdk' hW hgap hglobal hr hinside hpeak
  change b < A at hba
  have hreserve' : δ / 16 < (2 - ell) * A ^ 2 := by
    convert hreserve using 1 <;> dsimp [δ, ell, A] <;> norm_num
  have hhole := R.cusp_source_original_hole_lower r i hW hd hgap hr hinside
  rw [hdk, ← hs] at hhole
  change b ^ 2 + 2 * b * (A + z) + A ^ 2 ≤ 1 - 2 * (15 / 32 : ℝ) at hhole
  have hhole' : T ^ 2 - z ^ 2 - 2 * A * z ≤ 1 / 16 := by
    rw [hT]
    nlinarith only [hhole]
  have hbudget := R.cusp_source_budget_lt r i 4 (by norm_num) hdk' hW hgap hglobal hr hinside
  have hcI := R.cuspPeakCredit_nonnegative hW hd hgap r i hr hinside
  have hCJ := R.cuspRemainderCredit_nonnegative hW hd hgap r i hr
  have hPhi := R.cuspCrossEnergy_nonnegative hW i
  have hF := R.cuspRemainderEnergy_nonnegative hW i
  have hbudget' : (ell - 1) * Q < δ * (T ^ 2 - 1 / 16) := by
    norm_num only [Nat.cast_ofNat] at hbudget
    change A * R.cuspPeakCredit r i + R.cuspRemainderCredit r i +
      A * R.cuspCrossEnergy i + R.cuspRemainderEnergy i / 2 <
      (3 / 2 + m) * (T ^ 2 - 1 / 16) / 2 - (-m - 1) * Q / 2 at hbudget
    dsimp [δ, ell]
    nlinarith only [hbudget, hCJ, hF, mul_nonneg hA.le hcI, mul_nonneg hA.le hPhi]
  have hden : 0 < ell - 1 := by linarith only [hell.1]
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hell.2]
  have hδeq : δ = 3 / 2 + m := by dsimp [δ, ell]; ring
  dsimp only
  rw [← hδeq]
  change 0 < A / T ∧ 0 < z / T ∧ A / T + z / T < 1 ∧ (1 - z / T) / 2 < A / T ∧
    (1 / 16 : ℝ) / T ^ 2 ∈ Ioo (2 / 5 : ℝ) 1 ∧
    δ / (ell - 1) ∈ Ioo (0 : ℝ) 4 ∧ 0 ≤ Q / T ^ 2 ∧
    Q / T ^ 2 < δ / (ell - 1) * (1 - (1 / 16 : ℝ) / T ^ 2) ∧
    Q / T ^ 2 < (5 / 2) * ((1 / 16 : ℝ) / T ^ 2) - 1 ∧
    δ / (ell - 1) * ((1 / 16 : ℝ) / T ^ 2) <
      (1 + 2 * (δ / (ell - 1))) * (A / T) ^ 2 ∧
    1 - (z / T) ^ 2 - 2 * (A / T) * (z / T) ≤ (1 / 16 : ℝ) / T ^ 2
  refine ⟨div_pos hA hT0, div_pos hz hT0, ?_, ?_, ⟨?_, ?_⟩,
    ⟨div_pos hδ hden, ?_⟩, div_nonneg hQ hT2.le, ?_, ?_, ?_, ?_⟩
  · rw [← add_div]
    exact (div_lt_one hT0).mpr (by linarith only [hT, hb])
  · have hx : A / T * T = A := div_mul_cancel₀ _ hT0.ne'
    have ht : z / T * T = z := div_mul_cancel₀ _ hT0.ne'
    apply (mul_lt_mul_iff_left₀ hT0).mp
    nlinarith only [hx, ht, hT, hba]
  · apply (lt_div_iff₀ hT2).mpr
    nlinarith only [hcut', hQ]
  · apply (div_lt_one hT2).mpr
    change 1 / 4 < T at hTlo
    nlinarith only [hTlo, hT0]
  · apply (div_lt_iff₀ hden).mpr
    dsimp [δ]
    linarith only [hell.1]
  · have he : δ / (ell - 1) * (1 - (1 / 16 : ℝ) / T ^ 2) =
        (δ * (T ^ 2 - 1 / 16) / (ell - 1)) / T ^ 2 := by field_simp
    rw [he]
    apply (div_lt_div_iff_of_pos_right hT2).mpr
    exact (lt_div_iff₀ hden).mpr (by nlinarith only [hbudget'])
  · have he : (5 / 2 : ℝ) * ((1 / 16 : ℝ) / T ^ 2) - 1 =
        (5 / 32 - T ^ 2) / T ^ 2 := by field_simp; ring
    rw [he]
    exact (div_lt_div_iff_of_pos_right hT2).mpr (by linarith only [hcut'])
  · have hl : δ / (ell - 1) * ((1 / 16 : ℝ) / T ^ 2) =
        (δ / 16) / ((ell - 1) * T ^ 2) := by field_simp
    have hr : (1 + 2 * (δ / (ell - 1))) * (A / T) ^ 2 =
        ((2 - ell) * A ^ 2) / ((ell - 1) * T ^ 2) := by
      dsimp [δ]
      field_simp
      ring
    rw [hl, hr]
    exact (div_lt_div_iff_of_pos_right (mul_pos hden hT2)).mpr hreserve'
  · have he : 1 - (z / T) ^ 2 - 2 * (A / T) * (z / T) =
        (T ^ 2 - z ^ 2 - 2 * A * z) / T ^ 2 := by field_simp
    rw [he]
    exact (div_le_div_iff_of_pos_right hT2).mpr hhole'
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspThreeHighSourceGuards
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_three_source_edge_integral_pos (R : S.ReverseRecovery)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m) :
    0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  obtain ⟨r, hr⟩ := R.cusp_three_plateau_singleton hdk hW hgap hell
  by_contra hn
  have hzero : (∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 0 :=
    le_antisymm (le_of_not_gt hn) (integral_nonneg (fun p => (adjacency_moment_mem W p).1))
  let P := {x | S.ρ x = r.val}
  let C := S.reverseCompulsorySource R.plateau
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hC : MeasurableSet C := R.measurableSet_source
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : C = S.reverseCompulsorySource {r} := by dsimp [C]; rw [hr]
  rw [← hSource] at hg
  have hi : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using KernelOperator.integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hCC : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ C → adjacencyKernel W p.1 p.2 = 0 := by
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun p : Ω × Ω => (adjacency_moment_mem W p).1))
      hi.integrableOn).mp hzero
    exact ((ae_restrict_iff' (hC.prod hC)).mp he).mono (fun _ hp hx hy => hp ⟨hx, hy⟩)
  have hind : ∀ᵐ p ∂(μ.restrict (P ∪ C)).prod (μ.restrict (P ∪ C)),
      adjacencyKernel W p.1 p.2 = 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' ((hP.union hC).prod (hP.union hC))).mpr
    filter_upwards [hg.zero_II, hg.zero_IC, hCC,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      adjacencyKernel_symm W] with p hPP hPC hCC hCP hs hp
    rcases hp.1 with hx | hx <;> rcases hp.2 with hy | hy
    · exact hPP hx hy
    · exact hPC hx hy
    · exact hs.trans (hCP hy hx)
    · exact hCC hx hy
  have hsquare := independent_set_mass_sq_le_missing_density W (P ∪ C) (hP.union hC) hind
  rw [measureReal_union hg.disjoint_IC hC, hW.density_eq] at hsquare
  have hheight := R.singleton_height_eq_mass_add_source r hr
  rw [← hSource] at hheight
  change R.height = μ.real P + μ.real C at hheight
  rw [← hheight] at hsquare
  rw [hdk] at hsquare
  have hheightLower := R.cusp_three_height_gt_third hdk hW hgap hglobal hell
  nlinarith only [hsquare, hheightLower]
theorem cusp_three_source_peak_guards (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 4 / 9)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) :
    S.originalAtomMass r < S.originalAtomMass i ∧
      (S.originalAtomMass r + S.originalAtomMass i) ^ 2 ≤ 1 / 9 ∧
      (4 / 3 + m) / 9 <
        (2 + m) * (S.originalAtomMass i) ^ 2 := by
  obtain ⟨hd, _, hell, _, hmargin⟩ :=
    hW.cusp_contact_parameters 3 (by norm_num)
      (show d = (1 - 1 / (3 : ℝ) ^ 2) / 2 by norm_num [hdk]) hgap hglobal
  norm_num only [Nat.cast_ofNat] at hmargin
  have hri : r ≠ i := by
    intro heq
    subst i
    obtain ⟨x, hx, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers r.val r.property).2.1.ne' hinside
    have hdis : Disjoint {x | S.ρ x = r.val} R.cuspSource := by
      rw [cuspSource, hr]
      exact S.disjoint_singleton_fiber_source r
    exact Set.disjoint_left.mp hdis hx hs
  obtain ⟨hDelta, j, _, _, hj, hlargest, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have hQi : (S.originalAtomMass i) ^ 2 ≤ ∑' j, (S.originalAtomMass j) ^ 2 := by
    simpa only [Finset.sum_singleton] using Summable.sum_le_tsum (s := {i})
      (fun j _ => sq_nonneg (S.originalAtomMass j)) S.originalAtomMass_sq_summable
  have hweighted := mul_le_mul_of_nonneg_left hQi (show 0 ≤ -m by linarith [hell.1])
  have hmass := R.cusp_source_peak_mass_sq_le_missing r i hW hd hgap hr hinside
  rw [hdk] at hmass
  exact ⟨hlargest r hri, by linarith only [hmass],
    by nlinarith only [hmargin, hreserve, hweighted]⟩
theorem cusp_three_high_source_normalized_guards (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m)
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) :
    let X := S.originalAtomMass i / R.height
    let t := μ.real (R.cuspSourceRemainder i) / R.height
    let y := (1 / 9 : ℝ) / R.height ^ 2
    let q := R.cuspOutsideSquares r i / R.height ^ 2
    0 < X ∧ 0 < t ∧ X + t < 1 ∧ (1 - t) / 2 < X ∧
      y ∈ Ioo (16 / 25 : ℝ) 1 ∧ -m ∈ Ico (1 : ℝ) (4 / 3) ∧ 0 ≤ q ∧
      q < (25 / 16) * y - 1 ∧
      (4 / 3 + m) * y < (2 + m) * X ^ 2 ∧ 1 - t ^ 2 - 2 * X * t ≤ y := by
  let T := R.height
  let A := S.originalAtomMass i
  let b := S.originalAtomMass r
  let z := μ.real (R.cuspSourceRemainder i)
  let Q := R.cuspOutsideSquares r i
  let ell := -m
  let δ := 4 / 3 - ell
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hp := hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal
  have hd := hp.1
  have hellUpper : ell < 4 / 3 := by
    have h := hp.2.1
    norm_num only [Nat.cast_ofNat] at h
    exact h.2
  have hE := R.cusp_three_source_edge_integral_pos hdk hW hgap hglobal hell
  have hz : 0 < z := R.cuspSourceRemainder_mass_pos i hE
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ _)
  have hb : 0 < b := ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne'
    (measure_ne_top μ _)
  have hs : A + z = μ.real R.cuspSource := by
    have h := R.cuspSource_mass_decomposition i
    rwa [R.cuspSourcePeak_mass_original i hinside] at h
  have hT : T = b + A + z := by
    have h := R.singleton_height_eq_mass_add_source r hr
    change R.height = b + μ.real (S.reverseCompulsorySource {r}) at h
    have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
    rw [← hc, ← hs] at h
    exact h.trans (by ring)
  have hT0 : 0 < T := R.height_pos
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT0
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ => sq_nonneg _)
  obtain ⟨hcut, hTlo, _⟩ := R.cusp_three_endpoint_bounds hdk hW hgap hglobal hell
  have hH := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  rw [← R.cuspOutsideSquares_eq_whole r i] at hH
  have hcut' : T ^ 2 + Q < 25 / 144 := by linarith only [hcut, hH]
  obtain ⟨hba, _, hreserve⟩ :=
    R.cusp_three_source_peak_guards r i hdk hW hgap hglobal hr hinside hpeak
  change b < A at hba
  have hreserve' : δ / 9 < (2 - ell) * A ^ 2 := by
    convert hreserve using 1 <;> dsimp [δ, ell, A] <;> norm_num
  have hhole := R.cusp_source_original_hole_lower r i hW hd hgap hr hinside
  rw [hdk, ← hs] at hhole
  change b ^ 2 + 2 * b * (A + z) + A ^ 2 ≤ 1 - 2 * (4 / 9 : ℝ) at hhole
  have hhole' : T ^ 2 - z ^ 2 - 2 * A * z ≤ 1 / 9 := by
    rw [hT]
    nlinarith only [hhole]
  change 0 < A / T ∧ 0 < z / T ∧ A / T + z / T < 1 ∧ (1 - z / T) / 2 < A / T ∧
    (1 / 9 : ℝ) / T ^ 2 ∈ Ioo (16 / 25 : ℝ) 1 ∧
    ell ∈ Ico (1 : ℝ) (4 / 3) ∧ 0 ≤ Q / T ^ 2 ∧
    Q / T ^ 2 < (25 / 16) * ((1 / 9 : ℝ) / T ^ 2) - 1 ∧
    (4 / 3 + m) * ((1 / 9 : ℝ) / T ^ 2) < (2 + m) * (A / T) ^ 2 ∧
    1 - (z / T) ^ 2 - 2 * (A / T) * (z / T) ≤ (1 / 9 : ℝ) / T ^ 2
  refine ⟨div_pos hA hT0, div_pos hz hT0, ?_, ?_, ⟨?_, ?_⟩,
    ⟨hell, hellUpper⟩, div_nonneg hQ hT2.le, ?_, ?_, ?_⟩
  · rw [← add_div]
    exact (div_lt_one hT0).mpr (by linarith only [hT, hb])
  · have hx : A / T * T = A := div_mul_cancel₀ _ hT0.ne'
    have ht : z / T * T = z := div_mul_cancel₀ _ hT0.ne'
    apply (mul_lt_mul_iff_left₀ hT0).mp
    nlinarith only [hx, ht, hT, hba]
  · apply (lt_div_iff₀ hT2).mpr
    nlinarith only [hcut', hQ]
  · apply (div_lt_one hT2).mpr
    change 1 / 3 < T at hTlo
    nlinarith only [hTlo, hT0]
  · have he : (25 / 16 : ℝ) * ((1 / 9 : ℝ) / T ^ 2) - 1 =
        (25 / 144 - T ^ 2) / T ^ 2 := by field_simp; ring
    rw [he]
    exact (div_lt_div_iff_of_pos_right hT2).mpr (by linarith only [hcut'])
  · have hl : (4 / 3 + m) * ((1 / 9 : ℝ) / T ^ 2) = (δ / 9) / T ^ 2 := by
      dsimp [δ, ell]
      ring
    have hr : (2 + m) * (A / T) ^ 2 = ((2 - ell) * A ^ 2) / T ^ 2 := by
      dsimp [ell]
      ring
    rw [hl, hr]
    exact (div_lt_div_iff_of_pos_right hT2).mpr hreserve'
  · have he : 1 - (z / T) ^ 2 - 2 * (A / T) * (z / T) =
        (T ^ 2 - z ^ 2 - 2 * A * z) / T ^ 2 := by field_simp
    rw [he]
    exact (div_le_div_iff_of_pos_right hT2).mpr hhole'
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspSourceFinitePivot
section
noncomputable section
namespace Erdos1017.CuspSourceFinitePivot
theorem exists_shift {A z g κ : ℝ} (hA : 0 < A) (hz : 0 < z)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ) (hD : 0 < A - (1 - g) * z) :
    ∃ x y : ℝ, 0 < y ∧ -A ≤ x ∧ x ≤ 0 ∧ x + y ≤ 0 ∧
      (z + κ) * x + (A + g * z + κ) * y + x * y + g * y ^ 2 / 2 = 0 ∧
      -z * x / y ≤ (z + Real.sqrt (z ^ 2 + 2 * A * z)) / 2 := by
  have hg0 := hg.1
  have hg1 := hg.2
  let w := Real.sqrt (z ^ 2 + 2 * A * z) - z
  have hs := Real.sq_sqrt (show 0 ≤ z ^ 2 + 2 * A * z by positivity)
  have hsn := Real.sqrt_nonneg (z ^ 2 + 2 * A * z)
  have hw : 0 < w := by dsimp [w]; nlinarith [mul_pos hA hz]
  have hwEq : w ^ 2 + 2 * z * w = 2 * A * z := by dsimp [w]; nlinarith
  let D := A - (1 - g) * z
  let y := min D w
  have hy : 0 < y := lt_min hD hw
  have hyD : y ≤ D := min_le_left _ _
  have hyw : y ≤ w := min_le_right _ _
  have hDA : D ≤ A := by dsimp [D]; nlinarith [mul_nonneg (sub_nonneg.mpr hg.2) hz.le]
  have hyA : y ≤ A := hyD.trans hDA
  have hyQuad : y ^ 2 + 2 * z * y ≤ 2 * A * z := by
    nlinarith [sq_le_sq₀ hy.le hw.le |>.2 hyw]
  let den := z + κ + y
  have hden : 0 < den := by dsimp [den]; positivity
  let x := -y * (A + g * z + κ + g * y / 2) / den
  have hx : x * den = -y * (A + g * z + κ + g * y / 2) := by
    dsimp [x]
    exact div_mul_cancel₀ _ hden.ne'
  have hx0 : x ≤ 0 := by
    dsimp [x]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) (by positivity)) hden.le
  have hxA : -A ≤ x := by
    apply (mul_le_mul_iff_left₀ hden).mp
    rw [hx]
    have hgy : g * (y ^ 2 + 2 * z * y) ≤ y ^ 2 + 2 * z * y :=
      mul_le_of_le_one_left (by positivity) hg.2
    have hκy := mul_le_mul_of_nonneg_left hyA hκ
    dsimp [den]
    nlinarith
  have hxy : x + y ≤ 0 := by
    apply (mul_le_mul_iff_left₀ hden).mp
    rw [add_mul, hx, zero_mul]
    have hDy : 0 ≤ y * (D - y) := mul_nonneg hy.le (sub_nonneg.mpr hyD)
    dsimp [den, D] at *
    nlinarith [mul_nonneg hg.1 (sq_nonneg y)]
  have hdensity : (z + κ) * x + (A + g * z + κ) * y + x * y +
      g * y ^ 2 / 2 = 0 := by
    dsimp [den] at hx
    nlinarith
  have hprice : -z * x / y ≤ z + w / 2 := by
    apply (div_le_iff₀ hy).2
    apply (mul_le_mul_iff_left₀ hden).mp
    have hxz : (-z * x) * den =
        z * y * (A + g * z + κ + g * y / 2) := by
      calc
        _ = -z * (x * den) := by ring
        _ = _ := by rw [hx]; ring
    rw [hxz]
    have hbase : z * (A + g * z + κ + g * y / 2) ≤ (z + w / 2) * den := by
      by_cases hDw : D ≤ w
      · have hyEq : y = D := min_eq_left hDw
        have hgap : 0 ≤ (1 - g) * z * D := by positivity
        have hκD : 0 ≤ κ * D := mul_nonneg hκ hD.le
        have hκw : 0 ≤ κ * w := mul_nonneg hκ hw.le
        have hDwz : z * D ≤ z * w := mul_le_mul_of_nonneg_left hDw hz.le
        have hDwD : D ^ 2 ≤ D * w := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hDw)]
        dsimp [den]
        rw [hyEq]
        dsimp [D] at *
        nlinarith
      · have hyEq : y = w := min_eq_right (le_of_not_ge hDw)
        have hgterm : 0 ≤ (1 - g) * z * (2 * z + w) := by positivity
        have hκw : 0 ≤ κ * w := mul_nonneg hκ hw.le
        dsimp [den]
        rw [hyEq]
        nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hbase hy.le]
  refine ⟨x, y, hy, hxA, hx0, hxy, hdensity, ?_⟩
  dsimp [w] at hprice
  linarith
end Erdos1017.CuspSourceFinitePivot
end
end
-- SelectedCuspSourceTangent
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open WholeSourceChild KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
private theorem original_peak_row_event (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ R.cuspSourcePeak i → adjacencyKernel W p.1 p.2 =
      1 - ({x | S.ρ x = r.val} ∪ R.cuspSourcePeak i).indicator (fun _ => 1) p.2 := by
  have hs := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hs
  have hs := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hs
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hc] at hg
  have hi := (ae_restrict_iff' (S.hfibers i.val i.property).1).mp hinside
  filter_upwards [hs, hg.joined_CO, adjacencyKernel_symm W,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
    singleton_zero_II (S := S) i, Measure.quasiMeasurePreserving_snd.ae hi]
    with p hh hjoin hsym hzrev hind hiy hx
  have hlabel : S.collapsedPartLabel p.1 = some i := by
    change p.1 ∈ S.collapsedPartLabel ⁻¹' {some i}
    rw [S.collapsedPartLabel_fiber]
    exact hx.2
  by_cases hp : S.ρ p.2 = r.val
  · rw [indicator_of_mem (show p.2 ∈ {x | S.ρ x = r.val} ∪ R.cuspSourcePeak i from Or.inl hp)]
    rw [hsym.trans (hzrev hp hx.1)]
    norm_num
  · by_cases hy : p.2 ∈ R.cuspSourcePeak i
    · rw [indicator_of_mem (show p.2 ∈ {x | S.ρ x = r.val} ∪ R.cuspSourcePeak i from Or.inr hy),
        hind hx.2 hy.2]
      norm_num
    · rw [indicator_of_notMem (show p.2 ∉ {x | S.ρ x = r.val} ∪ R.cuspSourcePeak i from
        fun h => h.elim hp hy)]
      simp only [sub_zero]
      by_cases hH : p.2 ∈ S.H
      · have hh := hh ⟨show p.1 ∈ S.half true from Or.inl hx.1.1,
            show p.2 ∈ S.half true from Or.inl hH⟩
        have hne : S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 := by
          intro he
          have hyi : S.ρ p.2 = i.val := by
            have hf : p.2 ∈ S.collapsedPartLabel ⁻¹' {some i} := he.symm.trans hlabel
            rwa [S.collapsedPartLabel_fiber] at hf
          exact hy ⟨hiy hyi, hyi⟩
        change adjacencyKernel W p.1 p.2 = _ at hh
        simpa only [ite_eq_left (Or.inl hne)] using hh
      · exact hjoin hx.1 ⟨hH, hp⟩
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem degree_eq_integral :
    ∀ᵐ x ∂μ, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x =
      ∫ y, adjacencyKernel W x y ∂μ := by
  filter_upwards [onL2_coe (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ))] with x hx
  change onL2 (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ)) x = _
  rw [hx, applyKernel]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
  simp only [hy, Function.const_apply, mul_one]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem degree_le_of_missing (C T : Set Ω) (hT : MeasurableSet T)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ T → adjacencyKernel W p.1 p.2 = 0) :
    ∀ᵐ x ∂μ, x ∈ C → adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x ≤ 1 - μ.real T := by
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  filter_upwards [degree_eq_integral (W := W), Measure.ae_ae_of_ae_prod hzero,
    hG.prod_right_ae] with x hx hz hi hC
  rw [hx]
  have hle : (∫ y, adjacencyKernel W x y ∂μ) ≤
      ∫ y, 1 - T.indicator (fun _ => (1 : ℝ)) y ∂μ := by
    apply integral_mono_ae hi ((integrable_const 1).sub ((integrable_const 1).indicator hT))
    filter_upwards [hz] with y hy
    change adjacencyKernel W x y ≤ 1 - T.indicator (fun _ => (1 : ℝ)) y
    by_cases ht : y ∈ T
    · rw [hy hC ht, indicator_of_mem ht]; norm_num
    · rw [indicator_of_notMem ht, sub_zero]
      exact (adjacency_moment_mem W (x, y)).2
  rw [integral_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hT),
    integral_indicator hT, setIntegral_const] at hle
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] using hle
theorem cusp_source_peak_degree (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    ∀ᵐ x ∂μ, x ∈ R.cuspSourcePeak i →
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x =
        1 - S.originalAtomMass r - S.originalAtomMass i := by
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hc] at hg
  have hdis : Disjoint {x | S.ρ x = r.val} (R.cuspSourcePeak i) :=
    hg.disjoint_IC.mono_right (inter_subset_left (s := R.cuspSource)
      (t := {x | S.ρ x = i.val}))
  have hm := (S.hfibers r.val r.property).1.union (R.measurableSet_cuspSourcePeak i)
  filter_upwards [degree_eq_integral (W := W),
    Measure.ae_ae_of_ae_prod (R.original_peak_row_event r i hW hd hgap hr hinside)]
    with x hx he hi
  rw [hx, integral_congr_ae (he.mono (fun _ h => h hi)),
    integral_sub (integrable_const 1) ((integrable_const 1).indicator hm),
    integral_indicator hm, setIntegral_const]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [measureReal_union hdis (R.measurableSet_cuspSourcePeak i),
    R.cuspSourcePeak_mass_original i hinside]
  change 1 - (S.originalAtomMass r + S.originalAtomMass i) = _
  ring
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem integral_sourceDirection (P T : Set Ω) (hP : MeasurableSet P)
    (hT : MeasurableSet T) (hPpos : 0 < μ.real P) :
    (∫ x, MissingFlow.OneCenter.sourceDirection μ P T x ∂μ) = 0 := by
  unfold MissingFlow.OneCenter.sourceDirection
  rw [integral_sub ((MissingFlow.OneCenter.integrable_recipientDensity hP).const_mul _)
      ((integrable_const 1).indicator hT), integral_const_mul,
    MissingFlow.OneCenter.integral_recipientDensity hP hPpos, integral_indicator hT,
    setIntegral_const, smul_eq_mul]
  ring
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem degree_sourceDirection (g : Ω → ℝ) (hg : Integrable g μ)
    (P T : Set Ω) (hP : MeasurableSet P) (hT : MeasurableSet T) :
    (∫ x, g x * MissingFlow.OneCenter.sourceDirection μ P T x ∂μ) =
      μ.real T / μ.real P * (∫ x in P, g x ∂μ) - ∫ x in T, g x ∂μ := by
  have he : (fun x => g x * MissingFlow.OneCenter.sourceDirection μ P T x) =
      fun x => μ.real T / μ.real P * P.indicator g x - T.indicator g x := by
    funext x
    by_cases hp : x ∈ P <;> by_cases ht : x ∈ T <;>
      simp [MissingFlow.OneCenter.sourceDirection,
        MissingFlow.AtomicAssignment.recipientDensity, hp, ht, div_eq_mul_inv] <;> ring
  rw [he, integral_sub ((hg.indicator hP).const_mul _) (hg.indicator hT),
    integral_const_mul, integral_indicator hP, integral_indicator hT]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem pairing_sourceDirections (K : Ω → Ω → ℝ)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (P T U : Set Ω) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hPP : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 0)
    (hPT : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ T → K p.1 p.2 = 0)
    (hPU : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ U → K p.1 p.2 = 0) :
    kernelPairing (μ := μ) K (MissingFlow.OneCenter.sourceDirection μ P T)
      (MissingFlow.OneCenter.sourceDirection μ P U) = crossIntegral μ K U T := by
  rw [← pairing_indicator K U T hU hT]
  apply integral_congr_ae
  filter_upwards [hPP, hPT, hsym,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hPU]
    with p hpp hpt hs hup
  change p.2 ∈ P → p.1 ∈ U → K p.2 p.1 = 0 at hup
  by_cases hp : p.1 ∈ P <;> by_cases hq : p.2 ∈ P <;>
    by_cases ht : p.2 ∈ T <;> by_cases hu : p.1 ∈ U <;>
    first
    | simp [hpp hp hq]
    | simp [hpt hp ht]
    | simp [hs.trans (hup hq hu)]
    | simp [MissingFlow.OneCenter.sourceDirection,
        MissingFlow.AtomicAssignment.recipientDensity, hp, hq, ht, hu]
private theorem tangent_bound {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (x y : Ω → ℝ) (hx : Integrable x μ) (hy : Integrable y μ)
    (hxm : (∫ a, x a ∂μ) = 0) (hym : (∫ a, y a ∂μ) = 0)
    (A s Phi : ℝ) (hPhi : 0 ≤ Phi)
    (hyq : kernelEnergy (μ := μ) (shiftedKernel W m) y = 0)
    (hxy : kernelPairing (μ := μ) (shiftedKernel W m) x y = A * Phi)
    (hLy : (∫ a, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) a * y a ∂μ) < 0)
    (hcomp : s * (∫ a, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) a * y a ∂μ) ≤
      A * (∫ a, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) a * x a ∂μ)) :
    kernelEnergy (μ := μ) (shiftedKernel W m) x / 2 ≤ s * Phi := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  obtain ⟨B, _, hB⟩ := operator_range_bounded (adjacencyKernel W) (by norm_num)
    (adjacencyKernel_measurable W) (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ))
  have hgx := integrable_bounded_mul (Lp.memLp g).aestronglyMeasurable hB hx
  have hgy := integrable_bounded_mul (Lp.memLp g).aestronglyMeasurable hB hy
  let t := (∫ a, g a * x a ∂μ) / (∫ a, g a * y a ∂μ)
  have ht : t * (∫ a, g a * y a ∂μ) = ∫ a, g a * x a ∂μ :=
    div_mul_cancel₀ _ (ne_of_lt hLy)
  have htA : t * A ≤ s := by
    have he : (t * A - s) * (∫ a, g a * y a ∂μ) =
        A * (∫ a, g a * x a ∂μ) - s * (∫ a, g a * y a ∂μ) := by
      linear_combination A * ht
    nlinarith
  have hmean : (∫ a, x a - t * y a ∂μ) = 0 := by
    rw [integral_sub hx (hy.const_mul t), integral_const_mul, hxm, hym]
    ring
  have hdegree : (∫ a, g a * (x a - t * y a) ∂μ) = 0 := by
    have he : (fun a => g a * (x a - t * y a)) =
        fun a => g a * x a - t * (g a * y a) := by funext a; ring
    rw [he, integral_sub hgx (hgy.const_mul t), integral_const_mul, ht, sub_self]
  have he := hW.integrable_tangent_nonpositive_of_strict_gap hd hgap _
    (hx.sub (hy.const_mul t)) hmean hdegree
  have hsym := (shiftedMoment_symm W m).mono (fun _ hp => hp.symm)
  change kernelEnergy (μ := μ) (shiftedKernel W m) (fun a => x a - t * y a) ≤ 0 at he
  rw [kernelEnergy_sub_mul _ (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    hsym x y hx hy t, hyq, hxy] at he
  nlinarith [mul_le_mul_of_nonneg_right htA hPhi]
theorem cusp_source_tangent_energy_le (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hsourceEdge : 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) :
    R.cuspRemainderEnergy i / 2 ≤ μ.real R.cuspSource * R.cuspCrossEnergy i := by
  let P := {x | S.ρ x = r.val}
  let I := R.cuspSourcePeak i
  let J := R.cuspSourceRemainder i
  let A := S.originalAtomMass i
  let b := S.originalAtomMass r
  let z := μ.real J
  let s := μ.real R.cuspSource
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let u := MissingFlow.OneCenter.sourceDirection μ P I
  let v := MissingFlow.OneCenter.sourceDirection μ P J
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := R.measurableSet_cuspSourcePeak i
  have hJ : MeasurableSet J := R.measurableSet_cuspSourceRemainder i
  have hA : 0 < A :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  have hb : 0 < b :=
    ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top μ _)
  have hz : 0 < z := R.cuspSourceRemainder_mass_pos i hsourceEdge
  have hmass : μ.real I = A := R.cuspSourcePeak_mass_original i hinside
  have hs : s = A + z := by
    have hm := R.cuspSource_mass_decomposition i
    rw [R.cuspSourcePeak_mass_original i hinside] at hm
    exact hm.symm
  have hg : Integrable (g : Ω → ℝ) μ := (Lp.memLp g).integrable (by norm_num)
  have hu : Integrable u μ := MissingFlow.OneCenter.integrable_sourceDirection hP hI
  have hv : Integrable v μ := MissingFlow.OneCenter.integrable_sourceDirection hP hJ
  have hum : (∫ x, u x ∂μ) = 0 := integral_sourceDirection P I hP hI hb
  have hvm : (∫ x, v x ∂μ) = 0 := integral_sourceDirection P J hP hJ hb
  have hgeom := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hc] at hgeom
  have hPP := singleton_zero_II (S := S) r
  have hPJ : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ J → adjacencyKernel W p.1 p.2 = 0 :=
    hgeom.zero_IC.mono (fun _ hp hx hy => hp hx hy.1)
  have hPI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ I → adjacencyKernel W p.1 p.2 = 0 :=
    hgeom.zero_IC.mono (fun _ hp hx hy => hp hx hy.1)
  have hPall : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P ∪ R.cuspSource →
      adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [hPP, hgeom.zero_IC] with p hp hc hx hy
    exact hy.elim (hp hx) (hc hx)
  have hJP : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∈ P → adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [adjacencyKernel_symm W,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hPJ] with p hs hp hx hy
    exact hs.trans (hp hy hx)
  have hgp : (∫ x in P, g x ∂μ) ≤ b * (1 - b - s) := by
    have he := degree_le_of_missing P (P ∪ R.cuspSource)
      (hP.union R.measurableSet_cuspSource) hPall
    have hbnd := integral_mono_ae hg.integrableOn (integrable_const (1 - μ.real
      (P ∪ R.cuspSource))).integrableOn ((ae_restrict_iff' hP).mpr he)
    rw [setIntegral_const, measureReal_union hgeom.disjoint_IC R.measurableSet_cuspSource,
      smul_eq_mul] at hbnd
    change (∫ x in P, g x ∂μ) ≤ b * (1 - (b + s)) at hbnd
    linarith
  have hgj : (∫ x in J, g x ∂μ) ≤ z * (1 - b) := by
    have he := degree_le_of_missing J P hP hJP
    have hbnd := integral_mono_ae hg.integrableOn (integrable_const (1 - μ.real P)).integrableOn
      ((ae_restrict_iff' hJ).mpr he)
    simpa only [setIntegral_const, smul_eq_mul, P, z, b, originalAtomMass] using hbnd
  have hgi : (∫ x in I, g x ∂μ) = A * (1 - b - A) := by
    rw [integral_congr_ae ((ae_restrict_iff' hI).mpr
      (R.cusp_source_peak_degree r i hW hd hgap hr hinside)), setIntegral_const,
      smul_eq_mul, hmass]
  let dp := (∫ x in P, g x ∂μ) / b
  have hdp : dp ≤ 1 - b - s := (div_le_iff₀ hb).mpr (by nlinarith [hgp])
  have hdu : (∫ x, g x * u x ∂μ) = A * (dp - (1 - b - A)) := by
    rw [degree_sourceDirection _ hg P I hP hI, hmass, hgi]
    change A / b * (∫ x in P, g x ∂μ) - A * (1 - b - A) = _
    dsimp [dp]
    ring
  have hdv : (∫ x, g x * v x ∂μ) = z * dp - ∫ x in J, g x ∂μ := by
    rw [degree_sourceDirection _ hg P J hP hJ]
    change z / b * (∫ x in P, g x ∂μ) - _ = _
    dsimp [dp]
    ring
  have hduNeg : (∫ x, g x * u x ∂μ) < 0 := by
    rw [hdu]
    apply mul_neg_of_pos_of_neg hA
    linarith
  have hcompare : s * (∫ x, g x * u x ∂μ) ≤ A * (∫ x, g x * v x ∂μ) := by
    rw [hdu, hdv]
    have hbnd : 0 ≤ s * (1 - b - A) - A * dp - ∫ x in J, g x ∂μ := by
      nlinarith [mul_le_mul_of_nonneg_left hdp hA.le]
    rw [hs] at hbnd ⊢
    nlinarith only [mul_nonneg hA.le hbnd]
  have hzero (C D : Set Ω)
      (h : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ D → adjacencyKernel W p.1 p.2 = 0) :
      ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ D → shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hW.complementary, h] with p hp hz hx hy
    change (1 - adjacencyKernel W p.1 p.2) * shiftedKernel W m p.1 p.2 = 0 at hp
    simpa only [hz hx hy, sub_zero, one_mul] using hp
  have hMPP := hzero P P hPP
  have hMPI := hzero P I hPI
  have hMPJ := hzero P J hPJ
  have hMII : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → shiftedKernel W m p.1 p.2 = 0 :=
    hzero I I ((singleton_zero_II (S := S) i).mono (fun _ hp hx hy => hp hx.2 hy.2))
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hp => hp.symm)
  have huq : kernelEnergy (μ := μ) (shiftedKernel W m) u = 0 := by
    rw [MissingFlow.OneCenter.energy_sourceDirection _ (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) hsym hP hI hMPP hMPI]
    apply integral_eq_zero_of_ae
    exact (ae_restrict_iff' (hI.prod hI)).mpr (hMII.mono (fun _ hp hx => hp hx.1 hx.2))
  have hvq : kernelEnergy (μ := μ) (shiftedKernel W m) v = R.cuspRemainderEnergy i :=
    MissingFlow.OneCenter.energy_sourceDirection _ (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) hsym hP hJ hMPP hMPJ
  have hvu : kernelPairing (μ := μ) (shiftedKernel W m) v u = A * R.cuspCrossEnergy i := by
    rw [kernelPairing_symm _ hsym v u,
      pairing_sourceDirections _ hsym P I J hI hJ hMPP hMPI hMPJ]
    change crossIntegral μ (shiftedKernel W m) J I =
      A * (crossIntegral μ (shiftedKernel W m) J I / A)
    field_simp
  have he := tangent_bound hW hd hgap v u hv hu hvm hum A s (R.cuspCrossEnergy i)
    (R.cuspCrossEnergy_nonnegative hW i) huq hvu hduNeg hcompare
  rwa [hvq] at he
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspOriginalSourceRows
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open WholeSourceChild KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private theorem row_of_missing_block {ν : Measure Ω} [IsProbabilityMeasure ν]
    (G : Ω → Ω → ℝ) (hG : AEStronglyMeasurable (Function.uncurry G) (ν.prod ν))
    (hbound : ∀ᵐ p ∂ν.prod ν, ‖G p.1 p.2‖ ≤ 1)
    (C P D : Set Ω) (hC : MeasurableSet C) (hP : MeasurableSet P) (hD : MeasurableSet D)
    (he : ∀ᵐ p ∂ν.prod ν, p.1 ∈ C → G p.1 p.2 =
      1 - P.indicator (fun _ => 1) p.2 - D.indicator (fun _ => 1) p.2 * (1 - G p.1 p.2)) :
    rowIntegral ν G C = ν.real C * (1 - ν.real P) -
      crossIntegral ν (fun x y => 1 - G x y) C D := by
  let f := C.indicator (fun _ => (1 : ℝ))
  let g := P.indicator (fun _ => (1 : ℝ))
  let h := D.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f ν := (integrable_const 1).indicator hC
  have hg : Integrable g ν := (integrable_const 1).indicator hP
  have hh : Integrable h ν := (integrable_const 1).indicator hD
  have hb : ∀ᵐ p ∂ν.prod ν, ‖1 - G p.1 p.2‖ ≤ 2 := by
    filter_upwards [hbound] with p hp
    calc
      ‖1 - G p.1 p.2‖ ≤ ‖(1 : ℝ)‖ + ‖G p.1 p.2‖ := norm_sub_le _ _
      _ ≤ 2 := by norm_num at *; linarith
  have heq : (fun p : Ω × Ω => G p.1 p.2 * 1 * f p.1) =ᵐ[ν.prod ν]
      fun p => f p.1 * 1 - f p.1 * g p.2 - (1 - G p.1 p.2) * h p.2 * f p.1 := by
    filter_upwards [he] with p hp
    by_cases hc : p.1 ∈ C
    · have hv := hp hc
      dsimp [f, g, h]
      rw [indicator_of_mem hc]
      linear_combination hv
    · simp only [f, indicator_of_notMem hc, mul_zero, zero_mul, sub_self]
  have hi : Integrable (fun p : Ω × Ω => (1 - G p.1 p.2) * h p.2 * f p.1) (ν.prod ν) :=
    integrable_kernel_bilinear (K := fun x y => 1 - G x y)
      (aestronglyMeasurable_const.sub hG) hb hh hf
  have hs₁ : (∫ p : Ω × Ω, f p.1 * 1 - f p.1 * g p.2 -
      (1 - G p.1 p.2) * h p.2 * f p.1 ∂ν.prod ν) =
      (∫ p : Ω × Ω, f p.1 * 1 - f p.1 * g p.2 ∂ν.prod ν) -
        ∫ p : Ω × Ω, (1 - G p.1 p.2) * h p.2 * f p.1 ∂ν.prod ν :=
    integral_sub ((hf.mul_prod (integrable_const 1)).sub (hf.mul_prod hg)) hi
  have hs₂ : (∫ p : Ω × Ω, f p.1 * 1 - f p.1 * g p.2 ∂ν.prod ν) =
      (∫ p : Ω × Ω, f p.1 * 1 ∂ν.prod ν) - ∫ p : Ω × Ω, f p.1 * g p.2 ∂ν.prod ν :=
    integral_sub (hf.mul_prod (integrable_const 1)) (hf.mul_prod hg)
  have hs₃ : (∫ p : Ω × Ω, f p.1 * 1 ∂ν.prod ν) =
      (∫ x, f x ∂ν) * ∫ _ : Ω, (1 : ℝ) ∂ν := integral_prod_mul f (fun _ : Ω => (1 : ℝ))
  rw [← pairing_one_indicator G hG hbound C hC, kernelPairing,
    integral_congr_ae heq, hs₁, hs₂, hs₃, integral_prod_mul]
  have hint (T : Set Ω) (hT : MeasurableSet T) :
      (∫ x, T.indicator (fun _ => (1 : ℝ)) x ∂ν) = ν.real T := by
    rw [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
  change (∫ x, f x ∂ν) * (∫ _ : Ω, (1 : ℝ) ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν) -
    kernelPairing (μ := ν) (fun x y => 1 - G x y) h f = _
  rw [show (∫ x, f x ∂ν) = ν.real C from hint C hC,
    show (∫ x, g x ∂ν) = ν.real P from hint P hP,
    pairing_indicator _ C D hC hD]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem cusp_original_remainder_row_event (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ R.cuspSourceRemainder i → adjacencyKernel W p.1 p.2 =
      1 - {x | S.ρ x = r.val}.indicator (fun _ => 1) p.2 -
        (R.cuspSourceRemainder i).indicator (fun _ => 1) p.2 *
          (1 - adjacencyKernel W p.1 p.2) := by
  let : Countable S.I := S.hI.to_subtype
  have hf : ∀ᵐ x ∂μ, ∀ k : S.I, S.ρ x = k.val →
      (x ∈ R.cuspSource ↔ S.fiberCompulsoryPredicate k {r}) := by
    apply ae_all_iff.mpr
    intro k
    have h := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp
      (S.ae_compulsorySource_iff_fiberPredicate k {r} hW)
    simpa only [cuspSource, hr, mem_ofPred_eq] using h
  have hs := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hs
  have hs := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hs
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hc] at hg
  filter_upwards [hs, hg.joined_CO, adjacencyKernel_symm W,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
    Measure.quasiMeasurePreserving_fst.ae hf, Measure.quasiMeasurePreserving_snd.ae hf]
    with p hh hjoin hsym hz hfx hfy hx
  have hJnotP : p.2 ∈ R.cuspSourceRemainder i → S.ρ p.2 ≠ r.val :=
    fun hy hp => disjoint_left.mp hg.disjoint_IC hp hy.1
  by_cases hp : S.ρ p.2 = r.val
  · rw [indicator_of_mem (show p.2 ∈ {x | S.ρ x = r.val} from hp),
      indicator_of_notMem (fun hy => hJnotP hy hp),
      hsym.trans (hz hp hx.1)]
    norm_num
  · rw [indicator_of_notMem (show p.2 ∉ {x | S.ρ x = r.val} from hp)]
    by_cases hy : p.2 ∈ R.cuspSourceRemainder i
    · rw [indicator_of_mem hy]
      ring
    · rw [indicator_of_notMem hy]
      have hG : adjacencyKernel W p.1 p.2 = 1 := by
        by_cases hH : p.2 ∈ S.H
        · have hh := hh ⟨Or.inl hx.1.1, Or.inl hH⟩
          have hlabel : S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨
              S.collapsedPartLabel p.1 = none := by
            by_cases he : S.collapsedPartLabel p.1 = S.collapsedPartLabel p.2
            · right
              cases hl : S.collapsedPartLabel p.1 with
              | none => rfl
              | some k =>
                have hkx : S.ρ p.1 = k.val := by
                  have hm : p.1 ∈ S.collapsedPartLabel ⁻¹' {some k} := hl
                  rwa [S.collapsedPartLabel_fiber] at hm
                have hky : S.ρ p.2 = k.val := by
                  have hm : p.2 ∈ S.collapsedPartLabel ⁻¹' {some k} := he.symm.trans hl
                  rwa [S.collapsedPartLabel_fiber] at hm
                have hsrc := (hfy k hky).mpr ((hfx k hkx).mp hx.1)
                exact False.elim (hy ⟨hsrc, fun hi => hx.2 (hkx.trans (hky.symm.trans hi))⟩)
            · exact Or.inl he
          change adjacencyKernel W p.1 p.2 = _ at hh
          simpa only [ite_eq_left hlabel] using hh
        · exact hjoin hx.1 ⟨hH, hp⟩
      rw [hG]
      norm_num
theorem cusp_original_adjacency_row_remainder (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    rowIntegral μ (adjacencyKernel W) (R.cuspSourceRemainder i) =
      μ.real (R.cuspSourceRemainder i) * (1 - S.originalAtomMass r) - R.cuspRemainderMissing i := by
  exact row_of_missing_block (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) _ _ _ (R.measurableSet_cuspSourceRemainder i)
    (S.hfibers r.val r.property).1 (R.measurableSet_cuspSourceRemainder i)
    (R.cusp_original_remainder_row_event r i hW hd hgap hr)
theorem cusp_remainder_missing_lt_peak_mul_mass (R : S.ReverseRecovery) (i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hpos : 0 < μ.real (R.cuspSourceRemainder i)) :
    R.cuspRemainderMissing i < S.originalAtomMass i * μ.real (R.cuspSourceRemainder i) := by
  let J := R.cuspSourceRemainder i
  let A := S.originalAtomMass i
  have hJ : MeasurableSet J := R.measurableSet_cuspSourceRemainder i
  obtain ⟨hΔ, k, hA, _, hk, _, _, ⟨ε, hε, hεgap⟩, _⟩ :=
    S.exists_unique_largest_original_forward_peak hW hd hgap
  have hki : k = i := (hk S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst k
  let η := min ε (A / 2)
  have hη : 0 < η := lt_min hε (by dsimp [A]; positivity)
  have hcap : 0 ≤ A - η := by have := min_le_right ε (A / 2); dsimp [η]; linarith
  have hbound : ∀ k : S.I, k ≠ i → S.originalAtomMass k ≤ A - η := by
    intro k hki
    have h := hεgap k hki
    have he : η ≤ ε := min_le_left _ _
    change S.originalAtomMass k ≤ A - ε at h
    linarith
  have hs := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hs
  have hs := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hs
  have hsJ : ∀ᵐ p ∂(μ.restrict J).prod (μ.restrict J),
      adjacencyKernel W p.1 p.2 =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨
          S.collapsedPartLabel p.1 = none then 1 else 0 := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hJ.prod hJ)).mpr
    exact hs.mono (fun _ hp hx => hp ⟨Or.inl hx.1.1.1, Or.inl hx.2.1.1⟩)
  have hrow : ∀ᵐ x ∂μ.restrict J,
      (∫ y in J, 1 - adjacencyKernel W x y ∂μ) ≤ A - η := by
    filter_upwards [ae_restrict_mem hJ, Measure.ae_ae_of_ae_prod hsJ] with x hx he
    cases hl : S.collapsedPartLabel x with
    | none =>
      have hz : (∫ y in J, 1 - adjacencyKernel W x y ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [he] with y hy
        rw [hy, hl]
        simp
      rw [hz]
      exact hcap
    | some k =>
      have hkx : S.ρ x = k.val := by
        have hm : x ∈ S.collapsedPartLabel ⁻¹' {some k} := hl
        rwa [S.collapsedPartLabel_fiber] at hm
      have hki : k ≠ i := by intro he; subst k; exact hx.2 hkx
      have hint : (∫ y in J, 1 - adjacencyKernel W x y ∂μ) =
          (μ.restrict J).real {y | S.ρ y = k.val} := by
        calc
          _ = ∫ y in J, {y | S.ρ y = k.val}.indicator (fun _ => (1 : ℝ)) y ∂μ := by
            apply integral_congr_ae
            filter_upwards [he] with y hy
            have hf : S.collapsedPartLabel y = some k ↔ S.ρ y = k.val := by
              change y ∈ S.collapsedPartLabel ⁻¹' {some k} ↔ _
              rw [S.collapsedPartLabel_fiber]
              rfl
            rw [hy, hl]
            by_cases hk : S.ρ y = k.val
            · rw [hf.mpr hk, indicator_of_mem (show y ∈ {y | S.ρ y = k.val} from hk)]
              norm_num
            · rw [indicator_of_notMem (show y ∉ {y | S.ρ y = k.val} from hk),
                ite_eq_left (Or.inl (Ne.symm (mt hf.mp hk)))]
              norm_num
          _ = _ := by rw [integral_indicator (S.hfibers k.val k.property).1,
            setIntegral_const, smul_eq_mul, mul_one]
      rw [hint]
      calc
        _ ≤ S.originalAtomMass k := by
          exact ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)
        _ ≤ A - η := hbound k hki
  have hK : Integrable (fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
      simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
        (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
    exact (integrable_const 1).sub hG
  have hKJ : Integrable (fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2)
      ((μ.restrict J).prod (μ.restrict J)) := by
    rw [Measure.prod_restrict]
    exact hK.integrableOn
  have hle := integral_mono_ae hKJ.integral_prod_left (integrable_const (A - η)) hrow
  rw [← integral_prod _ hKJ, Measure.prod_restrict, integral_const, smul_eq_mul,
    measureReal_restrict_apply_univ] at hle
  change R.cuspRemainderMissing i ≤ μ.real J * (A - η) at hle
  change R.cuspRemainderMissing i < A * μ.real J
  nlinarith [mul_pos hpos hη]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
