import Conjectures.Erdos.P1017.Part073

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MarkedMissingEditVariation
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace Erdos1017.MarkedMissingEdit
theorem quadratic_right_variation {B : ℝ → ℝ} {d c a z y q beta : ℝ}
    (ha : 0 < a) (hz : 0 ≤ z)
    (hB : HasDerivWithinAt B beta (Ici d) d)
    (hmax : ∀ alpha ∈ Icc (0 : ℝ) 1,
      c + alpha * y + alpha ^ 2 * q - B (d + alpha * a + alpha ^ 2 * z) ≤ c - B d) :
    y - beta * a ≤ 0 := by
  let D := fun alpha : ℝ => d + alpha * a + alpha ^ 2 * z
  let Y := fun alpha : ℝ => c + alpha * y + alpha ^ 2 * q
  let H := fun alpha : ℝ => Y alpha - B (D alpha)
  have hD0 : D 0 = d := by simp [D]
  have hD : HasDerivAt D a 0 := by
    convert ((hasDerivAt_const (0 : ℝ) d).add ((hasDerivAt_id 0).mul_const a)).add
      (((hasDerivAt_id 0).pow 2).mul_const z) using 1
    · rfl
    · simp
  have hY : HasDerivAt Y y 0 := by
    convert ((hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id 0).mul_const y)).add
      (((hasDerivAt_id 0).pow 2).mul_const q) using 1
    · rfl
    · simp
  have hstrict {alpha : ℝ} (halpha : 0 < alpha) : d < D alpha := by
    have hfirst := mul_pos halpha ha
    have hsecond := mul_nonneg (sq_nonneg alpha) hz
    dsimp [D]
    linarith only [hfirst, hsecond]
  have hmaps : MapsTo D (Ici 0) (Ici d) := by
    intro alpha halpha
    rcases (Set.mem_Ici.mp halpha).eq_or_lt with rfl | hpos
    · exact hD0.ge
    · exact (hstrict hpos).le
  have hcomp := hB.comp_of_eq 0 hD.hasDerivWithinAt hmaps hD0.symm
  have hH : HasDerivWithinAt H (y - beta * a) (Ici 0) 0 := hY.hasDerivWithinAt.sub hcomp
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hH.Ioi_of_Ici
  apply le_of_tendsto ht
  have hsmall0 : ∀ᶠ alpha : ℝ in 𝓝 0, alpha < 1 := Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)
  have hsmall : ∀ᶠ alpha : ℝ in 𝓝[>] 0, alpha < 1 := hsmall0.filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with alpha hsmall hpositive
  rw [slope_def_field]
  have hbound : H alpha ≤ H 0 := by
    simpa only [H, Y, D, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
      hmax alpha ⟨hpositive.le, hsmall.le⟩
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbound) (by simpa using hpositive.le)
end Erdos1017.MarkedMissingEdit
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem cusp_three_missing_edit_sign (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1))
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood i → p.2 ∈ S.rootNeighborhood i →
      PhysicalRepresentative.charge W m p.1 p.2 ≤ 0) :
    let J := S.cuspThreeMissingRegion i
    let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
    let v := ∫ p in J ×ˢ S.rootNeighborhood i, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    let FJ := ∫ p in J ×ˢ J, shiftedKernel W m p.1 p.2 ∂μ.prod μ
    (5 / 6) * v - FJ + (-2 * m - 5 / 3) * z ≤ 0 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let J := S.cuspThreeMissingRegion i
  let N := S.rootNeighborhood i
  let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
  let v := ∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let FJ := ∫ p in J ×ˢ J, shiftedKernel W m p.1 p.2 ∂μ.prod μ
  let YJJ := ∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂μ.prod μ
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hstructure := hW.strict_gap_structure hd hgap
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hJ : MeasurableSet J := S.measurableSet_cuspThreeMissingRegion i
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood i
  have hdis : Disjoint J N := disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hAsym := PhysicalRepresentative.adjacency_symm W m
  have hYsym := PhysicalRepresentative.charge_symm W m
  have hmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∉ J ∪ N → A p.1 p.2 = false := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (S.ae_root_adjacency i hW hd hgap)] with p hp hx hy
    have hi : S.ρ p.2 = i.val := by
      by_contra hi
      exact hy (Or.inl ⟨hi, fun hn => hy (Or.inr hn)⟩)
    apply Bool.eq_false_iff.mpr
    intro ha
    have ha' : A p.2 p.1 = true := (hAsym _ _).trans ha
    exact hx.2 ((hp hi).mp ha')
  have hfull := PhysicalRepresentative.full_feasible W hW.full m hstructure.strict_support hW.deterministic
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hC : Integrable (fun p : Ω × Ω => chargeKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (chargeKernel_measurable W)
      (chargeKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hArep := PhysicalRepresentative.adjacency_moment_ae_eq W m hstructure.strict_support
  have hYrep := PhysicalRepresentative.charge_ae_eq W m hstructure.strict_support
  let G : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
  have hGphys : Integrable G (μ.prod μ) := hG.congr hArep
  have hJN := ((integrable_const 1).sub hGphys).indicator (hJ.prod hN)
  have hJJ := hGphys.indicator (hJ.prod hJ)
  have hcross : (∫ p in J ×ˢ N, 1 - G p ∂μ.prod μ) = v := by
    apply integral_congr_ae
    exact (ae_restrict_of_ae hArep).mono (fun _ hp => congrArg (fun x : ℝ => 1 - x) hp.symm)
  have hsquare : (∫ p in J ×ˢ J, G p ∂μ.prod μ) = 2 * z := by
    have he : (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) =
        ∫ p in J ×ˢ J, G p ∂μ.prod μ := integral_congr_ae (ae_restrict_of_ae hArep)
    dsimp [z]
    linarith only [he]
  have hlinear : (∫ p : Ω × Ω, MarkedMissingEdit.densityLinear A J N p.1 p.2 ∂μ.prod μ) = v - 2 * z := by
    have he := integral_sub hJN hJJ
    rw [integral_indicator (hJ.prod hN), integral_indicator (hJ.prod hJ)] at he
    simp only [Pi.sub_apply] at he
    rw [hcross, hsquare] at he
    exact he
  have hquadratic : (∫ p : Ω × Ω, MarkedMissingEdit.densityQuadratic A J p.1 p.2 ∂μ.prod μ) = z := by
    have he : (∫ p : Ω × Ω, MarkedMissingEdit.densityQuadratic A J p.1 p.2 ∂μ.prod μ) =
        (∫ p in J ×ˢ J, G p ∂μ.prod μ) / 2 := by
      rw [← integral_indicator (hJ.prod hJ), ← integral_div]
      rfl
    rw [he, hsquare]
    ring
  have hobjective : (∫ p : Ω × Ω, MarkedMissingEdit.objectiveLinear Y J p.1 p.2 ∂μ.prod μ) = -YJJ := by
    change (∫ p, -(J ×ˢ J).indicator (Function.uncurry Y) p ∂μ.prod μ) = _
    rw [integral_neg, integral_indicator (hJ.prod hJ)]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae hYrep)
  have hFJ : FJ = YJJ - m * (2 * z) := by
    have he : (fun p : Ω × Ω => shiftedKernel W m p.1 p.2) =
        fun p => chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2 := by
      funext p
      exact shiftedMoment_eq W m p
    dsimp [FJ, YJJ, z]
    rw [he, integral_sub hC.integrableOn (hG.integrableOn.const_mul m), integral_const_mul]
    ring
  obtain ⟨hz, _, hL, _, _, _⟩ := S.cusp_three_missing_return i hdk hW hgap hglobal hell hpeak hnonuniv
  change 0 ≤ z at hz
  change 0 < v - 2 * z at hL
  have hright : HasDerivWithinAt benchmark (-(5 / 6 : ℝ)) (Ici d) d := by
    have he := (Benchmark.split_cusp_right_hasDerivAt 3 (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Benchmark.benchmark_split_cusp_right_eventually 3 (by norm_num)) (Set.mem_Ici.mpr le_rfl)
    norm_num at he
    simpa only [hdk] using he
  have hdold := (PhysicalRepresentative.density_eq W m hstructure.strict_support).trans hW.density_eq
  have hcold := (PhysicalRepresentative.objective_eq W m hstructure.strict_support).trans hW.objective_eq
  have hsign : -YJJ - (-(5 / 6 : ℝ)) * (v - 2 * z) ≤ 0 := by
    apply MarkedMissingEdit.quadratic_right_variation (q := YJJ / 2) hL hz hright
    intro alpha halpha
    let alpha' : unitInterval := ⟨alpha, halpha⟩
    have hden := MarkedMissingEdit.density_marked (μ := μ) alpha' A J N hA hJ hN hdis hAsym
    have hcost := MarkedMissingEdit.objective_marked (μ := μ) alpha' Y J hY hJ 3 (by norm_num)
      (PhysicalRepresentative.charge_bound W m)
    rw [hdold, hlinear, hquadratic] at hden
    rw [hcold, hobjective] at hcost
    have hcost' : FiniteCappedSamplingCost.physicalObjective (universalMeasure μ alpha')
        (MarkedMissingEdit.charge Y J) = c + alpha * -YJJ + alpha ^ 2 * (YJJ / 2) := by
      linarith only [hcost]
    have hcomp := MarkedMissingEdit.objective_le_densityLimit_ac A Y J N hA hY hJ hN hdis hAsym hYsym
      3 (by norm_num) (PhysicalRepresentative.charge_bound W m)
      (PhysicalRepresentative.charge_zero_of_nonedge W m) hmiss hbody hfull μ Measure.AbsolutelyContinuous.rfl alpha'
    have hdenmem := FiniteCappedSamplingCost.physicalDensity_mem_Icc
      (μ := universalMeasure μ alpha') (MarkedMissingEdit.adjacency A J N)
      (MarkedMissingEdit.adjacency_symm A J N hAsym) (MarkedMissingEdit.measurable_adjacency A J N hA hJ hN)
    obtain ⟨V, hV, hdV, hcV⟩ := exists_fullFeasible_at_density (μ := μ) _ hdenmem
    have hbound := hglobal μ V hV
    rw [hcV, hdV, hW.objective_eq, hW.density_eq] at hbound
    rw [hcost'] at hcomp
    rw [hden] at hcomp hbound
    change c + alpha * -YJJ + alpha ^ 2 * (YJJ / 2) -
      benchmark (d + alpha * (v - 2 * z) + alpha ^ 2 * z) ≤ c - benchmark d
    linarith only [hcomp, hbound]
  change (5 / 6) * v - FJ + (-2 * m - 5 / 3) * z ≤ 0
  nlinarith only [hsign, hFJ]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeDispersedComparison
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem cusp_three_dispersed_edit_excess (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    let J := S.cuspThreeMissingRegion i
    let N := S.rootNeighborhood i
    let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
    let v := ∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    let YJJ := ∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂μ.prod μ
    let L := ∫ p : Ω × Ω, IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
      Nᶜ p.1 p.2 ∂μ.prod μ
    c - YJJ / 2 - L / 2 - benchmark (d + v - z) ≤ c - benchmark d := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let J := S.cuspThreeMissingRegion i
  let N := S.rootNeighborhood i
  let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
  let v := ∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let YJJ := ∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂μ.prod μ
  let L := ∫ p : Ω × Ω, IndependentAtomCopy.positiveBody Y Nᶜ p.1 p.2 ∂μ.prod μ
  have hstructure := hW.strict_gap_structure hd hgap
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hJ : MeasurableSet J := S.measurableSet_cuspThreeMissingRegion i
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood i
  have hdis : Disjoint J N := disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hAsym := PhysicalRepresentative.adjacency_symm W m
  have hYsym := PhysicalRepresentative.charge_symm W m
  have hmiss : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → p.2 ∉ J ∪ N → A p.1 p.2 = false := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (S.ae_root_adjacency i hW hd hgap)] with p hp hx hy
    have hi : S.ρ p.2 = i.val := by
      by_contra hi
      exact hy (Or.inl ⟨hi, fun hn => hy (Or.inr hn)⟩)
    apply Bool.eq_false_iff.mpr
    intro ha
    have ha' : A p.2 p.1 = true := (hAsym _ _).trans ha
    exact hx.2 ((hp hi).mp ha')
  have hfull := PhysicalRepresentative.full_feasible W hW.full m hstructure.strict_support
    hW.deterministic
  have hArep := PhysicalRepresentative.adjacency_moment_ae_eq W m hstructure.strict_support
  have hYrep := PhysicalRepresentative.charge_ae_eq W m hstructure.strict_support
  have hvalues := DispersedMissingEdit.objective_le_densityLimit_values A Y J N hA hY hJ hN hdis
    hAsym hYsym 3 (by norm_num) (PhysicalRepresentative.charge_bound W m)
    (PhysicalRepresentative.charge_zero_of_nonedge W m) hmiss hfull μ
    Measure.AbsolutelyContinuous.rfl
  have hdold := (PhysicalRepresentative.density_eq W m hstructure.strict_support).trans
    hW.density_eq
  have hcold := (PhysicalRepresentative.objective_eq W m hstructure.strict_support).trans
    hW.objective_eq
  have hcross : (∫ p, (J ×ˢ N).indicator (fun p => 1 - if A p.1 p.2 = true then 1 else 0) p
      ∂μ.prod μ) = v := by
    rw [integral_indicator (hJ.prod hN)]
    apply integral_congr_ae
    exact (ae_restrict_of_ae hArep).mono (fun _ hp => congrArg (fun x : ℝ => 1 - x) hp.symm)
  have hsquare : (∫ p, (J ×ˢ J).indicator (fun p => if A p.1 p.2 = true then 1 else 0) p
      ∂μ.prod μ) / 2 = z := by
    rw [integral_indicator (hJ.prod hJ)]
    congr 1
    exact integral_congr_ae ((ae_restrict_of_ae hArep).mono (fun _ hp => hp.symm))
  have hcharge : (∫ p, (J ×ˢ J).indicator (Function.uncurry Y) p ∂μ.prod μ) = YJJ := by
    rw [integral_indicator (hJ.prod hJ)]
    exact integral_congr_ae (ae_restrict_of_ae hYrep)
  have hbody : (∫ p, (N ×ˢ N).indicator (fun p => max (Y p.1 p.2) 0) p ∂μ.prod μ) = L := by
    congr 1
    funext p
    by_cases hx : p.1 ∈ N <;> by_cases hy : p.2 ∈ N <;>
      simp [IndependentAtomCopy.positiveBody, Set.indicator, hx, hy]
  rw [hcold, hcross, hsquare, hcharge, hbody, hdold] at hvalues
  have hdenmem := FiniteCappedSamplingCost.physicalDensity_mem_Icc (μ := μ)
    (DispersedMissingEdit.adjacency A J N) (DispersedMissingEdit.adjacency_symm A J N hAsym)
    (DispersedMissingEdit.measurable_adjacency A J N hA hJ hN)
  rw [DispersedMissingEdit.density_eq A J N hA hJ hN hdis hAsym, hdold, hcross, hsquare]
    at hdenmem
  obtain ⟨V, hV, hdV, hcV⟩ := exists_fullFeasible_at_density (μ := μ) _ hdenmem
  have hbound := hglobal μ V hV
  rw [hcV, hdV, hW.objective_eq, hW.density_eq] at hbound
  change c - YJJ / 2 - L / 2 - benchmark (d + v - z) ≤ c - benchmark d
  linarith only [hvalues, hbound]
theorem benchmark_cusp_three : benchmark (4 / 9) = 2 / 27 := by
  have hband : (4 / 9 : ℝ) ∈ Ioo (1 / 2 - Benchmark.epsilonStar) (1 / 2) := by
    have h := Benchmark.split_cusp_mem_band 3 (by norm_num)
    norm_num at h ⊢
    exact h
  have hsqrt : Real.sqrt (1 - 2 * (4 / 9 : ℝ)) = 1 / ((3 : ℕ) : ℝ) := by
    rw [show 1 - 2 * (4 / 9 : ℝ) = (1 / ((3 : ℕ) : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  rw [(Benchmark.benchmark_split_eventually hband).eq_of_nhds, hsqrt,
    Benchmark.splitValue_reciprocal 3 (by norm_num)]
  norm_num
theorem cusp_three_dispersed_edit_value (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    let J := S.cuspThreeMissingRegion i
    let N := S.rootNeighborhood i
    let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
    let v := ∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    let YJJ := ∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂μ.prod μ
    let L := ∫ p : Ω × Ω, IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
      Nᶜ p.1 p.2 ∂μ.prod μ
    2 / 27 - YJJ / 2 - L / 2 ≤ benchmark (4 / 9 + v - z) := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hexcess := S.cusp_three_dispersed_edit_excess i hW hd hgap hglobal
  dsimp only at hexcess ⊢
  rw [hdk, benchmark_cusp_three] at hexcess
  linarith only [hexcess]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- KernelMixedSourceTax
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integral_rank_two_sq (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ x, ‖f x‖ ≤ 1) (hgB : ∀ x, ‖g x‖ ≤ 1) (horth : ∀ x, f x * g x = 0) :
    (∫ p : Ω × Ω, (f p.1 * g p.2 + g p.1 * f p.2) ^ 2 ∂μ.prod μ) =
      2 * ((∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ)) := by
  have hsq : ∀ (u w : Ω → ℝ), Measurable u → Measurable w → (∀ x, ‖u x‖ ≤ 1) →
      (∀ x, ‖w x‖ ≤ 1) →
      Integrable (fun p : Ω × Ω => (u p.1) ^ 2 * (w p.2) ^ 2) (μ.prod μ) :=
    fun u w hu hw huB hwB => Integrable.of_bound
      (((hu.comp measurable_fst).pow_const 2).mul
        ((hw.comp measurable_snd).pow_const 2)).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [norm_mul, norm_pow, norm_pow]
        simpa only [one_mul] using mul_le_mul (pow_le_one₀ (norm_nonneg _) (huB p.1))
          (pow_le_one₀ (norm_nonneg _) (hwB p.2)) (pow_nonneg (norm_nonneg _) 2) zero_le_one))
  calc
    _ = ∫ p : Ω × Ω, (f p.1) ^ 2 * (g p.2) ^ 2 + (g p.1) ^ 2 * (f p.2) ^ 2 ∂μ.prod μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by
        dsimp only
        linear_combination (2 * (f p.2 * g p.2)) * horth p.1)
    _ = (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) +
        (∫ x, (g x) ^ 2 ∂μ) * (∫ x, (f x) ^ 2 ∂μ) := by
      rw [integral_add (hsq f g hf hg hfB hgB) (hsq g f hg hf hgB hfB)]
      congr 1
      · exact integral_prod_mul (fun x => (f x) ^ 2) (fun x => (g x) ^ 2)
      · exact integral_prod_mul (fun x => (g x) ^ 2) (fun x => (f x) ^ 2)
    _ = _ := by ring
theorem rank_two_pairing_sq_le (T : Ω → Ω → ℝ) (f g : Ω → ℝ)
    (hT : Measurable (Function.uncurry T)) (hf : Measurable f) (hg : Measurable g)
    (hTB : ∀ x y, ‖T x y‖ ≤ 1) (hfB : ∀ x, ‖f x‖ ≤ 1) (hgB : ∀ x, ‖g x‖ ≤ 1)
    (horth : ∀ x, f x * g x = 0) :
    (∫ p : Ω × Ω, T p.1 p.2 * (f p.1 * g p.2 + g p.1 * f p.2) ∂μ.prod μ) ^ 2 ≤
      2 * (∫ p : Ω × Ω, (T p.1 p.2) ^ 2 ∂μ.prod μ) *
        ((∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ)) := by
  have hTl : MemLp (fun p : Ω × Ω => T p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hT.aestronglyMeasurable 1 (Eventually.of_forall (fun p => hTB p.1 p.2))
  have hRl : MemLp (fun p : Ω × Ω => f p.1 * g p.2 + g p.1 * f p.2) 2 (μ.prod μ) :=
    MemLp.of_bound (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).add
      ((hg.comp measurable_fst).mul (hf.comp measurable_snd))).aestronglyMeasurable 2
      (Eventually.of_forall (fun p => by
        calc
          _ ≤ ‖f p.1 * g p.2‖ + ‖g p.1 * f p.2‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by
            rw [norm_mul, norm_mul]
            apply add_le_add
            · simpa only [one_mul] using
                mul_le_mul (hfB p.1) (hgB p.2) (norm_nonneg _) zero_le_one
            · simpa only [one_mul] using
                mul_le_mul (hgB p.1) (hfB p.2) (norm_nonneg _) zero_le_one
          _ = 2 := by norm_num))
  have hcauchy := integral_mul_sq_le (fun p : Ω × Ω => T p.1 p.2)
    (fun p => f p.1 * g p.2 + g p.1 * f p.2) hTl hRl
  rw [integral_rank_two_sq f g hf hg hfB hgB horth] at hcauchy
  exact hcauchy.trans_eq (by ring)
theorem mixed_source_tax_sq_le (T b c : Ω → Ω → ℝ)
    (hT : Measurable (Function.uncurry T)) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hTB : ∀ x y, ‖T x y‖ ≤ 1) (hbB : ∀ z x, ‖b z x‖ ≤ 1) (hcB : ∀ z x, ‖c z x‖ ≤ 1)
    (horth : ∀ z x, b z x * c z x = 0) :
    (∫ z, ∫ p : Ω × Ω, T p.1 p.2 * (b z p.1 * c z p.2 + c z p.1 * b z p.2)
        ∂μ.prod μ ∂μ) ^ 2 ≤
      2 * (∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ) *
        (∫ p : Ω × Ω, (c p.1 p.2) ^ 2 ∂μ.prod μ) *
          (∫ p : Ω × Ω, (T p.1 p.2) ^ 2 ∂μ.prod μ) := by
  set X := ∫ p : Ω × Ω, (T p.1 p.2) ^ 2 ∂μ.prod μ
  let B : Ω → ℝ := fun z => ∫ x, (b z x) ^ 2 ∂μ
  let C : Ω → ℝ := fun z => ∫ x, (c z x) ^ 2 ∂μ
  let I : Ω → ℝ := fun z =>
    ∫ p : Ω × Ω, T p.1 p.2 * (b z p.1 * c z p.2 + c z p.1 * b z p.2) ∂μ.prod μ
  let S := ∫ z, Real.sqrt (B z) * Real.sqrt (C z) ∂μ
  have hX0 : 0 ≤ 2 * X := mul_nonneg zero_le_two (integral_nonneg (fun _ => sq_nonneg _))
  have hB0 : ∀ z, 0 ≤ B z := fun z => integral_nonneg (fun _ => sq_nonneg _)
  have hC0 : ∀ z, 0 ≤ C z := fun z => integral_nonneg (fun _ => sq_nonneg _)
  have hB1 : ∀ z, B z ≤ 1 := fun z => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := fun x => (b z x) ^ 2) (Eventually.of_forall (fun x => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hbB z x)))
    rw [probReal_univ, mul_one] at h
    exact (Real.le_norm_self _).trans h
  have hC1 : ∀ z, C z ≤ 1 := fun z => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := fun x => (c z x) ^ 2) (Eventually.of_forall (fun x => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hcB z x)))
    rw [probReal_univ, mul_one] at h
    exact (Real.le_norm_self _).trans h
  have hbz : ∀ z, Measurable (b z) := fun z => hb.comp (measurable_prodMk_left (x := z))
  have hcz : ∀ z, Measurable (c z) := fun z => hc.comp (measurable_prodMk_left (x := z))
  have hBm : Measurable B :=
    (StronglyMeasurable.integral_prod_right' (ν := μ)
      (hb.pow_const 2).stronglyMeasurable).measurable
  have hCm : Measurable C :=
    (StronglyMeasurable.integral_prod_right' (ν := μ)
      (hc.pow_const 2).stronglyMeasurable).measurable
  have hsB : MemLp (fun z => Real.sqrt (B z)) 2 μ :=
    MemLp.of_bound (Real.continuous_sqrt.measurable.comp hBm).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt (hB1 z)).trans_eq Real.sqrt_one))
  have hsC : MemLp (fun z => Real.sqrt (C z)) 2 μ :=
    MemLp.of_bound (Real.continuous_sqrt.measurable.comp hCm).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt (hC1 z)).trans_eq Real.sqrt_one))
  have hrow : ∀ z, (I z) ^ 2 ≤ 2 * X * (B z * C z) := fun z =>
    rank_two_pairing_sq_le (μ := μ) T (b z) (c z) hT (hbz z) (hcz z) hTB (hbB z) (hcB z)
      (horth z)
  have habs : ∀ z, |I z| ≤ Real.sqrt (2 * X) * (Real.sqrt (B z) * Real.sqrt (C z)) :=
    fun z => by
      rw [← Real.sqrt_mul (hB0 z), ← Real.sqrt_mul hX0, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hrow z)
  have hup : Integrable
      (fun z => Real.sqrt (2 * X) * (Real.sqrt (B z) * Real.sqrt (C z))) μ :=
    (hsB.integrable_mul hsC).const_mul _
  have hmono : (∫ z, |I z| ∂μ) ≤ Real.sqrt (2 * X) * S := by
    have h := integral_mono_of_nonneg (μ := μ) (f := fun z => |I z|)
      (g := fun z => Real.sqrt (2 * X) * (Real.sqrt (B z) * Real.sqrt (C z)))
      (Eventually.of_forall (fun z => abs_nonneg (I z))) hup (Eventually.of_forall habs)
    rwa [integral_const_mul] at h
  have htax : |∫ z, I z ∂μ| ≤ Real.sqrt (2 * X) * S :=
    (MeasureTheory.abs_integral_le_integral_abs (μ := μ) (f := I)).trans hmono
  have hsq : (∫ z, I z ∂μ) ^ 2 ≤ 2 * X * S ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) htax 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hX0] at h
  have hbl : Integrable (fun p : Ω × Ω => (b p.1 p.2) ^ 2) (μ.prod μ) :=
    (MemLp.of_bound hb.aestronglyMeasurable 1 (Eventually.of_forall (fun p => hbB p.1 p.2)) :
      MemLp (fun p : Ω × Ω => b p.1 p.2) 2 (μ.prod μ)).integrable_sq
  have hcl : Integrable (fun p : Ω × Ω => (c p.1 p.2) ^ 2) (μ.prod μ) :=
    (MemLp.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall (fun p => hcB p.1 p.2)) :
      MemLp (fun p : Ω × Ω => c p.1 p.2) 2 (μ.prod μ)).integrable_sq
  have hv : (∫ z, (Real.sqrt (B z)) ^ 2 ∂μ) = ∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ := by
    rw [integral_prod _ hbl]
    exact integral_congr_ae (Eventually.of_forall (fun z => Real.sq_sqrt (hB0 z)))
  have hV : (∫ z, (Real.sqrt (C z)) ^ 2 ∂μ) = ∫ p : Ω × Ω, (c p.1 p.2) ^ 2 ∂μ.prod μ := by
    rw [integral_prod _ hcl]
    exact integral_congr_ae (Eventually.of_forall (fun z => Real.sq_sqrt (hC0 z)))
  have hcs := integral_mul_sq_le (fun z => Real.sqrt (B z)) (fun z => Real.sqrt (C z)) hsB hsC
  rw [hv, hV] at hcs
  calc
    (∫ z, I z ∂μ) ^ 2 ≤ 2 * X * S ^ 2 := hsq
    _ ≤ 2 * X * ((∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ) *
        ∫ p : Ω × Ω, (c p.1 p.2) ^ 2 ∂μ.prod μ) := mul_le_mul_of_nonneg_left hcs hX0
    _ = _ := by ring
theorem mixed_source_tax_le_sqrt (T b c : Ω → Ω → ℝ)
    (hT : Measurable (Function.uncurry T)) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hTB : ∀ x y, ‖T x y‖ ≤ 1) (hbB : ∀ z x, ‖b z x‖ ≤ 1) (hcB : ∀ z x, ‖c z x‖ ≤ 1)
    (horth : ∀ z x, b z x * c z x = 0) :
    (∫ z, ∫ p : Ω × Ω, T p.1 p.2 * (b z p.1 * c z p.2 + c z p.1 * b z p.2)
        ∂μ.prod μ ∂μ) ≤
      Real.sqrt (2 * (∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ) *
        (∫ p : Ω × Ω, (c p.1 p.2) ^ 2 ∂μ.prod μ) *
          (∫ p : Ω × Ω, (T p.1 p.2) ^ 2 ∂μ.prod μ)) :=
  (le_abs_self _).trans (Real.abs_le_sqrt
    (mixed_source_tax_sq_le T b c hT hb hc hTB hbB hcB horth))
end Erdos1017.KernelOperator
end
end
-- CuspThreeDispersionScalar
section
noncomputable section
open scoped BigOperators unitInterval
namespace Erdos1017.CuspThreeDispersionScalar
private def radicand (B : ℝ) : ℝ := 2 * (1 / 9 - B ^ 2 - B / 567)
private def signPolynomial (B : ℝ) : ℝ :=
  (439 / 315) * (11 / 39) * (B - 11 / 39) -
    2 * (1 - B) * (B - 11 / 39 - 1 / 27)
private def squarePolynomial (B : ℝ) : ℝ :=
  signPolynomial B ^ 2 - (439 / 315) ^ 2 * (B - 11 / 39) ^ 2 * radicand B
private theorem bernstein_sum_pos (n : ℕ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ i, 1 ≤ c i) (x : I) :
    0 < ∑ i, c i * bernstein n i x := by
  have hsum : 1 ≤ ∑ i, c i * bernstein n i x := by
    rw [← bernstein.probability n x]
    apply Finset.sum_le_sum
    intro i _
    exact (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (hc i) bernstein_nonneg)
  linarith only [hsum]
private theorem sign_chart (x : I) :
    0 < signPolynomial (112 / 351 + (5 / 351) * x) := by
  let coeff : Fin 3 → ℝ := ![125554, 66049, 10044]
  have hpos := bernstein_sum_pos 2 coeff
    (by intro i; fin_cases i <;> norm_num [coeff]) x
  have hid : (8624070 : ℝ) * signPolynomial (112 / 351 + (5 / 351) * x) =
      ∑ i : Fin 3, coeff i * bernstein 2 i x := by
    norm_num [signPolynomial, coeff, Fin.sum_univ_succ, bernstein_apply, Nat.choose]
    ring
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp hpos
set_option maxHeartbeats 1200000 in
private theorem square_chart (j : Fin 4) (x : I) :
    0 < squarePolynomial (112 / 351 + (5 / 1404) * ((j : ℕ) + (x : ℝ))) := by
  let coeff : Fin 4 → Fin 5 → ℝ :=
    ![![669711136372096, 571280072081056, 482709053535516, 403947735554601, 334950907076811],
      ![334950907076811, 265954078599021, 206721739624356, 157208679091316, 117374820057776],
      ![117374820057776, 77540961024236, 47386303490196, 26870770513531, 15959419271491],
      ![15959419271491, 5048068029451, 3740898522036, 12002967926496, 29804467539456]]
  have hpos := bernstein_sum_pos 4 (coeff j)
    (by intro i; fin_cases j <;> fin_cases i <;> norm_num [coeff]) x
  have hid : (4048357321718236800 : ℝ) *
      squarePolynomial (112 / 351 + (5 / 1404) * ((j : ℕ) + (x : ℝ))) =
      ∑ i : Fin 5, coeff j i * bernstein 4 i x := by
    fin_cases j <;> norm_num [squarePolynomial, signPolynomial, radicand, coeff,
      Fin.sum_univ_succ, bernstein_apply, Nat.choose] <;> ring
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp hpos
private theorem square_pos_on_quarter (j : Fin 4) {B : ℝ}
    (hlo : 112 / 351 + (5 / 1404) * (j : ℕ) ≤ B)
    (hhi : B ≤ 112 / 351 + (5 / 1404) * ((j : ℕ) + 1)) :
    0 < squarePolynomial B := by
  let x : I := ⟨(B - 112 / 351) / (5 / 1404) - (j : ℕ), by
    constructor <;> norm_num <;> linarith only [hlo, hhi]⟩
  have hx : 112 / 351 + (5 / 1404) * ((j : ℕ) + (x : ℝ)) = B := by
    dsimp [x]
    ring
  simpa only [hx] using square_chart j x
private theorem sign_and_square_pos {B : ℝ}
    (hB : B ∈ Set.Icc (112 / 351 : ℝ) (1 / 3)) :
    0 < signPolynomial B ∧ 0 < squarePolynomial B := by
  let x : I := ⟨(B - 112 / 351) / (5 / 351), by
    constructor <;> norm_num <;> linarith only [hB.1, hB.2]⟩
  have hx : 112 / 351 + (5 / 351) * (x : ℝ) = B := by dsimp [x]; ring
  refine ⟨by simpa only [hx] using sign_chart x, ?_⟩
  by_cases h₀ : B ≤ 151 / 468
  · exact square_pos_on_quarter 0 (by norm_num; exact hB.1) (by norm_num; exact h₀)
  by_cases h₁ : B ≤ 229 / 702
  · exact square_pos_on_quarter 1 (by norm_num; linarith only [h₀]) (by norm_num; exact h₁)
  by_cases h₂ : B ≤ 463 / 1404
  · exact square_pos_on_quarter 2 (by norm_num; linarith only [h₁]) (by norm_num; exact h₂)
  exact square_pos_on_quarter 3 (by norm_num; linarith only [h₂]) (by norm_num; exact hB.2)
theorem limiting_ratio_lt {B : ℝ}
    (hB : B ∈ Set.Icc (112 / 351 : ℝ) (1 / 3))
    (hrad : 0 ≤ 2 * (1 / 9 - B ^ 2 - B / 567)) :
    2 * (1 - B) * (B - 11 / 39 - 1 / 27) /
        ((B - 11 / 39) * (11 / 39 - Real.sqrt (2 * (1 / 9 - B ^ 2 - B / 567)))) <
      439 / 315 := by
  obtain ⟨hsgn, hsq⟩ := sign_and_square_pos hB
  let s := Real.sqrt (2 * (1 / 9 - B ^ 2 - B / 567))
  have hs : s ^ 2 = 2 * (1 / 9 - B ^ 2 - B / 567) := Real.sq_sqrt hrad
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hD : 0 < B - 11 / 39 := by linarith only [hB.1]
  have hsL : s < 11 / 39 := by nlinarith only [hs, hs0, hB.1]
  have hden : 0 < (B - 11 / 39) * (11 / 39 - s) := mul_pos hD (sub_pos.mpr hsL)
  have hroot : (439 / 315) * (B - 11 / 39) * s < signPolynomial B := by
    apply (sq_lt_sq₀ (by positivity) hsgn.le).mp
    rw [mul_pow, mul_pow, hs]
    exact sub_pos.mp hsq
  apply (div_lt_iff₀ hden).mpr
  dsimp [signPolynomial] at hroot
  linarith only [hroot]
set_option maxHeartbeats 800000 in
theorem dispersed_contradiction {A t H gamma L X v V : ℝ}
    (hA : 11 / 39 ≤ A) (ht : 1 / 27 < t) (hmass : A + t ≤ 1 / 3)
    (hH : 0 ≤ H) (hHcap : H ≤ 1 / 9 - (A + t) ^ 2 - (A + t) / 567)
    (hgamma : 1 / 27 ≤ gamma) (hgt : gamma < t) (htg : t ≤ 2 * gamma)
    (hv : 0 < v) (hX : 0 < X) (hVcap : V ≤ t * (1 - A - t))
    (hL : (439 / 315) * v ≤ L)
    (hcopy : (A - Real.sqrt (2 * H)) * X + gamma * L ≤ t * L)
    (hmixed : ((A - Real.sqrt (2 * H)) * X + gamma * L) ^ 2 ≤ 2 * v * V * X) :
    False := by
  let B := A + t
  let D := B - 11 / 39
  let d := A - Real.sqrt (2 * H)
  let d₀ := 11 / 39 - Real.sqrt (radicand B)
  let a := t - gamma
  let w := 1 - B
  have ht0 : 0 < t := by linarith only [ht]
  have hB : B ∈ Set.Icc (112 / 351 : ℝ) (1 / 3) := by
    dsimp [B]
    constructor <;> linarith only [hA, ht, hmass]
  have hD : 0 < D := by dsimp [D]; linarith only [hB.1]
  have htD : t ≤ D := by dsimp [D, B]; linarith only [hA]
  have hw : 0 ≤ w := by dsimp [w]; linarith only [hB.2]
  have ha : 0 < a := sub_pos.mpr hgt
  have hag : a ≤ gamma := by dsimp [a]; linarith only [htg]
  have hg0 : 0 < gamma := by linarith only [hgamma]
  have hL0 : 0 < L := (mul_pos (by norm_num) hv).trans_le hL
  have hrad : 0 ≤ radicand B := by dsimp [radicand, B]; linarith only [hH, hHcap]
  have hs := Real.sq_sqrt hrad
  have hs0 := Real.sqrt_nonneg (radicand B)
  have hd₀ : 0 < d₀ := by
    dsimp [d₀, radicand]
    dsimp [radicand] at hs hs0
    nlinarith only [hs, hs0, hB.1]
  have hroot : Real.sqrt (2 * H) ≤ Real.sqrt (radicand B) := by
    apply Real.sqrt_le_sqrt
    dsimp [radicand, B]
    linarith only [hHcap]
  have hdd : d₀ ≤ d := by dsimp [d₀, d]; linarith only [hroot, hA]
  have hd : 0 < d := hd₀.trans_le hdd
  have hfirst : 0 ≤ a * L - d * X := by
    dsimp [a, d]
    linarith only [hcopy]
  have hsecond : 0 ≤ gamma ^ 2 * L - a * d * X := by
    have hp := mul_nonneg ha.le hfirst
    have hg := mul_le_mul hag hag ha.le hg0.le
    have hs := mul_nonneg (sub_nonneg.mpr hg) hL0.le
    nlinarith only [hp, hs]
  have hproduct := mul_nonneg hfirst hsecond
  have hmixed' : (d * X + gamma * L) ^ 2 ≤ 2 * v * V * X := hmixed
  have hscaled := mul_le_mul_of_nonneg_right hmixed' ha.le
  have hraw : d * t ^ 2 * L ≤ 2 * v * V * a := by
    apply (mul_le_mul_iff_left₀ hX).mp
    dsimp [a] at hproduct hscaled ⊢
    nlinarith only [hproduct, hscaled]
  have hpaid : d * t * L ≤ 2 * v * w * a := by
    apply (mul_le_mul_iff_left₀ ht0).mp
    calc
      (d * t * L) * t = d * t ^ 2 * L := by ring
      _ ≤ 2 * v * V * a := hraw
      _ ≤ 2 * v * (t * w) * a := by
        have hV : V ≤ t * w := by
          convert hVcap using 1
          dsimp [w, B]
          ring
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV (by positivity)) ha.le
      _ = (2 * v * w * a) * t := by ring
  have hratio : a * D ≤ (D - 1 / 27) * t := by
    have hp := mul_nonneg (sub_nonneg.mpr hgamma) hD.le
    dsimp [a] at *
    nlinarith only [hp, htD]
  have hpaid₀ : d₀ * D * L ≤ 2 * v * w * (D - 1 / 27) := by
    apply (mul_le_mul_iff_left₀ ht0).mp
    calc
      (d₀ * D * L) * t ≤ (d * D * L) * t := by gcongr
      _ = (d * t * L) * D := by ring
      _ ≤ (2 * v * w * a) * D := mul_le_mul_of_nonneg_right hpaid hD.le
      _ = (2 * v * w) * (a * D) := by ring
      _ ≤ (2 * v * w) * ((D - 1 / 27) * t) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (2 * v * w * (D - 1 / 27)) * t := by ring
  have hlim := limiting_ratio_lt hB hrad
  change 2 * w * (D - 1 / 27) / (D * d₀) < 439 / 315 at hlim
  have hlim' := (div_lt_iff₀ (mul_pos hD hd₀)).mp hlim
  have hstrict := mul_lt_mul_of_pos_right hlim' hv
  have hlower := mul_le_mul_of_nonneg_left hL (mul_nonneg hd₀.le hD.le)
  nlinarith only [hpaid₀, hstrict, hlower]
end Erdos1017.CuspThreeDispersionScalar
end
end
-- SelectedCuspThreeMixedSourceTax
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [MeasurableSpace Ω] in
theorem mixed_source_row_norm_le (b c : Ω → Ω → ℝ)
    (hbB : ∀ z x, ‖b z x‖ ≤ 1) (hcB : ∀ z x, ‖c z x‖ ≤ 1) (z x y : Ω) :
    ‖b z x * c z y + c z x * b z y‖ ≤ 2 := by
  calc
    _ ≤ ‖b z x * c z y‖ + ‖c z x * b z y‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
      rw [norm_mul, norm_mul]
      exact add_le_add
        ((mul_le_mul (hbB z x) (hcB z y) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
        ((mul_le_mul (hcB z x) (hbB z y) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
    _ = 2 := by norm_num
theorem integral_mul_mixed_source_row (T b c : Ω → Ω → ℝ)
    (hT : Measurable (Function.uncurry T)) (hb : Measurable (Function.uncurry b))
    (hc : Measurable (Function.uncurry c))
    (hTB : ∀ x y, ‖T x y‖ ≤ 1) (hbB : ∀ z x, ‖b z x‖ ≤ 1) (hcB : ∀ z x, ‖c z x‖ ≤ 1) :
    (∫ p : Ω × Ω, T p.1 p.2 * ∫ z, (b z p.1 * c z p.2 + c z p.1 * b z p.2) ∂μ
        ∂μ.prod μ) =
      ∫ z, ∫ p : Ω × Ω, T p.1 p.2 * (b z p.1 * c z p.2 + c z p.1 * b z p.2)
        ∂μ.prod μ ∂μ := by
  let f : Ω × Ω → Ω → ℝ := fun p z => T p.1 p.2 * (b z p.1 * c z p.2 + c z p.1 * b z p.2)
  have hbx : Measurable (fun q : (Ω × Ω) × Ω => b q.2 q.1.1) :=
    hb.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hby : Measurable (fun q : (Ω × Ω) × Ω => b q.2 q.1.2) :=
    hb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hcx : Measurable (fun q : (Ω × Ω) × Ω => c q.2 q.1.1) :=
    hc.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hcy : Measurable (fun q : (Ω × Ω) × Ω => c q.2 q.1.2) :=
    hc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hf : Integrable (Function.uncurry f) ((μ.prod μ).prod μ) :=
    Integrable.of_bound ((hT.comp measurable_fst).mul
      ((hbx.mul hcy).add (hcx.mul hby))).aestronglyMeasurable 2
      (Eventually.of_forall (fun q => by
        change ‖T q.1.1 q.1.2 * (b q.2 q.1.1 * c q.2 q.1.2 + c q.2 q.1.1 * b q.2 q.1.2)‖ ≤ 2
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hTB q.1.1 q.1.2)
          (mixed_source_row_norm_le b c hbB hcB q.2 q.1.1 q.1.2) (norm_nonneg _) zero_le_one))
  calc
    _ = ∫ p : Ω × Ω, ∫ z, f p z ∂μ ∂μ.prod μ := by
      congr 1
      funext p
      exact (integral_const_mul _ _).symm
    _ = _ := integral_integral_swap hf
theorem copy_row_trace_le_source_pairing [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K J R : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hR : Measurable (Function.uncurry R))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hRB : ∀ x y, ‖R x y‖ ≤ 2) (hsym : ∀ x y, K x y = K y x)
    (a g : ℝ)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1) + K p.1 p.2 * R p.1 p.2) :
    (a - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤
      ∫ p : Ω × Ω, K p.1 p.2 * R p.1 p.2 ∂μ.prod μ := by
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  have hKl : MemLp (fun p : Ω × Ω => K p.1 p.2) 2 (μ.prod μ) :=
    MemLp.of_bound hK.aestronglyMeasurable 1 (Eventually.of_forall (fun p => hKB p.1 p.2))
  have hJK := measurable_composedKernel (μ := μ) J K hJ hK
  have hpair : Integrable (fun p : Ω × Ω =>
      K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (hK.mul hJK).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [norm_mul]
        simpa only [mul_one] using mul_le_mul (hKB p.1 p.2)
          (composedKernel_bound (μ := μ) J K 1 1 (by norm_num) hJB hKB p.1 p.2)
          (norm_nonneg _) zero_le_one))
  have hpairSwap : Integrable (fun p : Ω × Ω =>
      K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1) (μ.prod μ) := by
    have hi := MeasurePreserving.integrable_comp_of_integrable
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)) hpair
    convert hi using 1
    funext p
    change K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1 =
      K p.2 p.1 * composedKernel (μ := μ) J K p.2 p.1
    rw [hsym p.2 p.1]
  have hsource : Integrable (fun p : Ω × Ω => K p.1 p.2 * R p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (hK.mul hR).aestronglyMeasurable 2
      (Eventually.of_forall (fun p => by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hKB p.1 p.2) (hRB p.1 p.2)
          (norm_nonneg _) zero_le_one))
  have hiL : Integrable (fun p : Ω × Ω => a * (K p.1 p.2) ^ 2 + g * K p.1 p.2)
      (μ.prod μ) := (hKl.integrable_sq.const_mul a).add
        ((hKl.integrable (by norm_num)).const_mul g)
  have hiC : Integrable (fun p : Ω × Ω => K p.1 p.2 *
      (composedKernel (μ := μ) J K p.1 p.2 + composedKernel (μ := μ) J K p.2 p.1))
      (μ.prod μ) := by
    have hi : Integrable (fun p : Ω × Ω =>
        K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2 +
        K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1) (μ.prod μ) :=
      hpair.add hpairSwap
    simpa only [mul_add] using hi
  have hbound : (∫ p : Ω × Ω, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ∂μ.prod μ) ≤
      ∫ p : Ω × Ω, K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1) + K p.1 p.2 * R p.1 p.2 ∂μ.prod μ :=
    integral_mono_ae hiL (hiC.add hsource) hrow
  have hswap : (∫ p : Ω × Ω, K p.1 p.2 * composedKernel (μ := μ) J K p.2 p.1 ∂μ.prod μ) =
      ∫ p : Ω × Ω, K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2 ∂μ.prod μ := by
    calc
      _ = ∫ p : Ω × Ω, K p.2 p.1 * composedKernel (μ := μ) J K p.2 p.1 ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => by dsimp only; rw [hsym p.1 p.2])
      _ = _ := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
        (MeasurableEquiv.prodComm (α := Ω) (β := Ω)).measurableEmbedding
        (fun p : Ω × Ω => K p.1 p.2 * composedKernel (μ := μ) J K p.1 p.2)
  have hcomposed : (∫ p : Ω × Ω, K p.1 p.2 *
      (composedKernel (μ := μ) J K p.1 p.2 + composedKernel (μ := μ) J K p.2 p.1) ∂μ.prod μ) =
      2 * (∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ) := by
    simp_rw [mul_add]
    rw [integral_add hpair hpairSwap, hswap, integral_mul_composed_swap K J hK hJ hKB hJB hsym]
    ring
  rw [integral_add (hKl.integrable_sq.const_mul a) ((hKl.integrable (by norm_num)).const_mul g),
    integral_const_mul, integral_const_mul, integral_add hiC hsource, hcomposed] at hbound
  have hsharp := orthogonal_composed_pairing_sq_le K J hK hJ 1 1 zero_le_one hKB hJB
    (Eventually.of_forall (fun p => hsym p.1 p.2)) hpositive horthogonal
  have hH : 0 ≤ ∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun p => sq_nonneg _)
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
  have hsharp' :
      (2 * (∫ p : Ω × Ω, J p.1 p.2 * composedKernel (μ := μ) K K p.1 p.2 ∂μ.prod μ)) ^ 2 ≤
      (Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ)) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)) ^ 2 := by
    simpa only [mul_pow, hsqrt] using hsharp
  have hupper := le_of_sq_le_sq hsharp' (mul_nonneg (Real.sqrt_nonneg _) hpositive.le)
  nlinarith only [hbound, hupper]
theorem copy_row_trace_le_mixed_source_tax [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K J b c : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hbB : ∀ z x, ‖b z x‖ ≤ 1) (hcB : ∀ z x, ‖c z x‖ ≤ 1)
    (hsym : ∀ x y, K x y = K y x) (a g : ℝ)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1) +
      K p.1 p.2 * ∫ z, (b z p.1 * c z p.2 + c z p.1 * b z p.2) ∂μ) :
    (a - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤
      ∫ z, ∫ p : Ω × Ω, K p.1 p.2 * (b z p.1 * c z p.2 + c z p.1 * b z p.2)
        ∂μ.prod μ ∂μ := by
  let R : Ω → Ω → ℝ := fun x y => ∫ z, (b z x * c z y + c z x * b z y) ∂μ
  have hbx : Measurable (fun q : (Ω × Ω) × Ω => b q.2 q.1.1) :=
    hb.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hby : Measurable (fun q : (Ω × Ω) × Ω => b q.2 q.1.2) :=
    hb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hcx : Measurable (fun q : (Ω × Ω) × Ω => c q.2 q.1.1) :=
    hc.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hcy : Measurable (fun q : (Ω × Ω) × Ω => c q.2 q.1.2) :=
    hc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hR : Measurable (Function.uncurry R) :=
    (StronglyMeasurable.integral_prod_right' (ν := μ)
      ((hbx.mul hcy).add (hcx.mul hby)).stronglyMeasurable).measurable
  have hRB : ∀ x y, ‖R x y‖ ≤ 2 := fun x y => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 2)
      (f := fun z => b z x * c z y + c z x * b z y)
      (Eventually.of_forall (fun z => mixed_source_row_norm_le b c hbB hcB z x y))
    rwa [probReal_univ, mul_one] at h
  have htrace := copy_row_trace_le_source_pairing K J R hK hJ hR hK01 hJB hRB hsym a g
    hpositive horthogonal hrow
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  rwa [integral_mul_mixed_source_row K b c hK hb hc hKB hbB hcB] at htrace
theorem copy_row_trace_sq_le_mixed_source [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K J b c : Ω → Ω → ℝ)
    (hK : Measurable (Function.uncurry K)) (hJ : Measurable (Function.uncurry J))
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (hK01 : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1)
    (hJB : ∀ x y, ‖J x y‖ ≤ 1) (hbB : ∀ z x, ‖b z x‖ ≤ 1) (hcB : ∀ z x, ‖c z x‖ ≤ 1)
    (hsym : ∀ x y, K x y = K y x) (horth : ∀ z x, b z x * c z x = 0) (a g : ℝ)
    (hmargin : Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ)) ≤ a) (hg : 0 ≤ g)
    (hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ)
    (horthogonal : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0)
    (hrow : ∀ᵐ p ∂μ.prod μ, a * (K p.1 p.2) ^ 2 + g * K p.1 p.2 ≤
      K p.1 p.2 * (composedKernel (μ := μ) J K p.1 p.2 +
        composedKernel (μ := μ) J K p.2 p.1) +
      K p.1 p.2 * ∫ z, (b z p.1 * c z p.2 + c z p.1 * b z p.2) ∂μ) :
    ((a - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ)) ^ 2 ≤
      2 * (∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ) *
        (∫ p : Ω × Ω, (c p.1 p.2) ^ 2 ∂μ.prod μ) *
          (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) := by
  have hKB : ∀ x y, ‖K x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK01 x y).1]
    exact (hK01 x y).2
  have htax := copy_row_trace_le_mixed_source_tax K J b c hK hJ hb hc hK01 hJB hbB hcB hsym
    a g hpositive horthogonal hrow
  have hL : 0 ≤ ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ :=
    integral_nonneg (fun p => (hK01 p.1 p.2).1)
  have hleft : 0 ≤ (a - Real.sqrt (2 * (∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ))) *
        (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
      g * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) := add_nonneg (mul_nonneg (sub_nonneg.mpr hmargin) hpositive.le) (mul_nonneg hg hL)
  exact (pow_le_pow_left₀ hleft htax 2).trans
    (mixed_source_tax_sq_le K b c hK hb hc hKB hbB hcB horth)
end Erdos1017.KernelOperator
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def mixedSourceMissing (A : Ω → Ω → Bool) (J D : Set Ω) (z x : Ω) : ℝ :=
  if z ∈ J ∧ x ∈ D ∧ A z x = false then 1 else 0
def mixedSourceCharge (Y : Ω → Ω → ℝ) (J D : Set Ω) (z x : Ω) : ℝ :=
  if z ∈ J ∧ x ∈ D then max (Y z x) 0 else 0
theorem measurable_mixedSourceMissing (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (J D : Set Ω) (hJ : MeasurableSet J)
    (hD : MeasurableSet D) : Measurable (Function.uncurry (mixedSourceMissing A J D)) :=
  Measurable.ite ((hJ.preimage measurable_fst).inter
    ((hD.preimage measurable_snd).inter (hA (measurableSet_singleton false))))
    measurable_const measurable_const
theorem measurable_mixedSourceCharge (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (J D : Set Ω) (hJ : MeasurableSet J)
    (hD : MeasurableSet D) : Measurable (Function.uncurry (mixedSourceCharge Y J D)) :=
  Measurable.ite ((hJ.preimage measurable_fst).inter (hD.preimage measurable_snd))
    (hY.max measurable_const) measurable_const
omit [MeasurableSpace Ω] in
theorem mixedSourceMissing_mem (A : Ω → Ω → Bool) (J D : Set Ω) (z x : Ω) :
    mixedSourceMissing A J D z x ∈ Icc (0 : ℝ) 1 := by
  unfold mixedSourceMissing
  split_ifs <;> constructor <;> norm_num
omit [MeasurableSpace Ω] in
theorem mixedSourceCharge_mem (Y : Ω → Ω → ℝ) (J D : Set Ω)
    (hY : ∀ x y, Y x y ≤ 1) (z x : Ω) : mixedSourceCharge Y J D z x ∈ Icc (0 : ℝ) 1 := by
  unfold mixedSourceCharge
  split_ifs
  · exact ⟨le_max_right _ _, max_le (hY z x) zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩
omit [MeasurableSpace Ω] in
theorem mixedSourceMissing_mul_charge (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J D : Set Ω)
    (hzero : ∀ x y, A x y = false → Y x y = 0) (z x : Ω) :
    mixedSourceMissing A J D z x * mixedSourceCharge Y J D z x = 0 := by
  by_cases h : z ∈ J ∧ x ∈ D ∧ A z x = false
  · simp [mixedSourceMissing, mixedSourceCharge, h.1, h.2.1, h.2.2, hzero z x h.2.2]
  · simp [mixedSourceMissing, h]
omit [MeasurableSpace Ω] in
theorem mixedSource_sq_add_le (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (J D : Set Ω)
    (hzero : ∀ x y, A x y = false → Y x y = 0) (hY : ∀ x y, Y x y ≤ 1) (z x : Ω) :
    (mixedSourceMissing A J D z x) ^ 2 + (mixedSourceCharge Y J D z x) ^ 2 ≤
      (J ×ˢ D).indicator (fun _ => (1 : ℝ)) (z, x) := by
  by_cases h : z ∈ J ∧ x ∈ D
  · have hmem : (z, x) ∈ J ×ˢ D := h
    rw [indicator_of_mem hmem]
    cases hA : A z x
    · simp [mixedSourceMissing, mixedSourceCharge, h.1, h.2, hA, hzero z x hA]
    · have hc := mixedSourceCharge_mem Y J D hY z x
      have hsq : (mixedSourceCharge Y J D z x) ^ 2 ≤ 1 := by nlinarith only [hc.1, hc.2]
      simpa [mixedSourceMissing, h.1, h.2, hA] using hsq
  · have hmem : (z, x) ∉ J ×ˢ D := h
    rw [indicator_of_notMem hmem]
    have hJD : ¬(z ∈ J ∧ x ∈ D ∧ A z x = false) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp [mixedSourceMissing, mixedSourceCharge, h, hJD]
theorem missing_pair_integral_le_neighborhood_source (G : Ω → Ω → Bool)
    (hG : Measurable (Function.uncurry G)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I D : Set Ω)
    (hI : MeasurableSet I) (hD : MeasurableSet D) (hdisj : Disjoint I D)
    (hYB : ∀ x y, ‖Y x y‖ ≤ 3) (hY1 : ∀ x y, Y x y ≤ 1)
    (hGsym : ∀ x y, G x y = G y x)
    (hsym : ∀ x y, Y x y = Y y x) (x y : Ω) (hx : x ∈ D) (hy : y ∈ D)
    (hcommon : ∀ᵐ z ∂μ, z ∈ I → G x z = true ∧ G y z = true) :
    (∫ z in missingSection G x, Y y z ∂μ) +
      (∫ z in missingSection G y, Y x z ∂μ) ≤
      KernelOperator.composedKernel (μ := μ) (missingBody G Dᶜ) (positiveBody Y Dᶜ) x y +
      KernelOperator.composedKernel (μ := μ) (missingBody G Dᶜ) (positiveBody Y Dᶜ) y x +
      ∫ z, (mixedSourceMissing G (Iᶜ \ D) D z x * mixedSourceCharge Y (Iᶜ \ D) D z y +
        mixedSourceCharge Y (Iᶜ \ D) D z x * mixedSourceMissing G (Iᶜ \ D) D z y) ∂μ := by
  let K := positiveBody Y Dᶜ
  let J := missingBody G Dᶜ
  let b := mixedSourceMissing G (Iᶜ \ D) D
  let q := mixedSourceCharge Y (Iᶜ \ D) D
  have hK := measurable_positiveBody Y hY Dᶜ hD.compl
  have hJ := measurable_missingBody G hG Dᶜ hD.compl
  have hb := measurable_mixedSourceMissing G hG (Iᶜ \ D) D (hI.compl.diff hD) hD
  have hq := measurable_mixedSourceCharge Y hY (Iᶜ \ D) D (hI.compl.diff hD) hD
  have hbB : ∀ z u, ‖b z u‖ ≤ 1 := fun z u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mixedSourceMissing_mem G (Iᶜ \ D) D z u).1]
    exact (mixedSourceMissing_mem G (Iᶜ \ D) D z u).2
  have hqB : ∀ z u, ‖q z u‖ ≤ 1 := fun z u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mixedSourceCharge_mem Y (Iᶜ \ D) D hY1 z u).1]
    exact (mixedSourceCharge_mem Y (Iᶜ \ D) D hY1 z u).2
  have hrow (u : Ω) : Integrable (Y u) μ := Integrable.of_bound
    (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (hYB u))
  have hprod (u v : Ω) : Integrable (fun z => J u z * K z v) μ :=
    Integrable.of_bound
      ((hJ.comp (measurable_const.prodMk measurable_id)).mul
        (hK.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
      (Eventually.of_forall (fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (missingBody_mem G Dᶜ u z).1,
          abs_of_nonneg (positiveBody_mem Y Dᶜ hY1 z v).1]
        exact (mul_le_mul (missingBody_mem G Dᶜ u z).2
          (positiveBody_mem Y Dᶜ hY1 z v).2
          (positiveBody_mem Y Dᶜ hY1 z v).1 zero_le_one).trans_eq (mul_one 1)))
  have hsource : Integrable (fun z => b z x * q z y + q z x * b z y) μ :=
    Integrable.of_bound
      (((hb.comp (measurable_id.prodMk measurable_const)).mul
        (hq.comp (measurable_id.prodMk measurable_const))).add
        ((hq.comp (measurable_id.prodMk measurable_const)).mul
          (hb.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable 2
      (Eventually.of_forall (fun z =>
        KernelOperator.mixed_source_row_norm_le b q hbB hqB z x y))
  have hmissingX := measurableSet_missingSection G hG x
  have hmissingY := measurableSet_missingSection G hG y
  have hprodAdd : Integrable (fun z => J x z * K z y + J y z * K z x) μ :=
    (hprod x y).add (hprod y x)
  have hbound : (∫ z, (missingSection G x).indicator (Y y) z +
      (missingSection G y).indicator (Y x) z ∂μ) ≤
      ∫ z, J x z * K z y + J y z * K z x +
        (b z x * q z y + q z x * b z y) ∂μ := by
    apply integral_mono_ae ((hrow y).indicator hmissingX |>.add ((hrow x).indicator hmissingY))
      (hprodAdd.add hsource)
    filter_upwards [hcommon] with z hz
    by_cases hzi : z ∈ I
    · have hzd : z ∉ D := fun h => Set.disjoint_left.mp hdisj hzi h
      obtain ⟨hGx, hGy⟩ := hz hzi
      simp [J, K, b, q, missingSection, missingBody, positiveBody, mixedSourceMissing,
        mixedSourceCharge, hzi, hzd, hGx, hGy]
    · by_cases hzd : z ∈ D
      · cases hGx : G x z <;> cases hGy : G y z <;>
          simp [J, K, b, q, missingSection, missingBody, positiveBody, mixedSourceMissing,
            mixedSourceCharge, hx, hy, hzi, hzd, hGx, hGy, hsym z x, hsym z y]
        exact add_le_add (le_max_left _ _) (le_max_left _ _)
      ·
        cases hGx : G x z <;> cases hGy : G y z <;>
          simp [J, K, b, q, missingSection, missingBody, positiveBody, mixedSourceMissing,
            mixedSourceCharge, hx, hy, hzi, hzd, hGx, hGy, hGsym z x, hGsym z y,
            hsym z x, hsym z y]
        exact add_le_add (le_max_left _ _) (le_max_left _ _)
  rw [integral_add ((hrow y).indicator hmissingX) ((hrow x).indicator hmissingY),
    integral_indicator hmissingX, integral_indicator hmissingY,
    integral_add hprodAdd hsource, integral_add (hprod x y) (hprod y x)] at hbound
  exact hbound
end Erdos1017.IndependentAtomCopy
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_neighborhood_positive_body_source_row (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    let D := S.rootNeighborhood r
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) Dᶜ
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) Dᶜ
    let b := IndependentAtomCopy.mixedSourceMissing (PhysicalRepresentative.adjacency W m)
      (S.cuspThreeMissingRegion r) D
    let q := IndependentAtomCopy.mixedSourceCharge (PhysicalRepresentative.charge W m)
      (S.cuspThreeMissingRegion r) D
    ∀ᵐ p ∂μ.prod μ, S.originalAtomMass r * (K p.1 p.2) ^ 2 +
      (2 * (c - m * d) + m) * K p.1 p.2 ≤
      K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
        KernelOperator.composedKernel (μ := μ) J K p.2 p.1) +
      K p.1 p.2 * ∫ z, (b z p.1 * q z p.2 + q z p.1 * b z p.2) ∂μ := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  let D := S.rootNeighborhood r
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  let J := IndependentAtomCopy.missingBody G Dᶜ
  let b := IndependentAtomCopy.mixedSourceMissing G (S.cuspThreeMissingRegion r) D
  let q := IndependentAtomCopy.mixedSourceCharge Y (S.cuspThreeMissingRegion r) D
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency r hW hd hgap)
  have hrows : ∀ᵐ x ∂μ, x ∈ D → ∀ᵐ z ∂μ, z ∈ I → G x z = true := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx hxn
    filter_upwards [hx] with z hz hzi
    change PhysicalRepresentative.adjacency W m x z = true
    rw [PhysicalRepresentative.adjacency_symm W m]
    exact (hz hzi).mpr hxn
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  filter_upwards [S.ae_common_neighborhood_copy_inequality r hW hd hgap,
    Measure.quasiMeasurePreserving_fst.ae hrows, Measure.quasiMeasurePreserving_snd.ae hrows]
    with p hp hx hy
  change μ.real I * (K p.1 p.2) ^ 2 + (2 * (c - m * d) + m) * K p.1 p.2 ≤
    K p.1 p.2 * (KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
      KernelOperator.composedKernel (μ := μ) J K p.2 p.1) +
    K p.1 p.2 * ∫ z, (b z p.1 * q z p.2 + q z p.1 * b z p.2) ∂μ
  by_cases hpos : 0 < K p.1 p.2
  · have hout : p.1 ∈ D ∧ p.2 ∈ D := by
      by_contra h
      simp [K, IndependentAtomCopy.positiveBody, h] at hpos
    have hKeq : K p.1 p.2 = Y p.1 p.2 := by
      have hmax : 0 < max (Y p.1 p.2) 0 := by
        simpa [K, IndependentAtomCopy.positiveBody, hout] using hpos
      have hypos : 0 < Y p.1 p.2 := by
        simpa only [lt_max_iff, lt_self_iff_false, or_false] using hmax
      simp [K, IndependentAtomCopy.positiveBody, hout, max_eq_left hypos.le]
    have hypos : 0 < Y p.1 p.2 := by rwa [hKeq] at hpos
    have hc := hp hout.1 hout.2 hypos
    have hcommon : ∀ᵐ z ∂μ, z ∈ I → G p.1 z = true ∧ G p.2 z = true := by
      filter_upwards [hx hout.1, hy hout.2] with z hx hy hi
      exact ⟨hx hi, hy hi⟩
    have hpair : (∫ z in IndependentAtomCopy.missingSection G p.1, Y p.2 z ∂μ) +
        (∫ z in IndependentAtomCopy.missingSection G p.2, Y p.1 z ∂μ) ≤
        KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
          KernelOperator.composedKernel (μ := μ) J K p.2 p.1 +
          ∫ z, (b z p.1 * q z p.2 + q z p.1 * b z p.2) ∂μ :=
      IndependentAtomCopy.missing_pair_integral_le_neighborhood_source G
        (PhysicalRepresentative.measurable_adjacency W m) Y
        (PhysicalRepresentative.measurable_charge W m) I D (S.hfibers r.val r.property).1
        (S.measurableSet_rootNeighborhood r) (S.rootNeighborhood_disjoint r)
        (PhysicalRepresentative.charge_bound W m) hY1
        (PhysicalRepresentative.adjacency_symm W m)
        (PhysicalRepresentative.charge_symm W m) p.1 p.2 hout.1 hout.2 hcommon
    have hmass : 0 ≤ μ.real (IndependentAtomCopy.missingSection G p.1 ∩
        IndependentAtomCopy.missingSection G p.2) := measureReal_nonneg
    have hbound : μ.real I * K p.1 p.2 + (2 * (c - m * d) + m) ≤
        KernelOperator.composedKernel (μ := μ) J K p.1 p.2 +
          KernelOperator.composedKernel (μ := μ) J K p.2 p.1 +
          ∫ z, (b z p.1 * q z p.2 + q z p.1 * b z p.2) ∂μ := by
      change μ.real I * Y p.1 p.2 + _ - m * μ.real _ ≤ _ at hc
      rw [hKeq]
      dsimp only [J, K, b, q] at *
      nlinarith only [hc, hpair, mul_nonpos_of_nonpos_of_nonneg hm.le hmass]
    have h := mul_le_mul_of_nonneg_right hbound hpos.le
    nlinarith only [h]
  · have hzero : K p.1 p.2 = 0 := le_antisymm (le_of_not_gt hpos)
      (IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1 p.1 p.2).1
    rw [hzero]
    simp
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace ↥(Lp ℝ 2 μ)] in
theorem cusp_three_mixed_source_sq_le (S : SelectedHighLowStructure W m) (i : S.I) :
    let D := S.rootNeighborhood i
    let t := μ.real (S.cuspThreeMissingRegion i)
    let b := IndependentAtomCopy.mixedSourceMissing (PhysicalRepresentative.adjacency W m)
      (S.cuspThreeMissingRegion i) D
    let q := IndependentAtomCopy.mixedSourceCharge (PhysicalRepresentative.charge W m)
      (S.cuspThreeMissingRegion i) D
    (∫ p : Ω × Ω, (q p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      t * (1 - S.originalAtomMass i - t) - ∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = i.val}
  let D := S.rootNeighborhood i
  let R := S.cuspThreeMissingRegion i
  let b := IndependentAtomCopy.mixedSourceMissing G R D
  let q := IndependentAtomCopy.mixedSourceCharge Y R D
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hD := S.measurableSet_rootNeighborhood i
  have hR := S.measurableSet_cuspThreeMissingRegion i
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hb := IndependentAtomCopy.measurable_mixedSourceMissing G
    (PhysicalRepresentative.measurable_adjacency W m) R D hR hD
  have hq := IndependentAtomCopy.measurable_mixedSourceCharge Y
    (PhysicalRepresentative.measurable_charge W m) R D hR hD
  have hbl : Integrable (fun p : Ω × Ω => (b p.1 p.2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hb.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hmem := IndependentAtomCopy.mixedSourceMissing_mem G R D p.1 p.2
        nlinarith only [hmem.1, hmem.2]))
  have hql : Integrable (fun p : Ω × Ω => (q p.1 p.2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (hq.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hmem := IndependentAtomCopy.mixedSourceCharge_mem Y R D hY1 p.1 p.2
        nlinarith only [hmem.1, hmem.2]))
  have hrect := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hR.prod hD)
  have hbound : (∫ p : Ω × Ω, (b p.1 p.2) ^ 2 + (q p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      ∫ p : Ω × Ω, (R ×ˢ D).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ :=
    integral_mono (hbl.add hql) hrect (fun p =>
      IndependentAtomCopy.mixedSource_sq_add_le G Y R D
        (PhysicalRepresentative.charge_zero_of_nonedge W m) hY1 p.1 p.2)
  rw [integral_add hbl hql, integral_indicator (hR.prod hD), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_prod_prod] at hbound
  have hDI : D ⊆ Iᶜ := fun x hx hxI => Set.disjoint_left.mp (S.rootNeighborhood_disjoint i) hxI hx
  have hsplit : μ.real R = μ.real Iᶜ - μ.real D := measureReal_sdiff hDI hD
  have hcompl : μ.real Iᶜ = 1 - μ.real I := probReal_compl_eq_one_sub hI
  have hDmass : μ.real D = 1 - S.originalAtomMass i - μ.real R := by
    change μ.real D = 1 - μ.real I - μ.real R
    linarith only [hsplit, hcompl]
  change (∫ p : Ω × Ω, (q p.1 p.2) ^ 2 ∂μ.prod μ) ≤
    μ.real R * (1 - S.originalAtomMass i - μ.real R) - ∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ
  rw [← hDmass]
  linarith only [hbound]
theorem cusp_three_mixed_source_tax_bounds (S : SelectedHighLowStructure W m) (i : S.I)
    {d c : ℝ} (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hpositive : 0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) :
    let D := S.rootNeighborhood i
    let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) Dᶜ
    let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) Dᶜ
    let b := IndependentAtomCopy.mixedSourceMissing (PhysicalRepresentative.adjacency W m)
      (S.cuspThreeMissingRegion i) D
    let q := IndependentAtomCopy.mixedSourceCharge (PhysicalRepresentative.charge W m)
      (S.cuspThreeMissingRegion i) D
    let A := S.originalAtomMass i
    let t := μ.real (S.cuspThreeMissingRegion i)
    let gamma := 2 * (c - m * d) + m
    let H := ∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ
    let X := ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ
    let L := ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ
    let v := ∫ p : Ω × Ω, (b p.1 p.2) ^ 2 ∂μ.prod μ
    let V := ∫ p : Ω × Ω, (q p.1 p.2) ^ 2 ∂μ.prod μ
    let tax := ∫ z, ∫ p : Ω × Ω, K p.1 p.2 * (b z p.1 * q z p.2 + q z p.1 * b z p.2)
      ∂μ.prod μ ∂μ
    1 / 27 < gamma ∧ 11 / 39 < A ∧ 0 < A - Real.sqrt (2 * H) ∧
      (A - Real.sqrt (2 * H)) * X + gamma * L ≤ tax ∧
      ((A - Real.sqrt (2 * H)) * X + gamma * L) ^ 2 ≤ 2 * v * V * X ∧
      (A - Real.sqrt (2 * H)) * X + gamma * L ≤ t * L ∧
      V ≤ t * (1 - A - t) - v := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let D := S.rootNeighborhood i
  let R := S.cuspThreeMissingRegion i
  let K := IndependentAtomCopy.positiveBody Y Dᶜ
  let J := IndependentAtomCopy.missingBody G Dᶜ
  let b := IndependentAtomCopy.mixedSourceMissing G R D
  let q := IndependentAtomCopy.mixedSourceCharge Y R D
  let H := ∫ p : Ω × Ω, (J p.1 p.2) ^ 2 ∂μ.prod μ
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  obtain ⟨_, hA, hfloor⟩ := S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
  obtain ⟨_, _, _, _, hcontact⟩ := hW.cusp_contact_parameters 3 (by norm_num)
    (show d = (1 - 1 / (3 : ℝ) ^ 2) / 2 by norm_num [hdk]) hgap hglobal
  have hgamma : 1 / 27 < 2 * (c - m * d) + m := by
    norm_num at hcontact
    linarith only [hcontact, hell]
  have hH := S.neighborhood_missing_body_square_le i hW hd hgap
  have hH0 : 0 ≤ H := integral_nonneg (fun p => sq_nonneg _)
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH0)
  have hmargin : 0 < S.originalAtomMass i - Real.sqrt (2 * H) := by
    change H ≤ 1 - 2 * d - (S.originalAtomMass i) ^ 2 at hH
    rw [hdk] at hH
    nlinarith only [hH, hfloor, hA, hsqrt, Real.sqrt_nonneg (2 * H)]
  have hY1 : ∀ x y, Y x y ≤ 1 := fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
  have hD := S.measurableSet_rootNeighborhood i
  have hR := S.measurableSet_cuspThreeMissingRegion i
  have hK := IndependentAtomCopy.measurable_positiveBody Y
    (PhysicalRepresentative.measurable_charge W m) Dᶜ hD.compl
  have hJ := IndependentAtomCopy.measurable_missingBody G
    (PhysicalRepresentative.measurable_adjacency W m) Dᶜ hD.compl
  have hb := IndependentAtomCopy.measurable_mixedSourceMissing G
    (PhysicalRepresentative.measurable_adjacency W m) R D hR hD
  have hq := IndependentAtomCopy.measurable_mixedSourceCharge Y
    (PhysicalRepresentative.measurable_charge W m) R D hR hD
  have hJB : ∀ x y, ‖J x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem G Dᶜ x y).1]
    exact (IndependentAtomCopy.missingBody_mem G Dᶜ x y).2
  have hbB : ∀ z x, ‖b z x‖ ≤ 1 := fun z x => by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (IndependentAtomCopy.mixedSourceMissing_mem G R D z x).1]
    exact (IndependentAtomCopy.mixedSourceMissing_mem G R D z x).2
  have hqB : ∀ z x, ‖q z x‖ ≤ 1 := fun z x => by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (IndependentAtomCopy.mixedSourceCharge_mem Y R D hY1 z x).1]
    exact (IndependentAtomCopy.mixedSourceCharge_mem Y R D hY1 z x).2
  have hK01 := IndependentAtomCopy.positiveBody_mem Y Dᶜ hY1
  have hsym := IndependentAtomCopy.positiveBody_symm Y Dᶜ (PhysicalRepresentative.charge_symm W m)
  have hzero := PhysicalRepresentative.charge_zero_of_nonedge W m
  have horth : (∫ p : Ω × Ω, J p.1 p.2 * K p.1 p.2 ∂μ.prod μ) = 0 := by
    calc
      _ = ∫ _p : Ω × Ω, (0 : ℝ) ∂μ.prod μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p =>
          IndependentAtomCopy.missingBody_positiveBody_mul G Y Dᶜ hzero p.1 p.2)
      _ = 0 := integral_zero _ _
  have hrow := S.ae_neighborhood_positive_body_source_row i hW hd hgap
  have htax := KernelOperator.copy_row_trace_le_mixed_source_tax K J b q hK hJ hb hq hK01 hJB
    hbB hqB hsym (S.originalAtomMass i) (2 * (c - m * d) + m) hpositive horth hrow
  have hsq := KernelOperator.copy_row_trace_sq_le_mixed_source K J b q hK hJ hb hq hK01 hJB
    hbB hqB hsym (IndependentAtomCopy.mixedSourceMissing_mul_charge G Y R D hzero)
    (S.originalAtomMass i) (2 * (c - m * d) + m) (sub_nonneg.mp hmargin.le)
    (by linarith only [hgamma]) hpositive horth hrow
  have htrace := S.neighborhood_positive_body_signed_trace i hW hd hgap hpositive
  have hcap := S.cusp_three_mixed_source_sq_le i
  refine ⟨hgamma, hA, hmargin, htax, hsq, ?_, hcap⟩
  change (S.originalAtomMass i - Real.sqrt (2 * H)) * (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
    (2 * (c - m * d) + m - μ.real R) * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤ 0 at htrace
  change (S.originalAtomMass i - Real.sqrt (2 * H)) * (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) +
    (2 * (c - m * d) + m) * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) ≤
    μ.real R * (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ)
  linarith only [htrace]
theorem cusp_three_dispersed_false (S : SelectedHighLowStructure W m) (i : S.I)
    {d c : ℝ} (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hmass : S.originalAtomMass i + μ.real (S.cuspThreeMissingRegion i) ≤ 1 / 3)
    (hgt : 2 * (c - m * d) + m < μ.real (S.cuspThreeMissingRegion i))
    (htg : μ.real (S.cuspThreeMissingRegion i) ≤ 2 * (2 * (c - m * d) + m))
    (hHcap : (∫ p : Ω × Ω, (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      1 / 9 - (S.originalAtomMass i + μ.real (S.cuspThreeMissingRegion i)) ^ 2 -
        (S.originalAtomMass i + μ.real (S.cuspThreeMissingRegion i)) / 567)
    (hv : 0 < ∫ p : Ω × Ω, (IndependentAtomCopy.mixedSourceMissing
      (PhysicalRepresentative.adjacency W m) (S.cuspThreeMissingRegion i)
      (S.rootNeighborhood i) p.1 p.2) ^ 2 ∂μ.prod μ)
    (hL : (439 / 315) * (∫ p : Ω × Ω, (IndependentAtomCopy.mixedSourceMissing
      (PhysicalRepresentative.adjacency W m) (S.cuspThreeMissingRegion i)
      (S.rootNeighborhood i) p.1 p.2) ^ 2 ∂μ.prod μ) ≤
      ∫ p : Ω × Ω, IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        (S.rootNeighborhood i)ᶜ p.1 p.2 ∂μ.prod μ) :
    False := by
  let K := IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
    (S.rootNeighborhood i)ᶜ
  have hpositive : 0 < ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ := by
    have hY1 : ∀ x y, PhysicalRepresentative.charge W m x y ≤ 1 :=
      fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2
    have hK01 := IndependentAtomCopy.positiveBody_mem (PhysicalRepresentative.charge W m)
      (S.rootNeighborhood i)ᶜ hY1
    have hK := IndependentAtomCopy.measurable_positiveBody (PhysicalRepresentative.charge W m)
      (PhysicalRepresentative.measurable_charge W m) (S.rootNeighborhood i)ᶜ
      (S.measurableSet_rootNeighborhood i).compl
    have hi : Integrable (fun p : Ω × Ω => (K p.1 p.2) ^ 2) (μ.prod μ) :=
      Integrable.of_bound (hK.pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall (fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith only [(hK01 p.1 p.2).1, (hK01 p.1 p.2).2]))
    apply lt_of_le_of_ne (integral_nonneg (fun p => sq_nonneg _))
    intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun p : Ω × Ω => sq_nonneg (K p.1 p.2))) hi).mp hzero.symm
    have hL0 : (∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ) = 0 := by
      calc
        _ = ∫ _p : Ω × Ω, (0 : ℝ) ∂μ.prod μ := by
          apply integral_congr_ae
          filter_upwards [hae] with p hp
          exact sq_eq_zero_iff.mp hp
        _ = 0 := integral_zero _ _
    change (439 / 315) * _ ≤ ∫ p : Ω × Ω, K p.1 p.2 ∂μ.prod μ at hL
    linarith only [hL, hv, hL0]
  obtain ⟨hgamma, hA, _, _, hsq, hcopy, hcap⟩ :=
    S.cusp_three_mixed_source_tax_bounds i hdk hW hgap hglobal hell hpeak hpositive
  have hH0 : 0 ≤ ∫ p : Ω × Ω, (IndependentAtomCopy.missingBody
      (PhysicalRepresentative.adjacency W m) (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun p => sq_nonneg _)
  exact CuspThreeDispersionScalar.dispersed_contradiction hA.le
    (by linarith only [hgamma, hgt]) hmass hH0 hHcap hgamma.le hgt htg hv hpositive
    (by linarith only [hcap, hv]) hL hcopy hsq
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeMissingInventory
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem cusp_three_missing_class_inventory (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hlow : ∀ᵐ x ∂μ.restrict (S.cuspThreeMissingRegion i), x ∈ S.L) :
    let J := S.cuspThreeMissingRegion i
    let a := fun j : S.I => μ.real (J ∩ {x | S.ρ x = j.val})
    Summable a ∧ Summable (fun j => (a j) ^ 2) ∧
      (∑' j, a j) ≤ μ.real J ∧
      (∑' j, (a j) ^ 2) = (μ.real J) ^ 2 -
        ∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
  let : Countable S.I := S.hI.to_subtype
  let : MeasurableSpace (Option S.I) := ⊤
  let J := S.cuspThreeMissingRegion i
  let q : Ω → Option S.I := J.piecewise S.collapsedPartLabel (fun _ => none)
  have hJ := S.measurableSet_cuspThreeMissingRegion i
  have hq : Measurable q := S.measurable_collapsedPartLabel.piecewise hJ measurable_const
  have hf (j : S.I) : q ⁻¹' {some j} = J ∩ {x | S.ρ x = j.val} := by
    ext x
    by_cases hx : x ∈ J
    · simp only [q, Set.piecewise, hx, ite_true, mem_preimage, mem_singleton_iff,
        mem_inter_iff, mem_ofPred_eq, true_and]
      exact Iff.of_eq (congrArg (fun s : Set Ω => x ∈ s) (S.collapsedPartLabel_fiber j))
    · simp [q, hx]
  have hm (j : S.I) : MultipartiteClassMasses.classMass μ q j =
      μ.real (J ∩ {x | S.ρ x = j.val}) := by
    rw [MultipartiteClassMasses.classMass, hf]
  have hsum := MultipartiteClassMasses.classMass_summable (μ := μ) q hq
  have hsquare := MultipartiteClassMasses.classMass_sq_summable (μ := μ) q hq
  change Summable (fun j => MultipartiteClassMasses.classMass μ q j) at hsum
  simp only [hm] at hsum hsquare
  have htotal : (∑' j : S.I, μ.real (J ∩ {x | S.ρ x = j.val})) ≤ μ.real J := by
    have he := MultipartiteClassMasses.tsum_classMass (μ := μ) q hq
    simp only [hm, hf] at he
    rw [he]
    exact measureReal_mono (by
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hj.1)
  let Z := MultipartiteClassMasses.independentPairs q
  have hZ := MultipartiteClassMasses.independentPairs_measurable q hq
  have hhalf := S.ae_collapsed_half_support hW hd hgap false
  rw [Measure.prod_restrict] at hhalf
  have hh := (ae_restrict_iff' ((S.measurableSet_half false).prod
    (S.measurableSet_half false))).mp hhalf
  have hl := (ae_restrict_iff' hJ).mp hlow
  have he : (J ×ˢ J).indicator (fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2) =ᵐ[μ.prod μ]
      Z.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hh, Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl] with p hp hx hy
    have hz := MultipartiteClassMasses.mem_independentPairs_iff q p
    by_cases hxx : p.1 ∈ J <;> by_cases hyy : p.2 ∈ J
    · have hg := hp ⟨Or.inl (hx hxx), Or.inl (hy hyy)⟩
      change adjacencyKernel W p.1 p.2 = _ at hg
      simp only [q, Set.piecewise, hxx, hyy, ite_true] at hz
      simp only [Set.indicator, mem_prod, hxx, hyy, and_self, ite_true, hg]
      change _ = if p ∈ Z then 1 else 0
      change p ∈ Z ↔ _ at hz
      split_ifs <;> simp_all
    all_goals
      have hn : p ∉ Z := by
        change ¬p ∈ MultipartiteClassMasses.independentPairs q
        rw [MultipartiteClassMasses.mem_independentPairs_iff]
        simp [q, hxx, hyy]
      simp [hxx, hyy, hn]
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hi := integral_congr_ae he
  rw [integral_indicator (hJ.prod hJ), integral_sub (integrable_const 1) hG.integrableOn,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod,
    integral_indicator hZ, setIntegral_const, smul_eq_mul, mul_one,
    MultipartiteClassMasses.independentPairs_mass q hq] at hi
  simp only [hm] at hi
  exact ⟨hsum, hsquare, htotal, by simpa only [pow_two] using hi.symm⟩
theorem cusp_three_missing_dominant_or_dispersed (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1)) :
    let J := S.cuspThreeMissingRegion i
    (∃ j : S.I, j ≠ i ∧ (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ J) ∧
      μ.real J - S.originalAtomMass j ≤ S.originalAtomMass j / 20) ∨
      (μ.real J) ^ 2 / 42 ≤
        (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
  let J := S.cuspThreeMissingRegion i
  let a := fun j : S.I => μ.real (J ∩ {x | S.ρ x = j.val})
  have hJ := S.measurableSet_cuspThreeMissingRegion i
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  obtain ⟨ht, hlow, _⟩ :=
    S.cusp_three_low_slope_missing_region i hdk hW hgap hglobal hell hpeak hnonuniv
  obtain ⟨hs, hsq, htotal, hid⟩ :=
    S.cusp_three_missing_class_inventory i hW hd hgap (hlow.mono (fun _ hp => hp.1))
  change Summable a at hs
  change Summable (fun j => (a j) ^ 2) at hsq
  change (∑' j, a j) ≤ μ.real J at htotal
  by_cases hlarge : ∃ j, 20 * μ.real J / 21 ≤ a j
  · obtain ⟨j, hj⟩ := hlarge
    have haj : 0 < a j := lt_of_lt_of_le (by positivity) hj
    have hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ J := by
      rcases S.ae_fiber_missing_or_not j i hW with hin | hout
      · simpa only [← S.cuspThreeMissingRegion_eq_missingSet i] using hin
      · have hout' : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∉ J := by
          simpa only [← S.cuspThreeMissingRegion_eq_missingSet i] using hout
        have hz : μ (J ∩ {x | S.ρ x = j.val}) = 0 := by
          have he := (ae_iff.mp hout')
          have he' : (μ.restrict {x | S.ρ x = j.val}) J = 0 := by
            simpa only [not_not, Set.ofPred_mem_eq] using he
          rwa [Measure.restrict_apply hJ] at he'
        have ha0 : a j = 0 := by simp [a, measureReal_def, hz]
        exact False.elim (haj.ne' ha0)
    have heq : a j = S.originalAtomMass j := by
      apply measureReal_congr
      filter_upwards [(ae_restrict_iff' (S.hfibers j.val j.property).1).mp hinside]
        with x hx
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨And.right, fun hj => ⟨hx hj, hj⟩⟩
    have hne : j ≠ i := by
      intro hji
      subst j
      obtain ⟨x, hx, hmem⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (S.hfibers i.val i.property).2.1.ne' hinside
      exact hmem.1 hx
    exact Or.inl ⟨j, hne, hinside, by rw [heq] at hj; linarith only [hj]⟩
  · right
    have hbound (j : S.I) : (a j) ^ 2 ≤ (20 * μ.real J / 21) * a j := by
      have hlt : a j < 20 * μ.real J / 21 := lt_of_not_ge (fun h => hlarge ⟨j, h⟩)
      have ha : 0 ≤ a j := measureReal_nonneg
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hlt.le)]
    have hsum := hsq.tsum_le_tsum hbound (hs.mul_left (20 * μ.real J / 21))
    rw [tsum_mul_left] at hsum
    have htotal' := mul_le_mul_of_nonneg_left htotal
      (by positivity : 0 ≤ 20 * μ.real J / 21)
    change (∑' j, (a j) ^ 2) = _ at hid
    nlinarith only [hsum, htotal', hid]
theorem cusp_three_missing_hole_inventory (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    let J := S.cuspThreeMissingRegion i
    let N := S.rootNeighborhood i
    1 - 2 * d = (S.originalAtomMass i + μ.real J) ^ 2 -
      (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) +
      2 * (∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ) +
      ∫ p in N ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
  let I := {x | S.ρ x = i.val}
  let J := S.cuspThreeMissingRegion i
  let N := S.rootNeighborhood i
  let B := I ∪ J
  let K := fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hJ : MeasurableSet J := S.measurableSet_cuspThreeMissingRegion i
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood i
  have hB : MeasurableSet B := hI.union hJ
  have hIJ : Disjoint I J := disjoint_left.mpr (fun _ hx hy => hy.1 hx)
  have hIN : Disjoint I N := S.rootNeighborhood_disjoint i
  have hJN : Disjoint J N := disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  have hpart (x : Ω) : x ∈ I ∨ x ∈ J ∨ x ∈ N := by
    by_cases hi : x ∈ I
    · exact Or.inl hi
    · by_cases hn : x ∈ N
      · exact Or.inr (Or.inr hn)
      · exact Or.inr (Or.inl ⟨hi, hn⟩)
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hK : Integrable K (μ.prod μ) := (integrable_const 1).sub hG
  have hBB := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hB.prod hB)
  have hJJ := hG.indicator (hJ.prod hJ)
  have hJN' := hK.indicator (hJ.prod hN)
  have hNJ := hK.indicator (hN.prod hJ)
  have hNN := hK.indicator (hN.prod hN)
  have he : K =ᵐ[μ.prod μ] fun p =>
      (B ×ˢ B).indicator (fun _ => (1 : ℝ)) p -
        (J ×ˢ J).indicator (fun p => adjacencyKernel W p.1 p.2) p +
        (J ×ˢ N).indicator K p + (N ×ˢ J).indicator K p + (N ×ˢ N).indicator K p := by
    filter_upwards [S.ae_original_root_adjacency i hW hd hgap,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (S.ae_original_root_adjacency i hW hd hgap), adjacencyKernel_symm W]
      with p hx hy hsym
    have hxnI : p.1 ∈ N → p.1 ∉ I := fun h => disjoint_right.mp hIN h
    have hynI : p.2 ∈ N → p.2 ∉ I := fun h => disjoint_right.mp hIN h
    have hxjI : p.1 ∈ J → p.1 ∉ I := fun h => disjoint_right.mp hIJ h
    have hyjI : p.2 ∈ J → p.2 ∉ I := fun h => disjoint_right.mp hIJ h
    have hxiN : p.1 ∈ I → p.1 ∉ N := fun h => disjoint_left.mp hIN h
    have hyiN : p.2 ∈ I → p.2 ∉ N := fun h => disjoint_left.mp hIN h
    have hxjN : p.1 ∈ J → p.1 ∉ N := fun h => disjoint_left.mp hJN h
    have hyjN : p.2 ∈ J → p.2 ∉ N := fun h => disjoint_left.mp hJN h
    have hxnJ : p.1 ∈ N → p.1 ∉ J := fun h => disjoint_right.mp hJN h
    have hynJ : p.2 ∈ N → p.2 ∉ J := fun h => disjoint_right.mp hJN h
    have hxiJ : p.1 ∈ I → p.1 ∉ J := fun h => disjoint_left.mp hIJ h
    have hyiJ : p.2 ∈ I → p.2 ∉ J := fun h => disjoint_left.mp hIJ h
    rcases hpart p.1 with hxi | hxj | hxn <;> rcases hpart p.2 with hyi | hyj | hyn
    all_goals first
      | have hg := hx hxi
      | have hg := hsym.trans (hy hyi)
      | skip
    all_goals try first
      | change adjacencyKernel W p.1 p.2 = (if p.2 ∈ N then 1 else 0) at hg
      | change adjacencyKernel W p.1 p.2 = (if p.1 ∈ N then 1 else 0) at hg
    all_goals clear hx hy hsym
    all_goals simp_all [B, K]
  have hswap : (∫ p in N ×ˢ J, K p ∂μ.prod μ) =
      ∫ p in J ×ˢ N, K p ∂μ.prod μ := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
    calc
      _ = ∫ p, K (p.2, p.1) ∂(μ.restrict N).prod (μ.restrict J) := by
        apply integral_congr_ae
        filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) (adjacencyKernel_symm W)] with p hp
        exact congrArg (fun x : ℝ => 1 - x) hp
      _ = _ := integral_prod_swap K
  have hi := integral_congr_ae he
  have ha1 := integral_add (((hBB.sub hJJ).add hJN').add hNJ) hNN
  have ha2 := integral_add ((hBB.sub hJJ).add hJN') hNJ
  have ha3 := integral_add (hBB.sub hJJ) hJN'
  have ha4 := integral_sub hBB hJJ
  simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3 ha4
  rw [ha1, ha2, ha3, ha4,
    integral_indicator (hB.prod hB), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_prod_prod, integral_indicator (hJ.prod hJ),
    integral_indicator (hJ.prod hN), integral_indicator (hN.prod hJ),
    integral_indicator (hN.prod hN), hswap] at hi
  have hmass : μ.real B = μ.real I + μ.real J := measureReal_union hIJ hJ
  have htotal : (∫ p, K p ∂μ.prod μ) = 1 - 2 * d := by
    rw [integral_sub (integrable_const 1) hG, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
    have he := hW.density_eq
    unfold density at he
    change (∫ p : Ω × Ω, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at he
    change _ = 1 - 2 * d
    linarith only [he]
  rw [htotal, hmass] at hi
  change 1 - 2 * d = (μ.real I + μ.real J) ^ 2 - _ + 2 * _ + _
  nlinarith only [hi]
theorem cusp_three_neighborhood_missing_square (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    (∫ p in S.rootNeighborhood i ×ˢ S.rootNeighborhood i,
      1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ) =
      ∫ p : Ω × Ω, (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
        (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ := by
  rw [← integral_indicator ((S.measurableSet_rootNeighborhood i).prod
    (S.measurableSet_rootNeighborhood i))]
  apply integral_congr_ae
  filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support] with p hp
  change adjacencyKernel W p.1 p.2 = _ at hp
  by_cases hx : p.1 ∈ S.rootNeighborhood i <;>
    by_cases hy : p.2 ∈ S.rootNeighborhood i <;>
    cases hg : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    simp [hx, hy, IndependentAtomCopy.missingBody, hp, hg]
theorem cusp_three_cross_missing_square (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    (∫ p in S.cuspThreeMissingRegion i ×ˢ S.rootNeighborhood i,
      1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ) =
      ∫ p : Ω × Ω, ((S.cuspThreeMissingRegion i ×ˢ S.rootNeighborhood i).indicator
        (fun p => if PhysicalRepresentative.adjacency W m p.1 p.2 then (0 : ℝ) else 1) p) ^ 2
        ∂μ.prod μ := by
  rw [← integral_indicator ((S.measurableSet_cuspThreeMissingRegion i).prod
    (S.measurableSet_rootNeighborhood i))]
  apply integral_congr_ae
  filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support] with p hp
  change adjacencyKernel W p.1 p.2 = _ at hp
  by_cases hx : p.1 ∈ S.cuspThreeMissingRegion i <;>
    by_cases hy : p.2 ∈ S.rootNeighborhood i <;>
    cases hg : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    simp [hx, hy, hp, hg]
theorem cusp_three_dispersed_missing_bound (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1))
    (hdispersed : (μ.real (S.cuspThreeMissingRegion i)) ^ 2 / 42 ≤
      (∫ p in S.cuspThreeMissingRegion i ×ˢ S.cuspThreeMissingRegion i,
        adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2) :
    let A := S.originalAtomMass i
    let t := μ.real (S.cuspThreeMissingRegion i)
    (∫ p : Ω × Ω, (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) <
        1 / 9 - (A + t) ^ 2 - t * (A + t) / 21 := by
  let A := S.originalAtomMass i
  let J := S.cuspThreeMissingRegion i
  let t := μ.real J
  let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
  let v := ∫ p in J ×ˢ S.rootNeighborhood i, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let H := ∫ p : Ω × Ω, (IndependentAtomCopy.missingBody
    (PhysicalRepresentative.adjacency W m) (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hA : 0 < A :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  obtain ⟨ht, _⟩ :=
    S.cusp_three_low_slope_missing_region i hdk hW hgap hglobal hell hpeak hnonuniv
  change 0 < t at ht
  change t ^ 2 / 42 ≤ z at hdispersed
  have hz : 0 < z := lt_of_lt_of_le (div_pos (sq_pos_of_pos ht) (by norm_num)) hdispersed
  have hreturn := (S.cusp_three_missing_return i hdk hW hgap hglobal hell hpeak hnonuniv).2.2.2.1 hz
  change 0 < _ ∧ (2 + A / t) * z < v at hreturn
  have hret := mul_lt_mul_of_pos_right hreturn.2 ht
  have hdiv : (A / t) * t = A := div_mul_cancel₀ A ht.ne'
  have hret' : (2 * t + A) * z < v * t := by
    nlinarith only [hret, congrArg (fun x : ℝ => x * z) hdiv]
  have hhole := S.cusp_three_missing_hole_inventory i hW hd hgap
  dsimp only at hhole
  rw [S.cusp_three_neighborhood_missing_square i hW hd hgap] at hhole
  change 1 - 2 * d = (A + t) ^ 2 - _ + 2 * v + H at hhole
  have hhole' : 1 / 9 = (A + t) ^ 2 - 2 * z + 2 * v + H := by
    dsimp [z]
    rw [hdk] at hhole
    linarith only [hhole]
  have hpaid := mul_nonneg (show 0 ≤ A + t by positivity)
    (sub_nonneg.mpr hdispersed)
  change H < 1 / 9 - (A + t) ^ 2 - t * (A + t) / 21
  have hstrict : t * H < t * (1 / 9 - (A + t) ^ 2 - t * (A + t) / 21) := by
    nlinarith only [hret', hpaid, congrArg (fun x : ℝ => t * x) hhole']
  exact (mul_lt_mul_iff_right₀ ht).mp hstrict
theorem cusp_three_dispersed_missing_bound_of_mass (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1))
    (hdispersed : (μ.real (S.cuspThreeMissingRegion i)) ^ 2 / 42 ≤
      (∫ p in S.cuspThreeMissingRegion i ×ˢ S.cuspThreeMissingRegion i,
        adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2)
    (hmass : 1 / 27 ≤ μ.real (S.cuspThreeMissingRegion i)) :
    let B := S.originalAtomMass i + μ.real (S.cuspThreeMissingRegion i)
    (∫ p : Ω × Ω, (IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m)
      (S.rootNeighborhood i)ᶜ p.1 p.2) ^ 2 ∂μ.prod μ) ≤ 1 / 9 - B ^ 2 - B / 567 := by
  have hstrict := S.cusp_three_dispersed_missing_bound i hdk hW hgap hglobal hell hpeak
    hnonuniv hdispersed
  have hB : 0 ≤ S.originalAtomMass i + μ.real (S.cuspThreeMissingRegion i) := by
    exact add_nonneg measureReal_nonneg measureReal_nonneg
  dsimp only at hstrict ⊢
  nlinarith only [hstrict, mul_nonneg hB (sub_nonneg.mpr hmass)]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeMissingEdgeCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
private theorem tupleCharge_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hsym : ∀ a b, Y a b = Y b a) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hsym y x, hsym z x, hsym z y]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
private theorem ae_pair_triangle (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hAm : Measurable (Function.uncurry A)) (hAs : ∀ x y, A x y = A y x)
    (hYm : Measurable (Function.uncurry Y)) (hYs : ∀ x y, Y x y = Y y x)
    (htest : FiniteArity.FeasibleOrder μ A Y 3) :
    ∀ᵐ q ∂μ.prod μ, ∀ᵐ z ∂μ, A q.1 q.2 = true → A q.1 z = true → A q.2 z = true →
      Y q.1 q.2 + Y q.1 z + Y q.2 z ≤ 1 := by
  have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
    (measurePreserving_finTwoArrow μ)
  have hvec (z : Ω) (q : Ω × Ω) :
      Fin.cons z ((MeasurableEquiv.finTwoArrow (α := Ω)).symm q) = ![z, q.1, q.2] := by
    ext k
    fin_cases k <;> rfl
  have hrooted : ∀ᵐ z ∂μ, ∀ᵐ q ∂μ.prod μ, A q.1 q.2 = true → A q.1 z = true →
      A q.2 z = true → Y q.1 q.2 + Y q.1 z + Y q.2 z ≤ 1 := by
    filter_upwards [FiniteArity.ae_root_sections μ 2 _ htest] with z hz
    filter_upwards [hmp.quasiMeasurePreserving.ae hz] with q hq hxy hxz hyz
    rw [hvec] at hq
    have hyx : A q.2 q.1 = true := (hAs q.2 q.1).trans hxy
    have hzx : A z q.1 = true := (hAs z q.1).trans hxz
    have hzy : A z q.2 = true := (hAs z q.2).trans hyz
    have hclique : FiniteArity.TupleClique A ![z, q.1, q.2] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hzx
      · exact hzy
      · exact hxz
      · exact absurd rfl hab
      · exact hxy
      · exact hyz
      · exact hyx
      · exact absurd rfl hab
    have hbound := hq hclique
    rw [tupleCharge_three Y z q.1 q.2 hYs, hYs z q.1, hYs z q.2] at hbound
    linarith only [hbound]
  have hpairA (f g : Ω × (Ω × Ω) → Ω) (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {w | A (f w) (g w) = true} :=
    (hAm.comp (hf.prodMk hg)) (measurableSet_singleton true)
  have hpairY (f g : Ω × (Ω × Ω) → Ω) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun w => Y (f w) (g w)) :=
    hYm.comp (hf.prodMk hg)
  have h0 : Measurable (fun w : Ω × (Ω × Ω) => w.1) := measurable_fst
  have h1 : Measurable (fun w : Ω × (Ω × Ω) => w.2.1) := measurable_snd.fst
  have h2 : Measurable (fun w : Ω × (Ω × Ω) => w.2.2) := measurable_snd.snd
  have hmeas : MeasurableSet {w : Ω × (Ω × Ω) | A w.2.1 w.2.2 = true →
      A w.2.1 w.1 = true → A w.2.2 w.1 = true →
        Y w.2.1 w.2.2 + Y w.2.1 w.1 + Y w.2.2 w.1 ≤ 1} :=
    (hpairA _ _ h1 h2).imp ((hpairA _ _ h1 h0).imp ((hpairA _ _ h2 h0).imp
      (measurableSet_le (((hpairY _ _ h1 h2).add (hpairY _ _ h1 h0)).add
        (hpairY _ _ h2 h0)) measurable_const)))
  exact (Measure.ae_ae_comm (p := fun (z : Ω) (q : Ω × Ω) => A q.1 q.2 = true →
    A q.1 z = true → A q.2 z = true → Y q.1 q.2 + Y q.1 z + Y q.2 z ≤ 1) hmeas).mp hrooted
private theorem integrable_shifted_row (x : Ω) :
    Integrable (shiftedKernel W m x) μ := by
  have hmeas : StronglyMeasurable (shiftedKernel W m x) := by
    exact (W.stronglyMeasurable_moment
      (continuous_shiftedColor m).measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hmeas.aestronglyMeasurable (3 + ‖m‖)
  exact Eventually.of_forall (fun z => by
    have h := norm_integral_le_of_norm_le_const (μ := W.kernel (x, z))
      (Filter.Eventually.of_forall (shiftedColor_norm_le m))
    simpa only [shiftedKernel, shiftedMoment, DecoratedKernel.moment,
      probReal_univ, mul_one] using h)
omit [IsProbabilityMeasure μ] in
private theorem shiftedKernel_eq_physical (x z : Ω)
    (hG : adjacencyKernel W x z =
      if PhysicalRepresentative.adjacency W m x z = true then 1 else 0)
    (hY : PhysicalRepresentative.charge W m x z = chargeKernel W x z) :
    shiftedKernel W m x z = if PhysicalRepresentative.adjacency W m x z = true then
      PhysicalRepresentative.charge W m x z - m else 0 := by
  have hs := shiftedMoment_eq W m (x, z)
  change shiftedKernel W m x z = chargeKernel W x z - m * adjacencyKernel W x z at hs
  rw [hs, hG, ← hY]
  cases ha : PhysicalRepresentative.adjacency W m x z
  · simp [PhysicalRepresentative.charge_zero_of_nonedge W m x z ha]
  · simp
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {d c : ℝ}
set_option maxHeartbeats 1050000 in
theorem cusp_three_missing_edge_charge_lt (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.cuspThreeMissingRegion i → p.2 ∈ S.cuspThreeMissingRegion i →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
        PhysicalRepresentative.charge W m p.1 p.2 < 4 / 21 := by
  let I := {x | S.ρ x = i.val}
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  obtain ⟨hslope, hfloor, _⟩ :=
    S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
  change 11 / 39 < μ.real I at hfloor
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨_, _, _, _, hmargin⟩ := hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal
  have hrow : 4 / 27 - 8 * m / 9 < 2 * (c - m * d) := by
    rw [hdk] at hmargin ⊢
    norm_num at hmargin
    linarith only [hmargin]
  have hs := hW.strict_gap_structure hd hgap
  have hcol : ∀ᵐ p ∂μ.prod μ, S.ρ p.2 = i.val → p.1 ∉ S.rootNeighborhood i →
      adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [adjacencyKernel_symm W,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (S.ae_original_root_adjacency i hW hd hgap)] with p hsym hp hz hx
    simpa [hx] using hsym.trans (hp hz)
  have hpair : ∀ᵐ p ∂μ.prod μ,
      (adjacencyKernel W p.1 p.2 = if A p.1 p.2 = true then 1 else 0) ∧
        Y p.1 p.2 = chargeKernel W p.1 p.2 ∧
        (S.ρ p.2 = i.val → p.1 ∉ S.rootNeighborhood i → adjacencyKernel W p.1 p.2 = 0) := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support, hcol] with p hG hY hz
    exact ⟨hG, hY, hz⟩
  have hsec := Measure.ae_ae_of_ae_prod hpair
  have htest := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
    hW.deterministic 3
  filter_upwards [ae_pair_triangle A Y (PhysicalRepresentative.measurable_adjacency W m)
      (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.measurable_charge W m)
      (PhysicalRepresentative.charge_symm W m) htest,
    Measure.quasiMeasurePreserving_fst.ae hsec, Measure.quasiMeasurePreserving_snd.ae hsec,
    Measure.quasiMeasurePreserving_fst.ae hW.stationary,
    Measure.quasiMeasurePreserving_snd.ae hW.stationary]
    with p htri hxsec hysec hxflat hyflat hxJ hyJ hxy
  by_contra hq
  have hq' : 4 / 21 ≤ Y p.1 p.2 := le_of_not_gt hq
  have hbound : ∀ᵐ z ∂μ, shiftedKernel W m p.1 z + shiftedKernel W m p.2 z ≤
      (-2 * m + 17 / 21) * (1 - I.indicator (fun _ => (1 : ℝ)) z) := by
    filter_upwards [htri, hxsec, hysec] with z hz hxz hyz
    rw [shiftedKernel_eq_physical p.1 z hxz.1 hxz.2.1,
      shiftedKernel_eq_physical p.2 z hyz.1 hyz.2.1]
    by_cases hzI : S.ρ z = i.val
    · have hxfalse : A p.1 z = false := by
        have hG := hxz.1
        rw [hxz.2.2 hzI hxJ.2] at hG
        cases ha : A p.1 z
        · rfl
        · change (0 : ℝ) = if A p.1 z = true then 1 else 0 at hG
          rw [ha] at hG
          norm_num at hG
      have hyfalse : A p.2 z = false := by
        have hG := hyz.1
        rw [hyz.2.2 hzI hyJ.2] at hG
        cases ha : A p.2 z
        · rfl
        · change (0 : ℝ) = if A p.2 z = true then 1 else 0 at hG
          rw [ha] at hG
          norm_num at hG
      have hzmem : z ∈ I := hzI
      change (if A p.1 z = true then Y p.1 z - m else 0) +
        (if A p.2 z = true then Y p.2 z - m else 0) ≤ _
      rw [hxfalse, hyfalse, indicator_of_mem hzmem]
      norm_num
    · have hznot : z ∉ I := hzI
      change (if A p.1 z = true then Y p.1 z - m else 0) +
        (if A p.2 z = true then Y p.2 z - m else 0) ≤ _
      rw [indicator_of_notMem hznot]
      have hYx := (PhysicalRepresentative.charge_mem_Icc W m p.1 z).2
      have hYy := (PhysicalRepresentative.charge_mem_Icc W m p.2 z).2
      change Y p.1 z ≤ 1 at hYx
      change Y p.2 z ≤ 1 at hYy
      have hlow := hslope.1
      cases ha : A p.1 z <;> cases hb : A p.2 z
      · norm_num
        linarith only [hlow]
      · norm_num
        linarith only [hlow, hYy]
      · norm_num
        linarith only [hlow, hYx]
      · have htriangle := hz hxy ha hb
        norm_num
        linarith only [htriangle, hq']
  have hMx := integrable_shifted_row (W := W) (m := m) p.1
  have hMy := integrable_shifted_row (W := W) (m := m) p.2
  have hcap : Integrable (fun z => (-2 * m + 17 / 21) *
      (1 - I.indicator (fun _ => (1 : ℝ)) z)) μ :=
    ((integrable_const 1).sub ((integrable_const 1).indicator hI)).const_mul _
  have hle := integral_mono_ae (hMx.add hMy) hcap hbound
  rw [integral_add' hMx hMy, integral_const_mul,
    integral_sub (integrable_const 1) ((integrable_const 1).indicator hI),
    integral_const, integral_indicator hI, setIntegral_const] at hle
  simp only [probReal_univ, smul_eq_mul, mul_one] at hle
  change (∫ y, shiftedKernel W m p.1 y ∂μ) = 2 * (c - m * d) at hxflat
  change (∫ y, shiftedKernel W m p.2 y ∂μ) = 2 * (c - m * d) at hyflat
  rw [hxflat, hyflat] at hle
  have hlow := hslope.1
  have hprod := mul_pos (by linarith only [hlow] : 0 < -2 * m + 17 / 21)
    (by linarith only [hfloor] : 0 < μ.real I - 11 / 39)
  nlinarith only [hle, hprod, hrow, hlow]
theorem cusp_three_missing_charge_le_edge_mass (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i) :
    (∫ p in S.cuspThreeMissingRegion i ×ˢ S.cuspThreeMissingRegion i,
      chargeKernel W p.1 p.2 ∂μ.prod μ) ≤
      8 / 21 * ((∫ p in S.cuspThreeMissingRegion i ×ˢ S.cuspThreeMissingRegion i,
        adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2) := by
  let J := S.cuspThreeMissingRegion i
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hJ : MeasurableSet J := S.measurableSet_cuspThreeMissingRegion i
  have hs := hW.strict_gap_structure hd hgap
  have hedge := S.cusp_three_missing_edge_charge_lt i hdk hW hgap hglobal hell hpeak
  have hpoint : ∀ᵐ p ∂(μ.prod μ).restrict (J ×ˢ J),
      chargeKernel W p.1 p.2 ≤ 4 / 21 * adjacencyKernel W p.1 p.2 := by
    filter_upwards [ae_restrict_of_ae hedge,
      ae_restrict_of_ae (PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support),
      ae_restrict_of_ae (PhysicalRepresentative.charge_ae_eq W m hs.strict_support),
      ae_restrict_mem (hJ.prod hJ)] with p hp hG hY hpJ
    change adjacencyKernel W p.1 p.2 = _ at hG
    rw [← hY, hG]
    cases ha : PhysicalRepresentative.adjacency W m p.1 p.2
    · simp [PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 ha]
    · have hlt := hp hpJ.1 hpJ.2 ha
      norm_num
      exact hlt.le
  have hY : Integrable (fun p : Ω × Ω => chargeKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (chargeKernel_measurable W)
      (chargeKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hmono := integral_mono_ae hY.integrableOn (hG.integrableOn.const_mul (4 / 21)) hpoint
  rw [integral_const_mul] at hmono
  change (∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂μ.prod μ) ≤
    8 / 21 * ((∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2)
  linarith only [hmono]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeSmallMissing
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_three_small_missing_of_nonpositive_body
    (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1))
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood i → p.2 ∈ S.rootNeighborhood i →
      PhysicalRepresentative.charge W m p.1 p.2 ≤ 0) : False := by
  let J := S.cuspThreeMissingRegion i
  let A := S.originalAtomMass i
  let t := μ.real J
  let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
  let v := ∫ p in J ×ˢ S.rootNeighborhood i, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let FJ := ∫ p in J ×ˢ J, shiftedKernel W m p.1 p.2 ∂μ.prod μ
  have hreturn := S.cusp_three_missing_return i hdk hW hgap hglobal hell hpeak hnonuniv
  change 0 ≤ z ∧ 0 ≤ FJ ∧ 0 < v - 2 * z ∧
    (0 < z → 0 < FJ ∧ (2 + A / t) * z < v) ∧
    (z = 0 → FJ = 0 ∧ 0 < v) ∧ FJ ≤ 2 * (1 - m) * z at hreturn
  obtain ⟨hz, _, _, hpositive, hzero, hcap⟩ := hreturn
  have hsign := S.cusp_three_missing_edit_sign i hdk hW hgap hglobal hell hpeak hnonuniv hbody
  change (5 / 6) * v - FJ + (-2 * m - 5 / 3) * z ≤ 0 at hsign
  by_cases hz0 : z = 0
  · obtain ⟨hFJ, hv⟩ := hzero hz0
    rw [hz0, hFJ] at hsign
    linarith only [hv, hsign]
  · have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    have hv := (hpositive hzpos).2
    obtain ⟨_, hfloor, _⟩ := S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
    obtain ⟨ht, _, _, hsmall, _⟩ :=
      S.cusp_three_low_slope_missing_region i hdk hW hgap hglobal hell hpeak hnonuniv
    change 0 < t at ht
    change t < 2 / 39 at hsmall
    change 11 / 39 < A at hfloor
    have hratio : 11 / 2 < A / t := (lt_div_iff₀ ht).mpr (by linarith only [hsmall, hfloor])
    have hpaid := mul_nonneg (by linarith only [hratio] : (0 : ℝ) ≤ A / t - 11 / 2) hz
    nlinarith only [hv, hpaid, hcap, hsign, hzpos]
theorem no_cusp_three_small_missing (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hsmall : μ.real (S.cuspThreeMissingRegion i) ≤ 2 * (c - m * d) + m) : False := by
  have hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1) :=
    fun huniv => S.no_cusp_three_low_slope_universal_peak i hdk hW hgap hglobal hell hpeak huniv
  have hbody := S.cusp_three_small_missing_body_nonpos i hdk hW hgap hglobal hell hpeak hsmall
  exact S.no_cusp_three_small_missing_of_nonpositive_body i hdk hW hgap hglobal hell hpeak hnonuniv hbody
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- BenchmarkCuspThreeDispersedComparison
section
noncomputable section
namespace Erdos1017.Benchmark
theorem cusp_three_right_tangent_bound {d : ℝ}
    (hd : d ∈ Set.Icc (4 / 9 : ℝ) (9 / 20)) :
    benchmark d ≤ 2 / 27 - (5 / 6) * (d - 4 / 9) := by
  have hband : d ∈ Set.Ioo (1 / 2 - epsilonStar) (1 / 2) := by
    constructor <;> linarith only [hd.1, hd.2, two_twenty_fifths_lt_epsilonStar]
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 2 * d by linarith only [hd.2])
  have hs0 := Real.sqrt_nonneg (1 - 2 * d)
  have hcell : Real.sqrt (1 - 2 * d) ∈
      Set.Icc (1 / (((2 : ℕ) : ℝ) + 2)) (1 / (((2 : ℕ) : ℝ) + 1)) := by
    constructor <;> norm_num <;> nlinarith only [hd.1, hd.2, hs, hs0]
  rw [(benchmark_split_eventually hband).eq_of_nhds, splitValue_on_cell 2 hcell]
  norm_num [splitPolynomial]
  nlinarith only [hs, sq_nonneg (3 * Real.sqrt (1 - 2 * d) - 1)]
theorem cusp_three_dispersed_body_ratio {A t z v L YJJ : ℝ}
    (hA : 11 / 39 < A) (ht : 0 < t) (hmass : A + t < 1 / 3)
    (hz : 0 ≤ z) (hreturn : (2 + A / t) * z < v)
    (hd : 4 / 9 + v - z ∈ Set.Icc (4 / 9 : ℝ) (9 / 20))
    (hcharge : YJJ ≤ (8 / 21) * z)
    (hvalue : 2 / 27 - YJJ / 2 - L / 2 ≤ benchmark (4 / 9 + v - z)) :
    (439 / 315) * v < L := by
  have hvt : (2 * t + A) * z < v * t := by
    have hscaled := mul_lt_mul_of_pos_right hreturn ht
    have hid : ((2 + A / t) * z) * t = (2 * t + A) * z := by
      field_simp
    rwa [hid] at hscaled
  have hmass' : 11 * t < 2 * A := by linarith only [hA, hmass]
  have hzv : 15 * z < 2 * v := by
    apply (mul_lt_mul_iff_left₀ ht).mp
    have hpositive := mul_nonneg (sub_pos.mpr hmass').le hz
    nlinarith only [hvt, hpositive]
  have hbenchmark := cusp_three_right_tangent_bound hd
  have hbody : (5 / 3) * v - (43 / 21) * z ≤ L := by
    linarith only [hvalue, hbenchmark, hcharge]
  linarith only [hzv, hbody]
end Erdos1017.Benchmark
end
end
-- SelectedCuspThreeDispersedMissing
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [MetricSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] in
theorem mixedSourceMissing_sq_eq_cross (S : SelectedHighLowStructure W m) (i : S.I) :
    (∫ p : Ω × Ω, (IndependentAtomCopy.mixedSourceMissing (PhysicalRepresentative.adjacency W m)
      (S.cuspThreeMissingRegion i) (S.rootNeighborhood i) p.1 p.2) ^ 2 ∂μ.prod μ) =
      ∫ p : Ω × Ω, ((S.cuspThreeMissingRegion i ×ˢ S.rootNeighborhood i).indicator
        (fun p => if PhysicalRepresentative.adjacency W m p.1 p.2 then (0 : ℝ) else 1) p) ^ 2
        ∂μ.prod μ := by
  congr 1
  funext p
  by_cases hx : p.1 ∈ S.cuspThreeMissingRegion i <;>
    by_cases hy : p.2 ∈ S.rootNeighborhood i <;>
    cases hg : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    simp [IndependentAtomCopy.mixedSourceMissing, Set.indicator, hx, hy, hg]
theorem no_cusp_three_dispersed_missing (S : SelectedHighLowStructure W m) (i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : -m < 1) (hpeak : S.IsCommonForwardPeak d c i)
    (hdispersed : (μ.real (S.cuspThreeMissingRegion i)) ^ 2 / 42 ≤
      (∫ p in S.cuspThreeMissingRegion i ×ˢ S.cuspThreeMissingRegion i,
        adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2) : False := by
  let J := S.cuspThreeMissingRegion i
  let N := S.rootNeighborhood i
  let A := S.originalAtomMass i
  let t := μ.real J
  let z := (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2
  let v := ∫ p in J ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let YJJ := ∫ p in J ×ˢ J, chargeKernel W p.1 p.2 ∂μ.prod μ
  let L := ∫ p : Ω × Ω, IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
    Nᶜ p.1 p.2 ∂μ.prod μ
  let H := ∫ p in N ×ˢ N, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  have hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1) :=
    fun huniv => S.no_cusp_three_low_slope_universal_peak i hdk hW hgap hglobal hell hpeak huniv
  obtain ⟨ht, _, hmass, htsmall, _⟩ :=
    S.cusp_three_low_slope_missing_region i hdk hW hgap hglobal hell hpeak hnonuniv
  change 0 < t at ht
  change A + t < 1 / 3 at hmass
  change t < 2 / 39 at htsmall
  obtain ⟨_, hA, _⟩ := S.cusp_three_low_slope_peak_bounds i hdk hW hgap hglobal hell hpeak
  change 11 / 39 < A at hA
  obtain ⟨_, _, _, _, hcontact⟩ := hW.cusp_contact_parameters 3 (by norm_num)
    (show d = (1 - 1 / (3 : ℝ) ^ 2) / 2 by norm_num [hdk]) hgap hglobal
  have hgamma : 1 / 27 < 2 * (c - m * d) + m := by
    norm_num at hcontact
    linarith only [hcontact, hell]
  have hgt : 2 * (c - m * d) + m < t := lt_of_not_ge
    (fun hsmall => S.no_cusp_three_small_missing i hdk hW hgap hglobal hell hpeak hsmall)
  change t ^ 2 / 42 ≤ z at hdispersed
  have hz : 0 < z := lt_of_lt_of_le (div_pos (sq_pos_of_pos ht) (by norm_num)) hdispersed
  have hreturn := S.cusp_three_missing_return i hdk hW hgap hglobal hell hpeak hnonuniv
  change 0 ≤ z ∧ _ ∧ 0 < v - 2 * z ∧ (0 < z → _ ∧ (2 + A / t) * z < v) ∧ _ at hreturn
  obtain ⟨_, _, hv2, hpositive, _⟩ := hreturn
  have hret := (hpositive hz).2
  have hhole := S.cusp_three_missing_hole_inventory i hW hd hgap
  change 1 - 2 * d = (A + t) ^ 2 - (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) +
    2 * v + H at hhole
  have hzint : (∫ p in J ×ˢ J, adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 2 * z := by
    dsimp only [z]
    ring
  rw [hzint] at hhole
  have hH0 : 0 ≤ H := by
    change 0 ≤ ∫ p in S.rootNeighborhood i ×ˢ S.rootNeighborhood i,
      1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    rw [S.cusp_three_neighborhood_missing_square i hW hd hgap]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hdint : 4 / 9 + v - z ∈ Icc (4 / 9 : ℝ) (9 / 20) := by
    rw [hdk] at hhole
    have hB : 112 / 351 < A + t := by linarith only [hA, hgamma, hgt]
    constructor
    · linarith only [hv2, hz]
    · nlinarith only [hhole, hH0, hB]
  have hcharge := S.cusp_three_missing_charge_le_edge_mass i hdk hW hgap hglobal hell hpeak
  change YJJ ≤ 8 / 21 * z at hcharge
  have hvalue := S.cusp_three_dispersed_edit_value i hdk hW hgap hglobal
  change 2 / 27 - YJJ / 2 - L / 2 ≤ benchmark (4 / 9 + v - z) at hvalue
  have hratio := Benchmark.cusp_three_dispersed_body_ratio hA ht hmass hz.le hret hdint
    hcharge hvalue
  have hHcap := S.cusp_three_dispersed_missing_bound_of_mass i hdk hW hgap hglobal hell hpeak
    hnonuniv hdispersed (by linarith only [hgamma, hgt])
  have hcross : (∫ p : Ω × Ω, (IndependentAtomCopy.mixedSourceMissing
      (PhysicalRepresentative.adjacency W m) J N p.1 p.2) ^ 2 ∂μ.prod μ) = v := by
    rw [S.mixedSourceMissing_sq_eq_cross i,
      ← S.cusp_three_cross_missing_square i hW hd hgap]
  refine S.cusp_three_dispersed_false i hdk hW hgap hglobal hell hpeak hmass.le hgt
    (by linarith only [htsmall, hgamma]) hHcap ?_ ?_
  · rw [hcross]
    linarith only [hv2, hz]
  · rw [hcross]
    exact hratio.le
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- BenchmarkCuspCap
section
noncomputable section
open Set
namespace Erdos1017.Benchmark
private theorem polynomial_cap (k j : ℕ) (hk : 4 ≤ k) (hjk : k ≤ j) {x : ℝ}
    (hx : x ∈ Icc (1 / ((j : ℝ) + 1)) (1 / (j : ℝ))) :
    2 * splitPolynomial j x - (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) * x ^ 2 ≤
      2 * (((k : ℝ) - 1) / (k : ℝ) ^ 3) -
        (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjk' : (k : ℝ) ≤ j := by exact_mod_cast hjk
  let L := 2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)
  let a := 1 / (k : ℝ)
  let y := 1 / (j : ℝ)
  let B := 2 * (2 * (j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) + L
  have hL : 0 ≤ L := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hk1
    have h₂ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ (k : ℝ) + 1)
    dsimp [L]
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have h₃ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hk4
    simp only [div_eq_mul_inv, one_mul] at h₂ h₃ ⊢
    linarith
  have hLj : L ≤ 2 - 2 / (j : ℝ) - 2 / ((j : ℝ) + 1) := by
    have h₁ := one_div_le_one_div_of_le hk0 hjk'
    have h₂ := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (by linarith : (k : ℝ) + 1 ≤ (j : ℝ) + 1)
    dsimp [L]
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ ⊢
    linarith
  have hy : 0 ≤ y := by positivity
  have hya : y ≤ a := one_div_le_one_div_of_le hk0 hjk'
  have hxa : x ≤ y := hx.2
  have hB : 0 ≤ B := add_nonneg (by positivity) hL
  have hbracket : 0 ≤ 4 / (j : ℝ) - B * (x + y) := by
    have he : 4 / (j : ℝ) - 2 * B * y =
        2 / (j : ℝ) * (2 - 2 / (j : ℝ) - 2 / ((j : ℝ) + 1) - L) := by
      dsimp [B, y]
      field_simp
      ring
    have hp := mul_nonneg (show 0 ≤ 2 / (j : ℝ) by positivity) (sub_nonneg.mpr hLj)
    rw [← he] at hp
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hxa)]
  have hcell : 2 * splitPolynomial j x - L * x ^ 2 ≤
      2 * splitPolynomial j y - L * y ^ 2 := by
    have he : (2 * splitPolynomial j y - L * y ^ 2) -
        (2 * splitPolynomial j x - L * x ^ 2) = (y - x) * (4 / (j : ℝ) - B * (x + y)) := by
      dsimp [splitPolynomial, B]
      field_simp
      ring
    rw [← sub_nonneg, he]
    exact mul_nonneg (sub_nonneg.mpr hxa) hbracket
  have hLa : 0 ≤ 2 - L - 3 * a := by
    have he : 2 - L - 3 * a = ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      dsimp [L, a]
      field_simp
      ring
    rw [he]
    apply div_nonneg _ (by positivity)
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hrecip : (2 - L) * y ^ 2 - 2 * y ^ 3 ≤ (2 - L) * a ^ 2 - 2 * a ^ 3 := by
    have hp : 0 ≤ (2 - L) * (a + y) - 2 * (a ^ 2 + a * y + y ^ 2) := by
      have h₁ := mul_nonneg hLa (show 0 ≤ a + y by positivity)
      have h₂ := mul_nonneg (sub_nonneg.mpr hya) (show 0 ≤ a + 2 * y by positivity)
      nlinarith
    have hmul := mul_nonneg (sub_nonneg.mpr hya) hp
    nlinarith
  have hjvalue : 2 * splitPolynomial j y - L * y ^ 2 = (2 - L) * y ^ 2 - 2 * y ^ 3 := by
    dsimp [splitPolynomial, y]
    field_simp
    ring
  have hkvalue : (2 - L) * a ^ 2 - 2 * a ^ 3 =
      2 * (((k : ℝ) - 1) / (k : ℝ) ^ 3) - L / (k : ℝ) ^ 2 := by
    dsimp [a]
    field_simp
    ring
  rw [hjvalue] at hcell
  exact hcell.trans (hrecip.trans_eq hkvalue)
theorem splitValue_le_cusp_cap (k : ℕ) (hk : 4 ≤ k) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / (k : ℝ))) :
    splitValue x ≤ ((k : ℝ) - 1) / (k : ℝ) ^ 3 +
      (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) * (x ^ 2 - 1 / (k : ℝ) ^ 2) / 2 := by
  have hk0 : (0 : ℝ) < k := by positivity
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have he : ((k : ℝ) - 1) / (k : ℝ) ^ 3 +
        (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) * ((0 : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2) / 2 =
        1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by field_simp; ring
    rw [he]
    simpa [splitValue] using (show (0 : ℝ) ≤ 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) by positivity)
  let j := ⌊1 / x⌋₊
  have hkj : k ≤ j := Nat.le_floor ((le_div_iff₀ hx0).mpr
    (by simpa only [mul_comm] using (le_div_iff₀ hk0).mp hx.2))
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hcell : x ∈ Icc (1 / ((j : ℝ) + 1)) (1 / (j : ℝ)) := by
    constructor
    · apply le_of_lt
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
      have h := (div_lt_iff₀ hx0).mp (Nat.lt_floor_add_one (1 / x))
      nlinarith
    · apply (le_div_iff₀ hj0).mpr
      have h := (le_div_iff₀ hx0).mp (Nat.floor_le (one_div_nonneg.mpr hx0.le))
      nlinarith
  have hvalue : splitValue x = splitPolynomial j x := by
    have hj1 : 1 ≤ j := by omega
    have hcell' : x ∈ Icc (1 / (((j - 1 : ℕ) : ℝ) + 2)) (1 / (((j - 1 : ℕ) : ℝ) + 1)) := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
      simpa only [sub_add_cancel, show (j : ℝ) - 1 + 2 = (j : ℝ) + 1 by ring] using hcell
    simpa only [Nat.sub_add_cancel hj1] using splitValue_on_cell (j - 1) hcell'
  rw [hvalue]
  have h := polynomial_cap k j hk hkj hcell
  linear_combination h / 2
end Erdos1017.Benchmark
end
end
-- MultipartiteCuspCap
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.MultipartiteClassMasses
open CappedModel
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
local instance cuspCapOptionMeasurable : MeasurableSpace (Option ι) := ⊤
theorem objective_le_cusp_cap (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i : ι) (hpos : 0 < classMass μ q i) (hmax : ∀ j, classMass μ q j ≤ classMass μ q i)
    (k : ℕ) (hk : 4 ≤ k) (hcap : classMass μ q i ≤ 1 / (k : ℝ)) :
    objective W ≤ ((k : ℝ) - 1) / (k : ℝ) ^ 3 +
      (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) *
        (1 - 2 * density W - 1 / (k : ℝ) ^ 2) / 2 := by
  have hcollision := objective_le_split_add_tail W hW q hq hsupport i hpos hmax
  have hcurve := Benchmark.splitValue_le_cusp_cap k hk ⟨hpos.le, hcap⟩
  have hmissing := one_sub_two_density_eq_tsum_classMass_sq W q hq hsupport
  have hsq := (classMass_sq_summable (μ := μ) q hq).le_tsum i (fun _ _ => sq_nonneg _)
  rw [← hmissing] at hsq
  have hL := Benchmark.split_cusp_lower_slope_ge_eleven_tenths k hk
  have hprod := mul_nonneg
    (show 0 ≤ (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)) - 1 by linarith)
    (sub_nonneg.mpr hsq)
  nlinarith
end Erdos1017.MultipartiteClassMasses
end
end
