import Conjectures.Erdos.P1017.Part029
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- ControlledDiffuseAtomization
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem diffuse_subset_collapsed_dust (S : SelectedHighLowStructure W m) :
    S.D ⊆ S.collapsedPartLabel ⁻¹' {none} := by
  intro x hx
  apply (HalfGraphMultipartite.collapsedLabel_eq_none_iff S.ρ S.I x).mpr
  intro hi
  exact Set.disjoint_left.mp (S.diffuse_disjoint_fiber ⟨S.ρ x, hi⟩) hx rfl
namespace IsFullForwardFlow
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem endpoint_diffuse_internal_charge (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (C : Set Ω) (hC : MeasurableSet C) (hCD : C ⊆ S.D) :
    (∫ p : Ω × Ω in C ×ˢ C, chargeKernel hq.endpoint p.1 p.2
      ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) =
      (∫ p : Ω × Ω in C ×ˢ C, shiftedKernel W m p.1 p.2
        ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) +
        m * ((missingFlowEndpointLaw μ q).real C) ^ 2 := by
  let := hq.endpoint_probability
  have hA : ∀ᵐ p ∂((missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)).restrict (C ×ˢ C),
      adjacencyKernel hq.endpoint p.1 p.2 = 1 := by
    filter_upwards [ae_restrict_of_ae (hq.endpoint_collapsed_support hW hd hgap),
      ae_restrict_mem (hC.prod hC)] with p hp hx
    have hn : S.collapsedPartLabel p.1 = none := S.diffuse_subset_collapsed_dust (hCD hx.1)
    rw [ite_eq_left (Or.inr hn)] at hp
    exact hp
  have heq : ∀ᵐ p ∂((missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)).restrict (C ×ˢ C),
      chargeKernel hq.endpoint p.1 p.2 = shiftedKernel W m p.1 p.2 + m := by
    filter_upwards [hA] with p hp
    have he := shiftedMoment_eq hq.endpoint m p
    change shiftedKernel W m p.1 p.2 =
      chargeKernel hq.endpoint p.1 p.2 - m * adjacencyKernel hq.endpoint p.1 p.2 at he
    rw [hp] at he
    linarith
  have hM : Integrable (fun p : Ω × Ω => shiftedKernel W m p.1 p.2)
      ((missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) :=
    integrable_bounded_moment hq.endpoint (shiftedColor m)
      (continuous_shiftedColor m).measurable.stronglyMeasurable (3 + ‖m‖) (shiftedColor_norm_le m)
  rw [integral_congr_ae heq, integral_add hM.restrict (integrable_const m),
    setIntegral_const, smul_eq_mul, measureReal_prod_prod]
  ring
theorem dust_atomization_budget_le (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (A : ℝ) (hAi : S.forwardClassMass q i = A)
    (hclasses : ∀ j, S.forwardClassMass q j ≤ A)
    (C : Set Ω) (hC : MeasurableSet C) (hCD : C ⊆ S.D)
    (b : ℝ) (hb : 0 < b) (hmass : (missingFlowEndpointLaw μ q).real C = b) (hbA : b ≤ A) :
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) ≤
      (2 + m) * A ^ 2 + m * b ^ 2 +
        ∫ p : Ω × Ω in C ×ˢ C, shiftedKernel W m p.1 p.2
          ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q) := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hCpos : 0 < (missingFlowEndpointLaw μ q) C := by
    have hp : 0 < (missingFlowEndpointLaw μ q).real C := by rw [hmass]; exact hb
    exact ENNReal.toReal_pos_iff.mp hp |>.1
  have hcost := DustAtomization.objective_sub_internal_le_sq hq.endpoint (hq.endpoint_fullFeasible hW.full)
    S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp) C hC hCpos
    (hCD.trans S.diffuse_subset_collapsed_dust) A hclasses (by rw [hmass]; exact hbA)
  have hmassProps := hq.classMass_properties
  have hsq : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hmassProps.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith [(hmassProps.1 j).1, (hmassProps.1 j).2])
  have hsingle := (hsq.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq
    (hq.missing_density_eq_classMass_sq hW hd hgap).symm
  rw [hAi] at hsingle
  have hneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hmul := mul_le_mul_of_nonpos_left hsingle hneg.le
  have hcharge := hq.endpoint_diffuse_internal_charge hW hd hgap C hC hCD
  rw [hmass] at hcharge
  have hbudget := hq.endpoint_budget hW
  nlinarith
end IsFullForwardFlow
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_controlled_diffuse_peak_atom (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      0 < μ.real {x | S.ρ x = i} ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      (∀ (u : Ω × Ω → ℝ), S.IsFullForwardFlow u →
        0 < S.forwardClassMass u i ∧
        ForwardPeak.massPeak (S.forwardClassMass u) = S.forwardClassMass u i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass u) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
        μ.real {x | S.ρ x = k} + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
          μ.real {x | S.ρ x = i} - forwardPeakGap d c m) ∧
      (∀ k : S.I, k ≠ i → (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.N) →
        μ.real {x | S.ρ x = k} ≤ μ.real {x | S.ρ x = i} - forwardPeakGap d c m) ∧
      ∀ b ∈ Ioc (0 : ℝ) (μ.real {x | S.ρ x = i}),
        0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x}) →
          2 * (c - m * d) + m ≤
            (2 + m) * (μ.real {x | S.ρ x = i}) ^ 2 + m * b ^ 2 := by
  obtain ⟨hΔ, i, q, hq, havoid, hside, hmass, hpeak, havoided, hhigh, hneutral⟩ :=
    S.exists_common_forward_peak_atom hW hd hgap
  have hApos : 0 < μ.real {x | S.ρ x = i} := hmass ▸ (hpeak q hq).1
  refine ⟨hΔ, i, hApos, hside, hpeak, hhigh, hneutral, ?_⟩
  intro b hb hpositive
  apply le_of_forall_pos_le_add
  intro ε hε
  have hscale : 0 < 8 * b := mul_pos (by norm_num) hb.1
  obtain ⟨C, J, θ, hC, hJ, hCp, hCD, hCH, hJL, hJI, hzero, hsmall, hθ, hu, hCb, hkeep⟩ :=
    hq.exists_selected_small_diffuse_rerouting hW hd hgap b (ε / (8 * b)) hb.1
      (div_pos hε hscale) hpositive
  let u := fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p
  have hstill : ∀ᵐ p ∂μ.prod μ, u p ≠ 0 → S.ρ p.1 ≠ i := hkeep i havoid
  have hAi := (havoided u hu hstill).1
  have hclasses : ∀ j, S.forwardClassMass u j ≤ μ.real {x | S.ρ x = i} := by
    intro j
    by_cases hj : j = i
    · subst j
      exact hAi.le
    · have hsep := (hpeak u hu).2.2 j hj
      rw [hAi] at hsep
      linarith
  have hbudget := hu.dust_atomization_budget_le hW hd hgap i _ hAi hclasses
    C hC hCD b hb.1 hCb hb.2
  have herror := hq.diffuse_endpoint_energy_le_flow_energy_add_error hW hd hgap
    C J hC hJ hCp hCD hCH hJL hJI hzero θ ⟨hθ.1.le, hθ.2.le⟩ b hCb
  rw [hu.endpoint_internal_kernel_integral (shiftedKernel W m) C hC] at hbudget
  have hsmall' : 8 * b * (μ.real C + ∫ x in C, MissingFlow.receipt μ q x ∂μ) < ε := by
    have h := mul_lt_mul_of_pos_left hsmall hscale
    exact h.trans_eq (mul_div_cancel₀ ε hscale.ne')
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- IndependentClassMissingMass
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.MultipartiteClassMasses
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
local instance : MeasurableSpace (Option ι) := ⊤
theorem tsum_classMass_sq_le_missing_density (W : CappedModel.Model Ω μ)
    (q : Ω → Option ι) (hq : Measurable q)
    (hzero : ∀ᵐ p ∂μ.prod μ, p ∈ independentPairs q →
      W.moment CappedColor.adjacency p = 0) :
    (∑' i, (classMass μ q i) ^ 2) ≤ 1 - 2 * CappedModel.density W := by
  have hmeas := independentPairs_measurable q hq
  have ha := CappedModel.integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  have hle : (∫ p, (independentPairs q).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤
      ∫ p, 1 - W.moment CappedColor.adjacency p ∂μ.prod μ := by
    apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator hmeas)
      ((integrable_const 1).sub ha)
    filter_upwards [hzero] with p hp
    change (independentPairs q).indicator (fun _ => (1 : ℝ)) p ≤
      1 - W.moment CappedColor.adjacency p
    by_cases h : p ∈ independentPairs q
    · simp only [indicator_of_mem h, hp h, sub_zero, le_refl]
    · simp only [indicator_of_notMem h]
      exact sub_nonneg.mpr (CappedModel.adjacency_moment_mem W p).2
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
    independentPairs_mass q hq, integral_sub (integrable_const 1) ha] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  unfold CappedModel.density
  linarith
end Erdos1017.MultipartiteClassMasses
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem originalAtomMass_sq_sum_le_missing_density (S : SelectedHighLowStructure W m) :
    (∑' i, (S.originalAtomMass i) ^ 2) ≤ 1 - 2 * density W := by
  let : Countable S.I := S.hI.to_subtype
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hz := HalfGraphMultipartite.ae_sameAtom_adjacency_zero
    (adjacencyKernel W) S.ρ S.hρ.measurable S.I S.hI
    (fun r hr => (S.hfibers r hr).2.2.1)
  have hzero : ∀ᵐ p ∂μ.prod μ,
      p ∈ MultipartiteClassMasses.independentPairs S.collapsedPartLabel →
        W.moment CappedColor.adjacency p = 0 := by
    filter_upwards [hz] with p hp hmem
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    rw [S.collapsedPartLabel_fiber i] at hi
    exact hp ⟨i.val, i.property, hi.1, hi.2⟩
  have h := MultipartiteClassMasses.tsum_classMass_sq_le_missing_density
    W S.collapsedPartLabel S.measurable_collapsedPartLabel hzero
  convert h using 1
  apply tsum_congr
  intro i
  rw [MultipartiteClassMasses.classMass, S.collapsedPartLabel_fiber i]
  rfl
theorem two_originalAtomMass_sq_le_missing_density (S : SelectedHighLowStructure W m)
    (i j : S.I) (hne : i ≠ j) :
    (S.originalAtomMass i) ^ 2 + (S.originalAtomMass j) ^ 2 ≤ 1 - 2 * density W := by
  let : Countable S.I := S.hI.to_subtype
  have hs : Summable (fun i => (S.originalAtomMass i) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ S.originalAtomMass_summable.2
    intro i
    have hn := S.originalAtomMass_summable.1 i
    have hb : S.originalAtomMass i ≤ 1 := measureReal_le_one
    nlinarith
  have h := Summable.sum_le_tsum (s := {i, j}) (fun k _ => sq_nonneg (S.originalAtomMass k)) hs
  simpa only [Finset.sum_pair hne] using h.trans S.originalAtomMass_sq_sum_le_missing_density
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- OriginalForwardPeakLargest
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem ae_atomMass_le_outsideSectionMass_on_missing (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (j : S.I) :
    ∀ᵐ x ∂μ, x ∈ KernelOperator.wholeFiberMissingSet S.ρ j →
      S.originalAtomMass j ≤ S.outsideSectionMass x := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    ((S.ae_kernel_eq_fiber_row j j.property).and hW.moment_mem)
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx hxN
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [hx] with y hy hyj
  have he : shiftedKernel W m y x = (j : Lp ℝ 2 μ) x := hy.1 hyj
  refine ⟨le_antisymm (he.trans_le hxN.2) hy.2.1, ?_⟩
  exact fun h => hxN.1 (h.symm.trans hyj)
theorem IsFullForwardFlow.ae_atom_source_mass_le_recipient_missing
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
    (hq : S.IsFullForwardFlow q) {d c : ℝ} (hW : FullStationaryClass d c W m) (j : S.I) :
    ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.2 = j →
      S.originalAtomMass j ≤ S.outsideSectionMass p.1 := by
  have hrows := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_kernel_eq_fiber_row j j.property)
  have hb := S.ae_atomMass_le_outsideSectionMass_on_missing hW j
  filter_upwards [hq.support, hrows, shiftedMoment_symm W m,
    Measure.quasiMeasurePreserving_fst.ae hb] with p hs hr hsym hb hq0 hyj
  apply hb
  have hz := (hs hq0).1
  refine ⟨fun he => hz.2 (he.trans hyj.symm), ?_⟩
  have he : shiftedKernel W m p.2 p.1 = (j : Lp ℝ 2 μ) p.1 := hr hyj
  have hzero : shiftedKernel W m p.2 p.1 = 0 := hsym.trans hz.1
  rw [← he, hzero]
theorem IsFullForwardFlow.ae_large_atom_recipients_diffuse
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
    (hq : S.IsFullForwardFlow q) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (i j : S.I) (Δ : ℝ) (hΔ : 0 < Δ)
    (hlarge : S.originalAtomMass i ≤ S.originalAtomMass j)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hhigh : ∀ k : S.I, k ≠ i →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
      S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
        S.originalAtomMass i - Δ) :
    ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.2 = j →
      p.1 ∈ S.D ∧ p.1 ∈ S.H ∧ S.originalAtomMass j ≤ S.outsideSectionMass p.1 := by
  let : Countable S.I := S.hI.to_subtype
  have hnot : ∀ᵐ p ∂μ.prod μ, ∀ k : S.I,
      q p ≠ 0 → S.ρ p.2 = j → S.ρ p.1 ≠ k := by
    rw [ae_all_iff]
    intro k
    by_cases hki : k = i
    · subst k
      exact havoid.mono (fun _ hp hq0 _ => hp hq0)
    rcases S.hfiberClass k k.property with hH | hL | hN
    · have hb := (ae_restrict_iff'
        (KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ k)).mp
        (S.ae_ownIndependentMass_le_missingRegion hW k k.property)
      have hsource := S.atom_receipt_sources k k.property q
        (hq.support.mono (fun _ hp hq0 => (hp hq0).1))
      filter_upwards [hsource, Measure.quasiMeasurePreserving_snd.ae hb]
        with p hp hb hq0 hyj hxk
      have hbound := hb (hp hxk hq0)
      rw [S.ownIndependentMass_eq_fiber j j.property p.2 hyj] at hbound
      have hcap := hhigh k hki hH
      have hnonneg := S.originalAtomMass_summable.1 k
      change S.originalAtomMass j ≤ _ at hbound
      linarith
    · have hL' := (ae_restrict_iff' (S.hfibers k k.property).1).mp hL
      filter_upwards [hq.support, Measure.quasiMeasurePreserving_fst.ae hL']
        with p hp hl hq0 _ hxk
      exact Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hp hq0).2.1 (hl hxk)
    · have hN' := (ae_restrict_iff' (S.hfibers k k.property).1).mp hN
      filter_upwards [hq.support, Measure.quasiMeasurePreserving_fst.ae hN']
        with p hp hn hq0 _ hxk
      exact Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 (hp hq0).2.1 (hn hxk)
  filter_upwards [hnot, hq.support, hq.ae_atom_source_mass_le_recipient_missing hW j]
    with p hn hs hm hq0 hyj
  refine ⟨?_, (hs hq0).2.1, hm hq0 hyj⟩
  rw [S.hDeq]
  intro hmem
  obtain ⟨r, hr⟩ := mem_iUnion.mp hmem
  obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
  exact hn ⟨r, hrI⟩ hq0 hyj hxr
theorem IsFullForwardFlow.positive_diffuse_high_of_large_low_atom
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
    (hq : S.IsFullForwardFlow q) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (i j : S.I) (Δ : ℝ) (hΔ : 0 < Δ)
    (hlarge : S.originalAtomMass i ≤ S.originalAtomMass j)
    (hjL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j}, x ∈ S.L)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hhigh : ∀ k : S.I, k ≠ i →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
      S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
        S.originalAtomMass i - Δ) :
    0 < μ (S.D ∩ S.H ∩ {x | S.originalAtomMass i ≤ S.outsideSectionMass x}) := by
  let C := S.D ∩ S.H ∩ {x | S.originalAtomMass i ≤ S.outsideSectionMass x}
  by_contra hpos
  have hnull : μ C = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hpos)
  have hnot : ∀ᵐ x ∂μ, x ∉ C := by
    rw [ae_iff]
    have he : {x | ¬x ∉ C} = C := by
      ext x
      simp only [mem_ofPred_eq, not_not]
    rw [he]
    exact hnull
  have hp := hq.ae_large_atom_recipients_diffuse hW i j Δ hΔ hlarge havoid hhigh
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hp
  have hnested := Measure.ae_ae_of_ae_prod hswap
  have hsupply := ae_restrict_of_ae (s := {x | S.ρ x = j}) hq.supply
  obtain ⟨y, hyj, hyL, hys, hyp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j j.property).2.1.ne'
    (hjL.and (hsupply.and (ae_restrict_of_ae hnested)))
  have hz : MissingFlow.supply μ q y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hyp, hnot] with x hx hxnot
    by_contra hne
    have hg := hx hne hyj
    exact hxnot ⟨⟨hg.1, hg.2.1⟩, hlarge.trans hg.2.2⟩
  rw [indicator_of_mem hyL] at hys
  linarith
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem controlled_diffuse_boundary (S : SelectedHighLowStructure W m)
    {d c A : ℝ} (hA : 0 < A)
    (hcontrolled : ∀ b ∈ Ioc (0 : ℝ) A,
      0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x}) →
        2 * (c - m * d) + m ≤ (2 + m) * A ^ 2 + m * b ^ 2)
    (hpositive : 0 < μ (S.D ∩ S.H ∩ {x | A ≤ S.outsideSectionMass x})) :
    2 * (c - m * d) + m ≤ 2 * (1 + m) * A ^ 2 := by
  have hclosed : IsClosed {b : ℝ |
      2 * (c - m * d) + m ≤ (2 + m) * A ^ 2 + m * b ^ 2} :=
    isClosed_le continuous_const (by fun_prop)
  have hsub : Ioo (0 : ℝ) A ⊆ {b : ℝ |
      2 * (c - m * d) + m ≤ (2 + m) * A ^ 2 + m * b ^ 2} := by
    intro b hb
    apply hcontrolled b ⟨hb.1, hb.2.le⟩
    apply hpositive.trans_le (measure_mono _)
    intro x hx
    exact ⟨hx.1, hb.2.trans_le hx.2⟩
  have hmem : A ∈ closure (Ioo (0 : ℝ) A) := by
    rw [closure_Ioo hA.ne]
    exact ⟨hA.le, le_rfl⟩
  have h := closure_minimal hsub hclosed hmem
  change 2 * (c - m * d) + m ≤ (2 + m) * A ^ 2 + m * A ^ 2 at h
  nlinarith
theorem low_atom_mass_lt_controlled_peak (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (hA : 0 < S.originalAtomMass i)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hhigh : ∀ k : S.I, k ≠ i →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
      S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
        S.originalAtomMass i - Δ)
    (hcontrolled : ∀ b ∈ Ioc (0 : ℝ) (S.originalAtomMass i),
      0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x}) →
        2 * (c - m * d) + m ≤ (2 + m) * (S.originalAtomMass i) ^ 2 + m * b ^ 2)
    (j : S.I) (hji : j ≠ i)
    (hjL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j}, x ∈ S.L) :
    S.originalAtomMass j < S.originalAtomMass i := by
  by_contra hlt
  have hlarge : S.originalAtomMass i ≤ S.originalAtomMass j := le_of_not_gt hlt
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hpositive := hq.positive_diffuse_high_of_large_low_atom hW i j Δ hΔ hlarge
    hjL havoid hhigh
  have hboundary := S.controlled_diffuse_boundary hA hcontrolled hpositive
  have hs := hW.strict_gap_structure hd hgap
  have hbase := Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩
  have hdelta : 0 < 2 * c - (1 - 2 * d) := by linarith
  by_cases hm : 1 + m ≤ 0
  · have hnonpos := mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg (S.originalAtomMass i))
    linarith [hs.gamma_pos]
  · have hmpos : 0 < 1 + m := lt_of_not_ge hm
    have hpairs := S.two_originalAtomMass_sq_le_missing_density i j hji.symm
    rw [hW.density_eq] at hpairs
    have hsq : 2 * (S.originalAtomMass i) ^ 2 ≤ 1 - 2 * d := by
      nlinarith [S.originalAtomMass_summable.1 j]
    have hmul := mul_le_mul_of_nonneg_left hsq hmpos.le
    nlinarith
private theorem positive_gap_of_summable_unique_max {ι : Type*}
    (a : ι → ℝ) (hsum : Summable a) (i : ι) (hi : 0 < a i)
    (hlt : ∀ j, j ≠ i → a j < a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, j ≠ i → a j ≤ a i - ε := by
  let f : {j : ι // j ≠ i} → ℝ := fun j => a j.val
  have hs : Summable f := hsum.subtype (fun j => j ≠ i)
  by_cases hpos : ∃ j, 0 < f j
  · obtain ⟨j, _, hmax⟩ := ForwardPeak.exists_positive_max_of_summable f hs hpos
    refine ⟨a i - a j.val, sub_pos.mpr (hlt j.val j.property), ?_⟩
    intro k hki
    have h := hmax ⟨k, hki⟩
    change a k ≤ a j.val at h
    linarith
  · refine ⟨a i, hi, ?_⟩
    intro j hji
    have h : a j ≤ 0 := le_of_not_gt (fun hj => hpos ⟨⟨j, hji⟩, hj⟩)
    linarith
theorem exists_unique_largest_original_forward_peak (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      0 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      (∀ (u : Ω × Ω → ℝ), S.IsFullForwardFlow u →
        0 < S.forwardClassMass u i ∧
        ForwardPeak.massPeak (S.forwardClassMass u) = S.forwardClassMass u i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass u) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i →
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H) →
        S.originalAtomMass k + μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) ≤
          S.originalAtomMass i - forwardPeakGap d c m) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ k : S.I, k ≠ i →
        S.originalAtomMass k ≤ S.originalAtomMass i - ε) ∧
      ∀ b ∈ Ioc (0 : ℝ) (S.originalAtomMass i),
        0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x}) →
          2 * (c - m * d) + m ≤
            (2 + m) * (S.originalAtomMass i) ^ 2 + m * b ^ 2 := by
  obtain ⟨hΔ, i, hA, hside, hpeak, hhigh, hneutral, hcontrolled⟩ :=
    S.exists_controlled_diffuse_peak_atom hW hd hgap
  have hlt : ∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i := by
    intro k hki
    rcases S.hfiberClass k k.property with hH | hL | hN
    · have hb := hhigh k hki hH
      have hn : 0 ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ k) := measureReal_nonneg
      change S.originalAtomMass k + _ ≤ S.originalAtomMass i - _ at hb
      linarith
    · exact S.low_atom_mass_lt_controlled_peak hW hd hgap i hA
        (forwardPeakGap d c m) hΔ hhigh hcontrolled k hki hL
    · have hb := hneutral k hki hN
      change S.originalAtomMass k ≤ S.originalAtomMass i - _ at hb
      linarith
  exact ⟨hΔ, i, hA, hside, hpeak, hhigh, hlt,
    positive_gap_of_summable_unique_max S.originalAtomMass S.originalAtomMass_summable.2 i hA hlt,
    hcontrolled⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedLowAtomReceivers
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
def lowAtomRecipientRegion (S : SelectedHighLowStructure W m) (i j : S.I) : Set Ω :=
  (S.H ∩ KernelOperator.wholeFiberMissingSet S.ρ j) \ {x | S.ρ x = i}
theorem measurableSet_lowAtomRecipientRegion (S : SelectedHighLowStructure W m) (i j : S.I) :
    MeasurableSet (S.lowAtomRecipientRegion i j) :=
  (S.hpartition.1.inter (KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ j)).diff
    (S.hfibers i i.property).1
theorem lowAtomRecipientRegion_rectangle (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (i j : S.I)
    (hjL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j}, x ∈ S.L) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.lowAtomRecipientRegion i j → S.ρ p.2 = j →
      p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L := by
  have hrows := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_kernel_eq_fiber_row j j.property)
  have hL := (ae_restrict_iff' (S.hfibers j j.property).1).mp hjL
  filter_upwards [hrows, shiftedMoment_symm W m, hW.moment_mem,
    Measure.quasiMeasurePreserving_snd.ae hL] with p hr hs hn hl hx hy
  have he : shiftedKernel W m p.1 p.2 = (j : Lp ℝ 2 μ) p.1 := hs.symm.trans (hr hy)
  have hz : shiftedKernel W m p.1 p.2 = 0 := le_antisymm (he.trans_le hx.1.2.2) hn.1
  exact ⟨⟨hz, fun h => hx.1.2.1 (h.trans hy)⟩, hx.1.1, hl hy⟩
theorem IsFullForwardFlow.positive_lowAtomRecipientRegion
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    (i j : S.I) (hjL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j}, x ∈ S.L)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    0 < μ (S.lowAtomRecipientRegion i j) := by
  have hrows := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_kernel_eq_fiber_row j j.property)
  have hsupport : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.2 = j →
      p.1 ∈ S.lowAtomRecipientRegion i j := by
    filter_upwards [hq.support, havoid, hrows, shiftedMoment_symm W m]
      with p hs ha hr hsym hq0 hy
    have hz := (hs hq0).1
    refine ⟨⟨(hs hq0).2.1, ⟨fun h => hz.2 (h.trans hy.symm), ?_⟩⟩, ha hq0⟩
    have he : (j : Lp ℝ 2 μ) p.1 = shiftedKernel W m p.2 p.1 := (hr hy).symm
    exact le_of_eq (he.trans (hsym.trans hz.1))
  by_contra hpos
  have hnull : μ (S.lowAtomRecipientRegion i j) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hpos)
  have hnot : ∀ᵐ x ∂μ, x ∉ S.lowAtomRecipientRegion i j := by
    rw [ae_iff]
    have he : {x | ¬x ∉ S.lowAtomRecipientRegion i j} = S.lowAtomRecipientRegion i j := by
      ext x
      simp only [mem_ofPred_eq, not_not]
    rw [he]
    exact hnull
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hsupport
  obtain ⟨y, hy, hyL, hys, hyp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j j.property).2.1.ne'
    (hjL.and ((ae_restrict_of_ae hq.supply).and
      (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hswap))))
  have hz : MissingFlow.supply μ q y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hyp, hnot] with x hx hn
    by_contra hne
    exact hn (hx hne hy)
  rw [indicator_of_mem hyL] at hys
  linarith
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem high_fiber_of_positive_high_subset (S : SelectedHighLowStructure W m)
    (k : S.I) (C : Set Ω) (hpos : 0 < μ C) (hCH : C ⊆ S.H)
    (hCk : C ⊆ {x | S.ρ x = k}) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H := by
  rcases S.hfiberClass k k.property with hH | hL | hN
  · exact hH
  · have hl := (ae_restrict_iff' (S.hfibers k k.property).1).mp hL
    obtain ⟨x, hx, hxl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae hl)
    exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hCH hx) (hxl (hCk hx)))
  · have hn := (ae_restrict_iff' (S.hfibers k k.property).1).mp hN
    obtain ⟨x, hx, hxn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae hn)
    exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 (hCH hx) (hxn (hCk hx)))
theorem IsFullForwardFlow.exists_low_atom_receiver
    {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (i j : S.I)
    (hjL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j}, x ∈ S.L)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    ∃ C : Set Ω, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ S.H ∧
      Disjoint C {x | S.ρ x = i} ∧
      ((∃ k : S.I, k ≠ i ∧ C ⊆ {x | S.ρ x = k} ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H)) ∨ C ⊆ S.D) ∧
      (∀ᵐ p ∂μ.prod μ, p.1 ∈ C → S.ρ p.2 = j →
        p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L) := by
  let : Countable S.I := S.hI.to_subtype
  let R := S.lowAtomRecipientRegion i j
  have hR := S.measurableSet_lowAtomRecipientRegion i j
  have hRp := hq.positive_lowAtomRecipientRegion i j hjL havoid
  have hRH : R ⊆ S.H := fun _ hx => hx.1.1
  have hRi : Disjoint R {x | S.ρ x = i} := Set.disjoint_left.mpr (fun _ hx hi => hx.2 hi)
  have hrect := S.lowAtomRecipientRegion_rectangle hW i j hjL
  by_cases hatom : ∃ k : S.I, 0 < μ (R ∩ {x | S.ρ x = k})
  · obtain ⟨k, hk⟩ := hatom
    let C := R ∩ {x | S.ρ x = k}
    have hCk : C ⊆ {x | S.ρ x = k} := inter_subset_right
    have hCR : C ⊆ R := inter_subset_left
    have hki : k ≠ i := by
      intro he
      obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hk.ne'
      exact hx.1.2 (he ▸ hx.2)
    refine ⟨C, hR.inter (S.hfibers k k.property).1, hk, hCR.trans hRH,
      hRi.mono_left hCR, Or.inl ⟨k, hki, hCk,
        S.high_fiber_of_positive_high_subset k C hk (hCR.trans hRH) hCk⟩, ?_⟩
    exact hrect.mono (fun _ hp hx hy => hp (hCR hx) hy)
  · have hnull (k : S.I) : μ (R ∩ {x | S.ρ x = k}) = 0 :=
      nonpos_iff_eq_zero.mp (le_of_not_gt (fun h => hatom ⟨k, h⟩))
    have hno : ∀ᵐ x ∂μ, ∀ k : S.I, x ∈ R → S.ρ x ≠ k := by
      apply ae_all_iff.mpr
      intro k
      rw [ae_iff]
      have he : {x | ¬(x ∈ R → S.ρ x ≠ k)} = R ∩ {x | S.ρ x = k} := by
        ext x
        simp only [mem_ofPred_eq, not_imp, not_not, mem_inter_iff]
      rw [he]
      exact hnull k
    have hRD : ∀ᵐ x ∂μ, x ∈ R → x ∈ S.D := by
      filter_upwards [hno] with x hx hxR
      rw [S.hDeq]
      intro hmem
      obtain ⟨r, hr⟩ := mem_iUnion.mp hmem
      obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
      exact hx ⟨r, hrI⟩ hxR hxr
    have heq : R =ᵐ[μ] R ∩ S.D := by
      filter_upwards [hRD] with x hx
      exact ⟨fun hr => ⟨hr, hx hr⟩, fun h => h.1⟩
    have hpos : 0 < μ (R ∩ S.D) := by rw [← measure_congr heq]; exact hRp
    refine ⟨R ∩ S.D, hR.inter S.hD, hpos, inter_subset_left.trans hRH,
      hRi.mono_left inter_subset_left, Or.inr inter_subset_right, ?_⟩
    exact hrect.mono (fun _ hp hx hy => hp hx.1 hy)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- FiniteSmallFlowRecipientSets
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem exists_disjoint_positive_small_subsets (n : ℕ) (B : Fin n → Set Ω)
    (hB : ∀ j, MeasurableSet (B j)) (hBpos : ∀ j, 0 < μ (B j))
    (f : Ω → ℝ) (hf : Integrable f μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Fin n → Set Ω, (∀ j, C j ⊆ B j) ∧
      (∀ j, MeasurableSet (C j)) ∧ (∀ j, 0 < μ.real (C j)) ∧
      Pairwise (Disjoint on C) ∧
      ∀ j, μ.real (C j) + (∫ x in C j, ‖f x‖ ∂μ) < ε := by
  induction n with
  | zero =>
    exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (fun j => μ.real (B j))
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
    have hkpos : 0 < μ.real (B k) :=
      ENNReal.toReal_pos (hBpos k).ne' (measure_ne_top _ _)
    obtain ⟨C₀, hC₀B, hC₀, hC₀pos, hC₀small⟩ := exists_positive_subset_mass_add_integral_lt
      (B 0) (hB 0) (hBpos 0) (fun x => ‖f x‖) hf.norm
      (min ε (μ.real (B k) / 2)) (lt_min hε (half_pos hkpos))
    have hmass : μ.real C₀ < μ.real (B k) := by
      have hn : 0 ≤ ∫ x in C₀, ‖f x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
      have hb := hC₀small.trans_le (min_le_right _ _)
      linarith
    have htailpos (j : Fin n) : 0 < μ (B j.succ \ C₀) := by
      have hlt : μ.real C₀ < μ.real (B j.succ) :=
        hmass.trans_le (hk j.succ (Finset.mem_univ _))
      have hdiff : 0 < μ.real (B j.succ \ C₀) :=
        (sub_pos.mpr hlt).trans_le (le_measureReal_sdiff (μ := μ))
      exact (ENNReal.toReal_pos_iff.mp hdiff).1
    obtain ⟨C', hsub, hmeas, hpos, hdis, hsmall⟩ := ih
      (fun j => B j.succ \ C₀) (fun j => (hB j.succ).diff hC₀) htailpos
    let C : Fin (n + 1) → Set Ω := Fin.cases C₀ C'
    refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero => exact hC₀B
      | succ j => exact (hsub j).trans sdiff_subset
    · intro j
      induction j using Fin.cases with
      | zero => exact hC₀
      | succ j => exact hmeas j
    · intro j
      induction j using Fin.cases with
      | zero => exact hC₀pos
      | succ j => exact hpos j
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact False.elim (hij rfl)
        | succ j =>
          exact Set.disjoint_left.mpr (fun x hx hy => (hsub j hy).2 hx)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          exact Set.disjoint_left.mpr (fun x hx hy => (hsub i hx).2 hy)
        | succ j => exact hdis (fun he => hij (congrArg Fin.succ he))
    · intro j
      induction j using Fin.cases with
      | zero => exact hC₀small.trans_le (min_le_left _ _)
      | succ j => exact hsmall j
theorem exists_disjoint_positive_small_flow_recipients
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (n : ℕ) (B : Fin n → Set Ω)
    (hB : ∀ j, MeasurableSet (B j)) (hBpos : ∀ j, 0 < μ (B j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Fin n → Set Ω, (∀ j, C j ⊆ B j) ∧
      (∀ j, MeasurableSet (C j)) ∧ (∀ j, 0 < μ.real (C j)) ∧
      Pairwise (Disjoint on C) ∧
      ∀ j, μ.real (C j) + (∫ x in C j, MissingFlow.receipt μ q x ∂μ) < ε := by
  have hf := (MissingFlow.integrable_marginals hq).1
  obtain ⟨C, hsub, hmeas, hpos, hdis, hsmall⟩ := exists_disjoint_positive_small_subsets
    n B hB hBpos (MissingFlow.receipt μ q) hf ε hε
  refine ⟨C, hsub, hmeas, hpos, hdis, ?_⟩
  intro j
  have hle : (∫ x in C j, MissingFlow.receipt μ q x ∂μ) ≤
      ∫ x in C j, ‖MissingFlow.receipt μ q x‖ ∂μ :=
    integral_mono hf.restrict hf.norm.restrict (fun x => by
      rw [Real.norm_eq_abs]
      exact le_abs_self _)
  linarith [hsmall j]
end Erdos1017.CappedModel
end
end
-- SelectedFiniteLowReceivers
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem exists_small_finite_low_receivers (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m) (i : S.I) {n : ℕ}
    (j : Fin n → S.I)
    (hjL : ∀ a, ∀ᵐ x ∂μ.restrict {x | S.ρ x = j a}, x ∈ S.L)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i) :
    ∃ κ : Fin n → Option S.I, ∀ ε > 0, ∃ C : Fin n → Set Ω,
      (∀ a, MeasurableSet (C a)) ∧ (∀ a, 0 < μ.real (C a)) ∧
      Pairwise (Disjoint on C) ∧
      (∀ a, μ.real (C a) + (∫ x in C a, MissingFlow.receipt μ q x ∂μ) < ε) ∧
      (∀ a, C a ⊆ S.H) ∧ (∀ a, Disjoint (C a) {x | S.ρ x = i}) ∧
      (∀ a, κ a = none → C a ⊆ S.D) ∧
      (∀ a k, κ a = some k → k ≠ i ∧ C a ⊆ {x | S.ρ x = k} ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H)) ∧
      (∀ a, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C a → S.ρ p.2 = j a →
        p ∈ actualZeroRelation W m S.ρ ∧ p.1 ∈ S.H ∧ p.2 ∈ S.L) := by
  choose B hB hBp hBH hBi hkind hrect using
    (fun a => hq.exists_low_atom_receiver hW i (j a) (hjL a) havoid)
  have hlabel (a : Fin n) : ∃ k : Option S.I,
      (k = none → B a ⊆ S.D) ∧
      (∀ r, k = some r → r ≠ i ∧ B a ⊆ {x | S.ρ x = r} ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = r}, x ∈ S.H)) := by
    rcases hkind a with ⟨k, hki, hBk, hkH⟩ | hBD
    · refine ⟨some k, ?_, ?_⟩
      · intro h
        cases h
      · intro r hr
        have he : k = r := Option.some.inj hr
        subst r
        exact ⟨hki, hBk, hkH⟩
    · refine ⟨none, fun _ => hBD, ?_⟩
      intro r hr
      cases hr
  choose κ hκD hκI using hlabel
  refine ⟨κ, ?_⟩
  intro ε hε
  obtain ⟨C, hCB, hC, hCp, hdis, hsmall⟩ :=
    exists_disjoint_positive_small_flow_recipients q hq.integrable n B hB hBp ε hε
  refine ⟨C, hC, hCp, hdis, hsmall, (fun a => (hCB a).trans (hBH a)),
    (fun a => (hBi a).mono_left (hCB a)), ?_, ?_, ?_⟩
  · intro a ha
    exact (hCB a).trans (hκD a ha)
  · intro a k hk
    obtain ⟨hki, hBk, hkH⟩ := hκI a k hk
    exact ⟨hki, (hCB a).trans hBk, hkH⟩
  · intro a
    exact (hrect a).mono (fun _ hp hx hy => hp (hCB a hx) hy)
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- FiniteFlowClassMasses
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1150000 in
theorem integral_receipt_finiteRedirect_ge_assigned {ι : Type*} {n : ℕ}
    (q : Ω × Ω → ℝ) (hq : Integrable q (μ.prod μ))
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (C P : Fin n → Set Ω)
    (hC : ∀ i, MeasurableSet (C i)) (hP : ∀ i, MeasurableSet (P i))
    (hpos : ∀ i, 0 < μ.real (C i)) (θ : Fin n → ℝ)
    (hdis : Pairwise (Disjoint on P)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (κ : Fin n → Option ι) (k : ι) (T : Set Ω)
    (hCT : ∀ i, κ i = some k → C i ⊆ T) :
    (∑ i, if κ i = some k then θ i * μ.real (P i) else 0) ≤
      ∫ x in T, receipt μ (finiteRedirect μ q C P θ) x ∂μ := by
  let f : Fin n → Ω → ℝ := fun i x =>
    if κ i = some k then (θ i * μ.real (P i)) * (C i).indicator (fun _ => 1 / μ.real (C i)) x
    else 0
  have hf (i : Fin n) : Integrable (f i) μ := by
    dsimp only [f]
    split_ifs
    · exact ((integrable_const (μ := μ) (1 / μ.real (C i))).indicator (hC i)).const_mul (θ i * μ.real (P i))
    · exact integrable_const (0 : ℝ)
  have hle : ∀ᵐ x ∂μ, (∑ i, f i x) ≤ receipt μ (finiteRedirect μ q C P θ) x := by
    have hr0 := (nonnegative_marginals
      ((retainedFiniteSources_bounds q hq0 P θ hdis hθ).mono (fun _ hp => hp.1))).1
    filter_upwards [receipt_finiteRedirect q hq C P hC hP θ, hr0] with x he hr
    rw [he]
    refine le_trans ?_ (le_add_of_nonneg_left hr)
    apply Finset.sum_le_sum
    intro i _
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (hθ i).1 measureReal_nonneg)
        (indicator_nonneg (fun _ _ => by positivity) x)
  have hb := integral_mono_ae (μ := μ.restrict T)
    (integrable_finsetSum _ (fun i _ => (hf i).restrict))
    ((integrable_marginals (integrable_finiteRedirect q hq C P hC hP θ)).1.restrict)
    (ae_restrict_of_ae hle)
  rw [integral_finsetSum _ (fun i _ => (hf i).restrict)] at hb
  have he (i : Fin n) : (∫ x in T, f i x ∂μ) =
      if κ i = some k then θ i * μ.real (P i) else 0 := by
    by_cases hi : κ i = some k
    · have hzero : ∀ x, x ∉ T → f i x = 0 := by
        intro x hx
        have hc : x ∉ C i := fun hc => hx (hCT i hi hc)
        simp only [f, hi, ↓reduceIte, indicator_of_notMem hc, mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      simp only [f, hi, ↓reduceIte]
      rw [integral_const_mul, integral_indicator (hC i), setIntegral_const,
        smul_eq_mul, mul_one_div, div_self (hpos i).ne', mul_one]
    · simp only [f, hi, ↓reduceIte, integral_zero]
  simpa only [he] using hb
end Erdos1017.MissingFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def keptAtomMass (S : SelectedHighLowStructure W m) (k : S.I) : ℝ :=
  if (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L) then 0 else S.originalAtomMass k
theorem keptAtomMass_nonnegative (S : SelectedHighLowStructure W m) (k : S.I) :
    0 ≤ S.keptAtomMass k := by
  unfold keptAtomMass
  split_ifs
  · exact le_rfl
  · exact S.originalAtomMass_summable.1 k
theorem keptAtomMass_le_original (S : SelectedHighLowStructure W m) (k : S.I) :
    S.keptAtomMass k ≤ S.originalAtomMass k := by
  unfold keptAtomMass
  split_ifs
  · exact S.originalAtomMass_summable.1 k
  · exact le_rfl
theorem keptAtomMass_sq_summable (S : SelectedHighLowStructure W m) :
    Summable (fun k => (S.keptAtomMass k) ^ 2) := by
  have hle (k : S.I) : (S.keptAtomMass k) ^ 2 ≤ S.originalAtomMass k := by
    have hnonneg := S.keptAtomMass_nonnegative k
    have hbound := S.keptAtomMass_le_original k
    have hmass : S.originalAtomMass k ≤ 1 := measureReal_le_one
    nlinarith
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle S.originalAtomMass_summable.2
namespace IsFullForwardFlow
variable {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem classMass_eq_original_add_receipt_nonlow (hq : S.IsFullForwardFlow q) (k : S.I)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∉ S.L) :
    S.forwardClassMass q k = S.originalAtomMass k +
      ∫ x in {x | S.ρ x = k}, MissingFlow.receipt μ q x ∂μ := by
  rw [S.forwardClassMass_eq_fiber]
  apply MissingFlow.endpoint_real_set_eq_add_receipt q hq.integrable hq.nonnegative
    hq.supply_le_one _ (S.hfibers k k.property).1
  filter_upwards [hq.supply, (ae_restrict_iff' (S.hfibers k k.property).1).mp hnonlow]
    with x hs hn hx
  rw [hs, indicator_of_notMem (hn hx)]
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem finite_classMass_ge_kept_add_sources (hq : S.IsFullForwardFlow q) {n : ℕ}
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (hpos : ∀ i, 0 < μ.real (C i))
    (θ : Fin n → ℝ) (hdis : Pairwise (Disjoint on P))
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (ht : S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ))
    (κ : Fin n → Option S.I)
    (hκ : ∀ i k, κ i = some k → θ i = 1 ∧ C i ⊆ {x | S.ρ x = k} ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H)) (k : S.I) :
    S.keptAtomMass k + (∑ i, if κ i = some k then μ.real (P i) else 0) ≤
      S.forwardClassMass (MissingFlow.finiteRedirect μ q C P θ) k := by
  by_cases hkL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L
  · have hnone (i : Fin n) : κ i ≠ some k := by
      intro hi
      have hkH := (hκ i k hi).2.2
      obtain ⟨x, _, hxH, hxL⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (S.hfibers k k.property).2.1.ne' (hkH.and hkL)
      exact Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxH hxL
    simp only [keptAtomMass, hkL, ↓reduceIte, hnone, Finset.sum_const_zero, add_zero]
    exact (ht.classMass_properties.1 k).1
  · have hnL : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∉ S.L := by
      rcases S.hfiberClass k k.property with hH | hL | hN
      · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
      · exact False.elim (hkL hL)
      · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
    rw [ht.classMass_eq_original_add_receipt_nonlow k hnL]
    simp only [keptAtomMass, hkL, ↓reduceIte]
    have hreceipt := MissingFlow.integral_receipt_finiteRedirect_ge_assigned q hq.integrable
      hq.nonnegative C P hC hP hpos θ hdis hθ κ k {x | S.ρ x = k}
      (fun i hi => (hκ i k hi).2.1)
    have hb : (∑ i, if κ i = some k then μ.real (P i) else 0) ≤
        ∫ x in {x | S.ρ x = k}, MissingFlow.receipt μ
          (MissingFlow.finiteRedirect μ q C P θ) x ∂μ := by
      convert hreceipt using 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [(hκ i k hi).1, one_mul]
      · rfl
    linarith
theorem finite_endpoint_square_reserve (hq : S.IsFullForwardFlow q) {n : ℕ}
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (hpos : ∀ i, 0 < μ.real (C i))
    (θ : Fin n → ℝ) (hdis : Pairwise (Disjoint on P))
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (ht : S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ))
    (κ : Fin n → Option S.I)
    (hκ : ∀ i k, κ i = some k → θ i = 1 ∧ C i ⊆ {x | S.ρ x = k} ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.H)) :
    (∑' k, (S.keptAtomMass k) ^ 2) +
        (∑ i, if κ i = none then 0 else (μ.real (P i)) ^ 2) ≤
      ∑' k, (S.forwardClassMass (MissingFlow.finiteRedirect μ q C P θ) k) ^ 2 := by
  have hbSum : Summable (fun k =>
      (S.forwardClassMass (MissingFlow.finiteRedirect μ q C P θ) k) ^ 2) := by
    have hp := ht.classMass_properties
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hp.2.1
    intro k
    have hk := hp.1 k
    nlinarith [hk.1, hk.2]
  apply FiniteReceiverReserve.tsum_square_ge_base_add_optional_sources
    S.keptAtomMass (S.forwardClassMass (MissingFlow.finiteRedirect μ q C P θ)) κ
    (fun i => μ.real (P i)) S.keptAtomMass_nonnegative (fun _ => measureReal_nonneg)
    S.keptAtomMass_sq_summable hbSum
  intro k
  convert hq.finite_classMass_ge_kept_add_sources C P hC hP hpos θ hdis hθ ht κ hκ k using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl
end IsFullForwardFlow
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- FiniteFlowEndpointRemainder
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.MissingFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def finiteEndpointRemainder {n : ℕ} (μ : Measure Ω) (q : Ω × Ω → ℝ)
    (C : Set Ω) (P : Fin n → Set Ω) (θ : Fin n → ℝ) : Ω → ℝ :=
  C.indicator (fun x => 1 + receipt μ (retainedFiniteSources q P θ) x)
theorem integrable_finiteEndpointRemainder {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (C : Set Ω) (P : Fin n → Set Ω)
    (hC : MeasurableSet C) (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ) :
    Integrable (finiteEndpointRemainder μ q C P θ) μ :=
  ((integrable_const 1).add
    (integrable_marginals (integrable_retainedFiniteSources q hq P hP θ)).1).indicator hC
theorem finiteEndpointRemainder_nonnegative {n : ℕ} (q : Ω × Ω → ℝ)
    (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p) (C : Set Ω) (P : Fin n → Set Ω)
    (θ : Fin n → ℝ) (hdis : Pairwise (Disjoint on P))
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, 0 ≤ finiteEndpointRemainder μ q C P θ x := by
  have hret := (retainedFiniteSources_bounds q hq0 P θ hdis hθ).mono (fun _ hp => hp.1)
  filter_upwards [(nonnegative_marginals hret).1] with x hx
  by_cases hC : x ∈ C
  · rw [finiteEndpointRemainder, indicator_of_mem hC]
    exact add_nonneg zero_le_one hx
  · rw [finiteEndpointRemainder, indicator_of_notMem hC]
theorem integral_finiteEndpointRemainder_le {n : ℕ} (q : Ω × Ω → ℝ)
    (hq : Integrable q (μ.prod μ)) (hq0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ q p)
    (C : Set Ω) (P : Fin n → Set Ω) (hC : MeasurableSet C)
    (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ)
    (hdis : Pairwise (Disjoint on P)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    (∫ x, finiteEndpointRemainder μ q C P θ x ∂μ) ≤
      μ.real C + ∫ x in C, receipt μ q x ∂μ := by
  have hle : ∀ᵐ x ∂μ, finiteEndpointRemainder μ q C P θ x ≤
      C.indicator (fun x => 1 + receipt μ q x) x := by
    filter_upwards [receipt_retainedFiniteSources_le q hq hq0 P hP θ hdis hθ] with x hx
    by_cases hCx : x ∈ C
    · simp only [finiteEndpointRemainder, indicator_of_mem hCx]
      linarith
    · simp only [finiteEndpointRemainder, indicator_of_notMem hCx, le_refl]
  have hb := integral_mono_ae (integrable_finiteEndpointRemainder q hq C P hC hP θ)
    (((integrable_const 1).add (integrable_marginals hq).1).indicator hC) hle
  rw [integral_indicator hC] at hb
  change (∫ x, finiteEndpointRemainder μ q C P θ x ∂μ) ≤
    (∫ x in C, 1 + receipt μ q x ∂μ) at hb
  rw [integral_add (integrable_const 1) (integrable_marginals hq).1.restrict,
    setIntegral_const, smul_eq_mul, mul_one] at hb
  exact hb
end Erdos1017.MissingFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem finite_endpoint_density_decomposition (hq : S.IsFullForwardFlow q) {n : ℕ}
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ)
    (ht : S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ))
    (i : Fin n) (hCH : C i ⊆ S.H) (hdis : ∀ j, j ≠ i → Disjoint (C i) (C j)) :
    (C i).indicator (integrableTiltWeight
      (MissingFlow.direction μ (MissingFlow.finiteRedirect μ q C P θ)) 1) =ᵐ[μ]
      fun x => (θ i * μ.real (P i)) * (C i).indicator (fun _ => 1 / μ.real (C i)) x +
        MissingFlow.finiteEndpointRemainder μ q (C i) P θ x := by
  filter_upwards [ht.supply, MissingFlow.receipt_finiteRedirect q hq.integrable C P hC hP θ]
    with x hs hrec
  by_cases hx : x ∈ C i
  · have hnL : x ∉ S.L := fun hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hCH hx) hL
    have hsum : (∑ j, (θ j * μ.real (P j)) *
        (C j).indicator (fun _ => 1 / μ.real (C j)) x) =
        (θ i * μ.real (P i)) * (1 / μ.real (C i)) := by
      rw [Finset.sum_eq_single i]
      · rw [indicator_of_mem hx]
      · intro j _ hji
        have hj : x ∉ C j := fun hj => Set.disjoint_left.mp (hdis j hji) hx hj
        simp only [indicator_of_notMem hj, mul_zero]
      · simp
    simp only [indicator_of_mem hx, integrableTiltWeight, one_mul,
      MissingFlow.direction, MissingFlow.finiteEndpointRemainder, hs,
      indicator_of_notMem hnL, sub_zero, hrec, hsum]
    ring
  · simp only [MissingFlow.finiteEndpointRemainder, indicator_of_notMem hx, mul_zero, add_zero]
set_option maxHeartbeats 1150000 in
theorem finite_endpoint_mass_split (hq : S.IsFullForwardFlow q) {n : ℕ}
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ)
    (ht : S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ))
    (i : Fin n) (hpos : 0 < μ.real (C i)) (hCH : C i ⊆ S.H)
    (hdis : ∀ j, j ≠ i → Disjoint (C i) (C j)) :
    (missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ)).real (C i) =
      θ i * μ.real (P i) + ∫ x, MissingFlow.finiteEndpointRemainder μ q (C i) P θ x ∂μ := by
  let v := MissingFlow.direction μ (MissingFlow.finiteRedirect μ q C P θ)
  have hv := MissingFlow.integrable_direction ht.integrable
  change (weightedMeasure (μ := μ) (integrableTiltWeight v 1)).real (C i) = _
  rw [weightedMeasure_real_set _ (integrableTiltWeight_integrable v hv 1)
    (integrableTiltWeight_nonnegative v
      (MissingFlow.direction_ge_neg_one ht.nonnegative ht.supply_le_one) 1 ⟨by norm_num, le_rfl⟩)
      (C i) (hC i), ← integral_indicator (hC i),
    integral_congr_ae (hq.finite_endpoint_density_decomposition C P hC hP θ ht i hCH hdis),
    integral_add (((integrable_const _).indicator (hC i)).const_mul _)
      (MissingFlow.integrable_finiteEndpointRemainder q hq.integrable (C i) P (hC i) hP θ),
    integral_const_mul, integral_indicator (hC i), setIntegral_const, smul_eq_mul,
    mul_one_div, div_self hpos.ne', mul_one]
theorem finite_endpoint_energy_remainder_bound (hq : S.IsFullForwardFlow q) {n : ℕ}
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (θ : Fin n → ℝ)
    (hPdis : Pairwise (Disjoint on P)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (ht : S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ))
    (i : Fin n) (hpos : 0 < μ.real (C i)) (hCH : C i ⊆ S.H)
    (hdis : ∀ j, j ≠ i → Disjoint (C i) (C j)) :
    KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        ((C i).indicator (integrableTiltWeight
          (MissingFlow.direction μ (MissingFlow.finiteRedirect μ q C P θ)) 1)) ≤
      (θ i * μ.real (P i)) ^ 2 * KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        ((C i).indicator (fun _ => 1 / μ.real (C i))) +
      8 * (missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ)).real (C i) *
        (μ.real (C i) + ∫ x in C i, MissingFlow.receipt μ q x ∂μ) := by
  let ρ := (C i).indicator (fun _ => 1 / μ.real (C i))
  let w := MissingFlow.finiteEndpointRemainder μ q (C i) P θ
  have hρ : Integrable ρ μ := (integrable_const _).indicator (hC i)
  have hρ0 : ∀ᵐ x ∂μ, 0 ≤ ρ x := Eventually.of_forall
    (fun x => indicator_nonneg (fun _ _ => by positivity) x)
  have hmean : (∫ x, ρ x ∂μ) = 1 := by
    rw [integral_indicator (hC i), setIntegral_const, smul_eq_mul, mul_one_div, div_self hpos.ne']
  have hw := MissingFlow.integrable_finiteEndpointRemainder q hq.integrable (C i) P (hC i) hP θ
  have hw0 := MissingFlow.finiteEndpointRemainder_nonnegative q hq.nonnegative (C i) P θ hPdis hθ
  have hB : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hW.moment_mem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_of_nonneg hp.1]
    exact hp.2
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hp => hp.symm)
  have hb := KernelOperator.kernelEnergy_add_remainder_le (shiftedKernel W m)
    (by norm_num : (0 : ℝ) ≤ 4) (shiftedKernel_measurable W m) hB hsym ρ w hρ hw hρ0 hw0
    hmean (θ i * μ.real (P i)) (mul_nonneg (hθ i).1 measureReal_nonneg)
  rw [← hq.finite_endpoint_mass_split C P hC hP θ ht i hpos hCH hdis] at hb
  have hsmall := MissingFlow.integral_finiteEndpointRemainder_le q hq.integrable hq.nonnegative
    (C i) P (hC i) hP θ hPdis hθ
  have herror := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ 8 * (missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ)).real (C i)
      by positivity)
  rw [KernelOperator.kernelEnergy_congr_ae (shiftedKernel W m)
    (hq.finite_endpoint_density_decomposition C P hC hP θ ht i hCH hdis)]
  dsimp only [ρ, w] at hb
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- CappedFiniteDustAtomization
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.FiniteDustAtomization
open MultipartiteDustAtomization
local instance {α : Type*} : MeasurableSpace (Option α) := ⊤
private def stepEquiv (ι : Type*) (n : ℕ) : (ι ⊕ Unit) ⊕ Fin n ≃ ι ⊕ Fin (n + 1) where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr _) => .inr 0
    | .inr k => .inr k.succ
  invFun
    | .inl i => .inl (.inl i)
    | .inr k => Fin.cases (.inl (.inr ())) (fun j => .inr j) k
  left_inv := by
    intro x
    rcases x with (i | u) | k
    · rfl
    · cases u
      rfl
    · rfl
  right_inv := by
    intro x
    cases x with
    | inl i => rfl
    | inr k =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k => rfl
private theorem mapped_fiber {α β Ω : Type*} (e : α ≃ β)
    (q : Ω → Option α) (j : β) :
    (fun x => (q x).map e) ⁻¹' {some j} = q ⁻¹' {some (e.symm j)} := by
  ext x
  cases h : q x with
  | none => simp [h]
  | some i => simp [h, Equiv.eq_symm_apply]
private theorem mapped_none {α β Ω : Type*} (e : α ≃ β) (q : Ω → Option α) :
    (fun x => (q x).map e) ⁻¹' {none} = q ⁻¹' {none} := by
  ext x
  cases h : q x <;> simp [h]
private theorem mapped_support {α β Ω : Type*} (e : α ≃ β)
    (q : Ω → Option α) (x y : Ω) :
    ((q x).map e ≠ (q y).map e ∨ (q x).map e = none) ↔
      (q x ≠ q y ∨ q x = none) := by
  cases hx : q x <;> cases hy : q y <;> simp
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν]
theorem exists_model (W : Model Ω ν) (hW : FullFeasible W)
    (labels : Ω → Option ι) (hlabels : Measurable labels)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if labels p.1 ≠ labels p.2 ∨ labels p.1 = none then 1 else 0)
    (n : ℕ) (C : Fin n → Set Ω)
    (hC : ∀ j, MeasurableSet (C j)) (hCpos : ∀ j, 0 < ν (C j))
    (hdisjoint : Pairwise (Disjoint on C))
    (hCdust : ∀ j, C j ⊆ labels ⁻¹' {none}) :
    ∃ (V : Model Ω ν) (q : Ω → Option (ι ⊕ Fin n)),
      FullFeasible V ∧ Measurable q ∧
      (∀ i, q ⁻¹' {some (.inl i)} = labels ⁻¹' {some i}) ∧
      (∀ j, q ⁻¹' {some (.inr j)} = C j) ∧
      q ⁻¹' {none} = labels ⁻¹' {none} \ ⋃ j, C j ∧
      (∀ᵐ p ∂ν.prod ν, V.moment CappedColor.adjacency p =
        if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0) ∧
      (∀ᵐ p ∂ν.prod ν, (∀ j, p.1 ∉ C j) → (∀ j, p.2 ∉ C j) →
        chargeKernel V p.1 p.2 = chargeKernel W p.1 p.2) ∧
      density V = density W - (∑ j, (ν.real (C j)) ^ 2) / 2 ∧
      objective V = objective W -
        (∑ j, ∫ p in (C j) ×ˢ (C j), chargeKernel W p.1 p.2 ∂ν.prod ν) / 2 := by
  induction n generalizing ι W with
  | zero =>
    let q : Ω → Option (ι ⊕ Fin 0) := fun x => (labels x).map Sum.inl
    have hq : Measurable q :=
      (measurable_of_countable (Option.map (Sum.inl : ι → ι ⊕ Fin 0))).comp hlabels
    refine ⟨W, q, hW, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      ext x
      cases hx : labels x <;> simp [q, hx]
    · intro j
      exact Fin.elim0 j
    · ext x
      cases hx : labels x <;> simp [q, hx]
    · filter_upwards [hA] with p hp
      convert hp using 1
      cases hx : labels p.1 <;> cases hy : labels p.2 <;> simp [q, hx, hy]
    · exact Eventually.of_forall (fun _ _ _ => rfl)
    · simp
    · simp
  | succ n ih =>
    obtain ⟨U, hU, hUA, hUY, hUd, hUc⟩ := DustAtomization.exists_model
      W hW labels hlabels hA (C 0) (hC 0) (hCpos 0) (hCdust 0)
    let firstLabels := atomizedLabels labels (C 0)
    have hfirst : Measurable firstLabels :=
      measurable_atomizedLabels labels hlabels (C 0) (hC 0)
    have htailDust : ∀ j : Fin n, C j.succ ⊆ firstLabels ⁻¹' {none} := by
      intro j x hx
      rw [atomized_dust_fiber]
      exact ⟨hCdust j.succ hx, fun hz =>
        Set.disjoint_left.mp (hdisjoint (Fin.succ_ne_zero j)) hx hz⟩
    have htailDisjoint : Pairwise (Disjoint on fun j : Fin n => C j.succ) :=
      fun i j hij => hdisjoint (fun he => hij (Fin.succ_injective _ he))
    obtain ⟨V, q₀, hV, hq₀, hOld, hNew, hDust, hVA, hVY, hVd, hVc⟩ :=
      ih U hU firstLabels hfirst
        (by
          filter_upwards [] with p
          have hp := hUA p
          split_ifs at hp ⊢ <;> exact hp)
        (fun j => C j.succ) (fun j => hC j.succ) (fun j => hCpos j.succ)
        htailDisjoint htailDust
    let e := stepEquiv ι n
    let q : Ω → Option (ι ⊕ Fin (n + 1)) := fun x => (q₀ x).map e
    have hq : Measurable q := (measurable_of_countable (Option.map e)).comp hq₀
    have hzeroOutside : ∀ᵐ p ∂ν.prod ν,
        p.1 ∉ C 0 → p.2 ∉ C 0 → chargeKernel U p.1 p.2 = chargeKernel W p.1 p.2 := by
      filter_upwards [hUY] with p hp hx hy
      exact hp.trans (atomizedCharge_outside (C 0) _ hx hy)
    have hIntegral (j : Fin n) :
        (∫ p in (C j.succ) ×ˢ (C j.succ), chargeKernel U p.1 p.2 ∂ν.prod ν) =
          ∫ p in (C j.succ) ×ˢ (C j.succ), chargeKernel W p.1 p.2 ∂ν.prod ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hzeroOutside,
        ae_restrict_mem ((hC j.succ).prod (hC j.succ))] with p hp hpC
      have hdis := hdisjoint (Fin.succ_ne_zero j)
      exact hp (fun hx => Set.disjoint_left.mp hdis hpC.1 hx)
        (fun hy => Set.disjoint_left.mp hdis hpC.2 hy)
    refine ⟨V, q, hV, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [show q = fun x => (q₀ x).map e from rfl, mapped_fiber]
      change q₀ ⁻¹' {some (.inl (.inl i))} = _
      rw [hOld, atomized_old_fiber labels (C 0) (hCdust 0)]
    · intro j
      induction j using Fin.cases with
      | zero =>
        rw [show q = fun x => (q₀ x).map e from rfl, mapped_fiber]
        change q₀ ⁻¹' {some (.inl (.inr ()))} = _
        rw [hOld, atomized_new_fiber]
      | succ j =>
        rw [show q = fun x => (q₀ x).map e from rfl, mapped_fiber]
        exact hNew j
    · rw [show q = fun x => (q₀ x).map e from rfl, mapped_none, hDust,
        atomized_dust_fiber]
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, not_exists]
      constructor
      · rintro ⟨⟨hx, hzero⟩, htail⟩
        exact ⟨hx, fun j => Fin.cases hzero htail j⟩
      · rintro ⟨hx, hall⟩
        exact ⟨⟨hx, hall 0⟩, fun j => hall j.succ⟩
    · filter_upwards [hVA] with p hp
      have he := mapped_support e q₀ p.1 p.2
      change (_ ≠ _ ∨ _ = none) ↔ (q₀ p.1 ≠ q₀ p.2 ∨ q₀ p.1 = none) at he
      by_cases h : q₀ p.1 ≠ q₀ p.2 ∨ q₀ p.1 = none
      · have hnew : q p.1 ≠ q p.2 ∨ q p.1 = none := he.mpr h
        simpa only [h, hnew, ↓reduceIte] using hp
      · have hnew : ¬(q p.1 ≠ q p.2 ∨ q p.1 = none) := fun hn => h (he.mp hn)
        simpa only [h, hnew, ↓reduceIte] using hp
    · filter_upwards [hVY, hzeroOutside] with p hv hu hx hy
      exact (hv (fun j => hx j.succ) (fun j => hy j.succ)).trans (hu (hx 0) (hy 0))
    · rw [hVd, hUd, Fin.sum_univ_succ]
      ring
    · simp_rw [hIntegral] at hVc
      rw [hVc, hUc, Fin.sum_univ_succ]
      ring
variable [StandardBorelSpace Ω] [NullSingletonClass ν]
theorem objective_sub_sum_internal_le_sq (W : Model Ω ν) (hW : FullFeasible W)
    (labels : Ω → Option ι) (hlabels : Measurable labels)
    (hA : ∀ᵐ p ∂ν.prod ν, W.moment CappedColor.adjacency p =
      if labels p.1 ≠ labels p.2 ∨ labels p.1 = none then 1 else 0)
    (n : ℕ) (C : Fin n → Set Ω)
    (hC : ∀ j, MeasurableSet (C j)) (hCpos : ∀ j, 0 < ν (C j))
    (hdisjoint : Pairwise (Disjoint on C))
    (hCdust : ∀ j, C j ⊆ labels ⁻¹' {none}) (A : ℝ)
    (hclasses : ∀ i, MultipartiteClassMasses.classMass ν labels i ≤ A)
    (hCA : ∀ j, ν.real (C j) ≤ A) :
    objective W -
      (∑ j, ∫ p in (C j) ×ˢ (C j), chargeKernel W p.1 p.2 ∂ν.prod ν) / 2 ≤ A ^ 2 := by
  obtain ⟨V, q, hV, hq, hOld, hNew, _, hVA, _, _, hVc⟩ :=
    exists_model W hW labels hlabels hA n C hC hCpos hdisjoint hCdust
  have hparts : ∀ k, MultipartiteClassMasses.classMass ν q k ≤ A := by
    intro k
    cases k with
    | inl i => simpa only [MultipartiteClassMasses.classMass, hOld] using hclasses i
    | inr j => simpa only [MultipartiteClassMasses.classMass, hNew] using hCA j
  have h := MultipartiteClassMasses.objective_le_class_bound_sq V hV q hq
    (by
      filter_upwards [hVA] with p hp
      split_ifs at hp ⊢ <;> exact hp) A hparts
  rwa [hVc] at h
end Erdos1017.CappedModel.FiniteDustAtomization
end
end
-- FiniteDiffuseFlowBudget
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem finite_selected_uniform_energy_credit (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) {n k : ℕ}
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (hpos : ∀ i, 0 < μ.real (C i))
    (θ : Fin n → ℝ) (hPdis : Pairwise (Disjoint on P))
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (ht : S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ))
    (e : Fin k → Fin n) (he : Function.Injective e)
    (hzero : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C (e i) → p.2 ∈ P (e i) →
      shiftedKernel W m p.1 p.2 = 0) :
    (∑ i, (θ (e i) * μ.real (P (e i))) ^ 2 *
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        ((C (e i)).indicator (fun _ => 1 / μ.real (C (e i))))) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.finiteRedirect μ q C P θ)) := by
  let u : Fin n → Ω × Ω → ℝ := fun i => MissingFlow.uniformSubflow μ (C i) (P i) (θ i)
  have hu (i : Fin n) := MissingFlow.integrable_uniformSubflow (μ := μ) (C i) (P i) (hC i) (hP i) (θ i)
  have hu0 (i : Fin n) (p : Ω × Ω) : 0 ≤ u i p :=
    MissingFlow.uniformSubflow_nonnegative _ _ _ (hθ i).1 p
  have hdom : ∀ᵐ p ∂μ.prod μ, (∑ i, u (e i) p) ≤ MissingFlow.finiteRedirect μ q C P θ p := by
    filter_upwards [MissingFlow.sum_uniformSubflow_le_finiteRedirect q hq.nonnegative C P θ hPdis hθ]
      with p hp
    apply le_trans _ hp
    exact Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun a _ _ => hu0 a p)
  have hsum := hW.sum_subflow_energy_le hd hgap k (fun i => u (e i))
    (MissingFlow.finiteRedirect μ q C P θ) (fun i => hu (e i)) ht.integrable
    (fun i => Eventually.of_forall (hu0 (e i))) hdom ht.oriented_support
  have hB : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hW.moment_mem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_of_nonneg hp.1]
    exact hp.2
  apply le_trans _ hsum
  apply Finset.sum_le_sum
  intro i _
  exact MissingFlow.uniformSubflow_energy_ge (shiftedKernel W m)
    (shiftedKernel_measurable W m) hB ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm))
    (hW.moment_mem.mono (fun _ hp => hp.1))
    (C (e i)) (P (e i)) (hC (e i)) (hP (e i)) (hpos (e i)) (hzero i) (θ (e i))
theorem finite_selected_endpoint_energy_bound (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) {n k : ℕ}
    (C P : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hP : ∀ i, MeasurableSet (P i)) (hpos : ∀ i, 0 < μ.real (C i))
    (θ : Fin n → ℝ) (hPdis : Pairwise (Disjoint on P))
    (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (ht : S.IsFullForwardFlow (MissingFlow.finiteRedirect μ q C P θ))
    (e : Fin k → Fin n) (he : Function.Injective e)
    (hCdis : Pairwise (Disjoint on C)) (hCH : ∀ i, C (e i) ⊆ S.H)
    (hzero : ∀ i, ∀ᵐ p ∂μ.prod μ, p.1 ∈ C (e i) → p.2 ∈ P (e i) →
      shiftedKernel W m p.1 p.2 = 0) :
    (∑ i, ∫ p : Ω × Ω in C (e i) ×ˢ C (e i), shiftedKernel W m p.1 p.2
      ∂(missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ)).prod
        (missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ))) ≤
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ (MissingFlow.finiteRedirect μ q C P θ)) +
      8 * ∑ i, (missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ)).real (C (e i)) *
        (μ.real (C (e i)) + ∫ x in C (e i), MissingFlow.receipt μ q x ∂μ) := by
  have hcredit := hq.finite_selected_uniform_energy_credit hW hd hgap C P hC hP hpos θ
    hPdis hθ ht e he hzero
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    hq.finite_endpoint_energy_remainder_bound hW C P hC hP θ hPdis hθ ht (e i)
      (hpos (e i)) (hCH i) (fun j hji => hCdis hji.symm))
  have heq (i : Fin k) := ht.endpoint_internal_kernel_integral (shiftedKernel W m) (C (e i)) (hC (e i))
  simp only [Finset.sum_add_distrib] at hb
  have herror : (∑ i : Fin k,
      8 * (missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ)).real (C (e i)) *
        (μ.real (C (e i)) + ∫ x in C (e i), MissingFlow.receipt μ q x ∂μ)) =
      8 * ∑ i : Fin k,
        (missingFlowEndpointLaw μ (MissingFlow.finiteRedirect μ q C P θ)).real (C (e i)) *
          (μ.real (C (e i)) + ∫ x in C (e i), MissingFlow.receipt μ q x ∂μ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [herror] at hb
  simp_rw [heq]
  linarith
theorem finite_dust_atomization_budget (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (n : ℕ) (C : Fin n → Set Ω) (hC : ∀ i, MeasurableSet (C i))
    (hCpos : ∀ i, 0 < (missingFlowEndpointLaw μ q) (C i))
    (hdis : Pairwise (Disjoint on C)) (hCD : ∀ i, C i ⊆ S.D)
    (A : ℝ) (hclasses : ∀ j, S.forwardClassMass q j ≤ A)
    (hCA : ∀ i, (missingFlowEndpointLaw μ q).real (C i) ≤ A) :
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) ≤
      2 * A ^ 2 + m * (∑' j, (S.forwardClassMass q j) ^ 2) +
        (∑ i, ∫ p : Ω × Ω in C i ×ˢ C i, shiftedKernel W m p.1 p.2
          ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) +
        m * ∑ i, ((missingFlowEndpointLaw μ q).real (C i)) ^ 2 := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hcost := FiniteDustAtomization.objective_sub_sum_internal_le_sq hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp) n C hC hCpos hdis
    (fun i => (hCD i).trans S.diffuse_subset_collapsed_dust) A hclasses hCA
  have heq : (∑ i, ∫ p : Ω × Ω in C i ×ˢ C i, chargeKernel hq.endpoint p.1 p.2
        ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) =
      (∑ i, ∫ p : Ω × Ω in C i ×ˢ C i, shiftedKernel W m p.1 p.2
        ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) +
      m * ∑ i, ((missingFlowEndpointLaw μ q).real (C i)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact hq.endpoint_diffuse_internal_charge hW hd hgap (C i) (hC i) (hCD i)
  rw [heq] at hcost
  have hbudget := hq.endpoint_budget hW
  rw [hq.missing_density_eq_classMass_sq hW hd hgap] at hbudget
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- FiniteOriginalAtomicReserve
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem finite_low_square_reserve (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (A : ℝ) (hA : 0 < A)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hcap : ∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
      (∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) →
      ∀ k, S.forwardClassMass r k ≤ A)
    {n : ℕ} (j : Fin n → S.I) (hj : Function.Injective j)
    (hjL : ∀ a, ∀ᵐ x ∂μ.restrict {x | S.ρ x = j a}, x ∈ S.L)
    (hjA : ∀ a, S.originalAtomMass (j a) ≤ A) :
    2 * (c - m * d) + m + (-m) *
        ((∑' k, (S.keptAtomMass k) ^ 2) + ∑ a, (S.originalAtomMass (j a)) ^ 2) ≤
      2 * A ^ 2 := by
  let P : Fin n → Set Ω := fun a => {x | S.ρ x = j a}
  let a : Fin n → ℝ := fun v => S.originalAtomMass (j v)
  have hP (v : Fin n) : MeasurableSet (P v) := (S.hfibers (j v) (j v).property).1
  have ha (v : Fin n) : 0 < a v :=
    ENNReal.toReal_pos (S.hfibers (j v) (j v).property).2.1.ne' (measure_ne_top _ _)
  have hPdis : Pairwise (Disjoint on P) := by
    intro v w hvw
    exact Set.disjoint_left.mpr (fun x hx hy => hvw (hj (Subtype.ext (hx.symm.trans hy))))
  have hPL (v : Fin n) : ∀ᵐ y ∂μ, y ∈ P v → y ∈ S.L :=
    (ae_restrict_iff' (hP v)).mp (hjL v)
  obtain ⟨κ, hreceivers⟩ := hq.exists_small_finite_low_receivers hW i j hjL havoid
  let Didx := {v : Fin n // κ v = none}
  let k := Fintype.card Didx
  let e' : Fin k ≃ Didx := (Fintype.equivFin Didx).symm
  let e : Fin k → Fin n := fun v => (e' v).val
  have he : Function.Injective e := fun _ _ h => e'.injective (Subtype.ext h)
  have heD (v : Fin k) : κ (e v) = none := (e' v).property
  have hsumD (f : Fin n → ℝ) : (∑ v : Fin k, f (e v)) =
      ∑ v : Fin n, if κ v = none then f v else 0 := by
    calc
      _ = ∑ v : Didx, f v.val := e'.sum_comp (fun v => f v.val)
      _ = ∑ v : Fin n, if κ v = none then f v else 0 := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (by simp) f).symm
  have hm : m < 0 := (hW.strict_gap_structure hd hgap).multiplier_neg
  have htbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      2 * (c - m * d) + m + (-m) *
        ((∑' z, (S.keptAtomMass z) ^ 2) +
          ∑ v, if κ v = none then (t * a v) ^ 2 else (a v) ^ 2) ≤ 2 * A ^ 2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let K := 8 * A * ((k : ℝ) + 1)
    have hK : 0 < K := by dsimp only [K]; positivity
    let δ := min (ε / K) ((1 - t) * A / 2)
    have hδ : 0 < δ := lt_min (div_pos hε hK)
      (div_pos (mul_pos (sub_pos.mpr ht.2) hA) (by norm_num))
    have hδK : K * δ ≤ ε := by
      have hle : δ ≤ ε / K := min_le_left _ _
      have h := (le_div_iff₀ hK).mp hle
      nlinarith
    have hδA : δ ≤ (1 - t) * A / 2 := min_le_right _ _
    obtain ⟨C, hC, hCp, hCdis, hsmall, hCH, hCi, hCD, hCI, hrect⟩ := hreceivers δ hδ
    let θ : Fin n → ℝ := fun v => if κ v = none then t else 1
    have hθ (v : Fin n) : θ v ∈ Icc (0 : ℝ) 1 := by
      dsimp only [θ]
      split_ifs
      · exact ⟨ht.1.le, ht.2.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    let r := MissingFlow.finiteRedirect μ q C P θ
    have hr : S.IsFullForwardFlow r :=
      hq.finiteRedirect C P hC hP hCp hPdis θ hθ hPL hrect
    have hrAvoid := hq.finiteRedirect_avoids C P θ i havoid hCi
    have hclasses := hcap r hr hrAvoid
    have hκ : ∀ v z, κ v = some z → θ v = 1 ∧ C v ⊆ {x | S.ρ x = z} ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = z}, x ∈ S.H) := by
      intro v z hv
      obtain ⟨_, hsub, hzH⟩ := hCI v z hv
      refine ⟨?_, hsub, hzH⟩
      simp only [θ, hv, reduceCtorEq, ↓reduceIte]
    have hreserve := hq.finite_endpoint_square_reserve C P hC hP hCp θ hPdis hθ hr κ hκ
    let β : Fin k → ℝ := fun v => (missingFlowEndpointLaw μ r).real (C (e v))
    let η : Fin k → ℝ := fun v => μ.real (C (e v)) +
      ∫ x in C (e v), MissingFlow.receipt μ q x ∂μ
    have hη0 (v : Fin k) : 0 ≤ η v := add_nonneg measureReal_nonneg
      (integral_nonneg_of_ae (ae_restrict_of_ae (MissingFlow.nonnegative_marginals hq.nonnegative).1))
    have hηδ (v : Fin k) : η v < δ := hsmall (e v)
    have hβsplit (v : Fin k) : β v = t * a (e v) +
        ∫ x, MissingFlow.finiteEndpointRemainder μ q (C (e v)) P θ x ∂μ := by
      have hb := hq.finite_endpoint_mass_split C P hC hP θ hr (e v) (hCp (e v))
        (hCH (e v)) (fun w hw => hCdis hw.symm)
      change β v = θ (e v) * a (e v) +
        ∫ x, MissingFlow.finiteEndpointRemainder μ q (C (e v)) P θ x ∂μ at hb
      simpa only [θ, heD v, ↓reduceIte] using hb
    have hβlower (v : Fin k) : t * a (e v) ≤ β v := by
      rw [hβsplit v]
      exact le_add_of_nonneg_right (integral_nonneg_of_ae
        (MissingFlow.finiteEndpointRemainder_nonnegative q hq.nonnegative (C (e v)) P θ hPdis hθ))
    have hβpos (v : Fin k) : 0 < β v := (mul_pos ht.1 (ha (e v))).trans_le (hβlower v)
    have hβA (v : Fin k) : β v ≤ A := by
      have hrem := MissingFlow.integral_finiteEndpointRemainder_le q hq.integrable hq.nonnegative
        (C (e v)) P (hC (e v)) hP θ hPdis hθ
      have hmass := hjA (e v)
      change a (e v) ≤ A at hmass
      have hprod := mul_le_mul_of_nonneg_left hmass ht.1.le
      have hs := hβsplit v
      have hη := hηδ v
      change _ ≤ η v at hrem
      nlinarith
    have hzero (v : Fin k) : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C (e v) → p.2 ∈ P (e v) →
        shiftedKernel W m p.1 p.2 = 0 :=
      (hrect (e v)).mono (fun _ hp hx hy => (hp hx hy).1.1)
    have henergy := hq.finite_selected_endpoint_energy_bound hW hd hgap C P hC hP hCp θ
      hPdis hθ hr e he hCdis (fun v => hCH (e v)) hzero
    have hbudget := hr.finite_dust_atomization_budget hW hd hgap k (fun v => C (e v))
      (fun v => hC (e v)) (fun v => (ENNReal.toReal_pos_iff.mp (hβpos v)).1)
      (fun v w hvw => hCdis (fun heq => hvw (he heq)))
      (fun v => hCD (e v) (heD v)) A hclasses hβA
    have hβsq : (∑ v : Fin k, (t * a (e v)) ^ 2) ≤ ∑ v : Fin k, (β v) ^ 2 := by
      apply Finset.sum_le_sum
      intro v _
      nlinarith [hβlower v, mul_pos ht.1 (ha (e v)), hβpos v]
    have herror : 8 * (∑ v : Fin k, β v * η v) ≤ ε := by
      have hsum : (∑ v : Fin k, β v * η v) ≤ (k : ℝ) * (A * δ) := by
        calc
          _ ≤ ∑ _v : Fin k, A * δ := Finset.sum_le_sum (fun v _ =>
            mul_le_mul (hβA v) (hηδ v).le (hη0 v) hA.le)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum8 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 8)
      dsimp only [K] at hδK
      nlinarith [mul_nonneg hA.le hδ.le]
    have hcombined : 2 * (c - m * d) + m + (-m) *
        ((∑' z, (S.keptAtomMass z) ^ 2) +
          (∑ v, if κ v = none then 0 else (a v) ^ 2) +
          (∑ v : Fin k, (t * a (e v)) ^ 2)) ≤ 2 * A ^ 2 + ε := by
      have hmulR := mul_le_mul_of_nonpos_left hreserve hm.le
      have hmulB := mul_le_mul_of_nonpos_left hβsq hm.le
      change (∑' z, (S.keptAtomMass z) ^ 2) +
        (∑ v, if κ v = none then 0 else (a v) ^ 2) ≤ _ at hreserve
      change _ ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ r) + 8 * (∑ v, β v * η v) at henergy
      change 2 * (c - m * d) + m +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ r) ≤
        2 * A ^ 2 + m * (∑' z, (S.forwardClassMass r z) ^ 2) + _ + m * (∑ v, (β v) ^ 2) at hbudget
      change m * (∑' z, (S.forwardClassMass r z) ^ 2) ≤
        m * ((∑' z, (S.keptAtomMass z) ^ 2) +
          (∑ v, if κ v = none then 0 else (a v) ^ 2)) at hmulR
      nlinarith
    have hsum : (∑ v, if κ v = none then 0 else (a v) ^ 2) +
        (∑ v : Fin k, (t * a (e v)) ^ 2) =
        ∑ v, if κ v = none then (t * a v) ^ 2 else (a v) ^ 2 := by
      rw [hsumD (fun v => (t * a v) ^ 2), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> ring
    rw [add_assoc (∑' z, (S.keptAtomMass z) ^ 2), hsum] at hcombined
    exact hcombined
  have hcont : Continuous (fun t : ℝ =>
      ∑ v, if κ v = none then (t * a v) ^ 2 else (a v) ^ 2) := by
    apply continuous_finsetSum
    intro v _
    by_cases hv : κ v = none
    · simp only [hv, ↓reduceIte]
      fun_prop
    · simp only [hv, ↓reduceIte]
      exact continuous_const
  have hclosed : IsClosed {t : ℝ | 2 * (c - m * d) + m + (-m) *
      ((∑' z, (S.keptAtomMass z) ^ 2) +
        ∑ v, if κ v = none then (t * a v) ^ 2 else (a v) ^ 2) ≤ 2 * A ^ 2} :=
    isClosed_le (continuous_const.add (continuous_const.mul (continuous_const.add hcont)))
      continuous_const
  have hmem : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have h := closure_minimal (fun t ht => htbound t ht) hclosed hmem
  change 2 * (c - m * d) + m + (-m) *
    ((∑' z, (S.keptAtomMass z) ^ 2) +
      ∑ v, if κ v = none then (1 * a v) ^ 2 else (a v) ^ 2) ≤ 2 * A ^ 2 at h
  simpa only [one_mul, ite_self] using h
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- OriginalAtomicSquareReserve
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem originalAtomMass_sq_summable (S : SelectedHighLowStructure W m) :
    Summable (fun k => (S.originalAtomMass k) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ S.originalAtomMass_summable.2
  intro k
  have hnonneg := S.originalAtomMass_summable.1 k
  have hbound : S.originalAtomMass k ≤ 1 := measureReal_le_one
  nlinarith
theorem original_square_reserve_split (S : SelectedHighLowStructure W m) :
    (∑' k, (S.keptAtomMass k) ^ 2) +
      (∑' k : {k : S.I // ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L},
        (S.originalAtomMass k.val) ^ 2) =
      ∑' k, (S.originalAtomMass k) ^ 2 := by
  let L : Set S.I := {k | ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L}
  change (∑' k, (S.keptAtomMass k) ^ 2) +
    (∑' k : L, (S.originalAtomMass k.val) ^ 2) = _
  rw [tsum_subtype L (fun k => (S.originalAtomMass k) ^ 2), ← S.keptAtomMass_sq_summable.tsum_add (S.originalAtomMass_sq_summable.indicator L)]
  apply tsum_congr
  intro k
  by_cases hk : k ∈ L
  · have hlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L := hk
    simp only [keptAtomMass, hlow, ↓reduceIte, zero_pow (by decide : (2 : ℕ) ≠ 0),
      indicator_of_mem hk, zero_add]
  · have hn : ¬(∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L) := hk
    simp only [keptAtomMass, hn, ↓reduceIte, indicator_of_notMem hk, add_zero]
namespace IsFullForwardFlow
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem original_atomic_square_reserve (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (A : ℝ) (hA : 0 < A)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hcap : ∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
      (∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) →
      ∀ k, S.forwardClassMass r k ≤ A)
    (hbound : ∀ k, S.originalAtomMass k ≤ A) :
    2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤ 2 * A ^ 2 := by
  let L := {k : S.I // ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L}
  have hsum : Summable (fun k : L => (S.originalAtomMass k.val) ^ 2) :=
    S.originalAtomMass_sq_summable.subtype _
  have hfinite (F : Finset L) :
      (∑ k ∈ F, (-m) * (S.originalAtomMass k.val) ^ 2) ≤
        2 * A ^ 2 - (2 * (c - m * d) + m) - (-m) * (∑' k, (S.keptAtomMass k) ^ 2) := by
    let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
    let j : Fin (Fintype.card F) → S.I := fun v => (e v).val.val
    have hj : Function.Injective j := fun _ _ h => e.injective (Subtype.ext (Subtype.ext h))
    have hjL (v : Fin (Fintype.card F)) :
        ∀ᵐ x ∂μ.restrict {x | S.ρ x = j v}, x ∈ S.L := (e v).val.property
    have hb := hq.finite_low_square_reserve hW hd hgap i A hA havoid hcap j hj hjL
      (fun v => hbound (j v))
    have heq : (∑ v, (S.originalAtomMass (j v)) ^ 2) =
        ∑ z ∈ F, (S.originalAtomMass z.val) ^ 2 := by
      calc
        _ = ∑ z : F, (S.originalAtomMass z.val.val) ^ 2 :=
          e.sum_comp (fun z => (S.originalAtomMass z.val.val) ^ 2)
        _ = _ := Finset.sum_coe_sort F (fun z => (S.originalAtomMass z.val) ^ 2)
    rw [heq] at hb
    rw [← Finset.mul_sum]
    nlinarith
  have htotal := (hsum.mul_left (-m)).tsum_le_of_sum_le hfinite
  rw [tsum_mul_left] at htotal
  have hsplit := S.original_square_reserve_split
  change (∑' k, (S.keptAtomMass k) ^ 2) +
    (∑' k : L, (S.originalAtomMass k.val) ^ 2) = _ at hsplit
  rw [← hsplit]
  nlinarith
end IsFullForwardFlow
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_original_atomic_square_reserve (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      0 < S.originalAtomMass i ∧
      ((∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.H) ∨
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∈ S.N)) ∧
      (∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
        0 < S.forwardClassMass r i ∧
        ForwardPeak.massPeak (S.forwardClassMass r) = S.forwardClassMass r i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass r) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      (2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2) ∧
      (∑' k : {k : S.I // k ≠ i}, (S.originalAtomMass k.val) ^ 2) <
        (S.originalAtomMass i) ^ 2 := by
  obtain ⟨hΔ, i, hA, hside, hpeak, _, hlargest, _, _⟩ :=
    S.exists_unique_largest_original_forward_peak hW hd hgap
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  have hcap (r : Ω × Ω → ℝ) (hr : S.IsFullForwardFlow r)
      (havoid : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) :
      ∀ k, S.forwardClassMass r k ≤ S.originalAtomMass i := by
    have hret := hr.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
    change S.forwardClassMass r i = S.originalAtomMass i at hret
    intro k
    by_cases hki : k = i
    · rw [hki, hret]
    · have hsep := (hpeak r hr).2.2 k hki
      rw [hret] at hsep
      linarith
  have hbound (k : S.I) : S.originalAtomMass k ≤ S.originalAtomMass i := by
    by_cases hki : k = i
    · rw [hki]
    · exact (hlargest k hki).le
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hreserve := hq.original_atomic_square_reserve hW hd hgap i (S.originalAtomMass i)
    hA havoid hcap hbound
  have hQ : (∑' k, (S.originalAtomMass k) ^ 2) < 2 * (S.originalAtomMass i) ^ 2 := by
    have hs := hW.strict_gap_structure hd hgap
    have hgamma : 0 < 2 * (c - m * d) + m := hs.gamma_pos
    by_cases hm : -1 ≤ m
    · have hmissing := S.originalAtomMass_sq_sum_le_missing_density
      rw [hW.density_eq] at hmissing
      have hbase := Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩
      have hdelta : 0 < 2 * c - (1 - 2 * d) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hmissing (show 0 ≤ 1 + m by linarith)
      nlinarith
    · have hQ0 : 0 ≤ ∑' k, (S.originalAtomMass k) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
      have hmul := mul_nonneg (show 0 ≤ -m - 1 by linarith) hQ0
      nlinarith
  have hsplit := S.originalAtomMass_sq_summable.sum_add_tsum_subtype_compl {i}
  simp only [Finset.sum_singleton] at hsplit
  let e : {k : S.I // k ∉ ({i} : Finset S.I)} ≃ {k : S.I // k ≠ i} :=
    Equiv.subtypeEquivRight (fun k => by simp)
  have he := e.tsum_eq (fun k => (S.originalAtomMass k.val) ^ 2)
  change (∑' k : {k : S.I // k ∉ ({i} : Finset S.I)}, (S.originalAtomMass k.val) ^ 2) =
    (∑' k : {k : S.I // k ≠ i}, (S.originalAtomMass k.val) ^ 2) at he
  rw [he] at hsplit
  refine ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, ?_⟩
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SmoothWScalarExclusion
section
noncomputable section
open Set
namespace Erdos1017.SmoothWScalar
open Benchmark
theorem mixed_intercept_identity {s : ℝ} (hs : 0 < s) :
    2 * mixedValue s - (s + 1) / (3 * s) * (2 * mixedDensity s) =
      (-s ^ 3 + 7 * s ^ 2 - 2 * s - 1) / (3 * s * mixedDenominator s) := by
  have hD := (mixedDenominator_pos hs.le).ne'
  unfold mixedValue mixedDensity
  field_simp
  unfold mixedDenominator
  ring
theorem mixed_intercept_gt {s : ℝ} (hs : s ∈ Icc (7 / 6 : ℝ) (19 / 15)) :
    103 / 1000 <
      2 * mixedValue s - (s + 1) / (3 * s) * (2 * mixedDensity s) := by
  have hs0 : 0 < s := by linarith [hs.1]
  rw [mixed_intercept_identity hs0]
  have hsq : s ^ 2 ≤ (19 / 15 : ℝ) ^ 2 := by
    gcongr
    exact hs.2
  have hsecant : 41167 / 25 ≤
      -1309 * (s ^ 2 + s * (7 / 6) + (7 / 6 : ℝ) ^ 2) +
        4528 * (s + 7 / 6) - 2618 := by
    nlinarith [hs.1, hs.2]
  have hproduct := mul_nonneg (sub_nonneg.mpr hs.1)
    (show 0 ≤ -1309 * (s ^ 2 + s * (7 / 6) + (7 / 6 : ℝ) ^ 2) +
      4528 * (s + 7 / 6) - 2618 by linarith)
  have hN : 0 < -1309 * s ^ 3 + 4528 * s ^ 2 - 2618 * s - 1000 := by
    nlinarith
  have hden : 0 < 3 * s * mixedDenominator s :=
    mul_pos (by positivity) (mixedDenominator_pos hs0.le)
  apply (lt_div_iff₀ hden).mpr
  unfold mixedDenominator
  nlinarith
private theorem multiplier_bounds {s : ℝ} (hs : s ∈ Icc (7 / 6 : ℝ) (19 / 15)) :
    (s + 1) / (3 * s) ∈ Ioo (0 : ℝ) (2 / 3) ∧
      1 - (s + 1) / (3 * s) < 101 / 250 := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hden : 0 < 3 * s := by positivity
  have hlo : (149 / 250 : ℝ) < (s + 1) / (3 * s) := by
    apply (lt_div_iff₀ hden).mpr
    nlinarith [hs.2]
  constructor
  · constructor
    · exact div_pos (by linarith) hden
    · apply (div_lt_iff₀ hden).mpr
      linarith [hs.1]
  · linarith
theorem selector_intercept_bound {ell A C hF : ℝ}
    (hell : ell ∈ Icc (0 : ℝ) (2 / 3))
    (hC : C ≤ A ^ 2) (hH : 3 * C ≤ hF + A ^ 2) :
    2 * C - ell * hF ≤ 2 * (1 - ell) * A ^ 2 := by
  rcases le_total hF (2 * A ^ 2) with hlow | hhigh
  · have hp := mul_nonneg (sub_nonneg.mpr hell.2) (sub_nonneg.mpr hlow)
    nlinarith
  · have hp := mul_nonneg hell.1 (sub_nonneg.mpr hhigh)
    nlinarith
theorem small_selector_intercept_contradiction {s c C hF : ℝ}
    (hs : s ∈ Icc (7 / 6 : ℝ) (19 / 15)) (hc : mixedValue s < c)
    (hforward : 2 * c - (s + 1) / (3 * s) * (2 * mixedDensity s) ≤
      2 * C - (s + 1) / (3 * s) * hF)
    (hC : C ≤ 1 / 9) (hH : 3 * C ≤ hF + 1 / 9) : False := by
  have hb := multiplier_bounds hs
  have hselector := selector_intercept_bound
    (A := (1 / 3 : ℝ)) ⟨hb.1.1.le, hb.1.2.le⟩ (by norm_num; exact hC)
    (by norm_num; exact hH)
  have hfloor := mixed_intercept_gt hs
  nlinarith [hb.2]
theorem active_mixed_trace_contradiction {e c A : ℝ}
    (he : e ∈ Icc epsilonStar epsilonD) (hactive : twoHeadCurve e ≤ mixedCurve e)
    (hc : mixedCurve e < c) (hA : 0 ≤ A)
    (hselector : 2 * c - (mixedInverse e + 1) / (3 * mixedInverse e) * (2 * e) ≤
      2 * (1 - (mixedInverse e + 1) / (3 * mixedInverse e)) * A ^ 2)
    (htrace : 3 * A ^ 2 +
      2 * A * (2 * c - (mixedInverse e + 1) / (3 * mixedInverse e) * (2 * e)) +
      (2 * c - (mixedInverse e + 1) / (3 * mixedInverse e) * (2 * e)) ^ 2 ≤ 4 * e) :
    False := by
  have hguards := active_mixed_parameter_guards he hactive
  have hi := mixedInverse_spec he
  have hs : mixedInverse e ∈ Icc (7 / 6 : ℝ) (19 / 15) :=
    ⟨hguards.1.le, hi.1.2.trans sigmaZero_lt_nineteen_fifteenths.le⟩
  have hcurve : mixedCurve e = mixedValue (mixedInverse e) := by
    rcases eq_or_lt_of_le he.1 with heq | hlt
    · rw [← heq]
      simp only [mixedCurve, le_refl, ite_true]
      exact mixed_branch_match.symm
    · simp only [mixedCurve, not_le.mpr hlt, ite_false, he.2, ite_true]
  rw [hcurve] at hc
  let ell := (mixedInverse e + 1) / (3 * mixedInverse e)
  let gamma := 2 * c - ell * (2 * e)
  change gamma ≤ 2 * (1 - ell) * A ^ 2 at hselector
  change 3 * A ^ 2 + 2 * A * gamma + gamma ^ 2 ≤ 4 * e at htrace
  have hb := multiplier_bounds hs
  change ell ∈ Ioo (0 : ℝ) (2 / 3) ∧ 1 - ell < 101 / 250 at hb
  have hfloor := mixed_intercept_gt hs
  rw [hi.2] at hfloor
  have hgamma : 103 / 1000 < gamma := by
    dsimp [gamma, ell]
    linarith
  have hAsq : (103 / 808 : ℝ) < A ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hb.2.le) (sq_nonneg A)
    nlinarith
  have hAlo : (357 / 1000 : ℝ) < A := by
    by_contra h
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (show 0 ≤ A + 357 / 1000 by linarith)
    nlinarith
  have hA2 : (357 / 1000 : ℝ) ^ 2 < A ^ 2 := by
    gcongr
  have hcross : (357 / 1000 : ℝ) * (103 / 1000) < A * gamma := by
    gcongr
  have hgamma2 : (103 / 1000 : ℝ) ^ 2 < gamma ^ 2 := by
    gcongr
  nlinarith [hguards.2]
end Erdos1017.SmoothWScalar
end
end
-- FullSharpWPeak
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology
namespace Erdos1017.Benchmark
theorem benchmark_mixed_hasDerivAt_strict {d : ℝ} (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (he : 1 / 2 - d ∈ Ioo epsilonStar epsilonD)
    (hactive : twoHeadCurve (1 / 2 - d) < mixedCurve (1 / 2 - d)) :
    HasDerivAt benchmark (-((mixedInverse (1 / 2 - d) + 1) /
      (3 * mixedInverse (1 / 2 - d)))) d := by
  have hedom : 1 / 2 - d ∈ Ioo (0 : ℝ) (1 / 4) := by constructor <;> linarith [hd.1, hd.2]
  have hm := (mixedCurve_continuousOn _ ⟨hedom.1.le, hedom.2.le⟩).continuousAt
    (Icc_mem_nhds hedom.1 hedom.2)
  have ht := (twoHeadCurve_continuousOn _ ⟨hedom.1.le, hedom.2.le⟩).continuousAt
    (Icc_mem_nhds hedom.1 hedom.2)
  have hnear := (ht.comp (by fun_prop : ContinuousAt (fun x : ℝ => 1 / 2 - x) d)).eventually_lt
    (hm.comp (by fun_prop : ContinuousAt (fun x : ℝ => 1 / 2 - x) d)) hactive
  have hder : HasDerivAt (fun x : ℝ => mixedCurve (1 / 2 - x))
      (-((mixedInverse (1 / 2 - d) + 1) / (3 * mixedInverse (1 / 2 - d)))) d := by
    convert (mixedCurve_hasDerivAt he).comp d
      ((hasDerivAt_const d (1 / 2 : ℝ)).sub (hasDerivAt_id d)) using 1
    · rfl
    · ring
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hd.1 hd.2, hnear] with x hx hact
  change twoHeadCurve (1 / 2 - x) < mixedCurve (1 / 2 - x) at hact
  simp only [Erdos1017.benchmark, not_le.mpr hx.1, ite_false, hx.2, ite_true]
  exact max_eq_left hact.le
end Erdos1017.Benchmark
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem FullStationaryClass.smoothW_contact_parameters (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    m = -((Benchmark.mixedInverse (1 / 2 - d) + 1) /
      (3 * Benchmark.mixedInverse (1 / 2 - d))) ∧
      Benchmark.mixedInverse (1 / 2 - d) ∈ Ioo (7 / 6 : ℝ) (19 / 15) ∧
      -m ∈ Ioo (1 / 2 : ℝ) (2 / 3) ∧ 1 + m < 101 / 250 ∧
      103 / 1000 < 2 * (c - m * d) + m ∧ 1 - 2 * d < 1163 / 5000 := by
  have hstructure := hW.strict_gap_structure hd hgap
  have hder := Benchmark.benchmark_mixed_hasDerivAt_strict hd he hactive
  have hm := full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal
    (by simpa only [hW.density_eq] using hder) m _ hW.stationary hstructure.nonconstant_degree
  have hguards := Benchmark.active_mixed_parameter_guards ⟨he.1.le, he.2.le⟩ hactive.le
  have hinverse := Benchmark.mixedInverse_spec ⟨he.1.le, he.2.le⟩
  let s := Benchmark.mixedInverse (1 / 2 - d)
  have hs : s ∈ Ioo (7 / 6 : ℝ) (19 / 15) :=
    ⟨hguards.1, hinverse.1.2.trans_lt Benchmark.sigmaZero_lt_nineteen_fifteenths⟩
  have hs0 : 0 < s := by linarith [hs.1]
  have hden : 0 < 3 * s := by positivity
  have hell : (s + 1) / (3 * s) ∈ Ioo (1 / 2 : ℝ) (2 / 3) := by
    constructor
    · apply (lt_div_iff₀ hden).mpr
      linarith [hs.2]
    · apply (div_lt_iff₀ hden).mpr
      linarith [hs.1]
  have heta : 1 - (s + 1) / (3 * s) < 101 / 250 := by
    have hlo : (149 / 250 : ℝ) < (s + 1) / (3 * s) := by
      apply (lt_div_iff₀ hden).mpr
      linarith [hs.2]
    linarith
  have hB : benchmark d = Benchmark.mixedValue s := by
    simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true,
      max_eq_left hactive.le]
    simp only [Benchmark.mixedCurve, not_le.mpr he.1, ite_false, he.2.le, ite_true]
    rfl
  have hfloor := SmoothWScalar.mixed_intercept_gt ⟨hs.1.le, hs.2.le⟩
  rw [hinverse.2] at hfloor
  refine ⟨hm, hs, ?_, ?_, ?_, by linarith [hguards.2]⟩
  · simpa only [hm, neg_neg] using hell
  · rw [hm]
    change 1 + -((s + 1) / (3 * s)) < 101 / 250
    linarith
  · rw [hB] at hgap
    rw [hm]
    change 103 / 1000 < 2 * (c - -((s + 1) / (3 * s)) * d) - (s + 1) / (3 * s)
    nlinarith
theorem SelectedHighLowStructure.exists_sharp_smoothW_peak
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      357 / 1000 < S.originalAtomMass i ∧
      103 / 1000 < 2 * (c - m * d) + m ∧
      2 * (c - m * d) + m < S.originalAtomMass i ∧
      (∀ r : Ω × Ω → ℝ, S.IsFullForwardFlow r →
        0 < S.forwardClassMass r i ∧
        ForwardPeak.massPeak (S.forwardClassMass r) = S.forwardClassMass r i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass r) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2 := by
  obtain ⟨_, _, hell, heta, hgamma, _⟩ := hW.smoothW_contact_parameters hd hgap he hactive hglobal
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  change S.forwardClassMass q i = S.originalAtomMass i at hret
  have hmax (k : S.I) : S.forwardClassMass q k ≤ S.forwardClassMass q i := by
    by_cases hki : k = i
    · rw [hki]
    · have hsep := (hpeak q hq).2.2 k hki
      linarith
  have hb := hq.endpoint_sharp_selector_bounds hW hd hgap i (hpeak q hq).1 hmax
  dsimp only at hb
  rw [hret] at hb
  have hbudget := hq.endpoint_budget hW
  have henergy := hq.energy_nonnegative hW hd hgap
  have hforward : 2 * (c - m * d) + m ≤
      2 * objective hq.endpoint - (-m) * (1 - 2 * density hq.endpoint) := by nlinarith
  have hell' : -m ∈ Icc (0 : ℝ) (2 / 3) := ⟨by linarith [hell.1], hell.2.le⟩
  have hthird : 1 / 3 < S.originalAtomMass i := by
    by_contra h
    have hsmall := hb.2.2.1 (le_of_not_gt h)
    have hc := hsmall.trans (min_le_left _ _)
    have hh := hsmall.trans (min_le_right _ _)
    have hscalar := SmoothWScalar.selector_intercept_bound (A := (1 / 3 : ℝ))
      (hF := 1 - 2 * density hq.endpoint) hell'
      (by norm_num; exact hc) (by norm_num; linarith)
    nlinarith
  have hlarge := hb.2.2.2.1 hthird.le
  have hscalar := SmoothWScalar.selector_intercept_bound
    (hF := 1 - 2 * density hq.endpoint) hell' hb.1 (by linarith [hlarge])
  have hsharp : 2 * (c - m * d) + m ≤ 2 * (1 + m) * (S.originalAtomMass i) ^ 2 := by
    nlinarith
  have hsq : (103 / 808 : ℝ) < (S.originalAtomMass i) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr heta.le) (sq_nonneg (S.originalAtomMass i))
    nlinarith
  have hmass : 357 / 1000 < S.originalAtomMass i := by
    by_contra h
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (show 0 ≤ S.originalAtomMass i + 357 / 1000 by linarith)
    nlinarith
  have hunit := (hq.classMass_properties.1 i).2
  rw [hret] at hunit
  have hstrict : 2 * (1 + m) * (S.originalAtomMass i) ^ 2 < (S.originalAtomMass i) ^ 2 := by
    have hp := mul_lt_mul_of_pos_right (show 2 * (1 + m) < 1 by linarith [hell.1])
      (sq_pos_of_pos hA)
    simpa only [one_mul] using hp
  have hsmallSq : (S.originalAtomMass i) ^ 2 ≤ S.originalAtomMass i := by nlinarith
  exact ⟨hΔ, i, hmass, hgamma, hsharp.trans_lt (hstrict.trans_le hsmallSq), hpeak, hlargest, hreserve⟩
end Erdos1017.CappedModel
end
end
-- SelectedSmoothWRecovery
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private theorem one_twelfth_lt_epsilonStar : (1 / 12 : ℝ) < Benchmark.epsilonStar := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  unfold Benchmark.epsilonStar
  nlinarith
theorem smoothW_plateau_card_le_two (R : S.ReverseRecovery)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : R.plateau.card ≤ 2 := by
  obtain ⟨_, _, hell, _, _, _⟩ := hW.smoothW_contact_parameters hd hgap he hactive hglobal
  exact R.card_le_two_of_half_lt_neg_multiplier hW hd hgap hell.1
    (one_twelfth_lt_epsilonStar.trans he.1)
theorem smoothW_plateau_card_eq_one_or_two (R : S.ReverseRecovery)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : R.plateau.card = 1 ∨ R.plateau.card = 2 := by
  have hbound := R.smoothW_plateau_card_le_two hW hd hgap he hactive hglobal
  have hpos := Finset.card_pos.mpr R.plateau_nonempty
  omega
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- PhysicalPrimalOccupation
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
def orderFirstOccupation (n : ℕ) (ρ : Measure (Fin n → V)) : Measure V :=
  ∑ i, ρ.map (fun v => v i)
def firstOccupation (μ : Laws V) : Measure V :=
  Measure.sum (fun n => orderFirstOccupation n (μ n))
theorem fst_orderOccupation (n : ℕ) (ρ : Measure (Fin n → V)) :
    (orderOccupation n ρ).fst = (n - 1 : ℕ) • orderFirstOccupation n ρ := by
  classical
  rw [orderOccupation_eq_sum]
  simp only [Measure.fst, Measure.map_finset_sum measurable_fst.aemeasurable]
  have hpair (i j : Fin n) :
      (if i ≠ j then ρ.map (fun v => (v i, v j)) else 0).map Prod.fst =
        if i ≠ j then ρ.map (fun v => v i) else 0 := by
    split_ifs
    · exact Measure.map_map measurable_fst
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    · exact Measure.map_zero _
  simp_rw [hpair]
  rw [orderFirstOccupation, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun j : Fin n => i ≠ j) = Finset.univ.erase i := by
    ext j
    simp [ne_comm]
  rw [hfilter, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
theorem orderFirstOccupation_le_fst (n : ℕ) (ρ : Measure (Fin n → V)) (hn : 2 ≤ n) :
    orderFirstOccupation n ρ ≤ (orderOccupation n ρ).fst := by
  rw [fst_orderOccupation]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ n - 1 by omega))
theorem firstOccupation_le_fst_of_balance (μ : Laws V) (demand : Measure (V × V))
    (hzero : μ 0 = 0) (hone : μ 1 = 0) (hbalance : occupation μ = demand) :
    firstOccupation μ ≤ demand.fst := by
  rw [← hbalance, occupation, Measure.fst_sum]
  intro s
  simp only [firstOccupation, Measure.sum_apply_of_countable]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : 2 ≤ n
  · exact orderFirstOccupation_le_fst n (μ n) hn s
  · interval_cases n <;> simp [orderFirstOccupation, hzero, hone]
theorem coordinate_marginal_le_firstOccupation (μ : Laws V) (n : ℕ) (i : Fin n) :
    (μ n).map (fun v => v i) ≤ firstOccupation μ := by
  apply le_trans _ (Measure.le_sum (fun n => orderFirstOccupation n (μ n)) n)
  unfold orderFirstOccupation
  exact Finset.single_le_sum (f := fun j : Fin n => (μ n).map (fun v => v j))
    (fun _ _ => by intro s; exact bot_le) (Finset.mem_univ i)
theorem coordinate_marginal_absolutelyContinuous_of_balance (μ : Laws V)
    (demand : Measure (V × V)) (hzero : μ 0 = 0) (hone : μ 1 = 0)
    (hbalance : occupation μ = demand) (n : ℕ) (i : Fin n) :
    (μ n).map (fun v => v i) ≪ demand.fst :=
  ((coordinate_marginal_le_firstOccupation μ n i).trans
    (firstOccupation_le_fst_of_balance μ demand hzero hone hbalance)).absolutelyContinuous
def graphDegree (η : Measure V) (E : Set (V × V)) (x : V) : ℝ≥0∞ :=
  η (Prod.mk x ⁻¹' E)
theorem measurable_graphDegree (η : Measure V) [SFinite η] (E : Set (V × V))
    (hE : MeasurableSet E) : Measurable (graphDegree η E) :=
  measurable_measure_prodMk_left hE
theorem graphDemand_fst_eq_withDensity (η : Measure V) [SFinite η]
    (E : Set (V × V)) (hE : MeasurableSet E) :
    (graphDemand η E).fst = η.withDensity (graphDegree η E) := by
  ext s hs
  rw [Measure.fst_apply hs, graphDemand, Measure.restrict_apply (measurable_fst hs),
    Measure.prod_apply ((measurable_fst hs).inter hE), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · have hpre : Prod.mk x ⁻¹' Prod.fst ⁻¹' s = (Set.univ : Set V) := by ext y; simp [hx]
    simp [graphDegree, Set.preimage_inter, hpre, hx]
  · have hpre : Prod.mk x ⁻¹' Prod.fst ⁻¹' s = (∅ : Set V) := by ext y; simp [hx]
    simp [Set.preimage_inter, hpre, hx]
theorem graphDemand_fst_le (η : Measure V) [IsProbabilityMeasure η] (E : Set (V × V)) :
    (graphDemand η E).fst ≤ η := by
  calc
    (graphDemand η E).fst ≤ (η.prod η).fst := Measure.fst_mono Measure.restrict_le_self
    _ = η := Measure.fst_prod
theorem firstOccupation_graphDemand_bounds (μ : Laws V) (η : Measure V)
    [IsProbabilityMeasure η] (E : Set (V × V)) (hE : MeasurableSet E)
    (hzero : μ 0 = 0) (hone : μ 1 = 0) (hbalance : occupation μ = graphDemand η E) :
    firstOccupation μ ≤ η.withDensity (graphDegree η E) ∧
      η.withDensity (graphDegree η E) ≤ η := by
  rw [← graphDemand_fst_eq_withDensity η E hE]
  exact ⟨firstOccupation_le_fst_of_balance μ _ hzero hone hbalance, graphDemand_fst_le η E⟩
theorem coordinate_marginal_absolutelyContinuous_graphDemand (μ : Laws V) (η : Measure V)
    [IsProbabilityMeasure η] (E : Set (V × V))
    (hzero : μ 0 = 0) (hone : μ 1 = 0) (hbalance : occupation μ = graphDemand η E)
    (n : ℕ) (i : Fin n) :
    (μ n).map (fun v => v i) ≪ η :=
  ((coordinate_marginal_le_firstOccupation μ n i).trans
    ((firstOccupation_le_fst_of_balance μ _ hzero hone hbalance).trans
      (graphDemand_fst_le η E))).absolutelyContinuous
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalPrimalBalancedSupport
section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
theorem pair_marginal_le_of_balance (μ : Laws V) (demand : Measure (V × V))
    (hbalance : occupation μ = demand) (n : ℕ) (ij : PairIndex n) :
    (μ n).map (fun v => (v ij.val.1, v ij.val.2)) ≤ demand := by
  rw [← hbalance]
  exact (pair_le_orderOccupation n (μ n) ij).trans
    (Measure.le_sum (fun k => orderOccupation k (μ k)) n)
theorem pair_marginal_absolutelyContinuous_of_balance (μ : Laws V)
    (demand : Measure (V × V)) (hbalance : occupation μ = demand)
    (n : ℕ) (ij : PairIndex n) :
    (μ n).map (fun v => (v ij.val.1, v ij.val.2)) ≪ demand :=
  (pair_marginal_le_of_balance μ demand hbalance n ij).absolutelyContinuous
theorem feasible_of_balance (μ : Laws V) (A : V → V → Prop)
    (demand : Measure (V × V)) (hzero : μ 0 = 0) (hone : μ 1 = 0)
    (hbalance : occupation μ = demand) (hA : ∀ᵐ z ∂demand, A z.1 z.2) :
    Feasible A demand μ := by
  exact ⟨hzero, hone, fun n => ae_all_pairs_of_balance μ demand hbalance
    (fun z => A z.1 z.2) hA n, hbalance⟩
theorem ae_injective_of_balance (μ : Laws V) (demand : Measure (V × V))
    (hbalance : occupation μ = demand) (hne : ∀ᵐ z ∂demand, z.1 ≠ z.2) (n : ℕ) :
    ∀ᵐ v ∂μ n, Function.Injective v := by
  filter_upwards [ae_all_pairs_of_balance μ demand hbalance
    (fun z => z.1 ≠ z.2) hne n] with v hv
  intro i j hij
  by_contra hne
  exact hv i j hne hij
theorem feasible_graphDemand_of_balance (μ : Laws V) (η : Measure V)
    (E : Set (V × V)) (hE : MeasurableSet E)
    (hzero : μ 0 = 0) (hone : μ 1 = 0)
    (hbalance : occupation μ = graphDemand η E) :
    Feasible (fun x y => (x, y) ∈ E) (graphDemand η E) μ := by
  exact feasible_of_balance μ _ _ hzero hone hbalance (ae_restrict_mem hE)
theorem ae_injective_graphDemand_of_balance [MeasurableEq V]
    (μ : Laws V) (η : Measure V) [SFinite η] [NullSingletonClass η]
    (E : Set (V × V)) (hbalance : occupation μ = graphDemand η E) (n : ℕ) :
    ∀ᵐ v ∂μ n, Function.Injective v := by
  have hdiag : (η.prod η) (Set.diagonal V) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hpre (x : V) : Prod.mk x ⁻¹' Set.diagonal V = {x} := by
      ext y
      simp [Set.diagonal, eq_comm]
    simp_rw [hpre, measure_singleton]
    simp
  have hne : ∀ᵐ z ∂η.prod η, z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa only [not_not, Set.diagonal] using hdiag
  apply ae_injective_of_balance μ _ hbalance
  exact ae_mono Measure.restrict_le_self hne
theorem ae_tight_of_balance_and_cost_eq (μ : Laws V)
    [∀ n, IsFiniteMeasure (μ n)] (demand : Measure (V × V)) [IsFiniteMeasure demand]
    (Y : V × V → ℝ) (hzero : μ 0 = 0) (hone : μ 1 = 0)
    (hbalance : occupation μ = demand) (hY : Integrable Y demand)
    (hfeasible : ∀ n, ∀ᵐ v ∂μ n, charge Y v ≤ 1)
    (hcost : cost μ = (∫ z, Y z ∂demand) / 2) (n : ℕ) :
    ∀ᵐ v ∂μ n, charge Y v = 1 := by
  have htotal : Integrable Y (Measure.sum (fun k => orderOccupation k (μ k))) := by
    change Integrable Y (occupation μ)
    rwa [hbalance]
  have hi (k : ℕ) : Integrable Y (orderOccupation k (μ k)) :=
    htotal.mono_measure (Measure.le_sum (fun k => orderOccupation k (μ k)) k)
  have hc (k : ℕ) := integral_charge k (μ k) Y (hi k)
  have hmass := summable_mass_of_balance μ demand hzero hone hbalance
  have hcharge : Summable (fun k => ∫ v, charge Y v ∂μ k) := by
    simp_rw [(hc _).2]
    exact (hasSum_integral_measure htotal).summable.div_const 2
  have hslack (k : ℕ) : 0 ≤ (μ k).real Set.univ - ∫ v, charge Y v ∂μ k := by
    apply sub_nonneg.mpr
    simpa using integral_mono_ae (hc k).1 (integrable_const (1 : ℝ)) (hfeasible k)
  have hsum : (∑' k, ((μ k).real Set.univ - ∫ v, charge Y v ∂μ k)) = 0 := by
    rw [hmass.tsum_sub hcharge]
    simp_rw [(hc _).2]
    rw [tsum_div_const, ← integral_sum_measure htotal]
    change cost μ - (∫ z, Y z ∂occupation μ) / 2 = 0
    rw [hbalance, hcost, sub_self]
  have hsingle : (μ n).real Set.univ - ∫ v, charge Y v ∂μ n = 0 := by
    apply le_antisymm
    · exact ((hmass.sub hcharge).le_tsum n (fun k _ => hslack k)).trans_eq hsum
    · exact hslack n
  have hint : Integrable (fun v => 1 - charge Y v) (μ n) :=
    (integrable_const 1).sub (hc n).1
  have hn : 0 ≤ᵐ[μ n] fun v => 1 - charge Y v := by
    filter_upwards [hfeasible n] with v hv
    exact sub_nonneg.mpr hv
  have heq : (∫ v, 1 - charge Y v ∂μ n) = 0 := by
    rw [integral_sub (integrable_const 1) (hc n).1]
    simpa using hsingle
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hint).mp heq] with v hv
  exact (sub_eq_zero.mp hv).symm
theorem ae_tight_of_pairwise_tests (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (A : V → V → Prop) (demand : Measure (V × V)) [IsFiniteMeasure demand]
    (Y : V × V → ℝ) (hμ : Feasible A demand μ) (hY : Integrable Y demand)
    (P : V × V → Prop) (hP : ∀ᵐ z ∂demand, P z)
    (htest : ∀ n (v : Fin n → V),
      (∀ i j, i ≠ j → A (v i) (v j)) →
      (∀ i j, i ≠ j → P (v i, v j)) → charge Y v ≤ 1)
    (hcost : cost μ = (∫ z, Y z ∂demand) / 2) (n : ℕ) :
    ∀ᵐ v ∂μ n, charge Y v = 1 := by
  apply ae_tight_of_balance_and_cost_eq μ demand Y hμ.1 hμ.2.1 hμ.2.2.2 hY _ hcost n
  intro k
  filter_upwards [hμ.2.2.1 k, ae_all_pairs_of_balance μ demand hμ.2.2.2 P hP k] with v hv hPv
  exact htest k v hv hPv
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalPrimalRootLeaves
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
def orderRootLeaves (n : ℕ) (ρ : Measure (Fin n → V)) (I : Set V) : Measure V :=
  ∑ ij : PairIndex n,
    (ρ.restrict {v | v ij.val.1 ∈ I}).map (fun v => v ij.val.2)
def rootLeaves (μ : Laws V) (I : Set V) : Measure V :=
  Measure.sum (fun n => orderRootLeaves n (μ n) I)
theorem orderRootLeaves_eq_snd_restrict (n : ℕ) (ρ : Measure (Fin n → V))
    (I : Set V) (hI : MeasurableSet I) :
    orderRootLeaves n ρ I = ((orderOccupation n ρ).restrict (I ×ˢ univ)).snd := by
  classical
  ext B hB
  rw [orderRootLeaves, Measure.finsetSum_apply, Measure.snd_apply hB,
    Measure.restrict_apply (measurable_snd hB), orderOccupation, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply ((measurable_pi_apply _) hB),
    Measure.map_apply ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      ((measurable_snd hB).inter (hI.prod MeasurableSet.univ))]
  congr 1
  ext v
  simp
theorem rootLeaves_eq_snd_restrict (μ : Laws V) (I : Set V) (hI : MeasurableSet I) :
    rootLeaves μ I = ((occupation μ).restrict (I ×ˢ univ)).snd := by
  unfold rootLeaves occupation
  rw [Measure.restrict_sum _ (hI.prod MeasurableSet.univ), Measure.snd_sum]
  congr 1
  funext n
  exact orderRootLeaves_eq_snd_restrict n (μ n) I hI
theorem rootLeaves_of_balance (μ : Laws V) (demand : Measure (V × V))
    (hbalance : occupation μ = demand) (I : Set V) (hI : MeasurableSet I) :
    rootLeaves μ I = (demand.restrict (I ×ˢ univ)).snd := by
  rw [rootLeaves_eq_snd_restrict μ I hI, hbalance]
theorem rootLeaves_apply_of_balance (μ : Laws V) (demand : Measure (V × V))
    (hbalance : occupation μ = demand) (I B : Set V)
    (hI : MeasurableSet I) (hB : MeasurableSet B) :
    rootLeaves μ I B = demand (I ×ˢ B) := by
  rw [rootLeaves_of_balance μ demand hbalance I hI, Measure.snd_apply hB,
    Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext p
  simp [and_comm]
theorem ae_at_most_one_root_of_balance (μ : Laws V) (demand : Measure (V × V))
    (hbalance : occupation μ = demand) (I : Set V)
    (hindependent : demand (I ×ˢ I) = 0) (n : ℕ) :
    ∀ᵐ v ∂μ n, ∀ i j, v i ∈ I → v j ∈ I → i = j := by
  have hp : ∀ᵐ p ∂demand, ¬(p.1 ∈ I ∧ p.2 ∈ I) := by
    rw [ae_iff]
    have heq : {p : V × V | ¬¬(p.1 ∈ I ∧ p.2 ∈ I)} = I ×ˢ I := by
      ext p
      simp
    rw [heq]
    exact hindependent
  filter_upwards [ae_all_pairs_of_balance μ demand hbalance
    (fun p => ¬(p.1 ∈ I ∧ p.2 ∈ I)) hp n] with v hv
  intro i j hi hj
  by_contra hij
  exact hv i j hij ⟨hi, hj⟩
theorem ae_at_most_one_root_graphDemand (μ : Laws V) (η : Measure V)
    (E : Set (V × V)) (hbalance : occupation μ = graphDemand η E)
    (I : Set V) (hI : MeasurableSet I)
    (hindependent : (η.prod η) (E ∩ (I ×ˢ I)) = 0) (n : ℕ) :
    ∀ᵐ v ∂μ n, ∀ i j, v i ∈ I → v j ∈ I → i = j := by
  apply ae_at_most_one_root_of_balance μ (graphDemand η E) hbalance I _ n
  rw [graphDemand, Measure.restrict_apply (hI.prod hI), Set.inter_comm]
  exact hindependent
theorem rootLeaves_graphDemand_homogeneous (μ : Laws V) (η : Measure V) [SFinite η]
    (E : Set (V × V)) (hE : MeasurableSet E)
    (hbalance : occupation μ = graphDemand η E)
    (I N : Set V) (hI : MeasurableSet I)
    (hrow : ∀ᵐ p ∂(η.restrict I).prod η, p ∈ E ↔ p.2 ∈ N) :
    rootLeaves μ I = η I • η.restrict N := by
  rw [rootLeaves_of_balance μ _ hbalance I hI, graphDemand,
    Measure.restrict_restrict (hI.prod MeasurableSet.univ), Set.inter_comm,
    ← Measure.restrict_restrict hE]
  have hprod : (η.prod η).restrict (I ×ˢ univ) = (η.restrict I).prod η := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  have hsets : E =ᵐ[(η.restrict I).prod η] (univ ×ˢ N) := by
    filter_upwards [hrow] with p hp

    simpa only [mem_prod, mem_univ, true_and] using hp
  rw [Measure.restrict_congr_set hsets, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.snd, Measure.map_snd_prod,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
theorem rootLeaves_graphDemand_apply (μ : Laws V) (η : Measure V) [SFinite η]
    (E : Set (V × V)) (hE : MeasurableSet E)
    (hbalance : occupation μ = graphDemand η E)
    (I N B : Set V) (hI : MeasurableSet I)
    (hB : MeasurableSet B)
    (hrow : ∀ᵐ p ∂(η.restrict I).prod η, p ∈ E ↔ p.2 ∈ N) :
    rootLeaves μ I B = η I * η (B ∩ N) := by
  rw [rootLeaves_graphDemand_homogeneous μ η E hE hbalance I N hI hrow,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
end Erdos1017.PhysicalPrimal
end
end
