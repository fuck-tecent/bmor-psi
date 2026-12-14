import Conjectures.Erdos.P1017.Part062

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedMiddleOffPairThird
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem middle_e2_off_pair_peak_lt_third (S : SelectedHighLowStructure W m)
    (i r u : S.I) (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i) : S.originalAtomMass i < 1 / 3 := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hell := (hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal).2.1.2
  obtain ⟨_, _, _, _, R, p, k, hp, _, hkp, hk, _, _, _, hloc⟩ :=
    S.exists_middle_e2_one_center_entry hW hq hdq hvalue hderiv hgap hglobal
  obtain ⟨hDelta, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  have hki : k = i := (hk S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst k
  rcases hloc with ⟨_, hprivate⟩ | hjoined
  · have hsector := S.private_peak_large_sector i p hkp hW hq hdq hvalue hderiv
      hgap hglobal hpeak hprivate
    have hp0 : 0 < μ.real {x | S.ρ x = p.val} :=
      ENNReal.toReal_pos (S.hfibers p.val p.property).2.1.ne' (measure_ne_top μ _)
    change μ.real {x | S.ρ x = i.val} < 1 / 3
    linarith
  · rcases R.middle_e2_joined_peak_caseSplits hW hq hdq hvalue hderiv hgap hglobal
        p i hp hkp hpeak hjoined with ⟨hip, _, _⟩ | ⟨_, _, _, hthird⟩
    · rcases hip.unique hpair hW hd hgap hell with h | h
      · exact False.elim (hir h.1)
      · exact False.elim (hiu h.1)
    · exact hthird
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleOffPairCompulsory
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem compulsory_part_code
    (S : SelectedHighLowStructure W m) :
    ∃ (e : S.I → ℕ) (label : Ω → ℕ), Function.Injective e ∧ Measurable label ∧
      (∀ x, label x = 0 ↔ S.collapsedPartLabel x = none) ∧
      (∀ i : S.I, S.collapsedPartLabel ⁻¹' {some i} =
        label ⁻¹' {e i + 1}) := by
  let : Countable S.I := S.hI.to_subtype
  let : MeasurableSpace (Option S.I) := ⊤
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S.I
  let code : Option S.I → ℕ
    | none => 0
    | some i => e i + 1
  let label : Ω → ℕ := code ∘ S.collapsedPartLabel
  have hlabel : Measurable label :=
    (measurable_of_countable code).comp S.measurable_collapsedPartLabel
  refine ⟨e, label, he, hlabel, ?_, ?_⟩
  · intro x
    cases h : S.collapsedPartLabel x with
    | none => simp [label, code, h]
    | some i => simp [label, code, h]
  · intro i
    ext x
    change (S.collapsedPartLabel x = some i) ↔ label x = e i + 1
    cases h : S.collapsedPartLabel x with
    | none => simp [label, code, h]
    | some j =>
        simp only [label, Function.comp_apply, h, code, Option.some.injEq]
        constructor
        · intro hji
          rw [hji]
        · intro heq
          exact he (by omega)
private theorem compulsory_tupleCharge_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hsym : ∀ a b, Y a b = Y b a) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hsym y x, hsym z x, hsym z y]
  ring
private theorem compulsory_ae_root_triangle (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood r → p.2 ∈ S.rootNeighborhood r →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      S.rootChargeRow r p.1 + S.rootChargeRow r p.2 +
        PhysicalRepresentative.charge W m p.1 p.2 ≤ 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := hW.strict_gap_structure hd hgap
  have htest := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
    hW.deterministic 3
  have hroot : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (A p.1 p.2 = true ↔ p.2 ∈ S.rootNeighborhood r) ∧ Y p.1 p.2 = S.rootChargeRow r p.2 := by
    filter_upwards [S.ae_root_adjacency r hW hd hgap,
      S.ae_root_charge r hW hd hgap] with p ha hy hx
    exact ⟨ha hx, hy hx⟩
  have hsections := FiniteArity.ae_root_sections μ 2 _ htest
  obtain ⟨x, hx, hrow, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hroot)).and
      (ae_restrict_of_ae hsections))
  have hpairTest : ∀ᵐ p ∂μ.prod μ, FiniteArity.TupleClique A ![x, p.1, p.2] →
      FiniteArity.tupleCharge Y ![x, p.1, p.2] ≤ 1 := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) = ![x, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hsection] with p hp
    simpa only [hvec] using hp
  filter_upwards [hpairTest, Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hrow] with p ht hy hz hp1 hp2 hpA
  have hxy := (hy hx).1.mpr hp1
  have hxz := (hz hx).1.mpr hp2
  have hyx : A p.1 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxy
  have hzx : A p.2 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxz
  have hzy : A p.2 p.1 = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hpA
  have hclique : FiniteArity.TupleClique A ![x, p.1, p.2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at * <;>
      first | exact hxy | exact hxz | exact hyx | exact hpA | exact hzx | exact hzy
  have hbound := ht hclique
  rw [compulsory_tupleCharge_three Y x p.1 p.2 (PhysicalRepresentative.charge_symm W m),
    (hy hx).2, (hz hx).2] at hbound
  exact hbound
theorem ae_compulsory_source_joined_other_head
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ x ∂μ, x ∈ S.reverseCompulsorySource {p} → x ∈ S.rootNeighborhood r := by
  have hel := hpair.head_eligibleReverseAtom hW hd hgap hell
  filter_upwards [S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell]
    with x hx hs
  have hne : S.ρ x ≠ r.val := fun h => hx hs (Or.inl (Or.inl h))
  refine ⟨hne, ?_⟩
  by_contra hn
  have hmem : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val :=
    ⟨hne, le_of_not_gt hn⟩
  exact hpair.1 (Finset.mem_singleton.mp (hs.2.2.2 r hel hmem))
private theorem compulsory_deficit_pair
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (e : S.I → ℕ) (label : Ω → ℕ)
    (hcode : ∀ i : S.I, S.collapsedPartLabel ⁻¹' {some i} = label ⁻¹' {e i + 1}) :
    ∀ᵐ z ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
        (μ.restrict (S.reverseCompulsorySource {p})),
      (label z.1 = 0 ∨ label z.2 = 0 ∨ label z.1 ≠ label z.2) →
        1 + m ≤ S.universalRootDeficit r z.1 + S.universalRootDeficit r z.2 := by
  let source := S.reverseCompulsorySource {p}
  let ν := μ.restrict source
  have hνμ : ν.prod ν ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hsub : source ⊆ S.half true := fun _ hx => Or.inl hx.1
  have hhalf := ae_mono (Measure.prod_mono (Measure.restrict_mono hsub le_rfl)
    (Measure.restrict_mono hsub le_rfl)) (S.ae_collapsed_half_support hW hd hgap true)
  have hjoined : ∀ᵐ x ∂ν, x ∈ S.rootNeighborhood r := by
    filter_upwards [ae_restrict_of_ae (S.ae_compulsory_source_joined_other_head
      r p hpair hW hd hgap hell), ae_restrict_mem
        (S.measurableSet_reverseCompulsorySource {p})] with x hx hs
    exact hx hs
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [hhalf, Measure.quasiMeasurePreserving_fst.ae hjoined,
    Measure.quasiMeasurePreserving_snd.ae hjoined,
    ae_mono hνμ (S.compulsory_ae_root_triangle r hW hd hgap),
    ae_mono hνμ (PhysicalRepresentative.adjacency_moment_ae_eq W m hs),
    ae_mono hνμ (PhysicalRepresentative.charge_ae_eq W m hs),
    ae_mono hνμ hW.moment_mem] with z ha hx hy ht hphys hcharge hmem hcross
  have hlabels : S.collapsedPartLabel z.1 ≠ S.collapsedPartLabel z.2 ∨
      S.collapsedPartLabel z.1 = none := by
    by_contra hn
    push Not at hn
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hn.2
    have hxi : z.1 ∈ label ⁻¹' {e j + 1} := (hcode j) ▸ hj
    have hyi : z.2 ∈ label ⁻¹' {e j + 1} := (hcode j) ▸ (hn.1.symm.trans hj)
    rcases hcross with hzero | hzero | hne
    · change label z.1 = e j + 1 at hxi
      omega
    · change label z.2 = e j + 1 at hyi
      omega
    · exact hne (hxi.trans hyi.symm)
  change adjacencyKernel W z.1 z.2 = _ at ha hphys
  rw [ite_eq_left hlabels] at ha
  have hA : PhysicalRepresentative.adjacency W m z.1 z.2 = true := by
    cases hh : PhysicalRepresentative.adjacency W m z.1 z.2 <;> simp_all
  have htri := ht hx hy hA
  have hY : m ≤ chargeKernel W z.1 z.2 := by
    have hK := hmem.1
    rw [shiftedMoment_eq] at hK
    change 0 ≤ chargeKernel W z.1 z.2 - m * adjacencyKernel W z.1 z.2 at hK
    rw [ha] at hK
    linarith
  dsimp only [universalRootDeficit]
  linarith
theorem compulsory_source_deficit_lower_of_part_cap
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c C : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1) (hC : 0 ≤ C)
    (hcap : ∀ j : S.I,
      μ.real (S.reverseCompulsorySource {p} ∩ {x | S.ρ x = j.val}) ≤ C) :
    (1 + m) * (μ.real (S.reverseCompulsorySource {p}) - C) / 2 ≤
      ∫ x in S.reverseCompulsorySource {p}, 1 - S.rootChargeRow r x ∂μ := by
  let source := S.reverseCompulsorySource {p}
  obtain ⟨e, label, _, hlabel, hcode0, hcode⟩ := S.compulsory_part_code
  have hcell (n : ℕ) :
      (∃ j : S.I, {x | label x = n + 1} = {x | S.ρ x = j.val}) ∨
        {x | label x = n + 1} = ∅ := by
    by_cases hex : ∃ j : S.I, e j = n
    · obtain ⟨j, hj⟩ := hex
      left
      refine ⟨j, ?_⟩
      have hh := hcode j
      rw [S.collapsedPartLabel_fiber, hj] at hh
      exact hh.symm
    · right
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hn : S.collapsedPartLabel x ≠ none := by
        intro he
        have hz := (hcode0 x).mpr he
        change label x = n + 1 at hx
        omega
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hn
      have hc : x ∈ label ⁻¹' {e j + 1} := (hcode j) ▸ hj
      exact hex ⟨j, by change label x = e j + 1 at hc; change label x = n + 1 at hx; omega⟩
  have hmass (n : ℕ) : (μ.restrict source).real {x | label x = n + 1} ≤ C := by
    rcases hcell n with ⟨j, hj⟩ | hempty
    · rw [hj, measureReal_restrict_apply (S.hfibers j.val j.property).1, Set.inter_comm]
      exact hcap j
    · rw [hempty, measureReal_empty]
      exact hC
  have hconstant (n : ℕ) : ∃ t : ℝ,
      ∀ᵐ x ∂(μ.restrict source).restrict {x | label x = n + 1},
        S.universalRootDeficit r x = t := by
    rcases hcell n with ⟨j, hj⟩ | hempty
    · rw [hj, Measure.restrict_restrict (S.hfibers j.val j.property).1, Set.inter_comm]
      refine ⟨1 - S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl j), ?_⟩
      have hc : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
          S.universalRootDeficit r x =
            1 - S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl j) := by
        filter_upwards [S.ae_atomic_rootChargeRow r j hW hd hgap] with x hx
        exact congrArg (fun t : ℝ => 1 - t) hx
      exact ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hc
    · rw [hempty]
      exact ⟨0, by simp⟩
  have hδ : 0 < 1 + m := by linarith
  have hnonneg : ∀ᵐ x ∂μ.restrict source, 0 ≤ S.universalRootDeficit r x :=
    Eventually.of_forall (fun x => (S.universalRootDeficit_mem_Icc r x).1)
  have hbound : ∀ᵐ x ∂μ.restrict source, S.universalRootDeficit r x ≤ 4 :=
    Eventually.of_forall (fun x => (S.universalRootDeficit_mem_Icc r x).2)
  have h := UniversalDeficit.complete_part_deficit_integral_lower source
    (S.measurableSet_reverseCompulsorySource {p}) label hlabel
    (S.universalRootDeficit r) (S.measurable_universalRootDeficit r) 4 hnonneg hbound
    (1 + m) C hδ hmass hconstant
    (S.compulsory_deficit_pair r p hpair hW hd hgap hell e label hcode)
  have hD : 0 ≤ ∫ x in source, S.universalRootDeficit r x ∂μ :=
    integral_nonneg_of_ae hnonneg
  change (1 + m) * (μ.real source - C) / 2 ≤
    ∫ x in source, S.universalRootDeficit r x ∂μ
  by_cases ha : μ.real source ≤ C
  · have hprod := mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr ha)
    linarith
  · have hmin : (μ.real source - C) / 2 ≤ min (μ.real source / 2) (μ.real source - C) :=
      le_min (by linarith) (by linarith)
    have hscaled := (le_div_iff₀ hδ).mp (hmin.trans h)
    nlinarith
private theorem compulsory_partner_mass_le_missing
    (S : SelectedHighLowStructure W m) (r p j : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hjp : j ≠ p)
    (hcell : 0 < μ (S.reverseCompulsorySource {p} ∩ {x | S.ρ x = j.val})) :
    S.originalAtomMass p ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
  let Ip : Set Ω := {x | S.ρ x = p.val}
  let Ij : Set Ω := {x | S.ρ x = j.val}
  let source : Set Ω := S.reverseCompulsorySource {p}
  let H : Set Ω := S.universalPartnerHoleRegion r p
  have hsourceH : ∀ᵐ x ∂μ.restrict (source ∩ Ij), x ∈ H := by
    filter_upwards [ae_restrict_of_ae
      (S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell),
      ae_restrict_mem ((S.measurableSet_reverseCompulsorySource {p}).inter
        (S.hfibers j.val j.property).1)] with x hx hmem
    exact hx hmem.1
  have hmissingJ : 0 < μ (Ij ∩ {x | p.val x ≤ 0}) := by
    have hsub : ∀ᵐ x ∂μ, x ∈ source ∩ Ij → x ∈ Ij ∩ {x | p.val x ≤ 0} := by
      have h := (ae_restrict_iff'
        ((S.measurableSet_reverseCompulsorySource {p}).inter
          (S.hfibers j.val j.property).1)).mp hsourceH
      filter_upwards [h] with x hx hcellmem
      have hH := hx hcellmem
      have hnotp : S.ρ x ≠ p.val := by
        intro hp
        exact hH (Or.inl (Or.inr hp))
      have hnotN : x ∉ S.rootNeighborhood p := fun hn => hH (Or.inr hn)
      exact ⟨hcellmem.2, le_of_not_gt (fun hp => hnotN ⟨hnotp, hp⟩)⟩
    exact lt_of_lt_of_le hcell (measure_mono_ae hsub)
  have hcross := KernelOperator.whole_row_cross_block_zero_of_positive_nonpositive
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ
    p.val j.val
    (S.hfibers p.val p.property).2.1 (S.hfibers j.val j.property).2.1
    (S.hfibers p.val p.property).2.2.2 (S.hfibers j.val j.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
    (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun q hq => hq.symm)) hW.moment_mem
    (S.hfibers j.val j.property).1 hmissingJ
  have hsub : ∀ᵐ x ∂μ, x ∈ Ip →
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ j.val := by
    have h := (ae_restrict_iff' (S.hfibers p.val p.property).1).mp hcross.2.1
    filter_upwards [h] with x hx hxp
    have hxzero : j.val x = 0 := hx hxp
    refine ⟨?_, by simp [hxzero]⟩
    intro hsame
    exact hjp (Subtype.ext (hsame.symm.trans hxp))
  change μ.real Ip ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)
  exact ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono_ae hsub)
private theorem compulsory_part_mass_bound
    (S : SelectedHighLowStructure W m) (i r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c ρ : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hnot : ¬S.fiberCompulsoryPredicate i {p}) (hp : S.originalAtomMass p ≤ ρ)
    (hcap : ∀ j : S.I, j ≠ i →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H) →
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤ ρ)
    (j : S.I) :
    μ.real (S.reverseCompulsorySource {p} ∩ {x | S.ρ x = j.val}) ≤
      ρ - S.originalAtomMass p := by
  let source := S.reverseCompulsorySource {p}
  let Ij := {x | S.ρ x = j.val}
  by_cases hcell : 0 < μ (source ∩ Ij)
  · have hpredAE : ∀ᵐ x ∂μ.restrict (source ∩ Ij),
        x ∈ source ↔ S.fiberCompulsoryPredicate j {p} :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right
        (S.ae_compulsorySource_iff_fiberPredicate j {p} hW)
    obtain ⟨x, hx, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hcell.ne' hpredAE
    have hpred := heq.mp hx.1
    have hji : j ≠ i := fun he => hnot (he ▸ hpred)
    have hsourceJ : ∀ᵐ x ∂μ.restrict Ij, x ∈ source :=
      (S.ae_compulsorySource_iff_fiberPredicate j {p} hW).mono
        (fun _ hh => hh.mpr hpred)
    have hhigh := hsourceJ.mono (fun _ hh => hh.1)
    have hjp : j ≠ p := by
      intro he
      exact (S.mem_singleton_compulsorySource_missing p hx.1).1
        (hx.2.trans (congrArg Subtype.val he))
    have hmissing := S.compulsory_partner_mass_le_missing r p j hpair hW hd hgap
      hell hjp hcell
    have hc := hcap j hji hhigh
    have hle : μ.real (source ∩ Ij) ≤ S.originalAtomMass j :=
      measureReal_mono Set.inter_subset_right
    linarith
  · have hz : μ (source ∩ Ij) = 0 := le_antisymm (le_of_not_gt hcell) zero_le
    change μ.real (source ∩ Ij) ≤ _
    rw [Measure.real, hz, ENNReal.toReal_zero]
    linarith
theorem source_avoidance_cap_lower_bound
    (S : SelectedHighLowStructure W m) (i r u : S.I)
    (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    {d c ρ : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hrnot : ¬S.fiberCompulsoryPredicate i {r})
    (hunot : ¬S.fiberCompulsoryPredicate i {u})
    (hrcap : S.originalAtomMass r ≤ ρ) (hucap : S.originalAtomMass u ≤ ρ)
    (hcap : ∀ j : S.I, j ≠ i →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H) →
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤ ρ) :
    (1 + S.originalAtomMass i) / 2 -
      (1 - m - 2 * (2 * (c - m * d))) / (1 + m) ≤ ρ := by
  let Ir := {x | S.ρ x = r.val}
  let Iu := {x | S.ρ x = u.val}
  let I := {x | S.ρ x = i.val}
  let SA := S.reverseCompulsorySource {r}
  let SB := S.reverseCompulsorySource {u}
  let O := (Ir ∪ Iu ∪ SA ∪ SB)ᶜ
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIu : MeasurableSet Iu := (S.hfibers u.val u.property).1
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hSA : MeasurableSet SA := S.measurableSet_reverseCompulsorySource {r}
  have hSB : MeasurableSet SB := S.measurableSet_reverseCompulsorySource {u}
  have hru : Disjoint Ir Iu := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hpair.1 (Subtype.ext (hx.symm.trans hy))
  have hdA : AEDisjoint μ (Ir ∪ Iu) SA := by
    change μ ((Ir ∪ Iu) ∩ SA) = 0
    rw [union_inter_distrib_right]
    exact measure_union_null (hpair.head_compulsorySource_null hW hd hgap hell {r})
      (hpair.symm.head_compulsorySource_null hW hd hgap hell {r})
  have hdB : AEDisjoint μ (Ir ∪ Iu ∪ SA) SB := by
    change μ ((Ir ∪ Iu ∪ SA) ∩ SB) = 0
    rw [union_inter_distrib_right, union_inter_distrib_right]
    apply measure_union_null
    · exact measure_union_null (hpair.head_compulsorySource_null hW hd hgap hell {u})
        (hpair.symm.head_compulsorySource_null hW hd hgap hell {u})
    · rw [(S.disjoint_singleton_compulsorySources r u hpair.1).inter_eq]
      exact measure_empty
  have hOmass : μ.real O = 1 -
      (S.originalAtomMass r + S.originalAtomMass u + μ.real SA + μ.real SB) := by
    rw [measureReal_compl (((hIr.union hIu).union hSA).union hSB),
      measureReal_union₀ hSB.nullMeasurableSet hdB,
      measureReal_union₀ hSA.nullMeasurableSet hdA, measureReal_union hru hIu, probReal_univ]
    rfl
  have hIO : ∀ᵐ x ∂μ.restrict I, x ∈ O := by
    filter_upwards [S.ae_compulsorySource_iff_fiberPredicate i {r} hW,
      S.ae_compulsorySource_iff_fiberPredicate i {u} hW, ae_restrict_mem hI]
      with x hr hu hx
    have hnr : S.ρ x ≠ r.val := fun h => hir (Subtype.ext (hx.symm.trans h))
    have hnu : S.ρ x ≠ u.val := fun h => hiu (Subtype.ext (hx.symm.trans h))
    exact fun h => h.elim (fun h => h.elim (fun h => h.elim hnr hnu)
      (fun h => hrnot (hr.mp h))) (fun h => hunot (hu.mp h))
  have hAO : S.originalAtomMass i ≤ μ.real O :=
    ENNReal.toReal_mono (measure_ne_top μ O)
      (measure_mono_ae ((ae_restrict_iff' hI).mp hIO))
  have hDA := S.compulsory_source_deficit_lower_of_part_cap u r hpair.symm hW hd hgap
    hell (by linarith only [hrcap])
    (S.compulsory_part_mass_bound i u r hpair.symm hW hd hgap hell hrnot hrcap hcap)
  have hDB := S.compulsory_source_deficit_lower_of_part_cap r u hpair hW hd hgap
    hell (by linarith only [hucap])
    (S.compulsory_part_mass_bound i r u hpair hW hd hgap hell hunot hucap hcap)
  have hbudget := hpair.entire_source_score_budget hW hd hgap hell
  change _ + _ + (1 + m) * μ.real O ≤ _ at hbudget
  have hδ : 0 < 1 + m := by linarith
  have hAmul := mul_le_mul_of_nonneg_left hAO hδ.le
  have htarget : ((1 + S.originalAtomMass i) / 2 - ρ) * (1 + m) ≤
      1 - m - 2 * (2 * (c - m * d)) := by
    dsimp only [SA, SB] at hOmass
    nlinarith [hOmass]
  have hdiv := (le_div_iff₀ hδ).mpr htarget
  linarith
private theorem offpair_ratio_le_third {q : ℝ}
    (hq : q ∈ Icc (1 / 10 : ℝ) (157 / 1000)) : MiddleE2OffPair.ratioCap q ≤ 1 / 3 := by
  have hR := LowerE2Scalar.denominator_pos (show 0 ≤ q by linarith [hq.1])
  unfold MiddleE2OffPair.ratioCap
  rw [div_le_iff₀ (by positivity)]
  have hprod := mul_nonneg (sub_nonneg.mpr hq.2)
    (show 0 ≤ 13 - 2 * q - 2 * (157 / 1000 : ℝ) by linarith [hq.2])
  unfold LowerE2Scalar.denominator
  nlinarith
private theorem offpair_ratio_lt_two_fifths {q : ℝ}
    (hq : q ∈ Icc (1 / 10 : ℝ) (1 / 5)) : MiddleE2OffPair.ratioCap q < 2 / 5 := by
  have hR := LowerE2Scalar.denominator_pos (show 0 ≤ q by linarith [hq.1])
  unfold MiddleE2OffPair.ratioCap
  rw [div_lt_iff₀ (by positivity)]
  unfold LowerE2Scalar.denominator
  nlinarith [sq_nonneg q, hq.2]
private theorem offpair_sharp_neutral_sq_bound (S : SelectedHighLowStructure W m)
    (i j : S.I) (hji : j ≠ i) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hneutral : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.N)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3)) (hell : 2 / 3 ≤ -m) :
    2 * (c - m * d) + m + (-m - 2 / 3) * (S.originalAtomMass j) ^ 2 ≤
      (-1 + 8 * S.originalAtomMass i - (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  have hmassJ := hq.classMass_eq_original_of_neutral j hneutral
  have hp := hq.classMass_properties
  have hbdd : BddAbove (insert (0 : ℝ) (range (S.forwardClassMass q))) := by
    refine ⟨1, ?_⟩
    rintro y (rfl | ⟨k, rfl⟩)
    · norm_num
    · exact (hp.1 k).2
  have hmax (k : S.I) : S.forwardClassMass q k ≤ S.forwardClassMass q i := by
    rw [← (hpeak q hq).2.1]
    exact le_csSup hbdd (Or.inr (mem_range_self k))
  obtain ⟨_, _, _, _, hmiddle, _⟩ :=
    hq.endpoint_sharp_selector_bounds hW hd hgap i (hpeak q hq).1 hmax
  rw [hret] at hmiddle
  let A := S.originalAtomMass i
  have hApos : 0 < A := by dsimp only [A]; linarith [hA.1]
  have hT : (1 - A) / A ∈ Icc (2 : ℝ) 3 := by
    constructor
    · apply (le_div_iff₀ hApos).mpr
      linarith [hA.2]
    · apply (div_le_iff₀ hApos).mpr
      linarith [hA.1]
  have hcost := hmiddle hT
  have hid : 2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
      (-m) * A ^ 2 = (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 := by
    field_simp
    ring
  have hsq : Summable (fun k => (S.forwardClassMass q k) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      nlinarith only [(hp.1 k).1, (hp.1 k).2])
  have htwo := (hsq.sum_le_tsum {i, j} (fun _ _ => sq_nonneg _)).trans_eq
    (hq.missing_density_eq_classMass_sq hW hd hgap).symm
  rw [Finset.sum_pair hji.symm, hret, hmassJ] at htwo
  have htail := mul_le_mul_of_nonneg_left htwo (sub_nonneg.mpr hell)
  have henergy := hq.energy_nonnegative hW hd hgap
  have hbudget := hq.endpoint_budget hW
  change 2 * (c - m * d) + m + (-m - 2 / 3) * (S.originalAtomMass j) ^ 2 ≤ _
  dsimp only [A, originalAtomMass] at hid hcost ⊢
  nlinarith only [hcost, hid, henergy, hbudget, htail]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem middle_e2_off_pair_compulsory (S : SelectedHighLowStructure W m)
    (i r u : S.I) (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i) :
    S.fiberCompulsoryPredicate i {r} ∨ S.fiberCompulsoryPredicate i {u} := by
  by_contra hn
  push Not at hn
  obtain ⟨hrnot, hunot⟩ := hn
  have hqclosed : q ∈ Icc (1 / 10 : ℝ) (1 / 5) := ⟨hq.1.le, hq.2.le⟩
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by linarith
  have hδ : 0 < 1 + m := by linarith [hell.2]
  have hthird := S.middle_e2_off_pair_peak_lt_third i r u hir hiu hpair hW hq
    hdq hvalue hderiv hgap hglobal hpeak
  have hratio := hpair.middle_e2_score_ratio_bounds hW hqclosed hdq hvalue hderiv hgap hglobal
  obtain ⟨hDelta, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  obtain ⟨j, hApos, hside, hj, _, _, _, hhigh, hneutral, htail⟩ :=
    S.exists_conditional_missing_mass_cap hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hh hl => disjoint_left.mp S.hpartition.2.2.2.2.1 hh hl)
    · exact hN.mono (fun _ hh hl => disjoint_left.mp S.hpartition.2.2.2.2.2.2 hl hh)
  by_cases hsmall : q ≤ 157 / 1000
  · have hintercept := hW.e2_intercept_guard ⟨hq'.1, hq.2.le⟩ hdq hgap hglobal
    have hAsq : (S.originalAtomMass i) ^ 2 < (1 / 3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hthird hApos.le (by norm_num)
    have hscaled := mul_lt_mul_of_pos_left hAsq hδ
    have hguard : 2 * (1 + m) * (S.originalAtomMass i) ^ 2 <
        2 * (c - m * d) + m := by nlinarith
    obtain ⟨hρA, _, hlow⟩ := htail hguard
    have hatoms : ∀ j : S.I, j ≠ i →
        S.originalAtomMass j ≤ missingMassCapRadius d c m (S.originalAtomMass i) := by
      intro j hji
      rcases S.hfiberClass j j.property with hH | hL | hN
      · have h := hhigh j hji hH
        have hz : 0 ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) :=
          measureReal_nonneg
        linarith
      · exact hlow j hL
      · exact hneutral j hji hN
    have hsource := S.source_avoidance_cap_lower_bound i r u hir hiu hpair hW hd hgap
      hell.2 hrnot hunot (hatoms r hir.symm) (hatoms u hiu.symm) hhigh
    have hAr := hpair.off_source_atom_mass_le_score_ratio i hir hiu hW hd hgap
      hell.2 hrnot hunot
    have hrthird := offpair_ratio_le_third ⟨hq.1.le, hsmall⟩
    linarith [hratio.2.1]
  · have hqsharp : q ∈ Icc (157 / 1000 : ℝ) (1 / 5) :=
      ⟨(lt_of_not_ge hsmall).le, hq.2.le⟩
    obtain ⟨hDelta', k, hquarter, _, hk, _, _, _, _⟩ :=
      S.exists_original_forward_quarter_peak hW ⟨by linarith [hqsharp.1], hq.2.le⟩
        hdq hgap hglobal
    have hki : k = i := (hk S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta'
    subst k
    have hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3) :=
      ⟨hquarter.le, hthird.le⟩
    have hell23 : 2 / 3 ≤ -m := by
      rw [hneg]
      unfold LowerE2Scalar.multiplier
      rw [le_div_iff₀ (by linarith [hq.1])]
      linarith [hq.2]
    have hatomic : ∀ j : S.I, j ≠ i →
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H) →
        S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤
          4 / 25 := by
      intro j hji hjH
      have hb := S.middle_high_atom_closed_missing_sq_bound i j hji hW hd hgap hpeak
        hnonlow hjH hA hell23
      rw [hneg] at hb
      exact (MiddleE2UniversalSmallHead.closed_missing_lt_four_twentyfifths
        hqsharp hgamma hb).le
    have hmargin := MiddleE2UniversalSmallHead.selector_margin (A := S.originalAtomMass i) hqsharp
    rw [← hneg] at hmargin
    have hdiffuse := S.ae_middle_diffuse_high_outside_le i hW hd hgap hpeak hnonlow hA
      hell23 (R := 4 / 25) (by norm_num) (by linarith [hA.1])
      (by linarith [hgamma])
    have hrecipients := S.ae_nonpeak_high_outside_le hW i (4 / 25) hatomic hdiffuse
    obtain ⟨f, hf, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
    have hatoms : ∀ j : S.I, j ≠ i → S.originalAtomMass j ≤ 4 / 25 := by
      intro j hji
      rcases S.hfiberClass j j.property with hH | hL | hN
      · have h := hatomic j hji hH
        have hz : 0 ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) :=
          measureReal_nonneg
        linarith
      · exact hf.low_atom_mass_le_of_recipient_bound hW i (4 / 25) havoid hrecipients j hL
      · have hb := S.offpair_sharp_neutral_sq_bound i j hji hW hd hgap hpeak hnonlow hN hA hell23
        rw [hneg] at hb
        exact (MiddleE2UniversalSmallHead.closed_missing_lt_four_twentyfifths
          hqsharp hgamma hb).le
    have hsource := S.source_avoidance_cap_lower_bound i r u hir hiu hpair hW hd hgap
      hell.2 hrnot hunot (hatoms r hir.symm) (hatoms u hiu.symm) hatomic
    have hrcap := offpair_ratio_lt_two_fifths hqclosed
    linarith [hratio.2.1]
theorem middle_e2_off_pair_private_row (S : SelectedHighLowStructure W m)
    (i r u : S.I) (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i) :
    ∃ p : S.I, (p = r ∨ p = u) ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p}) ∧
      ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val → adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1 := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hchoice : ∃ p : S.I, (p = r ∨ p = u) ∧ S.fiberCompulsoryPredicate i {p} := by
    rcases S.middle_e2_off_pair_compulsory i r u hir hiu hpair hW hq hdq hvalue
      hderiv hgap hglobal hpeak with hr | hu
    · exact ⟨r, Or.inl rfl, hr⟩
    · exact ⟨u, Or.inr rfl, hu⟩
  obtain ⟨p, hp, hpred⟩ := hchoice
  have hsource := (S.ae_compulsorySource_iff_fiberPredicate i {p} hW).mono
    (fun _ hx => hx.mpr hpred)
  exact ⟨p, hp, hsource, S.ae_compulsory_fiber_private_row i p hW hd hgap hsource⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- FiniteDiffuseFlowSharpBudget
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem finite_dust_atomization_sharp_budget (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (n : ℕ) (C : Fin n → Set Ω) (hC : ∀ j, MeasurableSet (C j))
    (hCpos : ∀ j, 0 < (missingFlowEndpointLaw μ q) (C j))
    (hdis : Pairwise (Disjoint on C)) (hCD : ∀ j, C j ⊆ S.D)
    (A : ℝ) (hclasses : ∀ j, S.forwardClassMass q j ≤ A)
    (hCA : ∀ j, (missingFlowEndpointLaw μ q).real (C j) ≤ A)
    (i : S.I) (hmain : S.forwardClassMass q i = A)
    (hA : A ∈ Icc (1 / 4 : ℝ) (1 / 3)) :
    let T := (1 - A) / A
    (2 * (c - m * d) + m) +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) +
        (-m - 2 / 3) * ((∑' j, (S.forwardClassMass q j) ^ 2) +
          ∑ j, ((missingFlowEndpointLaw μ q).real (C j)) ^ 2) ≤
      2 * (A ^ 2 * (6 * T - T ^ 2) / 12) - (2 / 3) * A ^ 2 +
        ∑ j, ∫ p : Ω × Ω in C j ×ˢ C j, shiftedKernel W m p.1 p.2
          ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q) := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  obtain ⟨V, labels, hV, hlabels, hOld, hNew, _, hVA, _, hVd, hVc⟩ :=
    FiniteDustAtomization.exists_model hq.endpoint (hq.endpoint_fullFeasible hW.full)
      S.collapsedPartLabel S.measurable_collapsedPartLabel
      (by
        filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
        split_ifs at hp ⊢ <;> exact hp) n C hC hCpos hdis
      (fun j => (hCD j).trans S.diffuse_subset_collapsed_dust)
  have hmain' : MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q)
      labels (.inl i) = A := by
    simpa only [MultipartiteClassMasses.classMass, hOld, S.collapsedPartLabel_fiber,
      S.forwardClassMass_eq_fiber] using hmain
  have hparts : ∀ k, MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q)
      labels k ≤ MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q)
        labels (.inl i) := by
    intro k
    rw [hmain']
    cases k with
    | inl j => simpa only [MultipartiteClassMasses.classMass, hOld,
        S.collapsedPartLabel_fiber, S.forwardClassMass_eq_fiber] using hclasses j
    | inr j => simpa only [MultipartiteClassMasses.classMass, hNew] using hCA j
  have hApos : 0 < A := by linarith only [hA.1]
  obtain ⟨_, hmiddle, _⟩ := MultipartiteClassMasses.objective_sharp_countCells
    V hV labels hlabels (by
      filter_upwards [hVA] with p hp
      split_ifs at hp ⊢ <;> exact hp) (.inl i) (by rw [hmain']; exact hApos) hparts
  rw [hmain'] at hmiddle
  have hT : (1 - A) / A ∈ Icc (2 : ℝ) 3 := by
    constructor
    · apply (le_div_iff₀ hApos).mpr
      linarith only [hA.2]
    · apply (div_le_iff₀ hApos).mpr
      linarith only [hA.1]
  have hcost := hmiddle hT
  rw [hVc, hVd] at hcost
  have heq : (∑ j, ∫ p : Ω × Ω in C j ×ˢ C j, chargeKernel hq.endpoint p.1 p.2
        ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) =
      (∑ j, ∫ p : Ω × Ω in C j ×ˢ C j, shiftedKernel W m p.1 p.2
        ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q)) +
      m * ∑ j, ((missingFlowEndpointLaw μ q).real (C j)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hq.endpoint_diffuse_internal_charge hW hd hgap (C j) (hC j) (hCD j)
  rw [heq] at hcost
  have hbudget := hq.endpoint_budget hW
  have hmissing := hq.missing_density_eq_classMass_sq hW hd hgap
  dsimp only
  rw [hbudget, ← hmissing]
  nlinarith only [hcost]
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
end
end
-- SelectedMiddleSimultaneousSquareReserve
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical Function
namespace Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {q : Ω × Ω → ℝ}
theorem finite_low_middle_sharp_square_reserve (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (A : ℝ) (hA : 0 < A)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hmain : ∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
      (∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) →
      S.forwardClassMass r i = A)
    (hAbox : A ∈ Icc (1 / 4 : ℝ) (1 / 3)) (hell : 2 / 3 ≤ -m)
    (hcap : ∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
      (∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) →
      ∀ k, S.forwardClassMass r k ≤ A)
    {n : ℕ} (j : Fin n → S.I) (hj : Function.Injective j)
    (hjL : ∀ a, ∀ᵐ x ∂μ.restrict {x | S.ρ x = j a}, x ∈ S.L)
    (hjA : ∀ a, S.originalAtomMass (j a) ≤ A) :
    2 * (c - m * d) + m + (-m - 2 / 3) *
        ((∑' k, (S.keptAtomMass k) ^ 2) + ∑ a, (S.originalAtomMass (j a)) ^ 2) ≤
      2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
        (2 / 3) * A ^ 2 := by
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
  have hmcoef : m + 2 / 3 ≤ 0 := by linarith
  have htbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      2 * (c - m * d) + m + (-m - 2 / 3) *
        ((∑' z, (S.keptAtomMass z) ^ 2) +
          ∑ v, if κ v = none then (t * a v) ^ 2 else (a v) ^ 2) ≤
        2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
          (2 / 3) * A ^ 2 := by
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
      (integral_nonneg_of_ae
        (ae_restrict_of_ae (MissingFlow.nonnegative_marginals hq.nonnegative).1))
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
    have hbudget := hr.finite_dust_atomization_sharp_budget hW hd hgap k
      (fun v => C (e v)) (fun v => hC (e v))
      (fun v => (ENNReal.toReal_pos_iff.mp (hβpos v)).1)
      (fun v w hvw => hCdis (fun heq => hvw (he heq)))
      (fun v => hCD (e v) (heD v)) A hclasses hβA i
      (hmain r hr hrAvoid) hAbox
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
    have hcombined : 2 * (c - m * d) + m + (-m - 2 / 3) *
        ((∑' z, (S.keptAtomMass z) ^ 2) +
          (∑ v, if κ v = none then 0 else (a v) ^ 2) +
          (∑ v : Fin k, (t * a (e v)) ^ 2)) ≤
        2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
          (2 / 3) * A ^ 2 + ε := by
      have hmulR := mul_le_mul_of_nonpos_left hreserve hmcoef
      have hmulB := mul_le_mul_of_nonpos_left hβsq hmcoef
      change (∑' z, (S.keptAtomMass z) ^ 2) +
        (∑ v, if κ v = none then 0 else (a v) ^ 2) ≤ _ at hreserve
      change _ ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ r) + 8 * (∑ v, β v * η v) at henergy
      change 2 * (c - m * d) + m +
        KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ r) +
        (-m - 2 / 3) * ((∑' z, (S.forwardClassMass r z) ^ 2) +
          ∑ v, (β v) ^ 2) ≤
        2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
          (2 / 3) * A ^ 2 + _ at hbudget
      change (m + 2 / 3) * (∑' z, (S.forwardClassMass r z) ^ 2) ≤
        (m + 2 / 3) * ((∑' z, (S.keptAtomMass z) ^ 2) +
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
  have hclosed : IsClosed {t : ℝ | 2 * (c - m * d) + m + (-m - 2 / 3) *
      ((∑' z, (S.keptAtomMass z) ^ 2) +
        ∑ v, if κ v = none then (t * a v) ^ 2 else (a v) ^ 2) ≤
      2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
          (2 / 3) * A ^ 2} :=
    isClosed_le (continuous_const.add (continuous_const.mul (continuous_const.add hcont)))
      continuous_const
  have hmem : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have h := closure_minimal (fun t ht => htbound t ht) hclosed hmem
  change 2 * (c - m * d) + m + (-m - 2 / 3) *
    ((∑' z, (S.keptAtomMass z) ^ 2) +
      ∑ v, if κ v = none then (1 * a v) ^ 2 else (a v) ^ 2) ≤
    2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
          (2 / 3) * A ^ 2 at h
  simpa only [one_mul, ite_self] using h
theorem middle_original_atomic_square_sharp_reserve (hq : S.IsFullForwardFlow q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (i : S.I) (A : ℝ) (hA : 0 < A)
    (havoid : ∀ᵐ p ∂μ.prod μ, q p ≠ 0 → S.ρ p.1 ≠ i)
    (hmain : ∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
      (∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) →
      S.forwardClassMass r i = A)
    (hAbox : A ∈ Icc (1 / 4 : ℝ) (1 / 3)) (hell : 2 / 3 ≤ -m)
    (hcap : ∀ (r : Ω × Ω → ℝ), S.IsFullForwardFlow r →
      (∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) →
      ∀ k, S.forwardClassMass r k ≤ A)
    (hbound : ∀ k, S.originalAtomMass k ≤ A) :
    2 * (c - m * d) + m + (-m - 2 / 3) *
        (∑' k, (S.originalAtomMass k) ^ 2) ≤
      2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
        (2 / 3) * A ^ 2 := by
  let L := {k : S.I // ∀ᵐ x ∂μ.restrict {x | S.ρ x = k}, x ∈ S.L}
  have hsum : Summable (fun k : L => (S.originalAtomMass k.val) ^ 2) :=
    S.originalAtomMass_sq_summable.subtype _
  have hfinite (F : Finset L) :
      (∑ k ∈ F, (-m - 2 / 3) * (S.originalAtomMass k.val) ^ 2) ≤
        2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
          (2 / 3) * A ^ 2 - (2 * (c - m * d) + m) -
          (-m - 2 / 3) * (∑' k, (S.keptAtomMass k) ^ 2) := by
    let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
    let j : Fin (Fintype.card F) → S.I := fun v => (e v).val.val
    have hj : Function.Injective j := fun _ _ h => e.injective (Subtype.ext (Subtype.ext h))
    have hjL (v : Fin (Fintype.card F)) :
        ∀ᵐ x ∂μ.restrict {x | S.ρ x = j v}, x ∈ S.L := (e v).val.property
    have hb := hq.finite_low_middle_sharp_square_reserve hW hd hgap i A hA havoid
      hmain hAbox hell hcap j hj hjL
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
  have htotal := (hsum.mul_left (-m - 2 / 3)).tsum_le_of_sum_le hfinite
  rw [tsum_mul_left] at htotal
  have hsplit := S.original_square_reserve_split
  change (∑' k, (S.keptAtomMass k) ^ 2) +
    (∑' k : L, (S.originalAtomMass k.val) ^ 2) = _ at hsplit
  rw [← hsplit]
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure.IsFullForwardFlow
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem middle_original_total_square_sharp_gap_bound
    (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hell : 2 / 3 ≤ -m) :
    2 * (c - m * d) + m + (-m - 2 / 3) *
        ((∑' k, (S.originalAtomMass k) ^ 2) - (S.originalAtomMass i) ^ 2) ≤
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  let A := S.originalAtomMass i
  have hApos : 0 < A := by dsimp only [A]; linarith only [hA.1]
  have hmain (r : Ω × Ω → ℝ) (hr : S.IsFullForwardFlow r)
      (havoid : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) :
      S.forwardClassMass r i = A :=
    hr.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  obtain ⟨hΔ, j, _, _, hjpeak, _, hlargest, _, _⟩ :=
    S.exists_unique_largest_original_forward_peak hW hd hgap
  have hcap (r : Ω × Ω → ℝ) (hr : S.IsFullForwardFlow r)
      (havoid : ∀ᵐ p ∂μ.prod μ, r p ≠ 0 → S.ρ p.1 ≠ i) :
      ∀ k, S.forwardClassMass r k ≤ A := by
    have hret := hmain r hr havoid
    intro k
    by_cases hki : k = i
    · rw [hki, hret]
    · have hsep := (hpeak r hr).2.2 k hki
      rw [hret] at hsep
      linarith
  have hji : i = j := ForwardPeak.IsSeparatedPeak.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2
    (hjpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  have hbound (k : S.I) : S.originalAtomMass k ≤ A := by
    change S.originalAtomMass k ≤ S.originalAtomMass i
    rw [hji]
    by_cases hkj : k = j
    · rw [hkj]
    · exact (hlargest k hkj).le
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hreserve := hq.middle_original_atomic_square_sharp_reserve hW hd hgap i A
    hApos havoid hmain hA hell hcap hbound
  have hid : 2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
      (-m) * A ^ 2 = (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 := by
    field_simp
    ring
  change 2 * (c - m * d) + m + (-m - 2 / 3) *
    ((∑' k, (S.originalAtomMass k) ^ 2) - A ^ 2) ≤ _
  nlinarith only [hreserve, hid]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddlePrivateFailedInsertion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p : S.I} {c d : ℝ}
abbrev atomRow (S : SelectedHighLowStructure W m) (j : S.I) (y : Ω) : ℝ :=
  ∫ x in {x | S.ρ x = j.val}, PhysicalRepresentative.charge W m x y ∂μ
abbrev atomExtraHole (S : SelectedHighLowStructure W m) (j p : S.I) : Set Ω :=
  (S.rootNeighborhood j)ᶜ \ ({x | S.ρ x = j.val} ∪ {x | S.ρ x = p.val})
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurable_atomRow (S : SelectedHighLowStructure W m) (j : S.I) :
    Measurable (S.atomRow j) :=
  (PhysicalRepresentative.measurable_charge W m).stronglyMeasurable.integral_prod_left'.measurable
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_charge_left (y : Ω) (J : Set Ω) :
    Integrable (fun x => PhysicalRepresentative.charge W m x y) (μ.restrict J) :=
  Integrable.of_bound ((PhysicalRepresentative.measurable_charge W m).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable 3
    (Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem atomRow_abs_le (S : SelectedHighLowStructure W m) (j : S.I) (y : Ω) :
    |S.atomRow j y| ≤ 3 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.restrict {x | S.ρ x = j.val})
    (f := fun x => PhysicalRepresentative.charge W m x y) (C := 3)
    (Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y))
  rw [Real.norm_eq_abs] at h
  have hX1 : (μ.restrict {x | S.ρ x = j.val}).real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_le_one
  nlinarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem atomRow_le (S : SelectedHighLowStructure W m) (j : S.I) (y : Ω) :
    S.atomRow j y ≤ μ.real {x | S.ρ x = j.val} := by
  have h := integral_mono_ae (integrable_charge_left (W := W) (m := m) y {x | S.ρ x = j.val})
    (integrable_const (1 : ℝ))
    (Eventually.of_forall (fun x => (PhysicalRepresentative.charge_mem_Icc W m x y).2))
  rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  exact h
theorem ae_atomRow_zero (S : SelectedHighLowStructure W m) (j : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, y ∉ S.rootNeighborhood j → S.atomRow j y = 0 := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hswap.ae (S.ae_root_adjacency j hW hd hgap))]
    with y hy hyN
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hy, ae_restrict_mem (S.hfibers j.val j.property).1]
    with x hx hxJ
  apply PhysicalRepresentative.charge_zero_of_nonedge
  cases hb : PhysicalRepresentative.adjacency W m x y
  · rfl
  · exact False.elim (hyN ((hx hxJ).mp hb))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_of_fiber_section (S : SelectedHighLowStructure W m) (j : S.I)
    (T : Ω → Prop) (h : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = j.val → T z.2) : ∀ᵐ y ∂μ, T y := by
  obtain ⟨x, hx, hsec⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j.val j.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h))
  exact hsec.mono (fun _ hy => hy hx)
theorem ae_private_root_mem_atomNeighborhood (S : SelectedHighLowStructure W m)
    (i p j : S.I) (hji : j ≠ i) (hjp : j ≠ p)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ y ∂μ, S.ρ y = i.val → y ∈ S.rootNeighborhood j := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  apply S.ae_of_fiber_section j
  filter_upwards [S.ae_root_adjacency j hW hd hgap, hswap.ae (S.ae_root_adjacency i hW hd hgap),
    Measure.quasiMeasurePreserving_fst.ae
      (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate)] with z hJ hI hN hzj hzi
  have hne : S.ρ z.1 ≠ i.val ∧ S.ρ z.1 ≠ p.val :=
    ⟨fun h => hji (Subtype.ext (hzj.symm.trans h)), fun h => hjp (Subtype.ext (hzj.symm.trans h))⟩
  have hadj : PhysicalRepresentative.adjacency W m z.2 z.1 = true := (hI hzi).mpr (hN.mpr hne)
  rw [PhysicalRepresentative.adjacency_symm] at hadj
  exact (hJ hzj).mp hadj
theorem ae_second_root_not_mem_atomNeighborhood (S : SelectedHighLowStructure W m)
    (p j : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hJP : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∉ S.rootNeighborhood p) :
    ∀ᵐ y ∂μ, S.ρ y = p.val → y ∉ S.rootNeighborhood j := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  apply S.ae_of_fiber_section j
  filter_upwards [S.ae_root_adjacency j hW hd hgap, hswap.ae (S.ae_root_adjacency p hW hd hgap),
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_iff' (S.hfibers j.val j.property).1).mp hJP)] with z hJ hP hout hzj hzp hzN
  have hadj := (hJ hzj).mpr hzN
  rw [PhysicalRepresentative.adjacency_symm] at hadj
  exact hout hzj ((hP hzp).mp hadj)
theorem ae_atom_independent (S : SelectedHighLowStructure W m) (j : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = j.val → S.ρ z.2 = j.val →
      PhysicalRepresentative.adjacency W m z.1 z.2 = false := by
  filter_upwards [S.ae_root_adjacency j hW hd hgap] with z h h1 h2
  cases hb : PhysicalRepresentative.adjacency W m z.1 z.2
  · rfl
  · exact False.elim (((h h1).mp hb).1 h2)
namespace PrivatePhysicalPrimal
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_indicator_mul {n : ℕ} (τ : Measure (Fin n → Ω)) [IsFiniteMeasure τ]
    (E : Set (Fin n → Ω)) (hE : MeasurableSet E) (g : (Fin n → Ω) → ℝ) (hg : Measurable g)
    (hgi : Integrable g τ) :
    Integrable (fun v => E.indicator (fun _ => (1 : ℝ)) v * g v) τ :=
  hgi.mono ((measurable_const.indicator hE).mul hg).aestronglyMeasurable
    (Eventually.of_forall (fun v => by by_cases hv : v ∈ E <;> simp [hv]))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_row_sum {n : ℕ} (τ : Measure (Fin n → Ω)) [IsFiniteMeasure τ]
    (j : S.I) : Integrable (fun v : Fin n → Ω => ∑ k, S.atomRow j (v k)) τ :=
  integrable_finsetSum _ (fun k _ => Integrable.of_bound
    ((S.measurable_atomRow j).comp (measurable_pi_apply k)).aestronglyMeasurable 3
    (Eventually.of_forall (fun v => by
      simpa [Real.norm_eq_abs] using S.atomRow_abs_le j (v k))))
set_option maxHeartbeats 1100000 in
theorem atom_parent_stock_le (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (j : S.I) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v *
          ∑ k, S.atomRow j (v k)) ∂P.laws n) ≤
      μ.real {x | S.ρ x = j.val} * ∫ y, S.atomRow j y ∂μ := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let F := {x | S.ρ x = j.val}
  let N := S.rootNeighborhood j
  have hFm : MeasurableSet F := (S.hfibers j.val j.property).1
  have hNm : MeasurableSet N := S.measurableSet_rootNeighborhood j
  have hFpos : 0 < μ F := (S.hfibers j.val j.property).2.1
  let a := μ.real F
  let φ : Ω → ℝ := S.atomRow j
  have hφm : Measurable φ := S.measurable_atomRow j
  have hφB (y : Ω) : |φ y| ≤ 3 := S.atomRow_abs_le j y
  have hφzero := S.ae_atomRow_zero j hW hd hgap
  have hzeroF : ∀ᵐ y ∂μ, y ∈ F → φ y = 0 :=
    hφzero.mono (fun y hy hyF => hy (fun hN => hN.1 hyF))
  have hE : MeasurableSet {z : Ω × Ω | PhysicalRepresentative.adjacency W m z.1 z.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hleaves : PhysicalPrimal.rootLeaves P.laws F = μ F • μ.restrict N := by
    apply PhysicalPrimal.rootLeaves_graphDemand_homogeneous P.laws μ _ hE P.feasible.2.2.2
      F _ hFm
    have hle : (μ.restrict F).prod μ ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    filter_upwards [ae_mono hle (S.ae_root_adjacency j hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hFm)] with z hz hzF
    exact hz hzF
  have hK : Integrable (fun z : Ω × Ω => if z.1 ∈ F then φ z.2 else 0)
      (PhysicalPrimal.occupation P.laws) := by
    have hKm : Measurable (fun z : Ω × Ω => if z.1 ∈ F then φ z.2 else 0) :=
      Measurable.ite (hFm.preimage measurable_fst) (hφm.comp measurable_snd) measurable_const
    have hKi : Integrable (fun z : Ω × Ω => if z.1 ∈ F then φ z.2 else 0) (μ.prod μ) :=
      Integrable.of_bound hKm.aestronglyMeasurable 3 (Eventually.of_forall (fun z => by
        split_ifs
        · simpa [Real.norm_eq_abs] using hφB z.2
        · simp))
    rw [P.feasible.2.2.2]
    exact hKi.mono_measure Measure.restrict_le_self
  have hstock := PhysicalPrimal.integral_rootLeaves_eq_sum_of_cap P.orderCap P.laws
    (fun n hn => P.capped n (Or.inr hn)) F hFm φ hφm (by convert hK)
  rw [hleaves, integral_smul_measure] at hstock
  have hφi : Integrable φ μ := Integrable.of_bound hφm.aestronglyMeasurable 3
    (Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hφB y))
  have hNint : (∫ y in N, φ y ∂μ) = ∫ y, φ y ∂μ := by
    rw [← integral_add_compl hNm hφi]
    have h0 : (∫ y in Nᶜ, φ y ∂μ) = 0 := by
      apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [hφzero] with y hy hyN
      exact hy hyN
    rw [h0, add_zero]
  rw [hNint] at hstock
  have hφrow (y : Ω) : φ y = a * S.rootChargeRow j y := by
    simp only [φ, atomRow, rootChargeRow, ProbabilityTheory.cond, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv, a, measureReal_def]
    rw [← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hFpos.ne' (measure_ne_top μ _)).ne',
      one_mul]
  let G : Ω × Ω → Bool := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y : Ω × Ω → ℝ := Function.uncurry (PhysicalRepresentative.charge W m)
  have hG : Measurable G := PhysicalRepresentative.measurable_adjacency W m
  have hY : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hYb : ∀ z, |Y z| ≤ 3 := fun z => PhysicalRepresentative.charge_bound W m z.1 z.2
  have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro k _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic k] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry
      (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  have hpairgood : ∀ᵐ z ∂μ.prod μ, PhysicalCliqueRepresentative.PairRegular μ G Y z ∧
      (S.ρ z.1 = j.val → φ z.2 = a * PhysicalRepresentative.charge W m z.1 z.2) ∧
      (S.ρ z.1 = j.val → S.ρ z.2 = j.val → G z = false) := by
    filter_upwards [PhysicalCliqueRepresentative.ae_pairRegular μ hG hY 3 hYb,
      S.ae_root_charge j hW hd hgap, S.ae_atom_independent j hW hd hgap] with z hreg hr hind
    exact ⟨hreg, fun hz => by rw [hφrow, hr hz], hind⟩
  have horder (n : ℕ) : (∫ v, (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
      ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v * ∑ k, φ (v k)) ∂P.laws n) ≤
      ∫ v, (PhysicalPrimal.tupleCount F v : ℝ) * (∑ k, φ (v k)) -
        (∑ k, if v k ∈ F then φ (v k) else 0) ∂P.laws n := by
    by_cases hn : 2 ≤ n
    swap
    · have hz : P.laws n = 0 := by
        interval_cases n
        · exact P.feasible.1
        · exact P.feasible.2.1
      simp [hz]
    have hdemand : PhysicalPrimal.graphDemand μ
        {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true} ≪ μ.prod μ :=
      Measure.absolutelyContinuous_restrict
    have hpairs : ∀ x y : Fin n, x ≠ y →
        (P.laws n).map (fun v => (v x, v y)) ≪ μ.prod μ := fun x y hxy =>
      (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
        P.feasible.2.2.2 n ⟨(x, y), hxy⟩).trans hdemand
    have hpr : ∀ᵐ v ∂P.laws n, ∀ x y : Fin n, x ≠ y →
        PhysicalCliqueRepresentative.PairRegular μ G Y (v x, v y) ∧
        (S.ρ (v x) = j.val → φ (v y) = a * PhysicalRepresentative.charge W m (v x) (v y)) ∧
        (S.ρ (v x) = j.val → S.ρ (v y) = j.val → G (v x, v y) = false) := by
      apply ae_all_iff.mpr
      intro x
      apply ae_all_iff.mpr
      intro y
      by_cases hxy : x = y
      · exact Eventually.of_forall (fun _ h => (h hxy).elim)
      · exact (ae_of_ae_map ((measurable_pi_apply x).prodMk
          (measurable_pi_apply y)).aemeasurable ((hpairs x y hxy).ae_le hpairgood)).mono
            (fun _ h _ => h)
    have hcz := ae_coordinates P n _ hzeroF
    have hmono : ∀ᵐ v ∂P.laws n,
        (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
          ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v * ∑ k, φ (v k)) ≤
        (PhysicalPrimal.tupleCount F v : ℝ) * (∑ k, φ (v k)) -
          (∑ k, if v k ∈ F then φ (v k) else 0) := by
      filter_upwards [hpr, hcz, P.feasible.2.2.1 n, P.tight_physical n] with v hv hz hcl ht
      have hdiag : (∑ k, if v k ∈ F then φ (v k) else 0) = 0 :=
        Finset.sum_eq_zero (fun k _ => by split_ifs with hk; exacts [hz k hk, rfl])
      rw [hdiag, sub_zero]
      by_cases hEF : v ∈ firstRootEvent S j n
      · obtain ⟨j0, hj0⟩ := hEF
        have hcount : PhysicalPrimal.tupleCount F v = 1 := by
          apply PhysicalPrimal.tupleCount_eq_one_of_unique
          refine ⟨j0, hj0, fun k hk => ?_⟩
          by_contra hkj
          have hfalse := (hv k j0 hkj).2.2 hk hj0
          have htrue : G (v k, v j0) = true := hcl k j0 hkj
          rw [hfalse] at htrue
          contradiction
        have hstar : 0 ≤ ∑ k, φ (v k) := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          let σ := Equiv.swap (0 : Fin (k + 1)) j0
          let w : Fin k → Ω := fun l => v (σ l.succ)
          have hsum : (∑ l, φ (v l)) = φ (v j0) + ∑ l, φ (w l) := by
            rw [← Equiv.sum_comp σ, Fin.sum_univ_succ]
            simp [σ, w]
          have hw (l : Fin k) : φ (w l) = a * PhysicalRepresentative.charge W m (v j0) (w l) := by
            have hne : j0 ≠ σ l.succ := by
              intro h
              have : σ l.succ = σ 0 := by simp [σ, ← h]
              exact Fin.succ_ne_zero l (σ.injective this)
            exact (hv j0 (σ l.succ) hne).2.1 hj0
          have hcons : (fun l => v (σ l)) = (Fin.cons (v j0) w : Fin (k + 1) → Ω) := by
            funext l
            cases l using Fin.cases with
            | zero => simp [σ]
            | succ l => rfl
          have hcharge := PhysicalTriangleExposure.charge_comp_equiv Y v σ
          rw [hcons, PhysicalTriangleExposure.charge_cons Y
            (PhysicalRepresentative.charge_symm W m) w (v j0), ht] at hcharge
          have hσne (x y : Fin k) (hxy : x ≠ y) : σ x.succ ≠ σ y.succ := fun h =>
            hxy (Fin.succ_injective _ (σ.injective h))
          have hwcl : PhysicalCliqueRepresentative.Clique G w := fun x y hxy =>
            hcl (σ x.succ) (σ y.succ) (hσne x y hxy)
          have hwreg : ∀ x y, x ≠ y →
              PhysicalCliqueRepresentative.PairRegular μ G Y (w x, w y) :=
            fun x y hxy => (hv (σ x.succ) (σ y.succ) (hσne x y hxy)).1
          have hwle := PhysicalCliqueRepresentative.charge_le_of_pairRegular μ hG hY 3
            (by norm_num) hYb htest k w hwcl hwreg
          rw [hsum, hz j0 hj0, zero_add]
          simp_rw [hw]
          rw [← Finset.mul_sum]
          have ha0 : 0 ≤ a := measureReal_nonneg
          change 0 ≤ a * ∑ l, Y (v j0, w l)
          exact mul_nonneg ha0 (by linarith)
        rw [indicator_of_mem (show v ∈ firstRootEvent S j n from ⟨j0, hj0⟩), one_mul,
          hcount, Nat.cast_one, one_mul]
        by_cases hEI : v ∈ firstRootEvent S i n
        · rw [indicator_of_mem hEI, one_mul]
        · rw [indicator_of_notMem hEI, zero_mul]
          exact hstar
      · rw [indicator_of_notMem hEF, zero_mul, mul_zero]
        have hcount : PhysicalPrimal.tupleCount F v = 0 := by
          simp only [firstRootEvent, mem_ofPred_eq, not_exists] at hEF
          simp [PhysicalPrimal.tupleCount, F, hEF]
        simp [hcount]
    have hint1 : Integrable (fun v => (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v * ∑ k, φ (v k))) (P.laws n) :=
      integrable_indicator_mul _ _ (measurableSet_firstRootEvent S i n) _
        ((measurable_const.indicator (measurableSet_firstRootEvent S j n)).mul
          (Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun k _ => hφm.comp (measurable_pi_apply k))))
        (integrable_indicator_mul _ _ (measurableSet_firstRootEvent S j n) _
          (Finset.measurable_sum _ (fun k _ => hφm.comp (measurable_pi_apply k)))
          (integrable_row_sum _ j))
    have hint2 : Integrable (fun v => (PhysicalPrimal.tupleCount F v : ℝ) * (∑ k, φ (v k)) -
        (∑ k, if v k ∈ F then φ (v k) else 0)) (P.laws n) := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (n * (n * 3) + n * 3)
        (Eventually.of_forall (fun v => ?_))
      · exact ((measurable_from_nat.comp (PhysicalPrimal.measurable_tupleCount F hFm)).mul
          (Finset.measurable_sum _ (fun k _ => hφm.comp (measurable_pi_apply k)))).sub
          (Finset.measurable_sum _ (fun k _ => Measurable.ite
            (hFm.preimage (measurable_pi_apply k)) (hφm.comp (measurable_pi_apply k))
            measurable_const))
      · have hs : |∑ k, φ (v k)| ≤ n * 3 := by
          calc
            _ ≤ ∑ k, |φ (v k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin n, (3 : ℝ) := Finset.sum_le_sum (fun k _ => hφB (v k))
            _ = n * 3 := by simp
        have hs' : |∑ k, if v k ∈ F then φ (v k) else 0| ≤ n * 3 := by
          calc
            _ ≤ ∑ k, |if v k ∈ F then φ (v k) else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin n, (3 : ℝ) := Finset.sum_le_sum (fun k _ => by
                split_ifs
                · exact hφB (v k)
                · simp)
            _ = n * 3 := by simp
        have hc : |(PhysicalPrimal.tupleCount F v : ℝ)| ≤ n := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast PhysicalPrimal.tupleCount_le F v
        rw [Real.norm_eq_abs]
        calc
          _ ≤ |(PhysicalPrimal.tupleCount F v : ℝ) * (∑ k, φ (v k))| +
              |∑ k, if v k ∈ F then φ (v k) else 0| := abs_sub _ _
          _ ≤ n * (n * 3) + n * 3 := by
            rw [abs_mul]
            gcongr
    exact integral_mono_ae hint1 hint2 hmono
  have hstock' : (μ F).toReal • (∫ y, φ y ∂μ) =
      ∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
        (PhysicalPrimal.tupleCount F v : ℝ) * (∑ k, φ (v k)) -
          (∑ k, if v k ∈ F then φ (v k) else 0) ∂P.laws n := by
    rw [hstock]
    exact Finset.sum_congr rfl (fun n _ => integral_congr_ae (Eventually.of_forall
      (fun v => by
        dsimp only
        congr 1
        exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> rfl))))
  calc
    _ ≤ _ := Finset.sum_le_sum (fun n _ => horder n)
    _ = _ := hstock'.symm
    _ = _ := by
      rw [smul_eq_mul, measureReal_def]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem bad_parent_mass_le (P : S.PrivatePhysicalPrimal i p c)
    (Λ : Set Ω) (hΛ : MeasurableSet Λ)
    (hroot : ∀ᵐ y ∂μ, S.ρ y = i.val → y ∉ Λ) :
    (∑ n ∈ Finset.range (P.orderCap + 1),
      (P.laws n).real (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ})) ≤
      μ.real {x | S.ρ x = i.val} * μ.real Λ := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let I := {x | S.ρ x = i.val}
  have hn (n : ℕ) : (P.laws n) (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}) ≤
      PhysicalPrimal.orderRootLeaves n (P.laws n) I Λ := by
    have hcoord := ae_coordinates P n _ hroot
    have hsub : ∀ᵐ v ∂P.laws n, v ∈ firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ} →
        v ∈ ⋃ ab : PhysicalPrimal.PairIndex n,
          (fun v : Fin n → Ω => v ab.val.2) ⁻¹' Λ ∩ {v | v ab.val.1 ∈ I} := by
      filter_upwards [hcoord] with v hv hvE
      obtain ⟨⟨k, hk⟩, k0, hk0⟩ := hvE
      have hne : k ≠ k0 := by
        rintro rfl
        exact hv k hk hk0
      exact mem_iUnion.mpr ⟨⟨(k, k0), hne⟩, hk0, hk⟩
    calc
      _ ≤ _ := measure_mono_ae hsub
      _ ≤ _ := measure_iUnion_fintype_le _ _
      _ = _ := by
        rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
        apply Finset.sum_congr rfl
        intro ab _
        rw [Measure.map_apply (measurable_pi_apply _) hΛ,
          Measure.restrict_apply (hΛ.preimage (measurable_pi_apply _))]
  have hsumE : (∑ n ∈ Finset.range (P.orderCap + 1),
      (P.laws n) (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ})) ≤ μ I * μ Λ := by
    calc
      _ ≤ ∑ n ∈ Finset.range (P.orderCap + 1),
          PhysicalPrimal.orderRootLeaves n (P.laws n) I Λ := Finset.sum_le_sum (fun n _ => hn n)
      _ ≤ ∑' n, PhysicalPrimal.orderRootLeaves n (P.laws n) I Λ := ENNReal.sum_le_tsum _
      _ = PhysicalPrimal.rootLeaves P.laws I Λ := by
        rw [PhysicalPrimal.rootLeaves, Measure.sum_apply _ hΛ]
      _ = μ I * μ.restrict ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ Λ := by
        rw [P.leaves_first, Measure.smul_apply, smul_eq_mul]
      _ ≤ μ I * μ Λ := by
        gcongr
        exact Measure.restrict_le_self
  calc
    _ = (∑ n ∈ Finset.range (P.orderCap + 1),
        (P.laws n) (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ})).toReal := by
      rw [ENNReal.toReal_sum (fun n _ => measure_ne_top _ _)]
      rfl
    _ ≤ (μ I * μ Λ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hsumE
    _ = _ := by
      rw [ENNReal.toReal_mul]
      rfl
def positiveRootExcess (P : S.PrivatePhysicalPrimal i p c) : ℝ :=
  ∑ n ∈ Finset.range (P.orderCap + 1),
    max ((n : ℝ) - 3) 0 * (P.laws n).real (firstRootEvent S i n)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem positiveRootExcess_eq (P : S.PrivatePhysicalPrimal i p c) :
    P.positiveRootExcess = P.rootExcess + (P.laws 2).real (firstRootEvent S i 2) := by
  rw [P.rootExcess_eq_sum, positiveRootExcess]
  have h2 : 2 ∈ Finset.range (P.orderCap + 1) :=
    Finset.mem_range.mpr (by have := P.orderCap_ge_two; omega)
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single 2]
  · norm_num
  · intro n _ hn2
    by_cases h3 : 3 ≤ n
    · have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
      rw [max_eq_left (by linarith)]
      ring
    · have hz : P.laws n = 0 := by
        interval_cases n
        · exact P.feasible.1
        · exact P.feasible.2.1
        · exact absurd rfl hn2
      simp [hz, measureReal_def]
  · intro h
    exact absurd h2 h
theorem failed_insertion_atom (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m ≤ 1)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (j : S.I) (hji : j ≠ i) (hjp : j ≠ p)
    (hJP : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∉ S.rootNeighborhood p) :
    (μ.real {x | S.ρ x = i.val} - μ.real {x | S.ρ x = j.val}) * (∫ y, S.atomRow j y ∂μ) -
        μ.real {x | S.ρ x = j.val} * μ.real {x | S.ρ x = i.val} *
          μ.real (S.atomExtraHole j p) -
        μ.real {x | S.ρ x = j.val} * P.positiveRootExcess ≤
      (μ.real {x | S.ρ x = i.val} ^ 2 -
          (∑ n ∈ Finset.range (P.orderCap + 1), (P.laws n).real (firstRootEvent S i n)) +
          μ.real {x | S.ρ x = i.val} * μ.real (S.atomExtraHole j p)) *
        ∫ x in {x | S.ρ x = j.val}, S.rootChargeRow i x ∂μ := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let J := {x | S.ρ x = j.val}
  let Λ := S.atomExtraHole j p
  let cI := ∫ x in J, S.rootChargeRow i x ∂μ
  let a := μ.real J
  have hJm : MeasurableSet J := (S.hfibers j.val j.property).1
  have hPm : MeasurableSet {x | S.ρ x = p.val} := (S.hfibers p.val p.property).1
  have hΛm : MeasurableSet Λ :=
    (S.measurableSet_rootNeighborhood j).compl.diff (hJm.union hPm)
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hφm := S.measurable_atomRow j
  have hzero := S.ae_atomRow_zero j hW hd hgap
  have hIN := S.ae_private_root_mem_atomNeighborhood i p j hji hjp hW hd hgap hprivate
  have hPN := S.ae_second_root_not_mem_atomNeighborhood p j hW hd hgap hJP
  have hφI : ∀ᵐ y ∂μ, S.ρ y = i.val → S.atomRow j y = cI := by
    filter_upwards [Measure.ae_ae_of_ae_prod (S.ae_root_charge i hW hd hgap)] with y hy hyi
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hy] with x hx
    rw [PhysicalRepresentative.charge_symm]
    exact hx hyi
  have hφP : ∀ᵐ y ∂μ, S.ρ y = p.val → S.atomRow j y = 0 := by
    filter_upwards [hzero, hPN] with y h1 h2 hy
    exact h1 (h2 hy)
  have hφΛ : ∀ᵐ y ∂μ, y ∈ Λ → S.atomRow j y = 0 := by
    filter_upwards [hzero] with y h hy
    exact h hy.1
  have hrootΛ : ∀ᵐ y ∂μ, S.ρ y = i.val → y ∉ Λ := by
    filter_upwards [hIN] with y h hy hyΛ
    exact hyΛ.1 (h hy)
  have hjoin : ∀ᵐ z ∂μ.prod μ, z.1 ∈ J → z.2 ∉ J ∪ Λ → S.ρ z.2 ≠ p.val →
      PhysicalRepresentative.adjacency W m z.1 z.2 = true := by
    filter_upwards [S.ae_root_adjacency j hW hd hgap] with z h hz1 hz2 hz3
    apply (h hz1).mpr
    by_contra hN
    exact hz2 (Or.inr ⟨hN, fun h' => h'.elim (fun h1 => hz2 (Or.inl h1)) hz3⟩)
  have hmle : m ≤ 0 := (hW.strict_gap_structure hd hgap).multiplier_neg.le
  have hrcI : Integrable (S.rootChargeRow i) μ :=
    Integrable.of_bound (S.measurable_rootChargeRow i).aestronglyMeasurable 3
      (Eventually.of_forall (fun y => by
        have := S.rootChargeRow_mem_Icc i y
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [this.1, this.2]))
  have hcIlo : m * a ≤ cI := by
    have h := setIntegral_mono_ae (μ := μ) (s := J) (f := fun _ => m)
      (integrable_const _).integrableOn hrcI.integrableOn
      (ae_rootChargeRow_ge S i hW hd hgap hmle)
    simpa [setIntegral_const, a, mul_comm] using h
  have haci : 0 ≤ a + cI := by nlinarith [mul_nonneg (show 0 ≤ m + 1 by linarith) ha0]
  have hpoint (n : ℕ) : ∀ᵐ v ∂P.laws n,
      (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v * ∑ k, S.atomRow j (v k) ≤
        (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
            ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v *
              ∑ k, S.atomRow j (v k)) +
          (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}).indicator (fun _ => a + cI) v +
          (firstRootEvent S i n).indicator (fun _ => a * max ((n : ℝ) - 3) 0) v := by
    filter_upwards [P.ae_averaged_insertion hW hd hgap J (J ∪ Λ) hJm hjoin n,
      ae_coordinates P n _ hφI, ae_coordinates P n _ hφΛ,
      ae_coordinates P n _ hrootΛ] with v hins hI hΛ hr
    have hmax : 0 ≤ a * max ((n : ℝ) - 3) 0 := mul_nonneg ha0 (le_max_right _ _)
    by_cases hEI : v ∈ firstRootEvent S i n
    swap
    · have hnot : v ∉ firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ} := fun h => hEI h.1
      simp [indicator_of_notMem hEI, indicator_of_notMem hnot]
    simp only [indicator_of_mem hEI, one_mul]
    by_cases hEJ : v ∈ firstRootEvent S j n
    · rw [indicator_of_mem hEJ, one_mul]
      have h2 : 0 ≤ (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}).indicator
          (fun _ => a + cI) v := indicator_nonneg (fun _ _ => haci) v
      linarith
    rw [indicator_of_notMem hEJ, zero_mul, zero_add]
    by_cases hB : v ∈ {v : Fin n → Ω | ∃ k, v k ∈ Λ}
    · rw [indicator_of_mem (show v ∈ firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ} from ⟨hEI, hB⟩)]
      obtain ⟨k, hk⟩ := hEI
      obtain ⟨k0, hk0⟩ := hB
      have hne : k ≠ k0 := by
        rintro rfl
        exact hr k hk hk0
      have hle : ∑ l, S.atomRow j (v l) ≤
          ∑ l, (a + (if l = k then cI - a else 0) + (if l = k0 then -a else 0)) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hlk : l = k
        · subst hlk
          simp only [hne, ↓reduceIte, hI l hk]
          linarith
        · by_cases hlk0 : l = k0
          · subst hlk0
            simp only [hlk, ↓reduceIte, hΛ l hk0]
            linarith
          · simp only [hlk, hlk0, ↓reduceIte]
            linarith [S.atomRow_le j (v l)]
      have hsum : ∑ l : Fin n, (a + (if l = k then cI - a else 0) +
          (if l = k0 then -a else 0)) = n * a + (cI - a) + -a := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm3 := mul_le_mul_of_nonneg_left (le_max_left ((n : ℝ) - 3) 0) ha0
      linarith
    · have hnot : v ∉ firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ} := fun h => hB h.2
      rw [indicator_of_notMem hnot]
      have hins' : ∑ l, S.atomRow j (v l) ≤ 0 :=
        hins hEI (fun l hl => hl.elim (fun h => hEJ ⟨l, h⟩) (fun h => hB ⟨l, h⟩))
      linarith
  have hn (n : ℕ) : (∫ v, (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
      ∑ k, S.atomRow j (v k) ∂P.laws n) ≤
      (∫ v, (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
          ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v *
            ∑ k, S.atomRow j (v k)) ∂P.laws n) +
        (P.laws n).real (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}) • (a + cI) +
        (P.laws n).real (firstRootEvent S i n) • (a * max ((n : ℝ) - 3) 0) := by
    have hEI := measurableSet_firstRootEvent S i n
    have hEJ := measurableSet_firstRootEvent S j n
    have hB : MeasurableSet {v : Fin n → Ω | ∃ k, v k ∈ Λ} := by
      have h := MeasurableSet.iUnion (fun k : Fin n => hΛm.preimage (measurable_pi_apply k))
      convert h using 1
      ext v
      simp
    have hsm : Measurable (fun v : Fin n → Ω => ∑ k, S.atomRow j (v k)) :=
      Finset.measurable_sum _ (fun k _ => hφm.comp (measurable_pi_apply k))
    have hT1 : Integrable (fun v => (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v *
          ∑ k, S.atomRow j (v k))) (P.laws n) :=
      integrable_indicator_mul (P.laws n) _ hEI _
        ((measurable_const.indicator hEJ).mul hsm)
        (integrable_indicator_mul (P.laws n) _ hEJ _ hsm (integrable_row_sum _ j))
    have hT2 : Integrable (fun v => (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}).indicator
        (fun _ => a + cI) v) (P.laws n) := (integrable_const _).indicator (hEI.inter hB)
    have hT3 : Integrable (fun v => (firstRootEvent S i n).indicator
        (fun _ => a * max ((n : ℝ) - 3) 0) v) (P.laws n) := (integrable_const _).indicator hEI
    have hT12 : Integrable (fun v => (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ((firstRootEvent S j n).indicator (fun _ => (1 : ℝ)) v *
          ∑ k, S.atomRow j (v k)) +
        (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}).indicator (fun _ => a + cI) v)
        (P.laws n) := hT1.add hT2
    have hL : Integrable (fun v => (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ∑ k, S.atomRow j (v k)) (P.laws n) :=
      integrable_indicator_mul (P.laws n) _ hEI _ hsm (integrable_row_sum _ j)
    have hmono := integral_mono_ae hL (hT12.add hT3) (hpoint n)
    have hsplit := integral_add hT12 hT3
    have hsplit' := integral_add hT1 hT2
    have h2 := integral_indicator_const (μ := P.laws n) (a + cI) (hEI.inter hB)
    have h3 := integral_indicator_const (μ := P.laws n) (a * max ((n : ℝ) - 3) 0) hEI
    simp only [Pi.add_apply] at hmono hsplit hsplit'
    linarith
  have hle := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range (P.orderCap + 1)) => hn n)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
  have hsumT2 : (∑ n ∈ Finset.range (P.orderCap + 1),
      (P.laws n).real (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}) • (a + cI)) =
      (a + cI) * ∑ n ∈ Finset.range (P.orderCap + 1),
        (P.laws n).real (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [smul_eq_mul]; ring)
  have hsumT3 : (∑ n ∈ Finset.range (P.orderCap + 1),
      (P.laws n).real (firstRootEvent S i n) • (a * max ((n : ℝ) - 3) 0)) =
      a * P.positiveRootExcess := by
    rw [positiveRootExcess, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [smul_eq_mul]; ring)
  rw [hsumT2, hsumT3] at hle
  have hstock := P.first_root_stock (S.atomRow j) hφm 3 (S.atomRow_abs_le j) cI hφI hφP
  have hatom := P.atom_parent_stock_le hW hd hgap j
  have hbad := P.bad_parent_mass_le Λ hΛm hrootΛ
  have hbad' := mul_le_mul_of_nonneg_left hbad haci
  rw [hstock] at hle
  change _ ≤ (μ.real {x | S.ρ x = i.val} ^ 2 -
      (∑ n ∈ Finset.range (P.orderCap + 1), (P.laws n).real (firstRootEvent S i n)) +
      μ.real {x | S.ρ x = i.val} * μ.real Λ) * cI
  nlinarith [hle, hatom, hbad']
theorem failed_insertion_atom_normalized (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m ≤ 1)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (j : S.I) (hji : j ≠ i) (hjp : j ≠ p)
    (hJP : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∉ S.rootNeighborhood p) :
    (μ.real {x | S.ρ x = i.val} - μ.real {x | S.ρ x = j.val}) *
          ((∫ y, S.atomRow j y ∂μ) / μ.real {x | S.ρ x = j.val}) -
        μ.real {x | S.ρ x = i.val} * μ.real (S.atomExtraHole j p) - P.positiveRootExcess ≤
      (μ.real {x | S.ρ x = i.val} ^ 2 -
          (∑ n ∈ Finset.range (P.orderCap + 1), (P.laws n).real (firstRootEvent S i n)) +
          μ.real {x | S.ρ x = i.val} * μ.real (S.atomExtraHole j p)) *
        ((∫ x in {x | S.ρ x = j.val}, S.rootChargeRow i x ∂μ) /
          μ.real {x | S.ρ x = j.val}) := by
  have h := P.failed_insertion_atom hW hd hgap hell hprivate j hji hjp hJP
  have ha : 0 < μ.real {x | S.ρ x = j.val} :=
    ENNReal.toReal_pos (S.hfibers j.val j.property).2.1.ne' (measure_ne_top μ _)
  rw [← mul_div_assoc, ← mul_div_assoc, div_sub' ha.ne', div_sub' ha.ne',
    div_le_div_iff_of_pos_right ha]
  linarith
end PrivatePhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddlePrivateFailedInsertionDiffuse
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p : S.I} {c d : ℝ}
def diffuseExtraHole (S : SelectedHighLowStructure W m) (p : S.I) (x : Ω) : Set Ω :=
  {y | PhysicalRepresentative.adjacency W m x y = false} \ {y | S.ρ y = p.val}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_diffuseExtraHole (S : SelectedHighLowStructure W m)
    (p : S.I) (x : Ω) : MeasurableSet (S.diffuseExtraHole p x) :=
  (((PhysicalRepresentative.measurable_adjacency W m).comp
    (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)).diff
      (S.hfibers p.val p.property).1
theorem ae_missing_mass_eq_second_add_diffuseExtraHole
    (S : SelectedHighLowStructure W m) (p : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∉ S.rootNeighborhood p →
      μ.real {y | PhysicalRepresentative.adjacency W m x y = false} =
        μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_root_adjacency p hW hd hgap))] with x hx hxp
  let M := {y | PhysicalRepresentative.adjacency W m x y = false}
  let Pset := {y | S.ρ y = p.val}
  have hM : MeasurableSet M := ((PhysicalRepresentative.measurable_adjacency W m).comp
    (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
  have hP : MeasurableSet Pset := (S.hfibers p.val p.property).1
  have hsub : Pset ≤ᵐ[μ] M := by
    filter_upwards [hx] with y hy hyp
    have hn : PhysicalRepresentative.adjacency W m y x ≠ true :=
      fun h => hxp ((hy hyp).mp h)
    change PhysicalRepresentative.adjacency W m x y = false
    rw [PhysicalRepresentative.adjacency_symm]
    cases hh : PhysicalRepresentative.adjacency W m y x
    · rfl
    · exact (hn hh).elim
  have hMP : μ.real (M ∩ Pset) = μ.real Pset := by
    apply measureReal_congr
    filter_upwards [hsub] with y hy
    simp only [mem_inter_iff]
    exact ⟨And.right, fun h => ⟨hy h, h⟩⟩
  have hdis : Disjoint (M \ Pset) (M ∩ Pset) := disjoint_left.mpr
    (fun _ h1 h2 => h1.2 h2.2)
  have hsplit := measureReal_union (μ := μ) hdis (hM.inter hP)
  rw [sdiff_union_inter, hMP] at hsplit
  change μ.real M = μ.real Pset + μ.real (M \ Pset)
  linarith
theorem ae_missing_row_eq_second_add_diffuseExtraHole
    (S : SelectedHighLowStructure W m) (p : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∉ S.rootNeighborhood p →
      (∫ y, 1 - adjacencyKernel W x y ∂μ) =
        μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod
    (PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support),
    S.ae_missing_mass_eq_second_add_diffuseExtraHole p hW hd hgap]
    with x hx hm hxN
  rw [← hm hxN]
  let M := {y | PhysicalRepresentative.adjacency W m x y = false}
  have hM : MeasurableSet M := ((PhysicalRepresentative.measurable_adjacency W m).comp
    (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
  have heq : (fun y => 1 - adjacencyKernel W x y) =ᵐ[μ]
      M.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hx] with y hy
    change adjacencyKernel W x y =
      (if PhysicalRepresentative.adjacency W m x y = true then 1 else 0) at hy
    rw [hy]
    cases hb : PhysicalRepresentative.adjacency W m x y <;> simp [M, hb]
  rw [integral_congr_ae heq, integral_indicator hM, setIntegral_const, smul_eq_mul, mul_one]
namespace PrivatePhysicalPrimal
private theorem cons_pairs {α : Type*} {n : ℕ} (Q : α × α → Prop) (x : α) (v : Fin n → α)
    (hx : ∀ j, Q (x, v j) ∧ Q (v j, x)) (hv : ∀ a b, a ≠ b → Q (v a, v b)) :
    ∀ a b : Fin (n + 1), a ≠ b →
      Q ((Fin.cons x v : Fin (n + 1) → α) a, (Fin.cons x v : Fin (n + 1) → α) b) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact (hab rfl).elim
    | succ b => simpa using (hx b).1
  | succ a =>
    cases b using Fin.cases with
    | zero => simpa using (hx a).2
    | succ b => simpa using hv a b (fun h => hab (by rw [h]))
private theorem ae_fresh_insertion (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (n : ℕ) :
    ∀ᵐ x ∂μ, ∀ᵐ v ∂P.laws n,
      (∀ j, PhysicalRepresentative.adjacency W m x (v j) = true) →
        (∑ j, PhysicalRepresentative.charge W m x (v j)) ≤ 0 := by
  let G : Ω × Ω → Bool := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y : Ω × Ω → ℝ := Function.uncurry (PhysicalRepresentative.charge W m)
  have hG : Measurable G := PhysicalRepresentative.measurable_adjacency W m
  have hY : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hYb : ∀ z, |Y z| ≤ 3 := fun z => PhysicalRepresentative.charge_bound W m z.1 z.2
  have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro k _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic k] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry
      (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  by_cases hn : 2 ≤ n
  swap
  · have hz : P.laws n = 0 := by
      interval_cases n
      · exact P.feasible.1
      · exact P.feasible.2.1
    rw [hz, ae_zero]
    exact Eventually.of_forall (fun _ => Filter.eventually_bot)
  have hdemand : PhysicalPrimal.graphDemand μ
      {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true} ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict
  have hpairs : ∀ a b : Fin n, a ≠ b →
      (P.laws n).map (fun v => (v a, v b)) ≪ μ.prod μ := fun a b hab =>
    (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
      P.feasible.2.2.2 n ⟨(a, b), hab⟩).trans hdemand
  let Reg := {z | PhysicalCliqueRepresentative.PairRegular μ G Y z}
  have hReg : ∀ᵐ z ∂μ.prod μ, z ∈ Reg :=
    PhysicalCliqueRepresentative.ae_pairRegular μ hG hY 3 hYb
  have hpr : ∀ᵐ v ∂P.laws n, ∀ a b, a ≠ b → (v a, v b) ∈ Reg := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases hab : a = b
    · exact Eventually.of_forall (fun _ h => (h hab).elim)
    · exact (ae_of_ae_map ((measurable_pi_apply a).prodMk
        (measurable_pi_apply b)).aemeasurable ((hpairs a b hab).ae_le hReg)).mono
          (fun _ h _ => h)
  have hboth : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (x, y) ∈ Reg ∧ (y, x) ∈ Reg := by
    have h : ∀ᵐ z ∂μ.prod μ, z ∈ Reg ∧ z.swap ∈ Reg := by
      filter_upwards [hReg,
        (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hReg]
        with z h1 h2
      exact ⟨h1, h2⟩
    exact Measure.ae_ae_of_ae_prod h
  filter_upwards [hboth] with x hx
  filter_upwards [P.ae_coordinates n _ hx, hpr, P.feasible.2.2.1 n, P.tight_physical n]
    with v hc hr hcl ht hjoin
  have hcl' : PhysicalCliqueRepresentative.Clique G (Fin.cons x v : Fin (n + 1) → Ω) :=
    cons_pairs (fun z => G z = true) x v
      (fun j => ⟨hjoin j, by
        change PhysicalRepresentative.adjacency W m (v j) x = true
        rw [PhysicalRepresentative.adjacency_symm]
        exact hjoin j⟩) hcl
  have hreg := cons_pairs (· ∈ Reg) x v hc hr
  have hle := PhysicalCliqueRepresentative.charge_le_of_pairRegular μ hG hY 3
    (by norm_num) hYb htest (n + 1) _ hcl' hreg
  rw [PhysicalTriangleExposure.charge_cons Y (PhysicalRepresentative.charge_symm W m) v x,
    ht] at hle
  change (∑ j, Y (x, v j)) ≤ 0
  linarith
set_option maxHeartbeats 1450000 in
theorem failed_insertion_diffuse (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m ≤ 1)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ, S.ρ x ≠ i.val → S.ρ x ≠ p.val → x ∉ S.rootNeighborhood p →
      (μ.real {y | S.ρ y = i.val} ^ 2 -
          (∑ n ∈ Finset.range (P.orderCap + 1), (P.laws n).real (firstRootEvent S i n)) +
          μ.real {y | S.ρ y = i.val} * μ.real (S.diffuseExtraHole p x)) *
          S.rootChargeRow i x ≥
        μ.real {y | S.ρ y = i.val} *
          (2 * (c - m * d) + m + (-m) *
            (μ.real {y | S.ρ y = p.val} + μ.real (S.diffuseExtraHole p x))) -
          μ.real {y | S.ρ y = i.val} * μ.real (S.diffuseExtraHole p x) -
          P.positiveRootExcess := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hs := hW.strict_gap_structure hd hgap
  have hroot : ∀ᵐ z ∂μ.prod μ, S.ρ z.2 = i.val →
      PhysicalRepresentative.charge W m z.1 z.2 = S.rootChargeRow i z.1 ∧
      (S.ρ z.1 ≠ i.val → S.ρ z.1 ≠ p.val →
        PhysicalRepresentative.adjacency W m z.1 z.2 = true) := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
    filter_upwards [hswap.ae (S.ae_root_charge i hW hd hgap), hswap.ae hprivate,
      hswap.ae (PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support)]
      with z hy hp hg hi
    refine ⟨?_, ?_⟩
    · rw [PhysicalRepresentative.charge_symm]
      exact hy hi
    · intro hxi hxp
      have he := hp hi
      change adjacencyKernel W z.2 z.1 =
        (if S.ρ z.1 = i.val ∨ S.ρ z.1 = p.val then 0 else 1) at he
      simp only [hxi, hxp, or_self, ↓reduceIte] at he
      change adjacencyKernel W z.2 z.1 =
        (if PhysicalRepresentative.adjacency W m z.2 z.1 = true then 1 else 0) at hg
      cases hb : PhysicalRepresentative.adjacency W m z.2 z.1
      · rw [hb] at hg
        simp only [Bool.false_eq_true, ↓reduceIte] at hg
        exact (by linarith : False).elim
      · rw [PhysicalRepresentative.adjacency_symm]
        exact hb
  have hsecond := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency p hW hd hgap)
  filter_upwards [Measure.ae_ae_of_ae_prod hroot, Measure.ae_ae_of_ae_prod hsecond,
    ae_rootChargeRow_ge S i hW hd hgap hs.multiplier_neg.le,
    S.ae_physical_shifted_stationary hW hd hgap,
    S.ae_missing_mass_eq_second_add_diffuseExtraHole p hW hd hgap,
    ae_all_iff.mpr (fun n => P.ae_fresh_insertion hW hd hgap n)]
    with x hxI hxP hxβ hxstation hmass hins hxi hxp hxN
  let Λ := S.diffuseExtraHole p x
  let β := S.rootChargeRow i x
  let φ := PhysicalRepresentative.charge W m x
  have hΛm : MeasurableSet Λ := S.measurableSet_diffuseExtraHole p x
  have hpart {T : Type} [MeasurableSpace T] (g : Ω → Ω → T)
      (hg : Measurable (Function.uncurry g)) : Measurable (g x) :=
    hg.comp (show Measurable (fun y : Ω => (x, y)) from measurable_const.prodMk measurable_id)
  have hφm : Measurable φ := hpart (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.measurable_charge W m)
  have hAx : Measurable (PhysicalRepresentative.adjacency W m x) :=
    hpart (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.measurable_adjacency W m)
  have hφb (y : Ω) : |φ y| ≤ 3 := PhysicalRepresentative.charge_bound W m x y
  have hφI : ∀ᵐ y ∂μ, S.ρ y = i.val → φ y = β :=
    hxI.mono (fun _ hy hi => (hy hi).1)
  have hrootΛ : ∀ᵐ y ∂μ, S.ρ y = i.val → y ∉ Λ := by
    filter_upwards [hxI] with y hy hi hΛ
    have ht := (hy hi).2 hxi hxp
    have hf := hΛ.1
    change PhysicalRepresentative.adjacency W m x y = false at hf
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hφP : ∀ᵐ y ∂μ, S.ρ y = p.val → φ y = 0 := by
    filter_upwards [hxP] with y hy hyp
    apply PhysicalRepresentative.charge_zero_of_nonedge
    rw [PhysicalRepresentative.adjacency_symm]
    cases hb : PhysicalRepresentative.adjacency W m y x
    · rfl
    · exact (hxN ((hy hyp).mp hb)).elim
  have hφΛ (y : Ω) (hy : y ∈ Λ) : φ y = 0 :=
    PhysicalRepresentative.charge_zero_of_nonedge W m x y hy.1
  have hβ : 0 ≤ 1 + β := by dsimp only [β]; linarith
  have hpoint (n : ℕ) : ∀ᵐ v ∂P.laws n,
      (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v * ∑ k, φ (v k) ≤
        (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}).indicator (fun _ => 1 + β) v +
          (firstRootEvent S i n).indicator (fun _ => max ((n : ℝ) - 3) 0) v := by
    filter_upwards [hins n, P.ae_coordinates n _ hφI, P.ae_coordinates n _ hrootΛ,
      P.unique_roots n] with v hv hI hr hu
    by_cases hE : v ∈ firstRootEvent S i n
    swap
    · have hnot : v ∉ firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ} := fun h => hE h.1
      simp [indicator_of_notMem hE, indicator_of_notMem hnot]
    simp only [indicator_of_mem hE, one_mul]
    obtain ⟨k, hk⟩ := hE
    have hnoP : ∀ l, S.ρ (v l) ≠ p.val := by
      intro l hl
      have he := hu l k (Or.inr hl) (Or.inl hk)
      subst he
      exact P.distinct_roots (Subtype.ext (hk.symm.trans hl))
    by_cases hB : ∃ l, v l ∈ Λ
    · rw [indicator_of_mem (show v ∈ firstRootEvent S i n ∩ {v | ∃ l, v l ∈ Λ}
        from ⟨⟨k, hk⟩, hB⟩)]
      obtain ⟨k0, hk0⟩ := hB
      have hne : k ≠ k0 := by
        rintro rfl
        exact hr k hk hk0
      have hle : ∑ l, φ (v l) ≤
          ∑ l, ((1 : ℝ) + (if l = k then β - 1 else 0) +
            (if l = k0 then -1 else 0)) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hlk : l = k
        · subst hlk
          simp only [hne, ↓reduceIte, hI l hk]
          linarith
        · by_cases hlk0 : l = k0
          · subst hlk0
            simp only [hlk, ↓reduceIte, hφΛ _ hk0]
            linarith
          · simp only [hlk, hlk0, ↓reduceIte]
            simpa only [add_zero] using (PhysicalRepresentative.charge_mem_Icc W m x (v l)).2
      have hsum : (∑ l : Fin n, ((1 : ℝ) + (if l = k then β - 1 else 0) +
          (if l = k0 then -1 else 0))) = n + (β - 1) - 1 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
      linarith [le_max_left ((n : ℝ) - 3) 0]
    · rw [indicator_of_notMem (show v ∉ firstRootEvent S i n ∩ {v | ∃ l, v l ∈ Λ}
        from fun h => hB h.2)]
      have hjoin (l : Fin n) : PhysicalRepresentative.adjacency W m x (v l) = true := by
        cases hb : PhysicalRepresentative.adjacency W m x (v l)
        · exact (hB ⟨l, hb, hnoP l⟩).elim
        · rfl
      exact (hv hjoin).trans (by simp only [zero_add]; exact le_max_right _ _)
  have horder (n : ℕ) : (∫ v, (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
      ∑ k, φ (v k) ∂P.laws n) ≤
        (1 + β) * (P.laws n).real (firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}) +
          max ((n : ℝ) - 3) 0 * (P.laws n).real (firstRootEvent S i n) := by
    have hE := measurableSet_firstRootEvent S i n
    have hB : MeasurableSet {v : Fin n → Ω | ∃ k, v k ∈ Λ} := by
      have h := MeasurableSet.iUnion (fun k : Fin n => hΛm.preimage (measurable_pi_apply k))
      convert h using 1
      ext v
      simp
    have hsi : Integrable (fun v : Fin n → Ω => ∑ k, φ (v k)) (P.laws n) := by
      apply Integrable.of_bound (Finset.measurable_sum _
        (fun k _ => hφm.comp (measurable_pi_apply k))).aestronglyMeasurable (n * 3 : ℝ)
      exact Eventually.of_forall (fun v => by
        rw [Real.norm_eq_abs]
        calc
          _ ≤ ∑ k, |φ (v k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin n, (3 : ℝ) := Finset.sum_le_sum (fun k _ => hφb (v k))
          _ = _ := by simp)
    have hL : Integrable (fun v => (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ∑ k, φ (v k)) (P.laws n) := by
      convert hsi.indicator hE using 1
      funext v
      by_cases hv : v ∈ firstRootEvent S i n <;> simp [hv]
    have h1 : Integrable ((firstRootEvent S i n ∩ {v | ∃ k, v k ∈ Λ}).indicator
        (fun _ => 1 + β)) (P.laws n) := (integrable_const _).indicator (hE.inter hB)
    have h2 : Integrable ((firstRootEvent S i n).indicator
        (fun _ => max ((n : ℝ) - 3) 0)) (P.laws n) := (integrable_const _).indicator hE
    have h := integral_mono_ae hL (h1.add h2) (hpoint n)
    simp only [Pi.add_apply] at h
    rw [integral_add h1 h2, integral_indicator_const _ (hE.inter hB),
      integral_indicator_const _ hE, smul_eq_mul, smul_eq_mul] at h
    simpa only [mul_comm] using h
  have hsum := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range (P.orderCap + 1)) => horder n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hstock := P.first_root_stock φ hφm 3 hφb β hφI hφP
  have hbad := mul_le_mul_of_nonneg_left (P.bad_parent_mass_le Λ hΛm hrootΛ) hβ
  rw [hstock] at hsum
  have hφi : Integrable φ μ := Integrable.of_bound hφm.aestronglyMeasurable 3
    (Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hφb y))
  let G : Ω → ℝ := fun y => if PhysicalRepresentative.adjacency W m x y = true then 1 else 0
  have hGi : Integrable G μ := Integrable.of_bound (Measurable.ite
    (hAx (measurableSet_singleton true))
    measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall (fun y => by dsimp only [G]; split_ifs <;> simp))
  have hGint : (∫ y, G y ∂μ) =
      1 - μ.real {y | PhysicalRepresentative.adjacency W m x y = false} := by
    have hM : MeasurableSet {y | PhysicalRepresentative.adjacency W m x y = false} :=
      hAx (measurableSet_singleton false)
    have heq : G = {y | PhysicalRepresentative.adjacency W m x y = false}ᶜ.indicator
        (fun _ => (1 : ℝ)) := by
      funext y
      cases hb : PhysicalRepresentative.adjacency W m x y <;> simp [G, hb]
    rw [heq, integral_indicator hM.compl, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_compl hM, probReal_univ]
  have hZ : (∫ y, φ y ∂μ) = 2 * (c - m * d) + m + (-m) *
      (μ.real {y | S.ρ y = p.val} + μ.real Λ) := by
    rw [integral_sub hφi (hGi.const_mul m), integral_const_mul, hGint, hmass hxN]
      at hxstation
    change (∫ y, φ y ∂μ) - m *
      (1 - (μ.real {y | S.ρ y = p.val} + μ.real Λ)) = 2 * (c - m * d) at hxstation
    linarith
  rw [hZ] at hsum
  dsimp only [β, Λ] at hsum hbad
  rw [positiveRootExcess]
  nlinarith only [hsum, hbad]
end PrivatePhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
