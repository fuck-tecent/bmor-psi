import Conjectures.Erdos.P1017.Part046

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedSaturatedSourceBudget
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem ae_rootChargeRow_eq_shifted_row_plus
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y = r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict Ir,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir →
      PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow r p.2 ∧
      PhysicalRepresentative.charge W m p.1 p.2 = chargeKernel W p.1 p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hroot hp hIr
    exact ⟨hroot hIr, hp⟩
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      (hrows.and (ae_restrict_of_ae hsections))
  filter_upwards [hxrows, hxsection] with y hy hp
  exact (hp hxIr).1.symm.trans ((hp hxIr).2.trans hy)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_rootChargeRow (S : SelectedHighLowStructure W m)
    (r : S.I) : Integrable (S.rootChargeRow r) μ := by
  apply Integrable.of_bound (S.measurable_rootChargeRow r).aestronglyMeasurable 3
  filter_upwards [] with x
  have hx := S.rootChargeRow_mem_Icc r x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hx.1, hx.2.trans (by norm_num)⟩
private theorem ae_compulsorySource_deficit_eq_other_charge
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {r}),
      1 - m - r.val x - u.val x = 1 - S.rootChargeRow u x := by
  have hnothead : ∀ᵐ x ∂μ, x ∈ S.H → S.ρ x ≠ u.val := by
    filter_upwards [compl_mem_ae_iff.mpr
      (hpair.symm.high_head_null hW hd hgap hell)] with x hx hH hu
    exact hx ⟨hu, hH⟩
  filter_upwards [ae_restrict_of_ae (S.ae_whole_row_nonneg r hW),
    ae_restrict_of_ae (S.ae_rootChargeRow_eq_shifted_row_plus u hW hd hgap),
    ae_restrict_of_ae hnothead,
    ae_restrict_mem (S.measurableSet_reverseCompulsorySource {r})]
    with x hrnonneg hcharge hnot hx
  have hNr : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val := by
    obtain ⟨v, hv, hxv⟩ := hx.2.2.1
    have hvr : v = r := Finset.mem_singleton.mp (hx.2.2.2 v hv hxv)
    simpa only [hvr] using hxv
  have hrzero : r.val x = 0 := le_antisymm hNr.2 hrnonneg
  have hnotNu : x ∉ KernelOperator.wholeFiberMissingSet S.ρ u.val := by
    intro hu
    have hmem := hx.2.2.2 u (hpair.symm.head_eligibleReverseAtom hW hd hgap hell) hu
    exact hpair.1 (Finset.mem_singleton.mp hmem).symm
  have huPos : 0 < u.val x := by
    have huNotOwn : S.ρ x ≠ u.val := hnot hx.1
    exact lt_of_not_ge (fun h => hnotNu ⟨huNotOwn, h⟩)
  rw [hrzero, hcharge]
  simp only [ite_eq_left huPos]
  ring
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_head_deficit_eq_zero
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val},
      1 - m - r.val x - u.val x = 0 := by
  filter_upwards [S.root_row_zero_on_fiber r, hpair.symm.row_on_other] with x hr hu
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integral_shifted_score_deficit
    (S : SelectedHighLowStructure W m) (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (∫ x, 1 - m - r.val x - u.val x ∂μ) =
      1 - m - 2 * (2 * (c - m * d)) := by
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hfirst := integral_sub ((integrable_const (1 - m)).sub hr) hu
  have hsecond := integral_sub (integrable_const (1 - m)) hr
  simp only [Pi.sub_apply] at hfirst hsecond
  rw [hfirst, hsecond,
    S.row_integral_of_stationary r hW, S.row_integral_of_stationary u hW]
  simp
  ring
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem entire_source_integral_budget
    (Ir Iu SA SB : Set Ω) (hIr : MeasurableSet Ir) (hIu : MeasurableSet Iu)
    (hSA : MeasurableSet SA) (hSB : MeasurableSet SB)
    (f fA fB : Ω → ℝ) (δ : ℝ) (hf : Integrable f μ)
    (hfA : IntegrableOn fA SA μ) (hfB : IntegrableOn fB SB μ)
    (hdisjoint : ∀ᵐ x ∂μ, ¬(x ∈ SA ∧ x ∈ SB))
    (hheads : ∀ᵐ x ∂μ, x ∈ Ir ∪ Iu → f x = 0)
    (hA : ∀ᵐ x ∂μ.restrict SA, f x = fA x)
    (hB : ∀ᵐ x ∂μ.restrict SB, f x = fB x)
    (hfloor : ∀ᵐ x ∂μ.restrict (Ir ∪ Iu ∪ SA ∪ SB)ᶜ, δ ≤ f x) :
    (∫ x in SA, fA x ∂μ) + (∫ x in SB, fB x ∂μ) +
      δ * μ.real (Ir ∪ Iu ∪ SA ∪ SB)ᶜ ≤ ∫ x, f x ∂μ := by
  classical
  let R := (Ir ∪ Iu ∪ SA ∪ SB)ᶜ
  have hR : MeasurableSet R := (((hIr.union hIu).union hSA).union hSB).compl
  have hIA : Integrable (SA.indicator fA) μ := (integrable_indicator_iff hSA).mpr hfA
  have hIB : Integrable (SB.indicator fB) μ := (integrable_indicator_iff hSB).mpr hfB
  have hIC : Integrable (R.indicator (fun _ => δ)) μ :=
    (integrable_const δ).indicator hR
  have hA' := (ae_restrict_iff' hSA).mp hA
  have hB' := (ae_restrict_iff' hSB).mp hB
  have hfloor' := (ae_restrict_iff' hR).mp hfloor
  have hpoint : ∀ᵐ x ∂μ,
      SA.indicator fA x + SB.indicator fB x + R.indicator (fun _ => δ) x ≤ f x := by
    filter_upwards [hdisjoint, hheads, hA', hB', hfloor'] with x hdis hxhead hxA hxB hxR
    by_cases ha : x ∈ SA
    · have hb : x ∉ SB := fun hb => hdis ⟨ha, hb⟩
      have hr : x ∉ R := fun hx => hx (Or.inl (Or.inr ha))
      simpa only [indicator_of_mem ha, indicator_of_notMem hb,
        indicator_of_notMem hr, add_zero] using (hxA ha).symm.le
    · by_cases hb : x ∈ SB
      · have hr : x ∉ R := fun hx => hx (Or.inr hb)
        simpa only [indicator_of_notMem ha, indicator_of_mem hb,
          indicator_of_notMem hr, zero_add, add_zero] using (hxB hb).symm.le
      · by_cases hr : x ∈ R
        · simpa only [indicator_of_notMem ha, indicator_of_notMem hb,
            indicator_of_mem hr, zero_add] using hxR hr
        · have hhead : x ∈ Ir ∪ Iu := by
            simpa only [R, mem_compl_iff, not_not, mem_union, ha, hb, or_false] using hr
          simp only [indicator_of_notMem ha, indicator_of_notMem hb,
            indicator_of_notMem hr, zero_add, hxhead hhead, le_refl]
  have hbound := integral_mono_ae ((hIA.add hIB).add hIC) hf hpoint
  rw [integral_add' (hIA.add hIB) hIC, integral_add' hIA hIB,
    integral_indicator hSA, integral_indicator hSB, integral_indicator_const δ hR] at hbound
  simpa only [smul_eq_mul, mul_comm] using hbound
theorem IsSaturatedAtomPair.entire_source_score_budget
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    (∫ x in S.reverseCompulsorySource {r}, 1 - S.rootChargeRow u x ∂μ) +
      (∫ x in S.reverseCompulsorySource {u}, 1 - S.rootChargeRow r x ∂μ) +
      (1 + m) * μ.real
        ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val} ∪
          S.reverseCompulsorySource {r} ∪ S.reverseCompulsorySource {u})ᶜ ≤
      1 - m - 2 * (2 * (c - m * d)) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  let SA := S.reverseCompulsorySource {r}
  let SB := S.reverseCompulsorySource {u}
  let f : Ω → ℝ := fun x => 1 - m - r.val x - u.val x
  let fA : Ω → ℝ := fun x => 1 - S.rootChargeRow u x
  let fB : Ω → ℝ := fun x => 1 - S.rootChargeRow r x
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIu : MeasurableSet Iu := (S.hfibers u.val u.property).1
  have hSA : MeasurableSet SA := S.measurableSet_reverseCompulsorySource {r}
  have hSB : MeasurableSet SB := S.measurableSet_reverseCompulsorySource {u}
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hf : Integrable f μ := ((integrable_const (1 - m)).sub hr).sub hu
  have hfA : IntegrableOn fA SA μ :=
    ((integrable_const (1 : ℝ)).sub (integrable_rootChargeRow S u)).integrableOn
  have hfB : IntegrableOn fB SB μ :=
    ((integrable_const (1 : ℝ)).sub (integrable_rootChargeRow S r)).integrableOn
  have hdisjoint : ∀ᵐ x ∂μ, ¬(x ∈ SA ∧ x ∈ SB) :=
    Eventually.of_forall (fun x hx =>
      Set.disjoint_left.mp (S.disjoint_singleton_compulsorySources r u hpair.1) hx.1 hx.2)
  have hheads : ∀ᵐ x ∂μ, x ∈ Ir ∪ Iu → f x = 0 := by
    have hfirst := (ae_restrict_iff' hIr).mp (ae_head_deficit_eq_zero hpair)
    have hsecond := (ae_restrict_iff' hIu).mp (ae_head_deficit_eq_zero hpair.symm)
    filter_upwards [hfirst, hsecond] with x hx hy hmem
    rcases hmem with h | h
    · exact hx h
    · have hz := hy h
      dsimp only [f] at hz ⊢
      linarith
  have hA : ∀ᵐ x ∂μ.restrict SA, f x = fA x :=
    ae_compulsorySource_deficit_eq_other_charge hpair hW hd hgap hell
  have hB : ∀ᵐ x ∂μ.restrict SB, f x = fB x := by
    filter_upwards [ae_compulsorySource_deficit_eq_other_charge
      hpair.symm hW hd hgap hell] with x hx
    dsimp only [f, fB] at hx ⊢
    linarith
  have hfloor : ∀ᵐ x ∂μ.restrict (Ir ∪ Iu ∪ SA ∪ SB)ᶜ,
      1 + m ≤ f x :=
    hpair.ae_entire_source_score_floor hW hd hgap hell
  have hbound := entire_source_integral_budget Ir Iu SA SB hIr hIu hSA hSB
    f fA fB (1 + m) hf hfA hfB hdisjoint hheads hA hB hfloor
  rw [S.integral_shifted_score_deficit r u hW] at hbound
  exact hbound
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalRootDegree
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_universal_rootNeighborhood_iff (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood r ↔ S.ρ x ≠ r.val := by
  have hpair : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (p.2 ∈ S.rootNeighborhood r ↔ S.ρ p.2 ≠ r.val) := by
    filter_upwards [S.ae_original_root_adjacency r hW hd hgap,
      S.neutral_atom_adjacency r hW hd hgap hN] with p hn hg hr
    have he := (hn hr).symm.trans (hg hr)
    by_cases hne : S.ρ p.2 = r.val <;>
      by_cases hmem : p.2 ∈ S.rootNeighborhood r <;> simp_all
  obtain ⟨x, _, hx, hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    ((ae_restrict_of_ae (s := {x | S.ρ x = r.val})
      (Measure.ae_ae_of_ae_prod hpair)).and
        (ae_restrict_mem (S.hfibers r.val r.property).1))
  exact hx.mono (fun _ hy => hy hm)
theorem ae_unsaturated_universal_rootChargeRow (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val → S.rootChargeRow r x < 1 := by
  have hpair : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      S.rootChargeRow r p.2 < 1 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support,
      hstar] with p hr hY hs hp he
    rw [← hr hp, hY]
    exact hs hp he
  obtain ⟨x, _, hx, hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    ((ae_restrict_of_ae (s := {x | S.ρ x = r.val})
      (Measure.ae_ae_of_ae_prod hpair)).and
        (ae_restrict_mem (S.hfibers r.val r.property).1))
  exact hx.mono (fun _ hy => hy hm)
theorem ae_unsaturated_universal_degree_ge_twice_mass
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val →
      2 * μ.real {z | S.ρ z = r.val} ≤ ∫ z, adjacencyKernel W x z ∂μ := by
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hn := S.ae_universal_rootNeighborhood_iff r hW hd hgap hN
  have hsets : S.rootNeighborhood r =ᵐ[μ] Iᶜ := hn.mono (fun _ hx => hx)
  have hrow := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.neutral_atom_adjacency r hW hd hgap hN)
  have hsym := adjacencyKernel_symm W
  filter_upwards [S.ae_original_root_degree_ge_mass r hW hd hgap, hn,
    S.ae_unsaturated_universal_rootChargeRow r hW hd hgap hstar,
    Measure.ae_ae_of_ae_prod (hrow.and hsym)] with x hl hn hs hr hx
  have hbound := hl (hn.mpr hx) (hs hx)
  rw [Measure.restrict_congr_set hsets] at hbound
  have hroot : (∫ z in I, adjacencyKernel W x z ∂μ) = μ.real {z | S.ρ z = r.val} := by
    have heq : ∀ᵐ z ∂μ.restrict I, adjacencyKernel W x z = 1 := by
      filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem hI] with z hz hm
      have he := hz.1 hm
      change adjacencyKernel W z x = (if S.ρ x = r.val then 0 else 1) at he
      exact hz.2.trans (by simpa only [hx, ite_false] using he)
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one]
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have he := integral_add_compl hI hi
  rw [hroot] at he
  change μ.real {z | S.ρ z = r.val} ≤ ∫ z in Iᶜ, adjacencyKernel W x z ∂μ at hbound
  linarith
theorem ae_unsaturated_universal_missing_capacity
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val →
      μ.real {z | PhysicalRepresentative.adjacency W m x z = false} ≤
        1 - 2 * μ.real {z | S.ρ z = r.val} := by
  filter_upwards [S.ae_unsaturated_universal_degree_ge_twice_mass r hW hd hgap hN hstar,
    Measure.ae_ae_of_ae_prod (PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support)] with x hg hp hx
  let F := {z | PhysicalRepresentative.adjacency W m x z = false}
  have hF : MeasurableSet F :=
    (PhysicalRepresentative.measurable_adjacency W m).comp
      (measurable_const.prodMk measurable_id) (measurableSet_singleton false)
  have heq : F.indicator (fun _ : Ω => (1 : ℝ)) =ᵐ[μ]
      (fun z => 1 - adjacencyKernel W x z) := by
    filter_upwards [hp] with z hz
    change W.moment CappedColor.adjacency (x, z) = _ at hz
    change F.indicator (fun _ => (1 : ℝ)) z = 1 - W.moment CappedColor.adjacency (x, z)
    rw [hz]
    cases he : PhysicalRepresentative.adjacency W m x z <;> simp [F, he]
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have he := integral_congr_ae heq
  rw [integral_indicator hF, setIntegral_const, smul_eq_mul, mul_one,
    integral_sub (integrable_const 1) hi, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at he
  change μ.real F ≤ _
  linarith [hg hx]
theorem unsaturated_universal_mass_le_half
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1) :
    μ.real {z | S.ρ z = r.val} ≤ 1 / 2 := by
  let I := {z | S.ρ z = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hs : Summable (fun k => (S.originalAtomMass k) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ S.originalAtomMass_summable.2
    intro k
    have h0 := S.originalAtomMass_summable.1 k
    have h1 : S.originalAtomMass k ≤ 1 := measureReal_le_one
    nlinarith
  have hsq := (hs.le_tsum r (fun _ _ => sq_nonneg _)).trans
    S.originalAtomMass_sq_sum_le_missing_density
  rw [hW.density_eq] at hsq
  have hA : μ.real I < 1 := by
    change (μ.real I) ^ 2 ≤ 1 - 2 * d at hsq
    nlinarith [hd.1]
  have hc : 0 < μ.real Iᶜ := by
    rw [measureReal_compl hI, probReal_univ]
    linarith
  have hcpos : 0 < μ Iᶜ := pos_iff_ne_zero.mpr (by
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hc
    exact lt_irrefl _ hc)
  obtain ⟨x, _, hx, hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hcpos.ne'
    ((ae_restrict_of_ae (s := Iᶜ)
      (S.ae_unsaturated_universal_missing_capacity r hW hd hgap hN hstar)).and
        (ae_restrict_mem hI.compl))
  have hcap := hx hm
  have h0 : 0 ≤ μ.real {z | PhysicalRepresentative.adjacency W m x z = false} := measureReal_nonneg
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2PrivateRootStar
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_rootChargeRow_lt_one_of_high_fiber
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y < 1 := by
  let : Countable S.I := S.hI.to_subtype
  let Ir := {x | S.ρ x = r.val}
  have hIr := S.hfibers r.val r.property
  have hnot (u : S.I) (hru : r ≠ u) : ¬S.IsSaturatedAtomPair r u := by
    intro hpair
    have hz := hpair.high_head_null hW hd hgap hell
    have hnotH : ∀ᵐ x ∂μ.restrict Ir, x ∉ S.H := by
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hz),
        ae_restrict_mem hIr.1] with x hx hi hH
      exact hx ⟨hi, hH⟩
    obtain ⟨x, _, hh, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIr.2.1.ne' (hhigh.and hnotH)
    exact hn hh
  have hatom : ∀ᵐ y ∂μ, ∀ u : S.I, S.ρ y = u.val → S.rootChargeRow r y < 1 := by
    apply ae_all_iff.mpr
    intro u
    by_cases hru : r = u
    · subst u
      filter_upwards [S.rootChargeRow_zero_off_neighborhood r hW hd hgap] with y hy hyr
      have hn : y ∉ S.rootNeighborhood r :=
        Set.disjoint_left.mp (S.rootNeighborhood_disjoint r) hyr
      rw [hy hn]
      norm_num
    · exact (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
        (S.ae_rootChargeRow_lt_one_of_not_saturated r u hru hW hd hgap (hnot u hru))
  have hdiff : ∀ᵐ y ∂μ, y ∈ S.D → S.rootChargeRow r y < 1 := by
    have hp : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ S.D → S.rootChargeRow r p.2 < 1 := by
      filter_upwards [S.ae_root_charge r hW hd hgap,
        PhysicalRepresentative.charge_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support,
        S.charge_lt_one_on_atom_diffuse hW hd hgap hell r] with p hr he hc hx hy
      rw [← hr hx, he]
      exact hc hx hy
    obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIr.2.1.ne' ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hp)).and
        (ae_restrict_mem hIr.1))
    exact hrow.1.mono (fun _ hy hD => hy hrow.2 hD)
  filter_upwards [hatom, hdiff] with y ha hD
  by_cases hyD : y ∈ S.D
  · exact hD hyD
  · have hu : y ∈ ⋃ u ∈ S.I, {x | S.ρ x = u} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hyD
    obtain ⟨u, hyu⟩ := mem_iUnion.mp hu
    obtain ⟨huI, hyu⟩ := mem_iUnion.mp hyu
    exact ha ⟨u, huI⟩ hyu
theorem ae_original_root_degree_ge_mass_of_high_fiber
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H) :
    ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood r →
      μ.real {z | S.ρ z = r.val} ≤
        ∫ z in S.rootNeighborhood r, adjacencyKernel W x z ∂μ := by
  filter_upwards [S.ae_original_root_degree_ge_mass r hW hd hgap,
    S.ae_rootChargeRow_lt_one_of_high_fiber r hW hd hgap hell hhigh]
    with x hd hs hx
  exact hd hx hs
theorem ae_private_rootNeighborhood_iff
    (S : SelectedHighLowStructure W m) (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) :
    ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood r ↔
      S.ρ x ≠ r.val ∧ S.ρ x ≠ u.val := by
  let I := {x | S.ρ x = r.val}
  have hI := S.hfibers r.val r.property
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I →
      (p.2 ∈ S.rootNeighborhood r ↔
        S.ρ p.2 ≠ r.val ∧ S.ρ p.2 ≠ u.val) := by
    filter_upwards [hprivate, PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_root_adjacency r hW hd hgap] with p hp he hr hi
    have hvalue := he.symm.trans (hp hi)
    change (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then (1 : ℝ) else 0) =
      (if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) at hvalue
    have hb : PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔
        S.ρ p.2 ≠ r.val ∧ S.ρ p.2 ≠ u.val := by
      cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
        by_cases hr : S.ρ p.2 = r.val <;>
        by_cases hu : S.ρ p.2 = u.val <;> simp_all
    exact (hr hi).symm.trans hb
  obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hI.2.1.ne' ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)).and
      (ae_restrict_mem hI.1))
  exact hrow.1.mono (fun _ hy => hy hrow.2)
theorem ae_root_cross_adjacency_one
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood r →
      S.ρ p.2 = r.val → adjacencyKernel W p.1 p.2 = 1 := by
  have hroot : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      p.2 ∈ S.rootNeighborhood r → adjacencyKernel W p.1 p.2 = 1 := by
    filter_upwards [S.ae_root_adjacency r hW hd hgap,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with p hp he hr hn
    change W.moment CappedColor.adjacency p = 1
    rw [he, (hp hr).mpr hn]
    norm_num
  have hsw := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hroot
  filter_upwards [hsw, adjacencyKernel_symm W] with p hp hs hn hr
  exact hs.trans (hp hr hn)
theorem ae_private_neighbor_degree_ge
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) :
    ∀ᵐ x ∂μ, x ∈ ({z | S.ρ z = r.val} ∪ {z | S.ρ z = u.val})ᶜ ∩
        S.rootNeighborhood u →
      2 * μ.real {z | S.ρ z = r.val} + μ.real {z | S.ρ z = u.val} ≤
        ∫ z, adjacencyKernel W x z ∂μ := by
  let I := {z | S.ρ z = r.val}
  let P := {z | S.ρ z = u.val}
  let E := I ∪ P
  have hI := (S.hfibers r.val r.property).1
  have hP := (S.hfibers u.val u.property).1
  have hE : MeasurableSet E := hI.union hP
  have hdis : Disjoint I P := Set.disjoint_left.mpr (fun _ hx hy =>
    hru (Subtype.ext (hx.symm.trans hy)))
  have hV : S.rootNeighborhood r =ᵐ[μ] Eᶜ :=
    (S.ae_private_rootNeighborhood_iff r u hW hd hgap hprivate).mono
      (fun _ hx => (by simpa only [E, I, P, mem_compl_iff, mem_union,
        mem_ofPred_eq, not_or] using hx))
  have hrowI := Measure.ae_ae_of_ae_prod (S.ae_root_cross_adjacency_one r hW hd hgap)
  have hrowP := Measure.ae_ae_of_ae_prod (S.ae_root_cross_adjacency_one u hW hd hgap)
  filter_upwards [S.ae_original_root_degree_ge_mass_of_high_fiber r hW hd hgap hell hhigh,
    hV, hrowI, hrowP] with x hroot hVx hIrow hProw hx
  have hxV : x ∈ S.rootNeighborhood r := hVx.mpr hx.1
  have hbound := hroot hxV
  rw [Measure.restrict_congr_set hV] at hbound
  have hIr : (∫ z in I, adjacencyKernel W x z ∂μ) = μ.real I := by
    have heq : ∀ᵐ z ∂μ.restrict I, adjacencyKernel W x z = 1 := by
      filter_upwards [ae_restrict_of_ae hIrow, ae_restrict_mem hI] with z hz hi
      exact hz hxV hi
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one]
  have hPr : (∫ z in P, adjacencyKernel W x z ∂μ) = μ.real P := by
    have heq : ∀ᵐ z ∂μ.restrict P, adjacencyKernel W x z = 1 := by
      filter_upwards [ae_restrict_of_ae hProw, ae_restrict_mem hP] with z hz hi
      exact hz hx.2 hi
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one]
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have hEr : (∫ z in E, adjacencyKernel W x z ∂μ) = μ.real I + μ.real P := by
    rw [show E = I ∪ P from rfl,
      setIntegral_union hdis hP hi.integrableOn hi.integrableOn, hIr, hPr]
  have htotal := integral_add_compl hE hi
  rw [hEr] at htotal
  change μ.real I ≤ ∫ z in Eᶜ, adjacencyKernel W x z ∂μ at hbound
  change 2 * μ.real I + μ.real P ≤ ∫ z, adjacencyKernel W x z ∂μ
  linarith
theorem ae_private_neighbor_missing_capacity
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) :
    ∀ᵐ x ∂μ, x ∈ ({z | S.ρ z = r.val} ∪ {z | S.ρ z = u.val})ᶜ ∩
        S.rootNeighborhood u →
      μ.real {z | PhysicalRepresentative.adjacency W m x z = false} ≤
        1 - 2 * μ.real {z | S.ρ z = r.val} - μ.real {z | S.ρ z = u.val} := by
  filter_upwards [S.ae_private_neighbor_degree_ge r u hru hW hd hgap hell hhigh hprivate,
    Measure.ae_ae_of_ae_prod (PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support)] with x hg hp hx
  let F := {z | PhysicalRepresentative.adjacency W m x z = false}
  have hF : MeasurableSet F :=
    (PhysicalRepresentative.measurable_adjacency W m).comp
      (measurable_const.prodMk measurable_id) (measurableSet_singleton false)
  have heq : F.indicator (fun _ : Ω => (1 : ℝ)) =ᵐ[μ]
      (fun z => 1 - adjacencyKernel W x z) := by
    filter_upwards [hp] with z hz
    change W.moment CappedColor.adjacency (x, z) = _ at hz
    change F.indicator (fun _ => (1 : ℝ)) z = 1 - W.moment CappedColor.adjacency (x, z)
    rw [hz]
    cases he : PhysicalRepresentative.adjacency W m x z <;> simp [F, he]
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have he := integral_congr_ae heq
  rw [integral_indicator hF, setIntegral_const, smul_eq_mul, mul_one,
    integral_sub (integrable_const 1) hi, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at he
  change μ.real F ≤ _
  linarith [hg hx]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalSATGeometry
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
def universalPartnerHoleRegion (S : SelectedHighLowStructure W m) (r p : S.I) : Set Ω :=
  ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪ S.rootNeighborhood p)ᶜ
def universalPartnerCommonRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) : Set Ω :=
  ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪
    S.universalPartnerHoleRegion r p)ᶜ
def universalRootDeficit (S : SelectedHighLowStructure W m) (r : S.I) (x : Ω) : ℝ :=
  1 - S.rootChargeRow r x
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_universalPartnerHoleRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) : MeasurableSet (S.universalPartnerHoleRegion r p) :=
  (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).union
    (S.measurableSet_rootNeighborhood p)).compl
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_universalPartnerCommonRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) : MeasurableSet (S.universalPartnerCommonRegion r p) :=
  (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).union
    (S.measurableSet_universalPartnerHoleRegion r p)).compl
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem universalPartner_regions_partition (S : SelectedHighLowStructure W m)
    (r p : S.I) :
    {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪
      S.universalPartnerHoleRegion r p ∪ S.universalPartnerCommonRegion r p = univ := by
  ext x
  simp only [universalPartnerCommonRegion, mem_union, mem_ofPred_eq,
    mem_univ, iff_true]
  tauto
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem universalPartner_regions_disjoint (S : SelectedHighLowStructure W m)
    (r p : S.I) :
    Disjoint (S.universalPartnerHoleRegion r p)
      (S.universalPartnerCommonRegion r p) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hy (Or.inr hx)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem universalRoot_compulsorySource_null (S : SelectedHighLowStructure W m)
    (r : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    μ (S.reverseCompulsorySource {r}) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [S.ae_universal_rootNeighborhood_iff r hW hd hgap hN]
    with x hx hs
  obtain ⟨v, hel, hv⟩ := hs.2.2.1
  have hvr : v = r := Finset.mem_singleton.mp (hs.2.2.2 v hel hv)
  rw [hvr] at hv
  exact (not_lt_of_ge hv.2) ((hx.mpr hv.1).2)
theorem ae_partner_compulsorySource_subset_hole
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ, x ∈ S.reverseCompulsorySource {p} →
      x ∈ S.universalPartnerHoleRegion r p := by
  have hr := compl_mem_ae_iff.mpr (hpair.high_head_null hW hd hgap hell)
  have hp := compl_mem_ae_iff.mpr (hpair.symm.high_head_null hW hd hgap hell)
  filter_upwards [hr, hp] with x hxR hxP hs
  have hnotr : S.ρ x ≠ r.val := fun h => hxR ⟨h, hs.1⟩
  have hnotp : S.ρ x ≠ p.val := fun h => hxP ⟨h, hs.1⟩
  obtain ⟨v, hel, hv⟩ := hs.2.2.1
  have hvp : v = p := Finset.mem_singleton.mp (hs.2.2.2 v hel hv)
  rw [hvp] at hv
  change x ∉ {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪
    S.rootNeighborhood p
  intro hmem
  rcases hmem with (h | h) | h
  · exact hnotr h
  · exact hnotp h
  · exact (not_lt_of_ge hv.2) h.2
theorem ae_universalRootDeficit_eq_shifted_row
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, S.universalRootDeficit r x =
      1 - r.val x - m * (if 0 < r.val x then 1 else 0) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict Ir,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir →
      PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow r p.2 ∧
      PhysicalRepresentative.charge W m p.1 p.2 = chargeKernel W p.1 p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hroot hp hIr
    exact ⟨hroot hIr, hp⟩
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      (hrows.and (ae_restrict_of_ae hsections))
  filter_upwards [hxrows, hxsection] with y hy hp
  have heq := (hp hxIr).1.symm.trans ((hp hxIr).2.trans hy)
  change 1 - S.rootChargeRow r y = _
  rw [heq]
  ring
theorem ae_universalPartnerHole_high
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p), x ∈ S.H := by
  let Ip : Set Ω := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  have hIp : MeasurableSet Ip := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hnotP : ∀ᵐ x ∂μ, x ∈ Ip → x ∉ S.H := by
    filter_upwards [compl_mem_ae_iff.mpr
      (hpair.symm.high_head_null hW hd hgap hell)] with x hx hp hh
    exact hx ⟨hp, hh⟩
  have hprod : ∀ᵐ q ∂μ.prod μ, q.1 ∈ Ip → q.2 ∈ H → q.2 ∈ S.H := by
    filter_upwards [S.ae_kernel_eq_fiber_row p.val p.property,
      hW.moment_mem, S.hcoverage, S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae hnotP,
      Measure.quasiMeasurePreserving_snd.ae (S.ae_whole_row_nonneg p hW)]
      with q hrow hnonneg hcover hrelation hnot hpos hqP hqH
    have hnothead : S.ρ q.2 ≠ p.val := by
      intro h
      exact hqH (Or.inl (Or.inr h))
    have hnotN : q.2 ∉ S.rootNeighborhood p := by
      intro h
      exact hqH (Or.inr h)
    have hle : p.val q.2 ≤ 0 := le_of_not_gt (fun h => hnotN ⟨hnothead, h⟩)
    have hpzero : p.val q.2 = 0 := le_antisymm hle hpos
    have hK : shiftedKernel W m q.1 q.2 = 0 := (hrow hqP).trans hpzero
    rcases hcover hK with ⟨v, _, hv1, hv2⟩ | hz
    · have hv : S.ρ q.2 = p.val := hv2.trans (hv1.symm.trans hqP)
      exact False.elim (hnothead hv)
    · rcases hrelation hz with h | h
      · exact False.elim ((hnot hqP) h.1)
      · exact h.1
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hprod))
  exact (ae_restrict_iff' hH).mpr (hx.mono (fun _ hy hH' => hy (by
    change x ∈ Ip
    exact ‹x ∈ Ip›) hH'))
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_partner_row_zero_on_universalHole
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p), p.val x = 0 := by
  filter_upwards [ae_restrict_of_ae (S.ae_whole_row_nonneg p hW),
    ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)]
    with x hnonneg hx
  have hnotp : S.ρ x ≠ p.val := by
    intro h
    exact hx (Or.inl (Or.inr h))
  have hnotN : x ∉ S.rootNeighborhood p := by
    intro h
    exact hx (Or.inr h)
  exact le_antisymm (le_of_not_gt (fun h => hnotN ⟨hnotp, h⟩)) hnonneg
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_partner_row_pos_on_universalCommon
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerCommonRegion r p), 0 < p.val x := by
  filter_upwards [ae_restrict_mem
    (S.measurableSet_universalPartnerCommonRegion r p)] with x hx
  have hnotr : S.ρ x ≠ r.val := by
    intro h
    exact hx (Or.inl (Or.inl h))
  have hnotp : S.ρ x ≠ p.val := by
    intro h
    exact hx (Or.inl (Or.inr h))
  have hnotH : x ∉ S.universalPartnerHoleRegion r p := by
    intro h
    exact hx (Or.inr h)
  have hN : x ∈ S.rootNeighborhood p := by
    by_contra hn
    exact hnotH (by
      change x ∉ {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪
        S.rootNeighborhood p
      intro h
      rcases h with (h | h) | h
      · exact hnotr h
      · exact hnotp h
      · exact hn h)
  exact hN.2
theorem ae_universal_row_pos_on_outside
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val → 0 < r.val x := by
  filter_upwards [S.ae_universal_rootNeighborhood_iff r hW hd hgap hN]
    with x hx hnotr
  exact (hx.mpr hnotr).2
theorem ae_universalRootDeficit_eq_score_on_hole
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalRootDeficit r x = 1 - m - r.val x - p.val x := by
  filter_upwards [ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap),
    ae_restrict_of_ae (S.ae_universal_row_pos_on_outside r hW hd hgap hN),
    S.ae_partner_row_zero_on_universalHole r p hW,
    ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)]
    with x hroot hrpos hpzero hx
  have hnotr : S.ρ x ≠ r.val := by
    intro h
    exact hx (Or.inl (Or.inl h))
  rw [hroot, hpzero]
  simp only [ite_eq_left (hrpos hnotr)]
  ring
theorem ae_universalRootDeficit_gt_score_on_common
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerCommonRegion r p),
      1 - m - r.val x - p.val x < S.universalRootDeficit r x := by
  filter_upwards [ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap),
    ae_restrict_of_ae (S.ae_universal_row_pos_on_outside r hW hd hgap hN),
    S.ae_partner_row_pos_on_universalCommon r p,
    ae_restrict_mem (S.measurableSet_universalPartnerCommonRegion r p)]
    with x hroot hrpos hppos hx
  have hnotr : S.ρ x ≠ r.val := by
    intro h
    exact hx (Or.inl (Or.inl h))
  rw [hroot]
  simp only [ite_eq_left (hrpos hnotr)]
  linarith
theorem ae_universalRootDeficit_ge_floor_on_hole_compl_source
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict
      (S.universalPartnerHoleRegion r p \ S.reverseCompulsorySource {p}),
      1 + m ≤ S.universalRootDeficit r x := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Ip : Set Ω := {x | S.ρ x = p.val}
  let Sr := S.reverseCompulsorySource {r}
  let Sp := S.reverseCompulsorySource {p}
  let R := (Ir ∪ Ip ∪ Sr ∪ Sp)ᶜ
  let H := S.universalPartnerHoleRegion r p
  have hR : MeasurableSet R :=
    ((((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).union
      (S.measurableSet_reverseCompulsorySource {r})).union
      (S.measurableSet_reverseCompulsorySource {p})).compl
  have hset : MeasurableSet (H \ Sp) :=
    (S.measurableSet_universalPartnerHoleRegion r p).diff
      (S.measurableSet_reverseCompulsorySource {p})
  have hfloor := (ae_restrict_iff' hR).mp
    (hpair.ae_entire_source_score_floor hW hd hgap hell)
  have hnull : ∀ᵐ x ∂μ, x ∉ Sr :=
    compl_mem_ae_iff.mpr (S.universalRoot_compulsorySource_null r hW hd hgap hN)
  have hdef := (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mp
    (S.ae_universalRootDeficit_eq_score_on_hole r p hW hd hgap hN)
  apply (ae_restrict_iff' hset).mpr
  filter_upwards [hfloor, hnull, hdef] with x hf hn hd hx
  have hIr : x ∉ Ir := fun h => hx.1 (Or.inl (Or.inl h))
  have hIp : x ∉ Ip := fun h => hx.1 (Or.inl (Or.inr h))
  have hRmem : x ∈ R := by
    intro h
    rcases h with ((h | h) | h) | h
    · exact hIr h
    · exact hIp h
    · exact hn h
    · exact hx.2 h
  rw [hd hx.1]
  exact hf hRmem
theorem ae_universalRootDeficit_gt_floor_on_common
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerCommonRegion r p),
      1 + m < S.universalRootDeficit r x := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Ip : Set Ω := {x | S.ρ x = p.val}
  let Sr := S.reverseCompulsorySource {r}
  let Sp := S.reverseCompulsorySource {p}
  let R := (Ir ∪ Ip ∪ Sr ∪ Sp)ᶜ
  let U := S.universalPartnerCommonRegion r p
  have hR : MeasurableSet R :=
    ((((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).union
      (S.measurableSet_reverseCompulsorySource {r})).union
      (S.measurableSet_reverseCompulsorySource {p})).compl
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hfloor := (ae_restrict_iff' hR).mp
    (hpair.ae_entire_source_score_floor hW hd hgap hell)
  have hnull : ∀ᵐ x ∂μ, x ∉ Sr :=
    compl_mem_ae_iff.mpr (S.universalRoot_compulsorySource_null r hW hd hgap hN)
  have hSp := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  have hdef := (ae_restrict_iff' hU).mp
    (S.ae_universalRootDeficit_gt_score_on_common r p hW hd hgap hN)
  apply (ae_restrict_iff' hU).mpr
  filter_upwards [hfloor, hnull, hSp, hdef] with x hf hn hs hd hx
  have hIr : x ∉ Ir := fun h => hx (Or.inl (Or.inl h))
  have hIp : x ∉ Ip := fun h => hx (Or.inl (Or.inr h))
  have hSpnot : x ∉ Sp := fun h => hx (Or.inr (hs h))
  have hRmem : x ∈ R := by
    intro h
    rcases h with ((h | h) | h) | h
    · exact hIr h
    · exact hIp h
    · exact hn h
    · exact hSpnot h
  exact (hf hRmem).trans_lt (hd hx)
theorem universalPartnerHole_atom_degree_gt
    (S : SelectedHighLowStructure W m) (r p j : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hj : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) :
    wholeRowDegree p.val < wholeRowDegree j.val := by
  let Ip : Set Ω := {x | S.ρ x = p.val}
  let Ij : Set Ω := {x | S.ρ x = j.val}
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hIp : MeasurableSet Ip := (S.hfibers p.val p.property).1
  have hIj : MeasurableSet Ij := (S.hfibers j.val j.property).1
  have hnotP : ∀ᵐ x ∂μ, x ∈ Ip → x ∉ S.H := by
    filter_upwards [compl_mem_ae_iff.mpr
      (hpair.symm.high_head_null hW hd hgap hell)] with x hx hp hh
    exact hx ⟨hp, hh⟩
  have hdegP := (ae_restrict_iff' hIp).mp
    (wholeRowFiber_degree W m S.ρ p.val (S.hfibers p.val p.property).2.2.2)
  have hdegJ := (ae_restrict_iff' hIj).mp
    (wholeRowFiber_degree W m S.ρ j.val (S.hfibers j.val j.property).2.2.2)
  have hJ := (ae_restrict_iff' hIj).mp hj
  have hprod : ∀ᵐ q ∂μ.prod μ, q.1 ∈ Ip → q.2 ∈ Ij →
      wholeRowDegree p.val < wholeRowDegree j.val := by
    filter_upwards [S.ae_kernel_eq_fiber_row p.val p.property,
      hW.moment_mem, S.hcoverage, S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae hnotP,
      Measure.quasiMeasurePreserving_fst.ae hdegP,
      Measure.quasiMeasurePreserving_snd.ae hdegJ,
      Measure.quasiMeasurePreserving_snd.ae hJ,
      Measure.quasiMeasurePreserving_snd.ae (S.ae_whole_row_nonneg p hW)]
      with q hrow hnonneg hcover hrel hnot hdp hdj hJ' hpos hqP hqJ
    have hqH : q.2 ∈ S.universalPartnerHoleRegion r p := hJ' hqJ
    have hnothead : S.ρ q.2 ≠ p.val := by
      intro h
      exact hqH (Or.inl (Or.inr h))
    have hnotN : q.2 ∉ S.rootNeighborhood p := fun h => hqH (Or.inr h)
    have hle : p.val q.2 ≤ 0 := le_of_not_gt (fun h => hnotN ⟨hnothead, h⟩)
    have hpzero : p.val q.2 = 0 := le_antisymm hle hpos
    have hK : shiftedKernel W m q.1 q.2 = 0 := (hrow hqP).trans hpzero
    rcases hcover hK with ⟨v, _, hv1, hv2⟩ | hz
    · have hv : S.ρ q.2 = p.val := hv2.trans (hv1.symm.trans hqP)
      exact False.elim (hnothead hv)
    · rcases hrel hz with h | h
      · exact False.elim ((hnot hqP) h.1)
      · rw [hdp hqP, hdj hqJ] at h
        exact h.2.2
  obtain ⟨x, hxIp, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hprod))
  obtain ⟨y, hy, hresult⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j.val j.property).2.1.ne'
      (ae_restrict_of_ae (hx.mono (fun _ hy => hy hxIp)))
  exact hresult hy
theorem ae_universalPartnerHole_missing_iff_sameAtom
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
        q.2 ∈ S.universalPartnerHoleRegion r p →
          (adjacencyKernel W q.1 q.2 = 0 ↔ q ∈ S.sameAtomRelation) := by
  let H := S.universalPartnerHoleRegion r p
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hHigh := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_high r p hpair hW hd hgap hell)
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [S.ae_zero_iff_sameAtom_or_relation hW hd hgap,
    S.hrelation, hW.moment_mem, hs,
    Measure.quasiMeasurePreserving_fst.ae hHigh,
    Measure.quasiMeasurePreserving_snd.ae hHigh]
    with q hzero hrelation hmem hsupport hhx hhy hx hy
  have hxH : q.1 ∈ S.H := hhx hx
  have hyH : q.2 ∈ S.H := hhy hy
  have hnoRelation : q ∉ actualZeroRelation W m S.ρ := by
    intro hz
    rcases hrelation hz with h | h
    · exact (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hyH h.2.1).elim
    · exact (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxH h.2.1).elim
  have hzero' : shiftedKernel W m q.1 q.2 = 0 ↔ q ∈ S.sameAtomRelation := by
    constructor
    · intro hK
      rcases hzero.mp hK with h | h
      · exact h
      · exact False.elim (hnoRelation h)
    · exact hzero.mpr ∘ Or.inl
  have hsupport' : adjacencyKernel W q.1 q.2 =
      if 0 < shiftedKernel W m q.1 q.2 then 1 else 0 := hsupport
  constructor
  · intro hA
    have hnpos : ¬0 < shiftedKernel W m q.1 q.2 := by
      intro hpos
      rw [ite_eq_left hpos] at hsupport'
      linarith
    have hK : shiftedKernel W m q.1 q.2 = 0 :=
      le_antisymm (le_of_not_gt hnpos) hmem.1
    exact hzero'.mp hK
  · intro hsame
    have hK := hzero'.mpr hsame
    rw [hsupport', hK]
    norm_num
theorem ae_universalRootDeficit_eq_on_sameAtom
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ q ∂μ.prod μ, q ∈ S.sameAtomRelation →
      S.universalRootDeficit r q.1 = S.universalRootDeficit r q.2 := by
  let : Countable S.I := S.hI.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ j : S.I, S.ρ x = j.val →
      S.rootChargeRow r x =
        S.coveredCountableBoundaryCoefficient (Sum.inl r) (Sum.inl j) := by
    apply ae_all_iff.mpr
    intro j
    exact (ae_restrict_iff' (S.hfibers j.val j.property).1).mp
      (S.ae_atomic_rootChargeRow r j hW hd hgap)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall,
    Measure.quasiMeasurePreserving_snd.ae hall] with q hx hy hsame
  let j : S.I := ⟨S.ρ q.1, hsame.2⟩
  have hfirst := hx j rfl
  have hsecond := hy j hsame.1.symm
  change 1 - S.rootChargeRow r q.1 = 1 - S.rootChargeRow r q.2
  rw [hfirst, hsecond]
theorem ae_universalPartnerHole_missing_deficit_eq_mass_mul
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      (∫ z in S.universalPartnerHoleRegion r p,
        (1 - adjacencyKernel W x z) * S.universalRootDeficit r z ∂μ) =
      (∫ z in S.universalPartnerHoleRegion r p,
        1 - adjacencyKernel W x z ∂μ) * S.universalRootDeficit r x := by
  let H := S.universalPartnerHoleRegion r p
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hprod : ∀ᵐ q ∂μ.prod μ, q.1 ∈ H → q.2 ∈ H →
      (1 - adjacencyKernel W q.1 q.2) * S.universalRootDeficit r q.2 =
        (1 - adjacencyKernel W q.1 q.2) * S.universalRootDeficit r q.1 := by
    filter_upwards [S.ae_universalPartnerHole_missing_iff_sameAtom
      r p hpair hW hd hgap hell,
      S.ae_universalRootDeficit_eq_on_sameAtom r hW hd hgap, hs]
      with q hmissing hD hsupport hx hy
    by_cases hzero : adjacencyKernel W q.1 q.2 = 0
    · rw [hD ((hmissing hx hy).mp hzero)]
    · have hone : adjacencyKernel W q.1 q.2 = 1 := by
        change adjacencyKernel W q.1 q.2 =
          if 0 < shiftedKernel W m q.1 q.2 then 1 else 0 at hsupport
        by_cases hk : 0 < shiftedKernel W m q.1 q.2
        · simpa only [ite_eq_left hk] using hsupport
        · have hA : adjacencyKernel W q.1 q.2 = 0 := by
            simpa only [ite_eq_right hk] using hsupport
          exact False.elim (hzero hA)
      rw [hone]
      ring
  have hsections := Measure.ae_ae_of_ae_prod hprod
  apply (ae_restrict_iff' hH).mpr
  filter_upwards [hsections] with x hx hxH
  have hrow : ∀ᵐ z ∂μ.restrict H,
      (1 - adjacencyKernel W x z) * S.universalRootDeficit r z =
        (1 - adjacencyKernel W x z) * S.universalRootDeficit r x :=
    (ae_restrict_iff' hH).mpr (hx.mono (fun _ hz hZ => hz hxH hZ))
  rw [integral_congr_ae hrow, integral_mul_const]
theorem ae_rootChargeRow_lt_one_on_universalPartnerHole
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.rootChargeRow r x < 1 := by
  let : Countable S.I := S.hI.to_subtype
  let Ir := {x | S.ρ x = r.val}
  have hIr := S.hfibers r.val r.property
  have hnot (u : S.I) (hru : r ≠ u) (hpu : p ≠ u) :
      ¬S.IsSaturatedAtomPair r u := by
    intro hru'
    rcases hpair.unique hru' hW hd hgap hell with ⟨_, h⟩ | ⟨h, _⟩
    · exact hpu h
    · exact hru h
  have hatom : ∀ᵐ x ∂μ, ∀ u : S.I,
      S.ρ x = u.val →
        x ∈ S.universalPartnerHoleRegion r p → S.rootChargeRow r x < 1 := by
    apply ae_all_iff.mpr
    intro u
    by_cases hru : r = u
    · subst u
      filter_upwards [S.rootChargeRow_zero_off_neighborhood r hW hd hgap] with x hx hxr hh
      exact False.elim (hh (Or.inl (Or.inl hxr)))
    · by_cases hpu : p = u
      · subst u
        filter_upwards [S.rootChargeRow_zero_off_neighborhood r hW hd hgap] with x hx hxp hh
        exact False.elim (hh (Or.inl (Or.inr hxp)))
      · exact (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
          (S.ae_rootChargeRow_lt_one_of_not_saturated r u hru hW hd hgap
            (hnot u hru hpu)) |>.mono (fun _ hx hu hh => hx hu)
  have hdiff : ∀ᵐ x ∂μ, x ∈ S.D → S.rootChargeRow r x < 1 := by
    have hp : ∀ᵐ q ∂μ.prod μ, q.1 ∈ Ir → q.2 ∈ S.D →
        S.rootChargeRow r q.2 < 1 := by
      filter_upwards [S.ae_root_charge r hW hd hgap,
        PhysicalRepresentative.charge_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support,
        S.charge_lt_one_on_atom_diffuse hW hd hgap hell r] with q hr he hc hx hy
      rw [← hr hx, he]
      exact hc hx hy
    obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIr.2.1.ne' ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hp)).and
        (ae_restrict_mem hIr.1))
    exact hrow.1.mono (fun _ hy hD => hy hrow.2 hD)
  apply (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mpr
  filter_upwards [hatom, hdiff] with x ha hD hx
  by_cases hxD : x ∈ S.D
  · exact hD hxD
  · have hu : x ∈ ⋃ u ∈ S.I, {y | S.ρ y = u} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
    obtain ⟨u, hxu⟩ := mem_iUnion.mp hu
    obtain ⟨huI, hxu⟩ := mem_iUnion.mp hxu
    exact ha ⟨u, huI⟩ hxu hx
theorem ae_universalPartnerHole_degree_ge_twice_mass
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      2 * μ.real {z | S.ρ z = r.val} ≤ ∫ z, adjacencyKernel W x z ∂μ := by
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hn := S.ae_universal_rootNeighborhood_iff r hW hd hgap hN
  have hsets : S.rootNeighborhood r =ᵐ[μ] Iᶜ := hn.mono (fun _ hx => hx)
  have hrow := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.neutral_atom_adjacency r hW hd hgap hN)
  have hsym := adjacencyKernel_symm W
  apply (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mpr
  filter_upwards [S.ae_original_root_degree_ge_mass r hW hd hgap, hn,
    (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mp
      (S.ae_rootChargeRow_lt_one_on_universalPartnerHole r p hpair hW hd hgap hell),
    Measure.ae_ae_of_ae_prod (hrow.and hsym)] with x hl hn hs hr hH
  have hxI : S.ρ x ≠ r.val := by
    intro he
    exact hH (Or.inl (Or.inl he))
  have hbound := hl (hn.mpr hxI) (hs hH)
  rw [Measure.restrict_congr_set hsets] at hbound
  have hroot : (∫ z in I, adjacencyKernel W x z ∂μ) = μ.real I := by
    have heq : ∀ᵐ z ∂μ.restrict I, adjacencyKernel W x z = 1 := by
      filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem hI] with z hz hm
      have he := hz.1 hm
      change adjacencyKernel W z x = (if S.ρ x = r.val then 0 else 1) at he
      exact hz.2.trans (by simpa only [hxI, ite_false] using he)
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one]
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have he := integral_add_compl hI hi
  rw [hroot] at he
  change μ.real I ≤ ∫ z in Iᶜ, adjacencyKernel W x z ∂μ at hbound
  linarith
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem normalizedSetL2_inner_le_of_ae_le_universalHole (s : Set Ω)
    (hs : MeasurableSet s) (hspos : 0 < μ s) (f : Lp ℝ 2 μ) (a : ℝ)
    (hf : ∀ᵐ x ∂μ.restrict s, f x ≤ a) :
    ⟪f, KernelOperator.normalizedSetL2 s hs⟫ ≤ a := by
  have hi : Integrable (fun x => f x) (μ.restrict s) :=
    ((Lp.memLp f).integrable (by norm_num)).integrableOn
  have hint := integral_mono_ae hi (integrable_const a) hf
  have hmasspos : 0 < μ.real s := ENNReal.toReal_pos hspos.ne' (measure_ne_top μ _)
  rw [setIntegral_const, smul_eq_mul] at hint
  rw [real_inner_comm, KernelOperator.normalizedSetL2_inner]
  calc
    _ ≤ (μ.real s)⁻¹ * (μ.real s * a) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hmasspos.le)
    _ = a := by field_simp
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem normalizedSetL2_inner_ge_of_ae_ge_universalHole (s : Set Ω)
    (hs : MeasurableSet s) (hspos : 0 < μ s) (f : Lp ℝ 2 μ) (a : ℝ)
    (hf : ∀ᵐ x ∂μ.restrict s, a ≤ f x) :
    a ≤ ⟪f, KernelOperator.normalizedSetL2 s hs⟫ := by
  have hi : Integrable (fun x => f x) (μ.restrict s) :=
    ((Lp.memLp f).integrable (by norm_num)).integrableOn
  have hint := integral_mono_ae (integrable_const a) hi hf
  have hmasspos : 0 < μ.real s := ENNReal.toReal_pos hspos.ne' (measure_ne_top μ _)
  rw [setIntegral_const, smul_eq_mul] at hint
  rw [real_inner_comm, KernelOperator.normalizedSetL2_inner]
  calc
    a = (μ.real s)⁻¹ * (μ.real s * a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hmasspos.le)
theorem ae_universalRootDeficit_gt_floor_on_hole_compl_source
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict
      (S.universalPartnerHoleRegion r p \ S.reverseCompulsorySource {p}),
      1 + m < S.universalRootDeficit r x := by
  let H := S.universalPartnerHoleRegion r p
  let Sp := S.reverseCompulsorySource {p}
  let R := H \ Sp
  let E := R ∩ S.H ∩ {x | p.val x = 0} ∩ {x | 0 < r.val x} ∩
    {x | -2 * m ≤ p.val x + r.val x}
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hR : MeasurableSet R := hH.diff (S.measurableSet_reverseCompulsorySource {p})
  have hE : MeasurableSet E :=
    ((((hR.inter S.hpartition.1).inter
      (measurableSet_eq_fun (Lp.stronglyMeasurable p.val).measurable measurable_const)).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (Lp.stronglyMeasurable r.val).measurable)).inter
      (measurableSet_le measurable_const
        ((Lp.stronglyMeasurable p.val).measurable.add
          (Lp.stronglyMeasurable r.val).measurable)))
  have hEnull : μ E = 0 := by
    by_contra hne
    have hEpos : 0 < μ E := pos_iff_ne_zero.mpr hne
    obtain ⟨H₀, L₀, hH₀, hL₀, hHpos, hHsub, hLpos, hLLow,
      hLheads, hzero, hdegree⟩ :=
      hpair.symm.exists_low_extra_hole_witness hW hd hgap hell E hE hEpos
        (fun x hx => hx.1.1.1.2)
        (fun x hx => by
          have hh := hx.1.1.1.1.1
          have hnotp : S.ρ x ≠ p.val := by
            intro he
            exact hh (Or.inl (Or.inr he))
          refine ⟨hnotp, ?_⟩
          change p.val x ≤ 0
          rw [hx.1.1.2])
        (fun x hx hmissing => not_lt_of_ge hmissing.2 hx.1.2)
        (fun x hx => hx.1.1.1.1.2)
        (fun x hx hhead => by
          have hh := hx.1.1.1.1.1
          rcases hhead with h | h
          · exact hh (Or.inl (Or.inr h))
          · exact hh (Or.inl (Or.inl h)))
    let score : Lp ℝ 2 μ := p.val + r.val
    have hHscore : ∀ᵐ x ∂μ.restrict H₀, -2 * m ≤ score x := by
      filter_upwards [ae_restrict_mem hH₀,
        ae_restrict_of_ae (Lp.coeFn_add p.val r.val)] with x hx hc
      have hs := (hHsub hx).2
      change (p.val + r.val) x = p.val x + r.val x at hc
      change -2 * m ≤ p.val x + r.val x at hs
      simpa only [score, hc] using hs
    have hLscore : ∀ᵐ x ∂μ.restrict L₀, score x ≤ -2 * m := by
      filter_upwards [ae_restrict_mem hL₀,
        ae_restrict_of_ae
          (hpair.symm.ae_score_le_neg_two_m_of_not_high hW hd hgap hell),
        ae_restrict_of_ae (Lp.coeFn_add p.val r.val)] with x hx hs hc
      have hnotH : x ∉ S.H :=
        fun hh => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hh (hLLow hx)
      have hnotp : S.ρ x ≠ p.val := by
        intro h
        exact hLheads hx (Or.inl h)
      have hnotr : S.ρ x ≠ r.val := by
        intro h
        exact hLheads hx (Or.inr h)
      change (p.val + r.val) x = p.val x + r.val x at hc
      simpa only [score, hc] using hs hnotH hnotp hnotr
    have hHavg := normalizedSetL2_inner_ge_of_ae_ge_universalHole
      H₀ hH₀ hHpos score (-2 * m) hHscore
    have hLavg := normalizedSetL2_inner_le_of_ae_le_universalHole
      L₀ hL₀ hLpos score (-2 * m) hLscore
    have hstrict := hpair.symm.score_increases_across_missing_sets hW hd hgap hell
      H₀ L₀ hH₀ hL₀ hHpos hLpos hzero hdegree
    change ⟪score, KernelOperator.normalizedSetL2 H₀ hH₀⟫ <
      ⟪score, KernelOperator.normalizedSetL2 L₀ hL₀⟫ at hstrict
    linarith
  have hnull : ∀ᵐ x ∂μ, x ∉ E := measure_eq_zero_iff_ae_notMem.mp hEnull
  have hhigh := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_high r p hpair hW hd hgap hell)
  have hdef := (ae_restrict_iff' hH).mp
    (S.ae_universalRootDeficit_eq_score_on_hole r p hW hd hgap hN)
  have hrpos := S.ae_universal_row_pos_on_outside r hW hd hgap hN
  have hpzero := (ae_restrict_iff' hH).mp
    (S.ae_partner_row_zero_on_universalHole r p hW)
  apply (ae_restrict_iff' hR).mpr
  filter_upwards [hnull, hhigh, hdef, hrpos, hpzero] with x hnot hh hd hr hp hx
  have hnotr : S.ρ x ≠ r.val := by
    intro he
    exact hx.1 (Or.inl (Or.inl he))
  have hscore : S.universalRootDeficit r x = 1 - m - p.val x - r.val x := by
    rw [hd hx.1]
    ring
  by_contra hnotgt
  have hmem : x ∈ E := by
    refine ⟨⟨⟨⟨hx, hh hx.1⟩, hp hx.1⟩, hr hnotr⟩, ?_⟩
    rw [hscore] at hnotgt
    change -2 * m ≤ p.val x + r.val x
    linarith
  exact hnot hmem
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_reverse_pair_to_singleton_compulsorySource
    (S : SelectedHighLowStructure W m) (p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ q ∂μ.prod μ, q.2 ∈ S.reverseCompulsorySource {p} →
      q ∈ S.reverseAssignmentRelation → S.ρ q.1 = p.val := by
  let : Countable S.I := S.hI.to_subtype
  let C := S.reverseCompulsorySource {p}
  let Z := (S.D ×ˢ C) ∩ S.reverseAssignmentRelation
  have hZ : MeasurableSet Z :=
    (S.hD.prod (S.measurableSet_reverseCompulsorySource {p})).inter
      S.measurable_oriented_relations.2
  have hsec := (ae_restrict_iff' S.hpartition.1).mp
    S.ae_reverseRawDiffuse_eq_reverseDiffuseSupply
  have hzero : ∀ᵐ x ∂μ, μ {y | (y, x) ∈ Z} = 0 := by
    filter_upwards [hsec] with x hx
    by_cases hc : x ∈ C
    · have hm : μ.real {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 :=
        (hx hc.1).trans hc.2.1
      have hz : μ {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hm |>.resolve_right (measure_ne_top _ _)
      have he : {y | (y, x) ∈ Z} =
          {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} := by
        ext y
        simp only [Z, mem_inter_iff, mem_prod, hc, and_true, mem_ofPred_eq]
      rw [he, hz]
    · have he : {y | (y, x) ∈ Z} = ∅ := by
        ext y
        simp only [Z, mem_inter_iff, mem_prod, hc, and_false, false_and,
          mem_ofPred_eq, mem_empty_iff_false]
      rw [he, measure_empty]
  have hswap : (μ.prod μ) (Prod.swap ⁻¹' Z) = 0 :=
    (Measure.measure_prod_null (measurable_swap hZ)).mpr hzero
  have hz : (μ.prod μ) Z = 0 := by
    simpa only [Measure.measurePreserving_swap.measure_preimage hZ.nullMeasurableSet] using hswap
  have hdiff : ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.D → q.2 ∈ C →
      q ∉ S.reverseAssignmentRelation := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with q hq hD hC hR
    exact hq ⟨⟨hD, hC⟩, hR⟩
  have hrows : ∀ᵐ q ∂μ.prod μ, ∀ u : S.I,
      S.ρ q.1 = u.val → q.2 ∈ S.H →
        (q ∈ S.reverseAssignmentRelation ↔
          q.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val) :=
    ae_all_iff.mpr (fun u => S.ae_reverse_fiber_relation_iff_missing u.val u.property
      (hW.moment_mem.mono (fun _ hp => hp.1)))
  have heligible : ∀ᵐ x ∂μ, ∀ u : S.I,
      u ∉ S.eligibleReverseAtom → S.ρ x = u.val → x ∈ S.H :=
    ae_all_iff.mpr (fun u => by
      by_cases hu : u ∈ S.eligibleReverseAtom
      · exact Eventually.of_forall (fun _ h => False.elim (h hu))
      · filter_upwards [(ae_restrict_iff' (S.hfibers u.val u.property).1).mp
          (S.ae_high_of_not_eligibleReverseAtom u hu)] with x hx _ hxu
        exact hx hxu)
  filter_upwards [hrows, Measure.quasiMeasurePreserving_fst.ae heligible,
    hdiff, S.hrelation] with q hrow hel hd hrel hC hR
  have hnD : q.1 ∉ S.D := fun h => hd h hC hR
  have hU : q.1 ∈ ⋃ u ∈ S.I, {x | S.ρ x = u} := by
    by_contra h
    exact hnD (by rw [S.hDeq]; exact h)
  obtain ⟨u, hu, hqu⟩ := mem_iUnion₂.mp hU
  let v : S.I := ⟨u, hu⟩
  have hv : v ∈ S.eligibleReverseAtom := by
    by_contra hnot
    have hH := hel v hnot hqu
    rcases hrel hR.1 with h | h
    · exact (not_lt_of_ge h.2.2.le) hR.2
    · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hH h.2.1
  have hmissing := (hrow v hqu hC.1).mp hR
  have hvp : v = p := Finset.mem_singleton.mp (hC.2.2.2 v hv hmissing)
  exact hqu.trans (congrArg Subtype.val hvp)
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_partner_row_eq_on_sameAtom
    (S : SelectedHighLowStructure W m) (p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ q ∂μ.prod μ, q ∈ S.sameAtomRelation → p.val q.1 = p.val q.2 := by
  let : Countable S.I := S.hI.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ j : S.I,
      S.ρ x = j.val →
        ∃ a : ℝ, p.val x = a ∧
          ∀ᵐ y ∂μ.restrict {y | S.ρ y = j.val}, p.val y = a := by
    apply ae_all_iff.mpr
    intro j
    obtain ⟨a, _, hpa, _, _⟩ := KernelOperator.exists_whole_row_cross_block
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ p.val j.val
      (S.hfibers p.val p.property).2.1 (S.hfibers j.val j.property).2.1
      (S.hfibers p.val p.property).2.2.2 (S.hfibers j.val j.property).2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
      (chargeKernel_measurable W)
      ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
    exact ((ae_restrict_iff' (S.hfibers j.val j.property).1).mp hpa).mono
      (fun _ hx hmem => ⟨a, hx hmem, hpa⟩)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall,
    Measure.quasiMeasurePreserving_snd.ae hall] with q hx hy hsame
  let j : S.I := ⟨S.ρ q.1, hsame.2⟩
  obtain ⟨a, hxa, hyae⟩ := hx j rfl
  have hboth : ∀ᵐ z ∂μ, S.ρ z = j.val → p.val z = a :=
    (ae_restrict_iff' (S.hfibers j.val j.property).1).mp hyae
  have hya := hy j hsame.1.symm
  obtain ⟨b, hyb, hybae⟩ := hya
  have hba : a = b := by
    obtain ⟨z, hz, hza, hzb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers j.val j.property).2.1.ne'
      ((ae_restrict_of_ae hboth).and hybae |>.and
        (ae_restrict_mem (S.hfibers j.val j.property).1))
    exact (hza.1 hz).symm.trans hza.2
  rw [hxa, hyb, hba]
theorem ae_partner_compulsorySource_joined_common
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.reverseCompulsorySource {p} →
      q.2 ∈ S.universalPartnerCommonRegion r p →
        adjacencyKernel W q.1 q.2 = 1 := by
  have hsrc := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  have hzero := (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mp
    (S.ae_partner_row_zero_on_universalHole r p hW)
  have hpos := (ae_restrict_iff'
    (S.measurableSet_universalPartnerCommonRegion r p)).mp
      (S.ae_partner_row_pos_on_universalCommon r p)
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsrc,
    Measure.quasiMeasurePreserving_fst.ae hzero,
    Measure.quasiMeasurePreserving_snd.ae hpos,
    S.ae_partner_row_eq_on_sameAtom p hW,
    S.ae_zero_iff_sameAtom_or_relation hW hd hgap,
    S.hrelation,
    hswap.ae (S.ae_reverse_pair_to_singleton_compulsorySource p hW),
    actualZeroRelation_symm W m S.ρ, hW.moment_mem,
    (hW.strict_gap_structure hd hgap).strict_support]
    with q hs hp0 hppos hsame hcover hrel hrev hZsym hmem hsupport hx hy
  have hxH := hs hx
  have hxHigh : q.1 ∈ S.H := hx.1
  have hKpos : 0 < shiftedKernel W m q.1 q.2 := by
    apply lt_of_le_of_ne hmem.1
    intro he
    rcases hcover.mp he.symm with hA | hZ
    · have hpeq := hsame hA
      exact (not_lt_of_ge (by rw [← hpeq, hp0 hxH])) (hppos hy)
    · have hlt : adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) q.2 <
          adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) q.1 := by
        rcases hrel hZ with h | h
        · exact h.2.2
        · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1
            hxHigh h.2.1)
      have hR : (q.2, q.1) ∈ S.reverseAssignmentRelation := ⟨hZsym.mp hZ, hlt⟩
      have hqp := hrev hx hR
      exact hy (Or.inl (Or.inr hqp))
  change W.moment CappedColor.adjacency q = 1
  change 0 < shiftedMoment W m q at hKpos
  simpa only [hKpos, ite_true] using hsupport
theorem ae_partner_compulsorySource_commonMissing_zero
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ, x ∈ S.reverseCompulsorySource {p} →
      (∫ z in S.universalPartnerCommonRegion r p,
        1 - adjacencyKernel W x z ∂μ) = 0 := by
  have hjoined := Measure.ae_ae_of_ae_prod
    (S.ae_partner_compulsorySource_joined_common r p hpair hW hd hgap hell)
  filter_upwards [hjoined] with x hx hsource
  have hrow : ∀ᵐ z ∂μ.restrict (S.universalPartnerCommonRegion r p),
      1 - adjacencyKernel W x z = 0 := by
    filter_upwards [ae_restrict_of_ae hx,
      ae_restrict_mem (S.measurableSet_universalPartnerCommonRegion r p)] with z hz hm
    rw [hz hsource hm]
    ring
  rw [integral_congr_ae hrow, integral_zero]
theorem ae_universalPartnerHole_commonMissing_pos_deficit_gt
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      0 < (∫ z in S.universalPartnerCommonRegion r p,
        1 - adjacencyKernel W x z ∂μ) →
          1 + m < S.universalRootDeficit r x := by
  let H := S.universalPartnerHoleRegion r p
  let Sp := S.reverseCompulsorySource {p}
  have hstrict := (ae_restrict_iff'
    ((S.measurableSet_universalPartnerHoleRegion r p).diff
      (S.measurableSet_reverseCompulsorySource {p}))).mp
        (S.ae_universalRootDeficit_gt_floor_on_hole_compl_source
          r p hpair hW hd hgap hell hN)
  have hzero := S.ae_partner_compulsorySource_commonMissing_zero
    r p hpair hW hd hgap hell
  apply (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mpr
  filter_upwards [hstrict, hzero] with x hs hz hx hpos
  by_cases hc : x ∈ Sp
  · rw [hz hc] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · exact hs ⟨hx, hc⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalDeficitBudget
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem universalRootDeficit_mem_Icc (S : SelectedHighLowStructure W m)
    (r : S.I) (x : Ω) : S.universalRootDeficit r x ∈ Icc (0 : ℝ) 4 := by
  have h := S.rootChargeRow_mem_Icc r x
  constructor <;> unfold universalRootDeficit <;> linarith [h.1, h.2]
theorem measurable_universalRootDeficit (S : SelectedHighLowStructure W m) (r : S.I) :
    Measurable (S.universalRootDeficit r) :=
  measurable_const.sub (S.measurable_rootChargeRow r)
theorem integrable_universalRootDeficit (S : SelectedHighLowStructure W m) (r : S.I) :
    Integrable (S.universalRootDeficit r) μ := by
  apply Integrable.of_bound (S.measurable_universalRootDeficit r).aestronglyMeasurable 4
  exact Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using abs_le.mpr
      ⟨by linarith [(S.universalRootDeficit_mem_Icc r x).1],
        (S.universalRootDeficit_mem_Icc r x).2⟩)
def universalPartnerHoleMissingMass (S : SelectedHighLowStructure W m)
    (r p : S.I) (x : Ω) : ℝ :=
  ∫ z in S.universalPartnerHoleRegion r p, 1 - adjacencyKernel W x z ∂μ
def universalPartnerCommonMissingMass (S : SelectedHighLowStructure W m)
    (r p : S.I) (x : Ω) : ℝ :=
  ∫ z in S.universalPartnerCommonRegion r p, 1 - adjacencyKernel W x z ∂μ
def universalPartnerCommonMissingDeficit (S : SelectedHighLowStructure W m)
    (r p : S.I) (x : Ω) : ℝ :=
  ∫ z in S.universalPartnerCommonRegion r p,
    (1 - adjacencyKernel W x z) * S.universalRootDeficit r z ∂μ
theorem universalPartnerHoleMissingMass_nonneg (S : SelectedHighLowStructure W m)
    (r p : S.I) (x : Ω) : 0 ≤ S.universalPartnerHoleMissingMass r p x := by
  exact integral_nonneg (fun z => sub_nonneg.mpr (adjacency_moment_mem W (x, z)).2)
theorem universalPartnerCommonMissingMass_nonneg (S : SelectedHighLowStructure W m)
    (r p : S.I) (x : Ω) : 0 ≤ S.universalPartnerCommonMissingMass r p x := by
  exact integral_nonneg (fun z => sub_nonneg.mpr (adjacency_moment_mem W (x, z)).2)
private theorem integral_partner_regions (S : SelectedHighLowStructure W m) (r p : S.I)
    (f : Ω → ℝ) (hf : Integrable f μ)
    (hheads : ∀ᵐ x ∂μ, S.ρ x = r.val ∨ S.ρ x = p.val → f x = 0) :
    (∫ x, f x ∂μ) = (∫ x in S.universalPartnerHoleRegion r p, f x ∂μ) +
      ∫ x in S.universalPartnerCommonRegion r p, f x ∂μ := by
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  calc
    _ = ∫ x, H.indicator f x + U.indicator f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hheads] with x hx
      by_cases hHmem : x ∈ H
      · have hUnot : x ∉ U := fun hu =>
          Set.disjoint_left.mp (S.universalPartner_regions_disjoint r p) hHmem hu
        simp only [indicator_of_mem hHmem, indicator_of_notMem hUnot, add_zero]
      · by_cases hUmem : x ∈ U
        · simp only [indicator_of_notMem hHmem, indicator_of_mem hUmem, zero_add]
        · have hhead : S.ρ x = r.val ∨ S.ρ x = p.val := by
            by_contra hn
            apply hUmem
            change x ∉ {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪ H
            intro h
            rcases h with (h | h) | h
            · exact hn (Or.inl h)
            · exact hn (Or.inr h)
            · exact hHmem h
          simp only [indicator_of_notMem hHmem, indicator_of_notMem hUmem, add_zero,
            hx hhead]
    _ = _ := by
      rw [integral_add (hf.indicator hH) (hf.indicator hU),
        integral_indicator hH, integral_indicator hU]
theorem universalPartner_regions_mass (S : SelectedHighLowStructure W m) (r p : S.I)
    (hrp : r ≠ p) :
    S.originalAtomMass r + S.originalAtomMass p +
      μ.real (S.universalPartnerHoleRegion r p) +
        μ.real (S.universalPartnerCommonRegion r p) = 1 := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Ip : Set Ω := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIp : MeasurableSet Ip := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hheads : Disjoint Ir Ip := disjoint_left.mpr
    (fun _ hx hy => hrp (Subtype.ext (hx.symm.trans hy)))
  have hhole : Disjoint (Ir ∪ Ip) H := disjoint_left.mpr
    (fun _ hx hy => hy (Or.inl hx))
  have hU : μ.real (S.universalPartnerCommonRegion r p) =
      1 - (S.originalAtomMass r + S.originalAtomMass p + μ.real H) := by
    change μ.real (Ir ∪ Ip ∪ H)ᶜ = _
    rw [measureReal_compl ((hIr.union hIp).union hH), probReal_univ,
      measureReal_union hhole hH, measureReal_union hheads hIp]
    rfl
  linarith
theorem integral_universal_pair_score (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (∫ x, 1 - m - r.val x - p.val x ∂μ) =
      1 - m - 2 * (2 * (c - m * d)) := by
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hp : Integrable (p.val : Ω → ℝ) μ := (Lp.memLp p.val).integrable (by norm_num)
  have hfirst := integral_sub ((integrable_const (1 - m)).sub hr) hp
  have hsecond := integral_sub (integrable_const (1 - m)) hr
  simp only [Pi.sub_apply] at hfirst hsecond
  rw [hfirst, hsecond,
    S.row_integral_of_stationary r hW, S.row_integral_of_stationary p hW]
  simp
  ring
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem ae_universal_deficit_triangle (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (huniv : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val then 0 else 1) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 ≠ r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 + adjacencyKernel W p.1 p.2 ≤
        (S.universalRootDeficit r p.1 + S.universalRootDeficit r p.2) *
          adjacencyKernel W p.1 p.2 := by
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [S.ae_universal_root_triangle r hW hd hgap hN,
    PhysicalRepresentative.charge_ae_eq W m hs,
    PhysicalRepresentative.adjacency_moment_ae_eq W m hs]
    with p ht hy ha h1 h2
  by_cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 = true
  · have h := ht h1 h2 hA
    rw [hA] at ha
    simp only [ite_true] at ha
    change adjacencyKernel W p.1 p.2 = 1 at ha
    rw [ha]
    unfold universalRootDeficit
    nlinarith [hy]
  · have hA' : PhysicalRepresentative.adjacency W m p.1 p.2 = false :=
      Bool.eq_false_iff.mpr hA
    have hz := PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 hA'
    rw [hA'] at ha
    simp only [Bool.false_eq_true, ite_false] at ha
    change adjacencyKernel W p.1 p.2 = 0 at ha
    rw [ha, ← hy, hz]
    simp
theorem universalPartnerHole_deficit_cap (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    (∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ) ≤
      1 - m - 4 * (c - m * d) -
        (1 + m) * μ.real (S.universalPartnerCommonRegion r p) := by
  let f : Ω → ℝ := fun x => 1 - m - r.val x - p.val x
  let U := S.universalPartnerCommonRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hp : Integrable (p.val : Ω → ℝ) μ := (Lp.memLp p.val).integrable (by norm_num)
  have hf : Integrable f μ := ((integrable_const (1 - m)).sub hr).sub hp
  have hheads : ∀ᵐ x ∂μ, S.ρ x = r.val ∨ S.ρ x = p.val → f x = 0 := by
    have hfirst := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp
      ((S.root_row_zero_on_fiber r).and hpair.symm.row_on_other)
    have hsecond := (ae_restrict_iff' (S.hfibers p.val p.property).1).mp
      ((S.root_row_zero_on_fiber p).and hpair.row_on_other)
    filter_upwards [hfirst, hsecond] with x hx hy hhead
    rcases hhead with h | h
    · have hh := hx h
      dsimp only [f]
      linarith [hh.1, hh.2]
    · have hh := hy h
      dsimp only [f]
      linarith [hh.1, hh.2]
  have hfloor : ∀ᵐ x ∂μ.restrict U, 1 + m ≤ f x := by
    filter_upwards [ae_restrict_of_ae (S.ae_universal_row_pos_on_outside r hW hd hgap hN),
      S.ae_partner_row_pos_on_universalCommon r p,
      ae_restrict_of_ae (hpair.ae_common_neighbor_score_le hW hd hgap),
      ae_restrict_mem hU] with x hrpos hppos hscore hx
    have hnotr : S.ρ x ≠ r.val := fun h => hx (Or.inl (Or.inl h))
    have hh := hscore (hrpos hnotr) hppos
    dsimp only [f]
    linarith
  have hbound : (1 + m) * μ.real U ≤ ∫ x in U, f x ∂μ := by
    have h := integral_mono_ae (integrable_const (1 + m)) hf.integrableOn hfloor
    rw [setIntegral_const, smul_eq_mul] at h
    simpa only [mul_comm] using h
  have hpart := S.integral_partner_regions r p f hf hheads
  have hhole : (∫ x in S.universalPartnerHoleRegion r p, f x ∂μ) =
      ∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ := by
    apply integral_congr_ae
    filter_upwards [S.ae_universalRootDeficit_eq_score_on_hole r p hW hd hgap hN]
      with x hx
    exact hx.symm
  have hwhole := S.integral_universal_pair_score r p hW
  change (∫ x, f x ∂μ) = _ at hwhole
  rw [hwhole, hhole] at hpart
  change (1 + m) * μ.real (S.universalPartnerCommonRegion r p) ≤ _ at hbound
  linarith
theorem ae_universalRootDeficit_on_heads (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, (S.ρ x = r.val → S.universalRootDeficit r x = 1) ∧
      (S.ρ x = p.val → S.universalRootDeficit r x = 0) := by
  have hrow := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp
    (S.root_row_zero_on_fiber r)
  have hpartner := (ae_restrict_iff' (S.hfibers p.val p.property).1).mp hpair.row_on_other
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  filter_upwards [S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap, hrow, hpartner]
    with x hx hr hp
  constructor
  · intro h
    rw [hx, hr h]
    simp
  · intro h
    rw [hx, hp h]
    simp only [ite_eq_left (show 0 < 1 - m by linarith)]
    ring
set_option maxHeartbeats 600000 in
theorem universalPartner_regions_deficit_integral
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    (∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ) +
      (∫ x in S.universalPartnerCommonRegion r p, S.universalRootDeficit r x ∂μ) =
        (1 - m) * (1 - S.originalAtomMass r) - 2 * (c - m * d) := by
  let I : Set Ω := {x | S.ρ x = r.val}
  let D := S.universalRootDeficit r
  let f : Ω → ℝ := D - I.indicator (fun _ => 1)
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hD : Integrable D μ := S.integrable_universalRootDeficit r
  have hind : Integrable (I.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hI
  have hf : Integrable f μ := hD.sub hind
  have hrow := (ae_restrict_iff' hI).mp (S.root_row_zero_on_fiber r)
  have hpoint : D =ᵐ[μ] fun x => 1 - r.val x - m * Iᶜ.indicator (fun _ => 1) x := by
    filter_upwards [S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap, hrow,
      S.ae_universal_row_pos_on_outside r hW hd hgap hN] with x hx hz hp
    change S.universalRootDeficit r x = _
    rw [hx]
    by_cases hi : x ∈ I
    · have hnot : x ∉ Iᶜ := notMem_compl_iff.mpr hi
      rw [hz hi]
      simp [indicator_of_notMem hnot]
    · have hc : x ∈ Iᶜ := hi
      simp only [indicator_of_mem hc, ite_eq_left (hp hi)]
  have hroot : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hDc : (∫ x, D x ∂μ) =
      1 - 2 * (c - m * d) - m * (1 - S.originalAtomMass r) := by
    have hfirst := integral_sub ((integrable_const (μ := μ) (1 : ℝ)).sub hroot)
      (((integrable_const (μ := μ) (1 : ℝ)).indicator hI.compl).const_mul m)
    have hsecond := integral_sub (integrable_const (μ := μ) (1 : ℝ)) hroot
    simp only [Pi.sub_apply] at hfirst hsecond
    rw [integral_congr_ae hpoint, hfirst, hsecond, integral_const,
      integral_const_mul, integral_indicator hI.compl, setIntegral_const,
      S.row_integral_of_stationary r hW, smul_eq_mul,
      measureReal_compl hI, probReal_univ]
    change _ = 1 - 2 * (c - m * d) - m * (1 - μ.real I)
    simp
  have hheads : ∀ᵐ x ∂μ, S.ρ x = r.val ∨ S.ρ x = p.val → f x = 0 := by
    filter_upwards [S.ae_universalRootDeficit_on_heads r p hpair hW hd hgap]
      with x hx hhead
    rcases hhead with hr | hp
    · change D x - I.indicator (fun _ => 1) x = 0
      have hi : x ∈ I := hr
      have hDx : D x = 1 := hx.1 hr
      rw [indicator_of_mem hi, hDx]
      simp
    · have hnot : x ∉ I := by
        intro hi
        exact hpair.1 (Subtype.ext (hi.symm.trans hp))
      change D x - I.indicator (fun _ => 1) x = 0
      have hDx : D x = 0 := hx.2 hp
      rw [indicator_of_notMem hnot, hDx]
      simp
  have hpart := S.integral_partner_regions r p f hf hheads
  have heqH : (∫ x in S.universalPartnerHoleRegion r p, f x ∂μ) =
      ∫ x in S.universalPartnerHoleRegion r p, D x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)]
      with x hx
    have hnot : x ∉ I := fun hi => hx (Or.inl (Or.inl hi))
    simp [f, indicator_of_notMem hnot]
  have heqU : (∫ x in S.universalPartnerCommonRegion r p, f x ∂μ) =
      ∫ x in S.universalPartnerCommonRegion r p, D x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (S.measurableSet_universalPartnerCommonRegion r p)]
      with x hx
    have hnot : x ∉ I := fun hi => hx (Or.inl (Or.inl hi))
    simp [f, indicator_of_notMem hnot]
  have hfint : (∫ x, f x ∂μ) = (∫ x, D x ∂μ) - S.originalAtomMass r := by
    change (∫ x, D x - I.indicator (fun _ => 1) x ∂μ) = _
    rw [integral_sub hD hind, integral_indicator hI, setIntegral_const, smul_eq_mul]
    simp only [mul_one]
    rfl
  rw [heqH, heqU, hfint, hDc] at hpart
  linarith
theorem universalPartner_source_score_budget
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    (∫ x in S.reverseCompulsorySource {p}, S.universalRootDeficit r x ∂μ) +
      (1 + m) * (1 - S.originalAtomMass r - S.originalAtomMass p -
        μ.real (S.reverseCompulsorySource {p})) ≤ 1 - m - 4 * (c - m * d) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Ip : Set Ω := {x | S.ρ x = p.val}
  let V := Ir ∪ Ip
  let Sr := S.reverseCompulsorySource {r}
  let Sp := S.reverseCompulsorySource {p}
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIp : MeasurableSet Ip := (S.hfibers p.val p.property).1
  have hV : MeasurableSet V := hIr.union hIp
  have hSp : MeasurableSet Sp := S.measurableSet_reverseCompulsorySource {p}
  have hdisjoint : Disjoint Ir Ip := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hpair.1 (Subtype.ext (hx.symm.trans hy))
  have hVmass : μ.real V = S.originalAtomMass r + S.originalAtomMass p := by
    rw [measureReal_union hdisjoint hIp]
    rfl
  have hSrzero : μ Sr = 0 := S.universalRoot_compulsorySource_null r hW hd hgap hN
  have hSrnot : ∀ᵐ x ∂μ, x ∉ Sr := compl_mem_ae_iff.mpr hSrzero
  have hSpnot : ∀ᵐ x ∂μ, x ∈ Sp → x ∉ V := by
    filter_upwards [S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell]
      with x hx hsource hhead
    exact hx hsource (Or.inl hhead)
  have hinterzero : μ (V ∩ Sp) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hSpnot] with x hx hmem
    exact hx hmem.2 hmem.1
  have hinter : μ.real (V ∩ Sp) = 0 := by
    change (μ (V ∩ Sp)).toReal = 0
    simp [hinterzero]
  have hVM : μ.real (V ∪ Sp) = S.originalAtomMass r + S.originalAtomMass p +
      μ.real Sp := by
    have h := measureReal_union_add_inter (μ := μ) (s := V) hSp
    rw [hinter, hVmass, add_zero] at h
    exact h
  have hmass : μ.real (V ∪ Sr ∪ Sp)ᶜ =
      1 - S.originalAtomMass r - S.originalAtomMass p - μ.real Sp := by
    have heq : μ.real (V ∪ Sr ∪ Sp)ᶜ = μ.real (V ∪ Sp)ᶜ := by
      apply measureReal_congr
      filter_upwards [hSrnot] with x hx
      exact (by simp only [mem_compl_iff, mem_union, hx, or_false])
    rw [heq, measureReal_compl (hV.union hSp), probReal_univ, hVM]
    ring
  have hbudget := hpair.entire_source_score_budget hW hd hgap hell
  have hzero : (∫ x in Sr, 1 - S.rootChargeRow p x ∂μ) = 0 :=
    setIntegral_measure_zero _ hSrzero
  change (∫ x in Sr, 1 - S.rootChargeRow p x ∂μ) +
    (∫ x in Sp, S.universalRootDeficit r x ∂μ) +
      (1 + m) * μ.real (V ∪ Sr ∪ Sp)ᶜ ≤ _ at hbudget
  rw [hzero, zero_add, hmass] at hbudget
  linarith
theorem universalPartner_common_mass_le_source_residual
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    μ.real (S.universalPartnerCommonRegion r p) ≤
      1 - S.originalAtomMass r - S.originalAtomMass p -
        μ.real (S.reverseCompulsorySource {p}) := by
  have hsub : μ.real (S.reverseCompulsorySource {p}) ≤
      μ.real (S.universalPartnerHoleRegion r p) :=
    ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono_ae (S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell))
  have hmass := S.universalPartner_regions_mass r p hpair.1
  linarith
theorem universalPartner_source_residual_bound
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    1 - S.originalAtomMass r - S.originalAtomMass p -
      μ.real (S.reverseCompulsorySource {p}) ≤ (1 - m - 4 * (c - m * d)) / (1 + m) := by
  have hbudget := S.universalPartner_source_score_budget r p hpair hW hd hgap hell hN
  have hnonneg : 0 ≤ ∫ x in S.reverseCompulsorySource {p},
      S.universalRootDeficit r x ∂μ := by
    exact integral_nonneg (fun x => (S.universalRootDeficit_mem_Icc r x).1)
  apply (le_div_iff₀ (by linarith : 0 < 1 + m)).mpr
  nlinarith
theorem universalPartnerCommonMissingDeficit_ge_floor
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) (x : Ω) :
    (1 + m) * S.universalPartnerCommonMissingMass r p x ≤
      S.universalPartnerCommonMissingDeficit r p x := by
  let U := S.universalPartnerCommonRegion r p
  let D := S.universalRootDeficit r
  have hG : Measurable (fun z => adjacencyKernel W x z) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable.comp
        (measurable_const.prodMk measurable_id)
  have hmissing : Integrable (fun z => 1 - adjacencyKernel W x z) μ := by
    apply Integrable.of_bound (measurable_const.sub hG).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      have hz := adjacency_moment_mem W (x, z)
      change 0 ≤ adjacencyKernel W x z ∧ adjacencyKernel W x z ≤ 1 at hz
      change ‖1 - adjacencyKernel W x z‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - adjacencyKernel W x z)]
      linarith)
  have hdeficit : Integrable (fun z => (1 - adjacencyKernel W x z) * D z) μ := by
    apply Integrable.of_bound
      ((measurable_const.sub hG).mul (S.measurable_universalRootDeficit r)).aestronglyMeasurable 4
    exact Eventually.of_forall (fun z => by
      have hz := adjacency_moment_mem W (x, z)
      change 0 ≤ adjacencyKernel W x z ∧ adjacencyKernel W x z ≤ 1 at hz
      have hD := S.universalRootDeficit_mem_Icc r z
      change 0 ≤ D z ∧ D z ≤ 4 at hD
      change ‖(1 - adjacencyKernel W x z) * D z‖ ≤ 4
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hD.1)]
      nlinarith [mul_nonneg hz.1 hD.1])
  have hfloor : ∀ᵐ z ∂μ.restrict U,
      (1 + m) * (1 - adjacencyKernel W x z) ≤ (1 - adjacencyKernel W x z) * D z := by
    filter_upwards [S.ae_universalRootDeficit_gt_floor_on_common r p hpair hW hd hgap hell hN]
      with z hz
    have hGle := (adjacency_moment_mem W (x, z)).2
    change adjacencyKernel W x z ≤ 1 at hGle
    have h := mul_le_mul_of_nonneg_left hz.le (sub_nonneg.mpr hGle)
    simpa only [mul_comm] using h
  have hbound := integral_mono_ae (hmissing.const_mul (1 + m)).integrableOn
    hdeficit.integrableOn hfloor
  rw [integral_const_mul] at hbound
  exact hbound
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalDeficitRows
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
private theorem integrable_universal_shifted_row (x : Ω) :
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
private theorem integrable_universal_adjacency_row (x : Ω) :
    Integrable (adjacencyKernel W x) μ := by
  have hmeas : StronglyMeasurable (adjacencyKernel W x) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact Eventually.of_forall (fun z => by
    change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
    exact (adjacency_moment_mem W (x, z)).2)
private theorem integrable_universal_missing_deficit_row
    (S : SelectedHighLowStructure W m) (r : S.I) (x : Ω) :
    Integrable (fun z => (1 - adjacencyKernel W x z) * S.universalRootDeficit r z) μ := by
  have hG : Measurable (adjacencyKernel W x) := by
    exact (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable.comp
        (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun z => (1 - adjacencyKernel W x z) *
      S.universalRootDeficit r z) :=
    (measurable_const.sub hG).mul (S.measurable_universalRootDeficit r)
  apply Integrable.of_bound hmeas.aestronglyMeasurable 4
  exact Eventually.of_forall (fun z => by
    have hG0 := (adjacency_moment_mem W (x, z)).1
    have hG1 := (adjacency_moment_mem W (x, z)).2
    change 0 ≤ adjacencyKernel W x z at hG0
    change adjacencyKernel W x z ≤ 1 at hG1
    have hD := S.universalRootDeficit_mem_Icc r z
    have hD0 := hD.1
    have hD4 := hD.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hD.1)]
    nlinarith [mul_nonneg (show 0 ≤ 1 - adjacencyKernel W x z by linarith)
      (show 0 ≤ 4 - S.universalRootDeficit r z by linarith)])
private theorem integrable_universal_present_deficit_row
    (S : SelectedHighLowStructure W m) (r : S.I) (x : Ω) :
    Integrable (fun z => S.universalRootDeficit r z * adjacencyKernel W x z) μ := by
  have hG : Measurable (adjacencyKernel W x) := by
    exact (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable.comp
        (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun z => S.universalRootDeficit r z * adjacencyKernel W x z) :=
    (S.measurable_universalRootDeficit r).mul hG
  apply Integrable.of_bound hmeas.aestronglyMeasurable 4
  exact Eventually.of_forall (fun z => by
    have hG0 := (adjacency_moment_mem W (x, z)).1
    have hG1 := (adjacency_moment_mem W (x, z)).2
    change 0 ≤ adjacencyKernel W x z at hG0
    change adjacencyKernel W x z ≤ 1 at hG1
    have hD := S.universalRootDeficit_mem_Icc r z
    have hD0 := hD.1
    have hD4 := hD.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD0 hG0)]
    nlinarith [mul_nonneg hG0 (show 0 ≤ 4 - S.universalRootDeficit r z by linarith)])
private theorem universal_triangle_set_integral
    (S : SelectedHighLowStructure W m) (r : S.I) (x : Ω)
    (E : Set Ω) (hE : MeasurableSet E)
    (hEout : E ⊆ {z | S.ρ z ≠ r.val})
    (htri : ∀ᵐ z ∂μ, S.ρ z ≠ r.val →
      chargeKernel W x z + adjacencyKernel W x z ≤
        (S.universalRootDeficit r x + S.universalRootDeficit r z) *
          adjacencyKernel W x z) :
    (∫ z in E, shiftedKernel W m x z ∂μ) +
        (1 + m) * (∫ z in E, adjacencyKernel W x z ∂μ) ≤
      S.universalRootDeficit r x * (∫ z in E, adjacencyKernel W x z ∂μ) +
        ∫ z in E, S.universalRootDeficit r z * adjacencyKernel W x z ∂μ := by
  have hK := integrable_universal_shifted_row (W := W) (m := m) x
  have hG := integrable_universal_adjacency_row (W := W) x
  have hDG := S.integrable_universal_present_deficit_row r x
  have hleft : Integrable (fun z => shiftedKernel W m x z +
      (1 + m) * adjacencyKernel W x z) (μ.restrict E) :=
    (hK.add (hG.const_mul _)).integrableOn
  have hright : Integrable (fun z => S.universalRootDeficit r x *
      adjacencyKernel W x z + S.universalRootDeficit r z * adjacencyKernel W x z)
      (μ.restrict E) :=
    ((hG.const_mul _).add hDG).integrableOn
  have hmono : (∫ z in E, shiftedKernel W m x z +
      (1 + m) * adjacencyKernel W x z ∂μ) ≤
      ∫ z in E, S.universalRootDeficit r x * adjacencyKernel W x z +
        S.universalRootDeficit r z * adjacencyKernel W x z ∂μ := by
    apply integral_mono_ae hleft hright
    filter_upwards [ae_restrict_of_ae htri, ae_restrict_mem hE] with z hz hEz
    have h := hz (hEout hEz)
    have hshift := shiftedMoment_eq W m (x, z)
    change shiftedKernel W m x z = chargeKernel W x z -
      m * adjacencyKernel W x z at hshift
    rw [hshift]
    nlinarith
  rw [integral_add hK.integrableOn (hG.const_mul _).integrableOn,
    integral_const_mul,
    integral_add (hG.const_mul _).integrableOn hDG.integrableOn,
    integral_const_mul] at hmono
  exact hmono
private theorem integral_universal_four_regions
    (S : SelectedHighLowStructure W m) (r p : S.I) (hrp : r ≠ p)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) =
      (∫ x in {x | S.ρ x = r.val}, f x ∂μ) +
      (∫ x in {x | S.ρ x = p.val}, f x ∂μ) +
      (∫ x in S.universalPartnerHoleRegion r p, f x ∂μ) +
      (∫ x in S.universalPartnerCommonRegion r p, f x ∂μ) := by
  let I : Set Ω := {x | S.ρ x = r.val}
  let P : Set Ω := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hIP : Disjoint I P := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hrp (Subtype.ext (hx.symm.trans hy))
  have hIPH : Disjoint (I ∪ P) H := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hy (Or.inl hx)
  have hIPHU : Disjoint (I ∪ P ∪ H) U := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hy hx
  have hwhole : I ∪ P ∪ H ∪ U = univ := S.universalPartner_regions_partition r p
  calc
    (∫ x, f x ∂μ) = ∫ x in I ∪ P ∪ H ∪ U, f x ∂μ := by rw [hwhole]; simp
    _ = (∫ x in I ∪ P ∪ H, f x ∂μ) + (∫ x in U, f x ∂μ) :=
      setIntegral_union hIPHU hU hf.integrableOn hf.integrableOn
    _ = (∫ x in I ∪ P, f x ∂μ) + (∫ x in H, f x ∂μ) +
        (∫ x in U, f x ∂μ) := by
      rw [setIntegral_union hIPH hH hf.integrableOn hf.integrableOn]
    _ = (∫ x in I, f x ∂μ) + (∫ x in P, f x ∂μ) +
        (∫ x in H, f x ∂μ) + (∫ x in U, f x ∂μ) := by
      rw [setIntegral_union hIP hP hf.integrableOn hf.integrableOn]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_universal_shifted_column
    (S : SelectedHighLowStructure W m) (q : S.I) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.2 = q.val →
      shiftedKernel W m p.1 p.2 = q.val p.1 := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_kernel_eq_fiber_row q.val q.property)
  filter_upwards [hswap, shiftedMoment_symm W m] with p hs hh hq
  exact hh.symm.trans (hs hq)
private theorem ae_universal_hole_shifted_row
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      (∫ z in S.universalPartnerHoleRegion r p, shiftedKernel W m x z ∂μ) +
        (∫ z in S.universalPartnerCommonRegion r p, shiftedKernel W m x z ∂μ) =
          2 * (c - m * d) - S.originalAtomMass r *
            (1 - m - S.universalRootDeficit r x) := by
  let I : Set Ω := {x | S.ρ x = r.val}
  let P : Set Ω := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hcolumns := (S.ae_universal_shifted_column r).and
    (S.ae_universal_shifted_column p)
  have hsection := Measure.ae_ae_of_ae_prod hcolumns
  have hD := (ae_restrict_iff' hH).mp
    (S.ae_universalRootDeficit_eq_score_on_hole r p hW hd hgap hN)
  have hpzero := (ae_restrict_iff' hH).mp
    (S.ae_partner_row_zero_on_universalHole r p hW)
  filter_upwards [ae_restrict_of_ae hW.stationary, ae_restrict_of_ae hsection,
    ae_restrict_of_ae hD, ae_restrict_of_ae hpzero,
    ae_restrict_mem hH] with x hflat hcol hdef hpzero hxH
  have hK := integrable_universal_shifted_row (W := W) (m := m) x
  have hpart := S.integral_universal_four_regions r p hpair.1
    (shiftedKernel W m x) hK
  have hIrow : (∫ z in I, shiftedKernel W m x z ∂μ) =
      S.originalAtomMass r * r.val x := by
    have heq : ∀ᵐ z ∂μ.restrict I, shiftedKernel W m x z = r.val x := by
      filter_upwards [ae_restrict_of_ae hcol, ae_restrict_mem hI] with z hz hIz
      exact (hz.1 hIz)
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul]
    rfl
  have hProw : (∫ z in P, shiftedKernel W m x z ∂μ) = 0 := by
    have heq : ∀ᵐ z ∂μ.restrict P, shiftedKernel W m x z = 0 := by
      filter_upwards [ae_restrict_of_ae hcol, ae_restrict_mem hP] with z hz hPz
      exact (hz.2 hPz).trans (hpzero hxH)
    rw [integral_congr_ae heq]
    simp
  rw [hIrow, hProw] at hpart
  change (∫ z, shiftedKernel W m x z ∂μ) = 2 * (c - m * d) at hflat
  rw [hflat] at hpart
  have hdef' : S.universalRootDeficit r x = 1 - m - r.val x := by
    linarith [hdef hxH, hpzero hxH]
  have hrval : r.val x = 1 - m - S.universalRootDeficit r x := by linarith
  rw [hrval] at hpart
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integral_universal_adjacency_eq_mass_sub_missing
    (x : Ω) (E : Set Ω) :
    (∫ z in E, adjacencyKernel W x z ∂μ) =
      μ.real E - ∫ z in E, 1 - adjacencyKernel W x z ∂μ := by
  have hG := integrable_universal_adjacency_row (W := W) x
  have hsub := integral_sub (μ := μ.restrict E)
    (integrable_const (1 : ℝ)) hG.integrableOn
  change (∫ z in E, 1 - adjacencyKernel W x z ∂μ) = _ at hsub
  rw [setIntegral_const, smul_eq_mul] at hsub
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integral_universal_present_eq_total_sub_missing
    (S : SelectedHighLowStructure W m) (r : S.I)
    (x : Ω) (E : Set Ω) :
    (∫ z in E, S.universalRootDeficit r z * adjacencyKernel W x z ∂μ) =
      (∫ z in E, S.universalRootDeficit r z ∂μ) -
        ∫ z in E, (1 - adjacencyKernel W x z) * S.universalRootDeficit r z ∂μ := by
  have hD := S.integrable_universalRootDeficit r
  have hM := S.integrable_universal_missing_deficit_row r x
  have heq : (fun z => S.universalRootDeficit r z * adjacencyKernel W x z) =
      fun z => S.universalRootDeficit r z -
        (1 - adjacencyKernel W x z) * S.universalRootDeficit r z := by
    funext z
    ring
  rw [heq, integral_sub hD.integrableOn hM.integrableOn]
theorem ae_universalPartnerHole_deficit_row
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      (μ.real (S.universalPartnerHoleRegion r p) +
          μ.real (S.universalPartnerCommonRegion r p) - S.originalAtomMass r -
          2 * S.universalPartnerHoleMissingMass r p x -
          S.universalPartnerCommonMissingMass r p x) *
          S.universalRootDeficit r x ≥
        (1 + m) *
          (μ.real (S.universalPartnerHoleRegion r p) +
            μ.real (S.universalPartnerCommonRegion r p) -
            S.universalPartnerHoleMissingMass r p x -
            S.universalPartnerCommonMissingMass r p x) +
          S.universalPartnerCommonMissingDeficit r p x -
          (1 - m - 4 * (c - m * d)) := by
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let D := S.universalRootDeficit r
  let a := S.universalPartnerHoleMissingMass r p
  let k := S.universalPartnerCommonMissingMass r p
  let B := S.universalPartnerCommonMissingDeficit r p
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hHout : H ⊆ {z | S.ρ z ≠ r.val} := by
    intro z hz hr
    exact hz (Or.inl (Or.inl hr))
  have hUout : U ⊆ {z | S.ρ z ≠ r.val} := by
    intro z hz hr
    exact hz (Or.inl (Or.inl hr))
  have htri := S.ae_universal_deficit_triangle r hW hd hgap
    (S.neutral_atom_adjacency r hW hd hgap hN)
  have htriSec := Measure.ae_ae_of_ae_prod htri
  have hrow := S.ae_universal_hole_shifted_row r p hpair hW hd hgap hN
  have hHH := S.ae_universalPartnerHole_missing_deficit_eq_mass_mul
    r p hpair hW hd hgap hell
  have htotal := S.universalPartner_regions_deficit_integral
    r p hpair hW hd hgap hN
  filter_upwards [ae_restrict_of_ae htriSec, hrow, hHH, ae_restrict_mem hH]
    with x hxtri hxrow hxHH hxH
  have htriH := S.universal_triangle_set_integral r x H hH hHout
    (hxtri.mono fun z hz => hz (hHout hxH))
  have htriU := S.universal_triangle_set_integral r x U hU hUout
    (hxtri.mono fun z hz => hz (hHout hxH))
  have hGH := integral_universal_adjacency_eq_mass_sub_missing (W := W) x H
  have hGU := integral_universal_adjacency_eq_mass_sub_missing (W := W) x U
  have hDGH := S.integral_universal_present_eq_total_sub_missing r x H
  have hDGU := S.integral_universal_present_eq_total_sub_missing r x U
  change (∫ z in H, (1 - adjacencyKernel W x z) * D z ∂μ) = a x * D x at hxHH
  change (∫ z in H, adjacencyKernel W x z ∂μ) =
    μ.real H - a x at hGH
  change (∫ z in U, adjacencyKernel W x z ∂μ) =
    μ.real U - k x at hGU
  change (∫ z in H, D z * adjacencyKernel W x z ∂μ) =
    (∫ z in H, D z ∂μ) -
      (∫ z in H, (1 - adjacencyKernel W x z) * D z ∂μ) at hDGH
  change (∫ z in U, D z * adjacencyKernel W x z ∂μ) =
    (∫ z in U, D z ∂μ) - B x at hDGU
  change (∫ z in H, shiftedKernel W m x z ∂μ) +
    (∫ z in U, shiftedKernel W m x z ∂μ) =
      2 * (c - m * d) - S.originalAtomMass r * (1 - m - D x) at hxrow
  change (∫ z in H, D z ∂μ) + (∫ z in U, D z ∂μ) =
    (1 - m) * (1 - S.originalAtomMass r) - 2 * (c - m * d) at htotal
  change (μ.real H + μ.real U - S.originalAtomMass r - 2 * a x - k x) * D x ≥
    (1 + m) * (μ.real H + μ.real U - a x - k x) + B x -
      (1 - m - 4 * (c - m * d))
  have hsum := add_le_add htriH htriU
  dsimp only [D] at hDGH hDGU hxrow hxHH htotal ⊢
  rw [hGH, hGU, hDGH, hDGU, hxHH] at hsum
  nlinarith only [hsum, hxrow, htotal]
theorem ae_universalPartnerHole_missing_capacity
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x +
          S.universalPartnerCommonMissingMass r p x ≤
        μ.real (S.universalPartnerHoleRegion r p) +
          μ.real (S.universalPartnerCommonRegion r p) - S.originalAtomMass r := by
  classical
  let I : Set Ω := {x | S.ρ x = r.val}
  let P : Set Ω := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hsym := adjacencyKernel_symm W
  have hroot := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.neutral_atom_adjacency r hW hd hgap hN)
  have hpartner := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency p hW hd hgap)
  have hphysical := PhysicalRepresentative.adjacency_moment_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  have hsection := Measure.ae_ae_of_ae_prod
    (hroot.and (hpartner.and (hphysical.and hsym)))
  have hpzero := S.ae_partner_row_zero_on_universalHole r p hW
  have hdegree := S.ae_universalPartnerHole_degree_ge_twice_mass
    r p hpair hW hd hgap hell hN
  filter_upwards [ae_restrict_of_ae hsection, hpzero, hdegree,
    ae_restrict_mem hH] with x hcol hpzero hdeg hxH
  have hxI : S.ρ x ≠ r.val := by
    intro he
    exact hxH (Or.inl (Or.inl he))
  have hxP : S.ρ x ≠ p.val := by
    intro he
    exact hxH (Or.inl (Or.inr he))
  have hnotN : x ∉ S.rootNeighborhood p := by
    intro he
    exact hxH (Or.inr he)
  have hi := integrable_universal_adjacency_row (W := W) x
  have hpart := S.integral_universal_four_regions r p hpair.1
    (adjacencyKernel W x) hi
  have hIrow : (∫ z in I, adjacencyKernel W x z ∂μ) = μ.real I := by
    have heq : ∀ᵐ z ∂μ.restrict I, adjacencyKernel W x z = 1 := by
      filter_upwards [ae_restrict_of_ae hcol, ae_restrict_mem hI] with z hz hIz
      have h := hz.1 hIz
      change adjacencyKernel W z x = (if S.ρ x = r.val then 0 else 1) at h
      exact hz.2.2.2.trans (h.trans (by simp [hxI]))
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one]
  have hProw : (∫ z in P, adjacencyKernel W x z ∂μ) = 0 := by
    have heq : ∀ᵐ z ∂μ.restrict P, adjacencyKernel W x z = 0 := by
      filter_upwards [ae_restrict_of_ae hcol, ae_restrict_mem hP] with z hz hPz
      have h := hz.2.1 hPz
      change PhysicalRepresentative.adjacency W m z x = true ↔
        x ∈ S.rootNeighborhood p at h
      have hfalse : PhysicalRepresentative.adjacency W m z x = false := by
        cases hb : PhysicalRepresentative.adjacency W m z x <;> simp_all
      have hm := hz.2.2.1
      change adjacencyKernel W x z =
        (if PhysicalRepresentative.adjacency W m x z = true then 1 else 0) at hm
      rw [PhysicalRepresentative.adjacency_symm W m x z, hfalse] at hm
      simpa using hm
    rw [integral_congr_ae heq]
    simp
  rw [hIrow, hProw] at hpart
  have hGH := integral_universal_adjacency_eq_mass_sub_missing (W := W) x H
  have hGU := integral_universal_adjacency_eq_mass_sub_missing (W := W) x U
  change (∫ z in H, adjacencyKernel W x z ∂μ) =
    μ.real H - S.universalPartnerHoleMissingMass r p x at hGH
  change (∫ z in U, adjacencyKernel W x z ∂μ) =
    μ.real U - S.universalPartnerCommonMissingMass r p x at hGU
  rw [hGH, hGU] at hpart
  change S.universalPartnerHoleMissingMass r p x +
    S.universalPartnerCommonMissingMass r p x ≤ μ.real H + μ.real U - μ.real I
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalDeficitMass
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.UniversalDeficit
private theorem deficit_gt_floor_of_mass_lt {A eta u a k D delta Delta : ℝ}
    (hdelta : 0 < delta) (hD : 0 ≤ D) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hcapacity : a + k ≤ eta + u - A)
    (hrow : delta * (eta + u - a) - Delta ≤ (eta + u - A - 2 * a - k) * D)
    (hmass : Delta < delta * A) : delta < D := by
  have hC : 0 ≤ eta + u - A - a := by linarith
  have hright : 0 < delta * (eta + u - a) - Delta := by
    nlinarith [mul_nonneg hdelta.le hC]
  have hcoef : 0 < eta + u - A - 2 * a - k := by
    by_contra hn
    have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hD
    linarith
  by_contra hn
  have hprod := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hcoef.le
  have hnonneg := mul_nonneg hdelta.le (add_nonneg ha hk)
  nlinarith
private theorem atom_mass_le_ratio_of_hole_rows
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : Set Ω) (hpos : 0 < μ H)
    (D a k : Ω → ℝ) (hD : IntegrableOn D H μ)
    {A u delta Delta : ℝ} (hdelta : 0 < delta)
    (hcap : (∫ x in H, D x ∂μ) ≤ Delta - delta * u)
    (hrows : ∀ᵐ x ∂μ.restrict H,
      0 ≤ D x ∧ 0 ≤ a x ∧ 0 ≤ k x ∧
        a x + k x ≤ μ.real H + u - A ∧
        delta * (μ.real H + u - a x) - Delta ≤
          (μ.real H + u - A - 2 * a x - k x) * D x) : A ≤ Delta / delta := by
  have hcapacity : A ≤ μ.real H + u := by
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' hrows
    linarith [hx.2.1, hx.2.2.1, hx.2.2.2.1]
  by_contra hn
  have hmass : Delta < delta * A := by
    have h := (div_lt_iff₀ hdelta).mp (lt_of_not_ge hn)
    nlinarith
  have hstrict : ∀ᵐ x ∂μ.restrict H, delta < D x := by
    filter_upwards [hrows] with x hx
    exact deficit_gt_floor_of_mass_lt hdelta hx.1 hx.2.1 hx.2.2.1
      hx.2.2.2.1 hx.2.2.2.2 hmass
  have hle : (fun _ : Ω => delta) ≤ᵐ[μ.restrict H] D :=
    hstrict.mono (fun _ hx => hx.le)
  have hbound : (∫ x : Ω in H, delta ∂μ) < ∫ x in H, D x ∂μ := by
    apply lt_of_le_of_ne (integral_mono_ae (integrable_const delta) hD hle)
    intro heq
    have hsame := (integral_eq_iff_of_ae_le (integrable_const delta) hD hle).mp heq
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (hstrict.and hsame)
    linarith [hx.1, hx.2]
  rw [setIntegral_const, smul_eq_mul] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hcapacity hdelta.le
  nlinarith
end Erdos1017.UniversalDeficit
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem universal_atom_mass_le_saturated_deficit_ratio
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hholes : 0 < μ (S.universalPartnerHoleRegion r p)) :
    S.originalAtomMass r ≤ (1 - m - 4 * (c - m * d)) / (1 + m) := by
  refine UniversalDeficit.atom_mass_le_ratio_of_hole_rows
    (S.universalPartnerHoleRegion r p) hholes
    (S.universalRootDeficit r) (S.universalPartnerHoleMissingMass r p)
    (S.universalPartnerCommonMissingMass r p)
    (S.integrable_universalRootDeficit r).integrableOn (by linarith)
    (S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN) ?_
  filter_upwards [S.ae_universalPartnerHole_missing_capacity r p hpair hW hd hgap hell hN,
    S.ae_universalPartnerHole_deficit_row r p hpair hW hd hgap hell hN]
    with x hcapacity hrow
  refine ⟨(S.universalRootDeficit_mem_Icc r x).1,
    S.universalPartnerHoleMissingMass_nonneg r p x,
    S.universalPartnerCommonMissingMass_nonneg r p x, hcapacity, ?_⟩
  have hmissing := S.universalPartnerCommonMissingDeficit_ge_floor
    r p hpair hW hd hgap hell hN x
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
