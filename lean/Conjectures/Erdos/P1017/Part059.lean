import Conjectures.Erdos.P1017.Part058

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedEmptySatCornerBadRegion
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem corner_four_region_integral (S : SelectedHighLowStructure W m)
    (r p : S.I) (hrp : r ≠ p) (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = (∫ x in {x | S.ρ x = r.val}, f x ∂μ) +
      (∫ x in {x | S.ρ x = p.val}, f x ∂μ) +
      (∫ x in S.universalPartnerHoleRegion r p, f x ∂μ) +
      (∫ x in S.universalPartnerCommonRegion r p, f x ∂μ) := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hIP : Disjoint I P := disjoint_left.mpr
    (fun _ hx hy => hrp (Subtype.ext (hx.symm.trans hy)))
  have hIPH : Disjoint (I ∪ P) H := disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))
  have hIPHU : Disjoint (I ∪ P ∪ H) U := disjoint_left.mpr (fun _ hx hy => hy hx)
  have hwhole : I ∪ P ∪ H ∪ U = univ := S.universalPartner_regions_partition r p
  rw [← setIntegral_univ (f := f), ← hwhole,
    setIntegral_union hIPHU hU hf.integrableOn hf.integrableOn,
    setIntegral_union hIPH hH hf.integrableOn hf.integrableOn,
    setIntegral_union hIP hP hf.integrableOn hf.integrableOn]
private theorem corner_root_charge_shifted (S : SelectedHighLowStructure W m)
    (r : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y =
      r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let I := {x | S.ρ x = r.val}
  have hrows : ∀ᵐ x ∂μ.restrict I, chargeKernel W x =ᵐ[μ]
      fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ I →
      PhysicalRepresentative.charge W m q.1 q.2 = S.rootChargeRow r q.2 ∧
      PhysicalRepresentative.charge W m q.1 q.2 = chargeKernel W q.1 q.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support]
      with q hr he hI
    exact ⟨hr hI, he⟩
  obtain ⟨x, hx, hr, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (hrows.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)))
  filter_upwards [hr, hp] with y hy hh
  exact (hh hx).1.symm.trans ((hh hx).2.trans hy)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem corner_integrable_root_charge (S : SelectedHighLowStructure W m)
    (r : S.I) : Integrable (S.rootChargeRow r) μ := by
  apply Integrable.of_bound (S.measurable_rootChargeRow r).aestronglyMeasurable 3
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(S.rootChargeRow_mem_Icc r x).1,
      (S.rootChargeRow_mem_Icc r x).2.trans (by norm_num)⟩)
theorem empty_sat_corner_shared_budget (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    (∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ) +
      (∫ x in S.universalPartnerCommonRegion r p,
        -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ) =
      1 - m - 4 * (c - m * d) -
        (1 + m) * μ.real (S.universalPartnerCommonRegion r p) := by
  let f : Ω → ℝ := fun x => 1 - m - r.val x - p.val x
  have hf : Integrable f μ := ((integrable_const (1 - m)).sub
    ((Lp.memLp r.val).integrable (by norm_num))).sub
      ((Lp.memLp p.val).integrable (by norm_num))
  have hpart := S.corner_four_region_integral r p hpair.1 f hf
  have hheadr := (S.root_row_zero_on_fiber r).and hpair.symm.row_on_other
  have hheadp := (S.root_row_zero_on_fiber p).and hpair.row_on_other
  have hzeroR : (∫ x in {x | S.ρ x = r.val}, f x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hheadr] with x hx
    change f x = 0
    dsimp only [f]
    linarith only [hx.1, hx.2]
  have hzeroP : (∫ x in {x | S.ρ x = p.val}, f x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hheadp] with x hx
    change f x = 0
    dsimp only [f]
    linarith only [hx.1, hx.2]
  have hhole : (∫ x in S.universalPartnerHoleRegion r p, f x ∂μ) =
      ∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ := by
    apply integral_congr_ae
    exact (S.ae_universalRootDeficit_eq_score_on_hole r p hW hd hgap hN).mono
      (fun _ hx => hx.symm)
  have hU := S.measurableSet_universalPartnerCommonRegion r p
  have hscore : f =ᵐ[μ.restrict (S.universalPartnerCommonRegion r p)]
      fun x => (1 + m) - (S.rootChargeRow r x + S.rootChargeRow p x) := by
    filter_upwards [ae_restrict_of_ae (S.corner_root_charge_shifted r hW hd hgap),
      ae_restrict_of_ae (S.corner_root_charge_shifted p hW hd hgap),
      ae_restrict_of_ae (S.ae_universal_row_pos_on_outside r hW hd hgap hN),
      S.ae_partner_row_pos_on_universalCommon r p, ae_restrict_mem hU]
      with x hr hp hpos hppos hx
    have hnotr : S.ρ x ≠ r.val := fun h => hx (Or.inl (Or.inl h))
    rw [hr, hp, ite_eq_left (hpos hnotr), ite_eq_left hppos]
    dsimp only [f]
    ring
  have hcommon : (∫ x in S.universalPartnerCommonRegion r p, f x ∂μ) =
      (1 + m) * μ.real (S.universalPartnerCommonRegion r p) +
        ∫ x in S.universalPartnerCommonRegion r p,
          -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ := by
    have hsub := integral_sub (μ := μ.restrict (S.universalPartnerCommonRegion r p))
      (integrable_const (1 + m)) ((S.corner_integrable_root_charge r).add
        (S.corner_integrable_root_charge p)).integrableOn
    simp only [Pi.add_apply] at hsub
    rw [integral_congr_ae hscore, hsub, integral_neg, setIntegral_const, smul_eq_mul]
    ring
  have hwhole := S.integral_universal_pair_score r p hW
  change (∫ x, f x ∂μ) = _ at hwhole
  rw [hwhole, hzeroR, hzeroP, hhole, hcommon] at hpart
  linarith only [hpart]
variable {c : ℝ}
theorem UniversalPhysicalPrimal.ae_empty_sat_corner_bad_row
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalUpperE2BadRegion r p d c),
      2 * (c - m * d) + m - m * (1 - ∫ z, adjacencyKernel W x z ∂μ) ≤
        S.rootChargeRow r x *
          (2 * S.originalAtomMass r + μ.real (S.universalPartnerCommonRegion r p) - 1) +
        1 - m - 4 * (c - m * d) -
          (1 + m) * μ.real (S.universalPartnerCommonRegion r p) := by
  let I := {x | S.ρ x = r.val}
  let Ip := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let sigma : Ω → ℝ := fun x => -(S.rootChargeRow r x + S.rootChargeRow p x)
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hIp : MeasurableSet Ip := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hB : MeasurableSet B := S.measurableSet_universalUpperE2BadRegion r p d c
  have hsigma : Integrable sigma μ :=
    ((S.corner_integrable_root_charge r).add (S.corner_integrable_root_charge p)).neg
  have hYint : Integrable (fun q : Ω × Ω => chargeKernel W q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hGint : Integrable (fun q : Ω × Ω => adjacencyKernel W q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  have hroot (a : S.I) : ∀ᵐ q ∂μ.prod μ, S.ρ q.2 = a.val →
      chargeKernel W q.1 q.2 = S.rootChargeRow a q.1 := by
    have hr : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = a.val →
        chargeKernel W q.1 q.2 = S.rootChargeRow a q.2 := by
      filter_upwards [S.ae_root_charge a hW hd hgap,
        PhysicalRepresentative.charge_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support] with q hr he hx
      exact he.symm.trans (hr hx)
    filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hr,
      chargeKernel_symm W] with q hq hs hx
    exact hs.trans (hq hx)
  have hsubset := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap
    hN hA hAhalf hell hmargin
  have hpartner := (ae_restrict_iff' hB).mp
    (P.ae_universalUpperE2Bad_partner_charge S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hjoined := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (P.ae_universalUpperE2_hole_bad_join S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have htriangle := S.ae_universal_deficit_triangle r hW hd hgap
    (S.neutral_atom_adjacency r hW hd hgap hN)
  have hboundH : ∀ᵐ q ∂μ.prod μ, q.1 ∈ B → q.2 ∈ H →
      chargeKernel W q.1 q.2 ≤ S.universalRootDeficit r q.2 - S.rootChargeRow r q.1 := by
    filter_upwards [hjoined, htriangle, adjacencyKernel_symm W] with q hj ht hs hx hy
    have hxr : S.ρ q.1 ≠ r.val := fun h => hx.1 (Or.inl h)
    have hyr : S.ρ q.2 ≠ r.val := fun h => hy (Or.inl (Or.inl h))
    have hG : adjacencyKernel W q.1 q.2 = 1 := hs.trans (hj hy hx)
    have h := ht hxr hyr
    rw [hG] at h
    dsimp only [universalRootDeficit] at *
    linarith only [h]
  have hboundU : ∀ᵐ q ∂μ.prod μ, q.1 ∈ B → q.2 ∈ U →
      chargeKernel W q.1 q.2 ≤ sigma q.2 := by
    filter_upwards [S.ae_universal_saturated_common_charge_le r p hpair hW hd hgap hN,
      Measure.quasiMeasurePreserving_fst.ae hsubset,
      Measure.quasiMeasurePreserving_fst.ae hpartner] with q hq hs hp hx hy
    have hxU := hs hx
    have hn (x : Ω) (hx : x ∈ U) : x ∈ S.rootNeighborhood p := by
      by_contra hnot
      apply hx
      right
      intro h
      rcases h with (h | h) | h
      · exact hx (Or.inl (Or.inl h))
      · exact hx (Or.inl (Or.inr h))
      · exact hnot h
    have hxr : S.ρ q.1 ≠ r.val := fun h => hx.1 (Or.inl h)
    have hyr : S.ρ q.2 ≠ r.val := fun h => hy (Or.inl (Or.inl h))
    have hb := hq hxr hyr (hn q.1 hxU) (hn q.2 hy)
    have hp' := hp hx
    dsimp only [sigma]
    linarith only [hb, hp']
  have hshared := S.empty_sat_corner_shared_budget r p hpair hW hd hgap hN
  have hmass := S.universalPartner_regions_mass r p hpair.1
  have hcoeff : S.originalAtomMass r - S.originalAtomMass p - μ.real H =
      2 * S.originalAtomMass r + μ.real U - 1 := by
    change S.originalAtomMass r + S.originalAtomMass p + μ.real H + μ.real U = 1 at hmass
    linarith only [hmass]
  filter_upwards [ae_restrict_of_ae hW.stationary,
    ae_restrict_of_ae hYint.prod_right_ae, ae_restrict_of_ae hGint.prod_right_ae,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (hroot r)),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (hroot p)),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hboundH),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hboundU),
    ae_restrict_of_ae hpartner, ae_restrict_mem hB]
    with x hflat hYx hGx hr hp hHx hUx hpx hx
  have hIr : (∫ z in I, chargeKernel W x z ∂μ) =
      S.originalAtomMass r * S.rootChargeRow r x := by
    rw [integral_congr_ae (by
      filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem hI] with z hz hIz
      exact hz hIz), setIntegral_const, smul_eq_mul]
    rfl
  have hIp' : (∫ z in Ip, chargeKernel W x z ∂μ) =
      -S.originalAtomMass p * S.rootChargeRow r x := by
    rw [integral_congr_ae (by
      filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hIp] with z hz hIz
      exact (hz hIz).trans (hpx hx)), setIntegral_const, smul_eq_mul]
    change μ.real Ip * -S.rootChargeRow r x = -μ.real Ip * S.rootChargeRow r x
    ring
  have hHI : (∫ z in H, chargeKernel W x z ∂μ) ≤
      (∫ z in H, S.universalRootDeficit r z ∂μ) - μ.real H * S.rootChargeRow r x := by
    have hmono := integral_mono_ae hYx.integrableOn
      ((S.integrable_universalRootDeficit r).sub
        (integrable_const (S.rootChargeRow r x))).integrableOn
      (by filter_upwards [ae_restrict_of_ae hHx, ae_restrict_mem hH] with z hz hHz
          exact hz hx hHz)
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub (S.integrable_universalRootDeficit r).integrableOn
      (integrable_const (S.rootChargeRow r x)), setIntegral_const, smul_eq_mul] at hmono
    exact hmono
  have hUI : (∫ z in U, chargeKernel W x z ∂μ) ≤ ∫ z in U, sigma z ∂μ :=
    integral_mono_ae hYx.integrableOn hsigma.integrableOn (by
      filter_upwards [ae_restrict_of_ae hUx, ae_restrict_mem hU] with z hz hUz
      exact hz hx hUz)
  have hpart := S.corner_four_region_integral r p hpair.1 (chargeKernel W x) hYx
  rw [hIr, hIp'] at hpart
  have hshift : (fun z => shiftedKernel W m x z) =
      fun z => chargeKernel W x z - m * adjacencyKernel W x z := by
    funext z
    exact shiftedMoment_eq W m (x, z)
  rw [hshift, integral_sub hYx (hGx.const_mul m), integral_const_mul] at hflat
  have hcoeff' := congrArg (fun a => a * S.rootChargeRow r x) hcoeff
  change (∫ z in H, S.universalRootDeficit r z ∂μ) + (∫ z in U, sigma z ∂μ) = _ at hshared
  change _ ≤ S.rootChargeRow r x * (2 * S.originalAtomMass r + μ.real U - 1) +
    1 - m - 4 * (c - m * d) - (1 + m) * μ.real U
  nlinarith only [hflat, hpart, hHI, hUI, hshared, hcoeff']
theorem UniversalPhysicalPrimal.negative_common_mass_lt
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hnegative : 0 < μ (S.universalNegativeRegion r p)) :
    μ.real (S.universalPartnerCommonRegion r p) <
      1 + 2 * m * S.originalAtomMass r - 3 * (2 * (c - m * d) + m) := by
  have hdelta : 0 < 1 + m := by linarith only [hell.2]
  have hsubset := S.universalNegativeRegion_subset_upperE2Bad r p d c
    (show 0 < S.originalAtomMass r by linarith only [hA]) hmargin hdelta.le
  have hrow := (ae_restrict_iff'
    (S.measurableSet_universalUpperE2BadRegion r p d c)).mp
    (P.ae_empty_sat_corner_bad_row S r p hpair hW hd hgap hN hA hAhalf hell hmargin)
  have hGint : Integrable (fun q : Ω × Ω => adjacencyKernel W q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  obtain ⟨x, hx, hrowx, hroot, hpos, hGx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hnegative.ne' (ae_restrict_of_ae
      (hrow.and ((S.corner_root_charge_shifted r hW hd hgap).and
        ((S.ae_universal_row_pos_on_outside r hW hd hgap hN).and hGint.prod_right_ae))))
  have hxr : S.ρ x ≠ r.val := fun h => hx.1 (Or.inl (Or.inl h))
  have hrootpos := hpos hxr
  rw [ite_eq_left hrootpos] at hroot
  have hmissing : 0 ≤ 1 - ∫ z, adjacencyKernel W x z ∂μ := by
    have h := integral_mono_ae hGx (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun z => (adjacency_moment_mem W (x, z)).2))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    linarith only [h]
  let D := (1 - m - 4 * (c - m * d)) / (1 + m)
  have hD : (1 + m) * D = (1 + m) - 2 * (2 * (c - m * d) + m) := by
    dsimp only [D]
    rw [mul_div_cancel₀ _ hdelta.ne']
    ring
  have hraw := hrowx (hsubset hx)
  have hraw' : 2 * (c - m * d) + m + (-m) *
      (1 - ∫ z, adjacencyKernel W x z ∂μ) ≤
        (-S.rootChargeRow r x) *
          (1 - 2 * S.originalAtomMass r - μ.real (S.universalPartnerCommonRegion r p)) +
        (1 + m) * (D - μ.real (S.universalPartnerCommonRegion r p)) := by
    nlinarith only [hraw, hD]
  have hxneg : S.rootChargeRow r x < 0 := hx.2
  have hcap := EmptySatCorner.negative_bad_row_mass_lt hdelta
    (show 0 ≤ -m by linarith only [hell.1]) (by ring : (1 + m) + (-m) = 1)
    (neg_nonneg.mpr hxneg.le)
    (show -S.rootChargeRow r x < -m by linarith only [hroot, hrootpos])
    hmissing hmargin hD hraw'
  have hnonnegative := mul_nonneg (show 0 ≤ -m by linarith only [hell.1]) hmissing
  nlinarith only [hcap, hnonnegative]
private theorem corner_body_cap_of_bad_null
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hthreshold : 29 / 100 ≤ 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m))
    (hnull : μ (S.universalUpperE2BadRegion r p d c) = 0) :
    ∀ᵐ q ∂μ.prod μ,
      IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} q.1 q.2 ≤ 21 / 50 := by
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hnotB := measure_eq_zero_iff_ae_notMem.mp hnull
  have hbeta : ∀ᵐ x ∂μ, S.ρ x ≠ r.val → S.ρ x ≠ p.val →
      29 / 100 ≤ S.rootChargeRow r x := by
    filter_upwards [hnotB] with x hx hr hp
    apply hthreshold.trans
    by_contra hn
    exact hx ⟨fun h => h.elim hr hp, lt_of_not_ge hn⟩
  have hpzero := (ae_restrict_iff' (S.hfibers p.val p.property).1).mp
    (S.root_row_zero_on_fiber p)
  have hhole := (ae_restrict_iff'
    (S.measurableSet_universalPartnerHoleRegion r p)).mp
      (S.ae_partner_row_zero_on_universalHole r p hW)
  have hqnonpos : ∀ᵐ x ∂μ, S.ρ x ≠ r.val → S.rootChargeRow p x ≤ 0 := by
    filter_upwards [hbeta, S.corner_root_charge_shifted p hW hd hgap,
      hpzero, hhole, S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN]
      with x hb hq hp0 hH hscore hxr
    by_cases hxp : S.ρ x = p.val
    · rw [hq, hp0 hxp]
      simp
    by_cases hxN : x ∈ S.rootNeighborhood p
    · have hs := hscore hxr hxN
      linarith only [hs, hb hxr hxp]
    · have hxH : x ∈ H := by
        intro h
        rcases h with (h | h) | h
        · exact hxr h
        · exact hxp h
        · exact hxN h
      rw [hq, hH hxH]
      simp
  have hroot : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = p.val →
      chargeKernel W q.1 q.2 = S.rootChargeRow p q.2 := by
    filter_upwards [S.ae_root_charge p hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support]
      with q hp he hx
    exact he.symm.trans (hp hx)
  have hrootSwap :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot
  have htri := S.ae_universal_deficit_triangle r hW hd hgap
    (S.neutral_atom_adjacency r hW hd hgap hN)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbeta,
    Measure.quasiMeasurePreserving_snd.ae hbeta,
    Measure.quasiMeasurePreserving_fst.ae hqnonpos,
    Measure.quasiMeasurePreserving_snd.ae hqnonpos,
    hroot, hrootSwap, chargeKernel_symm W, htri,
    PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support]
    with q hb1 hb2 hq1 hq2 hroot hrootSwap hsym ht he
  by_cases h1 : S.ρ q.1 = r.val
  · simp only [IndependentAtomCopy.positiveBody, mem_ofPred_eq, h1, not_true_eq_false,
      false_and, ite_false]
    norm_num
  by_cases h2 : S.ρ q.2 = r.val
  · simp only [IndependentAtomCopy.positiveBody, mem_ofPred_eq, h2, not_true_eq_false,
      and_false, ite_false]
    norm_num
  have hraw : chargeKernel W q.1 q.2 ≤ 21 / 50 := by
    by_cases hp1 : S.ρ q.1 = p.val
    · exact (hroot hp1).le.trans ((hq2 h2).trans (by norm_num))
    by_cases hp2 : S.ρ q.2 = p.val
    · exact (hsym.trans (hrootSwap hp2)).le.trans ((hq1 h1).trans (by norm_num))
    have hb1' := hb1 h1 hp1
    have hb2' := hb2 h2 hp2
    have h := ht h1 h2
    have hG0 := (adjacency_moment_mem W q).1
    have hG1 := (adjacency_moment_mem W q).2
    change 0 ≤ adjacencyKernel W q.1 q.2 at hG0
    change adjacencyKernel W q.1 q.2 ≤ 1 at hG1
    have hp := mul_nonneg hG0
      (show 0 ≤ S.rootChargeRow r q.1 + S.rootChargeRow r q.2 - 29 / 50 by
        linarith only [hb1', hb2'])
    dsimp only [universalRootDeficit] at h
    nlinarith only [h, hp, hG1]
  simp only [IndependentAtomCopy.positiveBody, mem_ofPred_eq, h1, h2,
    not_false_eq_true, and_self, ite_true]
  rw [he]
  exact max_le hraw (by norm_num)
private theorem corner_trace_of_constant_cap
    (S : SelectedHighLowStructure W m) (r : S.I) {d C : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hC : 0 < C)
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val})
    (hcap : ∀ᵐ q ∂μ.prod μ,
      IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} q.1 q.2 ≤ C) :
    (S.originalAtomMass r + (2 * (c - m * d) + m) / C) ^ 2 ≤
      2 * (1 - 2 * d - (S.originalAtomMass r) ^ 2) := by
  let Y := PhysicalRepresentative.charge W m
  let G := PhysicalRepresentative.adjacency W m
  let I := {x | S.ρ x = r.val}
  let K := IndependentAtomCopy.positiveBody Y I
  let J := IndependentAtomCopy.missingBody G I
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hphysical : 0 < ∫ q : Ω × Ω, (K q.1 q.2) ^ 2 ∂μ.prod μ := by
    rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap I hI] at hpositive
    exact hpositive
  have hgamma := (hW.strict_gap_structure hd hgap).gamma_pos
  have horth : (∫ q : Ω × Ω, J q.1 q.2 * K q.1 q.2 ∂μ.prod μ) = 0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall (fun q => IndependentAtomCopy.missingBody_positiveBody_mul
      G Y I (PhysicalRepresentative.charge_zero_of_nonedge W m) q.1 q.2)
  have htrace := KernelOperator.copy_row_trace_bound_of_ae_cap K J
    (IndependentAtomCopy.measurable_positiveBody Y
      (PhysicalRepresentative.measurable_charge W m) I hI)
    (IndependentAtomCopy.measurable_missingBody G
      (PhysicalRepresentative.measurable_adjacency W m) I hI)
    (fun x y => (IndependentAtomCopy.positiveBody_mem Y I
      (fun x y => (PhysicalRepresentative.charge_mem_Icc W m x y).2) x y).1)
    (fun x y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (IndependentAtomCopy.missingBody_mem G I x y).1]
      exact (IndependentAtomCopy.missingBody_mem G I x y).2)
    (IndependentAtomCopy.positiveBody_symm Y I (PhysicalRepresentative.charge_symm W m))
    (S.originalAtomMass r) (2 * (c - m * d) + m) C hC hgamma.le
    (add_nonneg measureReal_nonneg (div_nonneg hgamma.le hC.le)) hcap hphysical horth
    (S.ae_universal_positive_body_row r hW hd hgap hN)
  have hinventory := S.universal_missing_body_square_integral r hW hd hgap hN
  change (∫ q : Ω × Ω, (J q.1 q.2) ^ 2 ∂μ.prod μ) =
    1 - 2 * d - (S.originalAtomMass r) ^ 2 at hinventory
  rw [hinventory] at htrace
  exact htrace
theorem corner_bad_region_pos_of_bounds
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 7 / 20 ≤ S.originalAtomMass r)
    (hgamma : 63 / 1000 < 2 * (c - m * d) + m)
    (hh : 1 - 2 * d < 467 / 2000)
    (hthreshold : 29 / 100 ≤ 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m))
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val}) :
    0 < μ (S.universalUpperE2BadRegion r p d c) := by
  by_contra hn
  have hz := le_antisymm (le_of_not_gt hn) zero_le
  have hcap := S.corner_body_cap_of_bad_null r p hpair hW hd hgap hN hthreshold hz
  have htrace := S.corner_trace_of_constant_cap r hW hd hgap hN
    (by norm_num : (0 : ℝ) < 21 / 50) hpositive hcap
  let A := S.originalAtomMass r
  let gamma := 2 * (c - m * d) + m
  have hsum : 1 / 2 < A + gamma / (21 / 50) := by
    dsimp only [A, gamma]
    norm_num
    linarith only [hA, hgamma]
  have hsum2 : (1 / 2 : ℝ) ^ 2 < (A + gamma / (21 / 50)) ^ 2 := by
    have hp := mul_pos (show 0 < A + gamma / (21 / 50) - 1 / 2 by linarith only [hsum])
      (show 0 < A + gamma / (21 / 50) + 1 / 2 by linarith only [hsum])
    nlinarith only [hp]
  have hA2 : (7 / 20 : ℝ) ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hA 2
  change (A + gamma / (21 / 50)) ^ 2 ≤ 2 * (1 - 2 * d - A ^ 2) at htrace
  nlinarith only [htrace, hsum2, hA2, hh]
theorem UniversalPhysicalPrimal.corner_negative_region_pos_of_bad_pos
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhi : S.originalAtomMass r < 3 / 8)
    (hell : -m ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hfloor : 2 * (138261458236451 / 1116960975000000 : ℝ) -
      (-m) * (23243417 / 10 ^ 8) < 2 * (c - m * d) + m)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hbad : 0 < μ (S.universalUpperE2BadRegion r p d c)) :
    0 < μ (S.universalNegativeRegion r p) := by
  by_contra hn
  have hnull : μ (S.universalNegativeRegion r p) = 0 :=
    le_antisymm (le_of_not_gt hn) zero_le
  have hnot := measure_eq_zero_iff_ae_notMem.mp hnull
  let U := S.universalPartnerCommonRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let delta := 1 + m
  let gamma := 2 * (c - m * d) + m
  let A := S.originalAtomMass r
  have hdelta : 0 < delta := by dsimp only [delta]; linarith only [hell.2]
  have hbeta : ∀ᵐ x ∂μ, x ∈ U → 0 ≤ S.rootChargeRow r x := by
    filter_upwards [hnot] with x hx hU
    exact le_of_not_gt (fun h => hx ⟨hU, h⟩)
  have hell' : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith only [hell.1, hell.2]
  have hAhalf : S.originalAtomMass r ≤ 1 / 2 := by linarith only [hAhi]
  have hrow := (ae_restrict_iff' (S.measurableSet_universalUpperE2BadRegion r p d c)).mp
    (P.ae_empty_sat_corner_bad_row S r p hpair hW hd hgap hN hA hAhalf hell' hmargin)
  have hsubset := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN
    hA hAhalf hell' hmargin
  have hGint : Integrable (fun q : Ω × Ω => adjacencyKernel W q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  obtain ⟨x, hx, hr, hb, hs, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbad.ne'
    (ae_restrict_of_ae (hrow.and (hbeta.and (hsubset.and hGint.prod_right_ae))))
  have hxU : x ∈ U := hs hx
  have hmissing : 0 ≤ 1 - ∫ z, adjacencyKernel W x z ∂μ := by
    have h := integral_mono_ae hg (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun z => (adjacency_moment_mem W (x, z)).2))
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_nonneg] using h
  have hthreshold : A * (S.rootChargeRow r x + delta) < 3 * gamma := by
    have h := hx.2
    have hA0 : 0 < A := by dsimp only [A]; linarith only [hA]
    have hdiv : S.rootChargeRow r x + delta < 3 * gamma / A := by
      change S.rootChargeRow r x < 3 * gamma / A - delta at h
      linarith only [h]
    have hscaled := (lt_div_iff₀ hA0).mp hdiv
    nlinarith only [hscaled]
  let D := (1 - m - 4 * (c - m * d)) / delta
  have hD : delta * D = delta - 2 * gamma := by
    dsimp only [D]
    rw [mul_div_cancel₀ _ hdelta.ne']
    dsimp only [delta, gamma]
    ring
  have hraw : gamma + (-m) * (1 - ∫ z, adjacencyKernel W x z ∂μ) ≤
      S.rootChargeRow r x * (2 * A + μ.real U - 1) + delta * (D - μ.real U) := by
    have h := hr hx
    change _ ≤ S.rootChargeRow r x * (2 * A + μ.real U - 1) +
      1 - m - 4 * (c - m * d) - delta * μ.real U at h
    dsimp only [gamma]
    nlinarith only [h, hD]
  have hmass := S.universalPartner_regions_mass r p hpair.1
  have hcap : delta * μ.real U ≤ delta - 3 * gamma :=
    EmptySatCorner.nonnegative_bad_row_mass_cap hdelta
      (show 0 ≤ -m by linarith only [hell.1]) (hb hxU) hmissing
      (show μ.real U ≤ 1 - A by
        change A + S.originalAtomMass p + μ.real (S.universalPartnerHoleRegion r p) +
          μ.real U = 1 at hmass
        have hbp : 0 ≤ S.originalAtomMass p := measureReal_nonneg
        linarith only [hmass, hbp,
          measureReal_nonneg (μ := μ) (s := S.universalPartnerHoleRegion r p)])
      hthreshold hmargin hD hraw
  have hU := S.measurableSet_universalPartnerCommonRegion r p
  have hpint : Integrable (p.val : Ω → ℝ) μ := (Lp.memLp p.val).integrable (by norm_num)
  have hUbound : ∀ᵐ x ∂μ.restrict U, p.val x ≤ -m := by
    filter_upwards [ae_restrict_of_ae hbeta,
      ae_restrict_of_ae (S.corner_root_charge_shifted p hW hd hgap),
      S.ae_partner_row_pos_on_universalCommon r p,
      ae_restrict_of_ae (S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN),
      ae_restrict_mem hU] with y hb hy hp hscore hyU
    have hyr : S.ρ y ≠ r.val := fun h => hyU (Or.inl (Or.inl h))
    have hyN : y ∈ S.rootNeighborhood p := by
      change S.ρ y ≠ p.val ∧ 0 < p.val y
      exact ⟨fun h => hyU (Or.inl (Or.inr h)), hp⟩
    have hs := hscore hyr hyN
    rw [ite_eq_left hp] at hy
    linarith only [hy, hs, hb hyU]
  have hUint : (∫ x in U, p.val x ∂μ) ≤ (-m) * μ.real U := by
    have h := integral_mono_ae hpint.integrableOn (integrable_const (-m)) hUbound
    rw [setIntegral_const, smul_eq_mul] at h
    simpa only [mul_comm] using h
  have hIr : (∫ x in {x | S.ρ x = r.val}, p.val x ∂μ) = (1 - m) * A := by
    rw [integral_congr_ae hpair.symm.row_on_other, setIntegral_const, smul_eq_mul]
    dsimp only [A, originalAtomMass]
    ring
  have hIp : (∫ x in {x | S.ρ x = p.val}, p.val x ∂μ) = 0 := by
    rw [integral_congr_ae (S.root_row_zero_on_fiber p)]
    simp
  have hH : (∫ x in S.universalPartnerHoleRegion r p, p.val x ∂μ) = 0 :=
    integral_eq_zero_of_ae (S.ae_partner_row_zero_on_universalHole r p hW)
  have hpart := S.corner_four_region_integral r p hpair.1 (p.val : Ω → ℝ) hpint
  rw [S.row_integral_of_stationary p hW, hIr, hIp, hH] at hpart
  change 2 * (c - m * d) = (1 - m) * A + 0 + 0 + ∫ x in U, p.val x ∂μ at hpart
  have hpartbound : 2 * (c - m * d) ≤ (1 - m) * A + (-m) * μ.real U := by
    linarith only [hpart, hUint]
  have hpartscaled := mul_le_mul_of_nonneg_left hpartbound hdelta.le
  have hcapscaled := mul_le_mul_of_nonneg_left hcap
    (show 0 ≤ -m by linarith only [hell.1])
  have hratio := EmptySatCorner.corner_negative_ratio hell hfloor
  have hAprod := mul_pos (sub_pos.mpr hAhi)
    (mul_pos hdelta (show 0 < 1 - m by linarith only [hell.1]))
  dsimp only [delta, gamma, A] at *
  nlinarith only [hpart, hpartscaled, hcapscaled, hratio, hAprod]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ReverseRecovery.empty_sat_corner_bad_region
    {S : SelectedHighLowStructure W m} (R : S.ReverseRecovery) (r p : S.I)
    (hr : R.plateau = {r}) (hpair : S.IsSaturatedAtomPair r p)
    (P : S.UniversalPhysicalPrimal r c) {d : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) (hstrip : 21 / 100 < 1 + m) :
    let A := S.originalAtomMass r
    let gamma := 2 * (c - m * d) + m
    7 / 20 < A ∧ A < 3 / 8 ∧ 2 * A * (1 + m) < 3 * gamma ∧
      0 < μ (S.universalNegativeRegion r p) ∧
      μ.real (S.universalPartnerCommonRegion r p) < 1 + 2 * m * A - 3 * gamma := by
  let A := S.originalAtomMass r
  let gamma := 2 * (c - m * d) + m
  have hN := R.empty_source_head_neutral r hr hW hd hgap hnull
  have hnonnegative := bodyPositiveEnergy_nonnegative W {x | S.ρ x = r.val}
  have hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val} := by
    apply lt_of_le_of_ne hnonnegative
    intro hz
    exact S.no_corner_zero_body r hW hd hgap he heq hglobal hz.symm
  have hphysical := hpositive
  rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap {x | S.ρ x = r.val}
    (S.hfibers r.val r.property).1] at hphysical
  have htrace := S.universal_positive_body_trace r hW hd hgap hN hphysical
  obtain ⟨hell, hc, hh, hfloor⟩ := hW.corner_contact_parameters hd hgap he heq hglobal
  have hcA := R.empty_source_objective_le_sq r hr hW hd hgap hnull
  change c ≤ A ^ 2 at hcA
  change 3 * A ^ 2 + 2 * A * gamma + gamma ^ 2 ≤ 2 * (1 - 2 * d) at htrace
  obtain ⟨hAlo, hAhi, hmargin, hstripbounds⟩ := EmptySatCorner.saturated_initial_guards
    hell hc hh (show 0 ≤ A from measureReal_nonneg) hcA hfloor htrace
  have hstrip' : 21 / 100 < 1 - (-m) := by linarith only [hstrip]
  obtain ⟨hgamma, hthreshold⟩ := hstripbounds hstrip'
  have hmargin' : 2 * A * (1 + m) < 3 * gamma := by
    simpa only [sub_neg_eq_add] using hmargin
  have hBad := S.corner_bad_region_pos_of_bounds r p hpair hW hd hgap hN hAlo.le
    hgamma (by linarith only [hh])
    (by simpa only [sub_neg_eq_add] using hthreshold.le) hpositive
  have hA : 1 / 3 < S.originalAtomMass r := by linarith only [hAlo]
  have hnegative := P.corner_negative_region_pos_of_bad_pos S r p hpair hW hd hgap hN
    hA hAhi hell hfloor hmargin' hBad
  have hell' : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith only [hell.1, hell.2]
  have hcommon := P.negative_common_mass_lt S r p hpair hW hd hgap hN hA
    (by linarith only [hAhi]) hell' hmargin' hnegative
  exact ⟨hAlo, hAhi, hmargin', hnegative, hcommon⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- UpperE2PrivateScalar
section
noncomputable section
open Set
namespace Erdos1017.UpperE2PrivateScalar
theorem triangle_margin {q A b k γ : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hA : 1 / 3 < A) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hγ : LowerE2Scalar.gapFloor q < γ)
    (hbody : (A + b) ^ 2 ≤ LowerE2Scalar.missingMass q)
    (htrace : b ≤ γ →
      2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤
        2 * LowerE2Scalar.missingMass q) :
    2 * (1 - LowerE2Scalar.multiplier q) * A < 3 * γ := by
  have hell := UpperE2Parameter.multiplier_mem hq
  have hh0 := UpperE2Parameter.missingMass_mem hq
  have hh : LowerE2Scalar.missingMass q < 59 / 250 :=
    lt_of_le_of_lt hh0.2 (by norm_num)
  have hg := UpperE2Parameter.gapFloor_ge hq
  have hγlower : 7 / 122 < γ := hg.trans_lt hγ
  have hα : A + b < 243 / 500 := by
    have hαpos : 0 < A + b := by linarith
    nlinarith [hbody, hh]
  have hAupper : A < 43 / 100 := by
    by_cases hbg : b ≤ γ
    · have ht := htrace hbg
      have hαsq : A ^ 2 ≤ (A + b) ^ 2 := by nlinarith
      have hβsq : A ^ 2 ≤ (A + γ - b) ^ 2 := by nlinarith
      have hbk : 0 ≤ b * k := mul_nonneg hb hk
      have hA2 : A < 2 / 5 := by nlinarith [ht, hαsq, hβsq, hh]
      linarith
    · have hbγ : γ < b := lt_of_not_ge hbg
      linarith [hα, hγlower]
  have hδ : 0 < 1 - LowerE2Scalar.multiplier q ∧
      1 - LowerE2Scalar.multiplier q < 1 / 5 := by
    constructor <;> linarith [hell.1, hell.2]
  have hmul := mul_lt_mul_of_pos_right hδ.2 (show 0 < A by linarith [hA])
  have hmul2 : (1 / 5 : ℝ) * A < (1 / 5) * (43 / 100) := by
    gcongr
  nlinarith [hmul, hmul2, hγlower]
private theorem r7_poly_pos {q : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000)) :
    0 < 435 - 1920 * q - 1629 * q ^ 2 + 7764 * q ^ 3 - 2706 * q ^ 4 := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hq2 : q ^ 2 ≤ (213 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hq0 hq.2 2
  have hq3 : (1 / 5 : ℝ) ^ 3 ≤ q ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hq.1 3
  have hq4 : q ^ 4 ≤ (213 / 1000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0 hq.2 4
  norm_num at hq2 hq3 hq4
  linarith [hq.2]
private theorem r7_identity {q : ℝ} (hq : 0 ≤ q) :
    let a0 := 2 / 3 + LowerE2Scalar.gapFloor q
    a0 ^ 2 - 2 * LowerE2Scalar.missingMass q +
      14 * Benchmark.twoHeadValue ((q + 2) / 3) -
      (7 + 2 * a0) ^ 2 / 40 =
      (435 - 1920 * q - 1629 * q ^ 2 + 7764 * q ^ 3 - 2706 * q ^ 4) /
        (360 * LowerE2Scalar.denominator q ^ 2) := by
  dsimp
  have hR := ne_of_gt (LowerE2Scalar.denominator_pos hq)
  have h2 : q + 2 ≠ 0 := by linarith
  have hB := LowerE2Scalar.gapFloor_eq_twoHeadValue hq
  rw [show Benchmark.twoHeadValue ((q + 2) / 3) =
    (LowerE2Scalar.gapFloor q +
      LowerE2Scalar.multiplier q * LowerE2Scalar.missingMass q) / 2 by linarith]
  unfold LowerE2Scalar.gapFloor LowerE2Scalar.multiplier
    LowerE2Scalar.missingMass
  field_simp
  simp only [LowerE2Scalar.denominator]
  ring
theorem unsaturated_small_b_false {q A b k γ c : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hA : 1 / 3 < A) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hγeq : γ = 2 * c - LowerE2Scalar.multiplier q * LowerE2Scalar.missingMass q)
    (hc : Benchmark.twoHeadValue ((q + 2) / 3) < c)
    (hbody : (A + b) ^ 2 ≤ LowerE2Scalar.missingMass q)
    (hbg : b ≤ γ)
    (htrace : 2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤
      2 * LowerE2Scalar.missingMass q)
    (hdemand : 2 * c ≤ (A + b) * (1 - A - b) - b * k) : False := by
  have hγ : LowerE2Scalar.gapFloor q < γ := by
    have hq0 : 0 ≤ q := by linarith [hq.1]
    linarith [LowerE2Scalar.gapFloor_eq_twoHeadValue hq0]
  let α := A + b
  let a0 := 2 / 3 + LowerE2Scalar.gapFloor q
  let h := LowerE2Scalar.missingMass q
  let B := Benchmark.twoHeadValue ((q + 2) / 3)
  have hαpos : 0 < α := by dsimp [α]; linarith
  have hαlt : α < 243 / 500 := by
    have hh := UpperE2Parameter.missingMass_mem hq
    have hh' : h < 59 / 250 := lt_of_le_of_lt hh.2 (by norm_num)
    dsimp [α, h] at *
    nlinarith [hbody]
  have hβpos : 0 < A + γ - b := by
    have hg := UpperE2Parameter.gapFloor_ge hq
    have hγlower : 7 / 122 < γ := hg.trans_lt hγ
    dsimp [α] at hαlt
    linarith
  have ha0pos : 0 < a0 - α := by
    have hG := UpperE2Parameter.gapFloor_ge hq
    dsimp [a0]
    linarith
  have hβgt : a0 - α < A + γ - b := by
    dsimp [a0, α]
    linarith [hA, hγ]
  have hsq : (a0 - α) ^ 2 < (A + γ - b) ^ 2 := by nlinarith
  have hbk : 0 ≤ b * k := mul_nonneg hb hk
  have hT : 2 * α ^ 2 + (a0 - α) ^ 2 - 2 * h < 0 := by
    dsimp [α, h] at *
    nlinarith [htrace, hsq, hbk]
  have hL : 0 < α * (1 - α) - 2 * B := by
    dsimp [α, B] at *
    nlinarith [hdemand, hc, hbk]
  have hr7 := r7_identity (show 0 ≤ q by linarith [hq.1])
  have hr7pos : 0 < a0 ^ 2 - 2 * h + 14 * B - (7 + 2 * a0) ^ 2 / 40 := by
    dsimp [a0, h, B]
    rw [hr7]
    exact div_pos (r7_poly_pos hq) (mul_pos (by norm_num)
      (pow_pos (LowerE2Scalar.denominator_pos (by linarith [hq.1])) 2))
  have hcomplete :
      2 * α ^ 2 + (a0 - α) ^ 2 - 2 * h - 7 * (α * (1 - α) - 2 * B) =
      10 * (α - (7 + 2 * a0) / 20) ^ 2 +
        (a0 ^ 2 - 2 * h + 14 * B - (7 + 2 * a0) ^ 2 / 40) := by ring
  nlinarith [sq_nonneg (α - (7 + 2 * a0) / 20)]
set_option maxHeartbeats 2000000 in
theorem unsaturated_large_b_false {q A b k γ c : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hA : 1 / 3 < A) (hb : γ < b) (hk : 0 < k)
    (hγeq : γ = 2 * c - LowerE2Scalar.multiplier q * LowerE2Scalar.missingMass q)
    (hc : Benchmark.twoHeadValue ((q + 2) / 3) < c)
    (hbody : (A + b) ^ 2 ≤ LowerE2Scalar.missingMass q)
    (hdemand : 2 * c ≤ (A + b) * (1 - A - b) - b * k)
    (hcov : (A + b + k - LowerE2Scalar.missingMass q) ^ 2 <
      2 * (γ + LowerE2Scalar.multiplier q) * k * (A + k)) : False := by
  let α := A + b
  let h := LowerE2Scalar.missingMass q
  let ell := LowerE2Scalar.multiplier q
  let ν := γ + ell
  have hell := UpperE2Parameter.multiplier_mem hq
  have hh := UpperE2Parameter.missingMass_mem hq
  have hG := UpperE2Parameter.gapFloor_ge hq
  have hB := UpperE2Parameter.twoHeadValue_gt hq
  have hγ : LowerE2Scalar.gapFloor q < γ := by
    have hq0 : 0 ≤ q := by linarith [hq.1]
    linarith [LowerE2Scalar.gapFloor_eq_twoHeadValue hq0]
  have hγ57 : 57 / 1000 < γ := by linarith [hG]
  have hαpos : 0 < α := by dsimp [α]; linarith [hA, hb, hγ57]
  have hαlt : α < 243 / 500 := by
    have hh' : h < 59 / 250 := lt_of_le_of_lt hh.2 (by norm_num)
    dsimp [α, h] at *
    nlinarith [hbody]
  have hαhalf : α < 1 / 2 := by linarith
  have hα109 : 109 / 250 < α := by
    have hprod : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    have hc123 : 123 / 1000 < c := lt_trans hB hc
    dsimp [α] at *
    nlinarith [hdemand]
  have hbk : b * k < 1 / 250 := by
    have hprod : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    have hc123 : 123 / 1000 < c := lt_trans hB hc
    dsimp [α] at *
    nlinarith [hdemand]
  have hk4 : k < 4 / 57 := by
    have hblt : 57 / 1000 < b := lt_trans hγ57 hb
    nlinarith [hbk]
  have hν : ν < 22 / 25 := by
    have hprod : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    have hhbelow : 23 / 100 < h := hh.1
    have hhh : 0 < 1 - h := by linarith [hh.2]
    have hellbound : ell * (1 - h) ≤ (9 / 11) * (1 - h) :=
      mul_le_mul_of_nonneg_right hell.2 (le_of_lt hhh)
    dsimp [ν, ell, h, α] at *
    nlinarith [hdemand, hellbound]
  have hD : 1 / 5 + k < α + k - h := by
    have hhupper : h < 59 / 250 := lt_of_le_of_lt hh.2 (by norm_num)
    dsimp [α, h] at *
    linarith
  have hAk : 0 < A + k ∧ A + k < 1 / 2 + k := by
    dsimp [α] at hαhalf
    constructor <;> linarith [hb, hγ57]
  have hcovupper :
      2 * ν * k * (A + k) < (44 / 25) * k * (1 / 2 + k) := by
    have h1 : 2 * ν * k * (A + k) < (44 / 25) * k * (A + k) := by
      have hkp : 0 < k * (A + k) := mul_pos hk hAk.1
      nlinarith [mul_lt_mul_of_pos_right hν hkp]
    have h2 : (44 / 25) * k * (A + k) < (44 / 25) * k * (1 / 2 + k) := by
      have hkp : 0 < (44 / 25 : ℝ) * k := mul_pos (by norm_num) hk
      nlinarith [mul_lt_mul_of_pos_left hAk.2 hkp]
    linarith
  have hpoly : (44 / 25) * k * (1 / 2 + k) < (1 / 5 + k) ^ 2 := by
    have hk0 : 0 ≤ k := le_of_lt hk
    nlinarith [hk4, mul_nonneg hk0 (show 0 ≤ 4 / 57 - k by linarith [hk4])]
  dsimp [α, h, ell, ν] at *
  nlinarith [sq_nonneg (A + b + k - LowerE2Scalar.missingMass q)]
set_option maxHeartbeats 2000000 in
theorem saturated_false {q A b k γ c : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hA : 1 / 3 < A) (hb : 0 < b) (hk : 0 < k)
    (hAk : k < A)
    (hγeq : γ = 2 * c - LowerE2Scalar.multiplier q * LowerE2Scalar.missingMass q)
    (hc : Benchmark.twoHeadValue ((q + 2) / 3) < c)
    (hDelta : 0 < 1 - LowerE2Scalar.multiplier q - 2 * γ)
    (hV : 0 < 1 - 2 * LowerE2Scalar.missingMass q - A + k)
    (hbill : k + 2 * (2 * c - LowerE2Scalar.missingMass q) +
        ((A - k) * k / (1 - 2 * LowerE2Scalar.missingMass q - A + k)) *
          (1 - LowerE2Scalar.multiplier q - 2 * γ) <
      (1 - LowerE2Scalar.multiplier q) *
        (1 - 2 * LowerE2Scalar.missingMass q - A))
    (hcov : (A + b + k - LowerE2Scalar.missingMass q) ^ 2 <
      2 * (γ + LowerE2Scalar.multiplier q) * k * (A + k)) : False := by
  let h := LowerE2Scalar.missingMass q
  let ell := LowerE2Scalar.multiplier q
  let g := LowerE2Scalar.gapFloor q
  let B := Benchmark.twoHeadValue ((q + 2) / 3)
  let δ := 1 - ell
  let ν := γ + ell
  let s := A + k
  let a := 1 / 3 + k
  have hell := UpperE2Parameter.multiplier_mem hq
  have hh := UpperE2Parameter.missingMass_mem hq
  have hg := UpperE2Parameter.gapFloor_ge hq
  have hBidentity : 2 * B = g + ell * h := by
    dsimp [B, g, ell, h]
    have hq0 : 0 ≤ q := by linarith [hq.1]
    linarith [LowerE2Scalar.gapFloor_eq_twoHeadValue hq0]
  have hcorr : 0 < ((A - k) * k /
      (1 - 2 * h - A + k)) * (1 - ell - 2 * γ) := by
    apply mul_pos
    · exact div_pos (mul_pos (by linarith [hAk]) hk) hV
    · exact hDelta
  have hk17 : k < 17 / 915 := by
    have hδ : δ < 1 / 5 := by dsimp [δ, ell]; linarith [hell.1]
    have hg7 : 7 / 122 ≤ g := hg
    dsimp [δ, ell, g, h] at *
    nlinarith [hbill, hcorr, hBidentity, hc, hA]
  have hk50 : k < 1 / 50 := by linarith [hk17]
  have hhupper : h < 59 / 250 := lt_of_le_of_lt hh.2 (by norm_num)
  have hν : 2 * ν < 20 / 11 := by
    dsimp [ν, ell] at *
    linarith [hDelta, hell.2]
  have hs : a < s := by dsimp [a, s]; linarith [hA]
  have ha : 0 < a := by dsimp [a]; linarith [hk]
  have hhsa : h < a := by dsimp [a]; linarith [hhupper, hk]
  have hsa : 0 < s := lt_trans ha hs
  have hsminus : 0 < s - h := by linarith
  have hD : s - h < A + b + k - h := by dsimp [s]; linarith [hb]
  have hDsq : (s - h) ^ 2 < (A + b + k - h) ^ 2 := by nlinarith
  have hcov' : (s - h) ^ 2 < (20 / 11) * k * s := by
    have hνk : 2 * ν * k * s < (20 / 11) * k * s := by
      have hks : 0 < k * s := mul_pos hk hsa
      nlinarith [mul_lt_mul_of_pos_right hν hks]
    dsimp [s, ν, ell, h] at *
    nlinarith [hcov, hDsq]
  have hmonotone : (a - h) ^ 2 * s < (s - h) ^ 2 * a := by
    have hsa2 : h ^ 2 < s * a := by nlinarith [mul_pos (sub_pos.mpr hhsa) (sub_pos.mpr (lt_trans hhsa hs))]
    calc
      (a - h) ^ 2 * s = (s - h) ^ 2 * a - (s - a) * (s * a - h ^ 2) := by ring
      _ < (s - h) ^ 2 * a := by nlinarith [hs, hsa2]
  have hratio : (a - h) ^ 2 < (20 / 11) * k * a := by
    have hcovmul := mul_lt_mul_of_pos_right hcov' ha
    have hratio2 : (a - h) ^ 2 * s < (20 / 11) * k * s * a := by
      nlinarith [hmonotone, hcovmul]
    nlinarith [hratio2, hsa]
  have hamin : 73 / 750 + k < a - h := by dsimp [a]; linarith [hhupper]
  have haminpos : 0 < 73 / 750 + k := by linarith [hk]
  have hamin_sq : (73 / 750 + k) ^ 2 < (a - h) ^ 2 := by nlinarith
  have hpoly : (20 / 11) * k * (1 / 3 + k) < (73 / 750 + k) ^ 2 := by
    have hk0 : 0 ≤ k := le_of_lt hk
    nlinarith [hk50, mul_nonneg hk0 (show 0 ≤ 1 / 50 - k by linarith [hk50])]
  dsimp [a] at hratio
  nlinarith [hpoly, hamin_sq, hratio]
end Erdos1017.UpperE2PrivateScalar
end
end
-- SelectedUpperE2PrivateMargin
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem upper_e2_private_triangle_margin
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = i.val}) :
    2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
        3 * (2 * (c - m * d) + m) ∧
      1 - 2 * d < μ.real {x | S.ρ x = i.val} := by
  have hh := UpperE2Parameter.missingMass_mem hq
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    constructor <;> linarith [hh.1, hh.2]
  have hs := hW.strict_gap_structure hd hgap
  have hderivW : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) (density W) := by
    rw [hW.density_eq]
    exact hderiv
  have hm : m = -LowerE2Scalar.multiplier q :=
    full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal hderivW
      m _ hW.stationary hs.nonconstant_degree
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  let A := μ.real I
  let b := μ.real P
  let k := μ.real K
  let γ := 2 * (c - m * d) + m
  let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) (I ∪ P)
  have hγ : LowerE2Scalar.gapFloor q < γ := by
    have hid := LowerE2Scalar.gapFloor_eq_twoHeadValue (show 0 ≤ q by linarith [hq.1])
    have hc := hgap
    rw [hvalue] at hc
    dsimp only [γ]
    rw [hm, hdq]
    nlinarith [hid, hc]
  have hmissing : 1 - 2 * d = LowerE2Scalar.missingMass q := by linarith [hdq]
  have hinventory : 1 - 2 * d = (A + b) ^ 2 +
      (∫ z : Ω × Ω, (J z.1 z.2) ^ 2 ∂μ.prod μ) + 2 * b * k :=
    S.private_body_missing_inventory i p hip hW hd hgap hprivate
  have hbody : (A + b) ^ 2 ≤ LowerE2Scalar.missingMass q := by
    have he : 0 ≤ ∫ z : Ω × Ω, (J z.1 z.2) ^ 2 ∂μ.prod μ :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hbk : 0 ≤ b * k := mul_nonneg measureReal_nonneg measureReal_nonneg
    nlinarith only [hinventory, he, hbk, hmissing]
  have htrace (hb : b ≤ γ) :
      2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤
        2 * LowerE2Scalar.missingMass q := by
    have ht := S.private_body_strong_trace i p hip hW hd hgap hprivate hb
    change 2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤ 2 * (1 - 2 * d) at ht
    rw [hmissing] at ht
    exact ht
  have hmargin := UpperE2PrivateScalar.triangle_margin hq hA
    (show 0 ≤ b from measureReal_nonneg) (show 0 ≤ k from measureReal_nonneg)
    hγ hbody htrace
  constructor
  · dsimp only [A, I, γ] at hmargin
    have hδ : 1 + m = 1 - LowerE2Scalar.multiplier q := by linarith only [hm]
    rw [hδ]
    exact hmargin
  · rw [hmissing]
    linarith [hh.2, hA]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedPrivateRootless
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem measurableSet_no_root {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (I : Set Ω) (hI : MeasurableSet I) :
    MeasurableSet {v : Fin n → Ω | ∀ i, v i ∉ I} := by
  have h := MeasurableSet.iInter (fun i : Fin n => (hI.preimage (measurable_pi_apply i)).compl)
  convert h using 1
  ext v
  simp
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r p : S.I} {c : ℝ}
namespace PrivatePhysicalPrimal
private theorem ae_rootChargeRow_lt_one_of_unsaturated
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hunsat : ∀ u : S.I, r ≠ u → ¬S.IsSaturatedAtomPair r u) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y < 1 := by
  let : Countable S.I := S.hI.to_subtype
  let Ir := {x | S.ρ x = r.val}
  have hIr := S.hfibers r.val r.property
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
        (S.ae_rootChargeRow_lt_one_of_not_saturated r u hru hW hd hgap (hunsat u hru))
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
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_pairs
    {S : SelectedHighLowStructure W m} {r u : S.I} {c : ℝ}
    (P : S.PrivatePhysicalPrimal r u c)
    (F : Ω × Ω → Prop) (hF : ∀ᵐ p ∂μ.prod μ, F p) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i j, i ≠ j → F (v i, v j) := by
  apply PhysicalPrimal.ae_all_pairs_of_balance P.laws _ P.feasible.2.2.2 F _ n
  exact Measure.absolutelyContinuous_restrict.ae_le hF
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_vertices
    {S : SelectedHighLowStructure W m} {r u : S.I} {c : ℝ}
    (P : S.PrivatePhysicalPrimal r u c)
    (F : Ω → Prop) (hF : ∀ᵐ x ∂μ, F x) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i, F (v i) := by
  simp only [ae_all_iff]
  intro i
  have hc := PhysicalPrimal.coordinate_marginal_absolutelyContinuous_of_balance
    P.laws _ P.feasible.1 P.feasible.2.1 P.feasible.2.2.2 n i
  have hd := (PhysicalPrimal.graphDemand_fst_le μ
    {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}).absolutelyContinuous
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hc.trans hd).ae_le hF)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] in
private theorem orderRootLeaves_eq_zero_of_no_incidence
    {n : ℕ} (ρ : Measure (Fin n → Ω)) (I B : Set Ω) (hB : MeasurableSet B)
    (hno : ∀ᵐ v ∂ρ, ∀ i j, i ≠ j → v i ∈ I → v j ∈ B → False) :
    PhysicalPrimal.orderRootLeaves n ρ I B = 0 := by
  rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro ij _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hno] with v hv hm
  exact hv ij.val.1 ij.val.2 ij.property hm.2 hm.1
theorem orderRootLeaves_two_second_eq_zero
    {d : ℝ} (P : S.PrivatePhysicalPrimal r p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hunsat : ∀ u : S.I, p ≠ u → ¬S.IsSaturatedAtomPair p u) :
    PhysicalPrimal.orderRootLeaves 2 (P.laws 2) {x | S.ρ x = p.val} = 0 := by
  have hslack := ae_vertices P _
    (ae_rootChargeRow_lt_one_of_unsaturated S p hW hd hgap hell hunsat) 2
  have hrow := ae_pairs P _ (S.ae_root_charge p hW hd hgap) 2
  apply Measure.ext
  intro B hB
  apply orderRootLeaves_eq_zero_of_no_incidence (P.laws 2) _ B hB
  filter_upwards [hslack, hrow, P.tight_physical 2]
    with v hs hr ht i j hij hi _
  have hcharge : PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v =
      PhysicalRepresentative.charge W m (v 0) (v 1) := by
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
      Fin.sum_univ_succ, PhysicalRepresentative.charge_symm W m (v 1) (v 0)]
  have hpair : ∀ a b : Fin 2, a ≠ b →
      PhysicalRepresentative.charge W m (v a) (v b) = 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · exact hcharge.symm.trans ht
    · exact (PhysicalRepresentative.charge_symm W m (v 1) (v 0)).trans
        (hcharge.symm.trans ht)
    · exact False.elim (hab rfl)
  have hlt := hs j
  have he := hr i j hij hi
  linarith [hpair i j hij]
private theorem ae_private_second_root_off_first_local
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ y ∂μ.restrict {x | S.ρ x = i.val}, y ∉ S.rootNeighborhood p := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ P → q.2 ∈ I →
      q.2 ∉ S.rootNeighborhood p := by
    filter_upwards [hswap.ae hprivate, adjacencyKernel_symm W,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_root_adjacency p hW hd hgap] with q hpriv hsym hphys hroot hp hi hn
    have hzero := hpriv hi
    change adjacencyKernel W q.2 q.1 =
      (if S.ρ q.1 = i.val ∨ S.ρ q.1 = p.val then 0 else 1) at hzero
    have hp' : S.ρ q.1 = p.val := hp
    simp only [hp', or_true, ite_true] at hzero
    have hz : adjacencyKernel W q.1 q.2 = 0 := hsym.trans hzero
    have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases he : PhysicalRepresentative.adjacency W m q.1 q.2
      · rfl
      · have hphys' := hphys
        simp only [he, ↓reduceIte] at hphys'
        change adjacencyKernel W q.1 q.2 = 1 at hphys'
        exact False.elim (by linarith only [hz, hphys'])
    have htrue := (hroot hp).mpr hn
    rw [hfalse] at htrue
    cases htrue
  obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)).and
      (ae_restrict_mem (S.hfibers p.val p.property).1))
  filter_upwards [ae_restrict_of_ae hgood.1,
    ae_restrict_mem (S.hfibers i.val i.property).1] with y hy hi
  exact hy hgood.2 hi
private theorem private_neighbor_mass
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    μ.real (S.rootNeighborhood p) =
      1 - μ.real {x | S.ρ x = i.val} - μ.real {x | S.ρ x = p.val} -
        μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let N := S.rootNeighborhood p
  let K := Eᶜ \ N
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood p
  have hK : MeasurableSet K := hE.compl.diff hN
  have hdis : Disjoint I P := disjoint_left.mpr (fun _ hi hp =>
    hip (Subtype.ext (hi.symm.trans hp)))
  have hNpI := ae_private_second_root_off_first_local S i p hW hd hgap hprivate
  have hNpE : ∀ᵐ x ∂μ, x ∈ N → x ∉ E := by
    filter_upwards [(ae_restrict_iff' hI).mp hNpI] with x hx hn he
    rcases he with hi | hp
    · exact hx hi hn
    · exact Set.disjoint_left.mp (S.rootNeighborhood_disjoint p) hp hn
  have hclip : N =ᵐ[μ] Eᶜ ∩ N := by
    filter_upwards [hNpE] with x hx
    exact ⟨(fun hn => ⟨hx hn, hn⟩), And.right⟩
  have hunion : Eᶜ = (Eᶜ ∩ N) ∪ K := by
    ext x
    simp only [K, mem_compl_iff, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdis' : Disjoint (Eᶜ ∩ N) K := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hEreal : μ.real Eᶜ = 1 - μ.real I - μ.real P := by
    rw [measureReal_compl hE, probReal_univ, measureReal_union hdis hP]
    ring
  have hNreal : μ.real N = 1 - μ.real I - μ.real P - μ.real K := by
    have hpart : μ.real Eᶜ = μ.real (Eᶜ ∩ N) + μ.real K := by
      calc
        μ.real Eᶜ = μ.real ((Eᶜ ∩ N) ∪ K) := congrArg μ.real hunion
        _ = μ.real (Eᶜ ∩ N) + μ.real K :=
          measureReal_union hdis' hK (measure_ne_top μ _) (measure_ne_top μ _)
    rw [← measureReal_congr hclip] at hpart
    linarith [hEreal]
  exact hNreal
theorem noRootLaw_eq_zero (P : S.PrivatePhysicalPrimal r p c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = r.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = r.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = r.val} <
      3 * (2 * (c - m * d) + m))
    (n : ℕ) : PhysicalRootReplacement.noRootLaw (P.laws n)
      ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) = 0 := by
  classical
  by_cases hn : 2 ≤ n
  · have : IsFiniteMeasure (P.laws n) := P.finite n
    let I := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})
    have hI : MeasurableSet I :=
      (S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1
    let ρ := PhysicalRootReplacement.noRootLaw (P.laws n) I
    have : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
    let ν : Measure Ω := PhysicalRootReplacement.rootLaw μ {x | S.ρ x = r.val}
      (S.hfibers r.val r.property).2.1.ne'
    have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hν : ν ≪ μ := PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous μ {x | S.ρ x = r.val}
    have hνI : ∀ᵐ z ∂ν, S.ρ z = r.val := by
      change ∀ᵐ z ∂(μ {x | S.ρ x = r.val})⁻¹ • μ.restrict {x | S.ρ x = r.val},
        S.ρ z = r.val
      exact Measure.ae_smul_measure (ae_restrict_mem (S.hfibers r.val r.property).1) _
    have hρ : ρ ≪ P.laws n := Measure.absolutelyContinuous_restrict
    have hdemand : PhysicalPrimal.graphDemand μ
        {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true} ≪ μ.prod μ :=
      Measure.absolutelyContinuous_restrict
    have hpairs : ∀ i j : Fin n, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ := by
      intro i j hij
      exact (hρ.map ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).trans
        ((PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
          P.feasible.2.2.2 n ⟨(i, j), hij⟩).trans hdemand)
    let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
    let Y := Function.uncurry (PhysicalRepresentative.charge W m)
    have hs := hW.strict_gap_structure hd hgap
    have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
        PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
      intro k _
      filter_upwards [PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
        hW.deterministic k] with v hv hc
      change PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v ≤ 1
      rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
      exact hv hc
    have hfresh := PhysicalCliqueRepresentative.freshLaw_pairs_absolutelyContinuous μ hn
      ρ hpairs ν hν
    have hlicense := PhysicalCliqueRepresentative.ae_charge_le_of_pair_marginals μ
      (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.measurable_charge W m)
      3 (by norm_num) (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
      htest (PhysicalCliqueRepresentative.freshLaw ν ρ) hfresh
    have hlicenseProd := ae_of_ae_map PhysicalCliqueRepresentative.measurable_cons.aemeasurable hlicense
    have hrow : ∀ᵐ z ∂μ.prod μ,
        (S.ρ z.1 = r.val → (G z = true ↔ z.2 ∉ I)) ∧
        (S.ρ z.1 = r.val → Y z = S.rootChargeRow r z.2) := by
      filter_upwards [S.ae_root_adjacency r hW hd hgap,
        Measure.quasiMeasurePreserving_snd.ae
          (S.ae_private_rootNeighborhood_iff r p hW hd hgap hprivate),
        S.ae_root_charge r hW hd hgap] with z ha hn hc
      constructor
      · intro hi
        exact (ha hi).trans (by simpa only [I, Set.mem_union, Set.mem_ofPred_eq,
          not_or] using hn)
      · exact hc
    have hfacts : ∀ᵐ w ∂PhysicalCliqueRepresentative.freshLaw ν ρ,
        ∀ i j : Fin (n + 1), i ≠ j →
          (S.ρ (w i) = r.val → (G (w i, w j) = true ↔ w j ∉ I)) ∧
          (S.ρ (w i) = r.val → Y (w i, w j) = S.rootChargeRow r (w j)) := by
      simp only [ae_all_iff]
      intro i j hij
      exact ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
        ((hfresh i j hij).ae_le hrow)
    have hfactsProd := ae_of_ae_map PhysicalCliqueRepresentative.measurable_cons.aemeasurable hfacts
    have hnone : ∀ᵐ v ∂ρ, ∀ i, v i ∉ I :=
      ae_restrict_mem (measurableSet_no_root I hI)
    have hpositive : ∀ᵐ v ∂ρ, ∀ j : Fin n, 0 < S.rootChargeRow r (v j) := by
      have hstar := (P.ae_positive_private_stars hW hd hgap hpeak hhigh hprivate
        hA hell hmargin).1
      have hstarμ : ∀ᵐ x ∂μ, x ∈ Iᶜ → 0 < S.rootChargeRow r x :=
        (ae_restrict_iff' hI.compl).mp hstar
      have hvertices : ∀ᵐ v ∂P.laws n, ∀ j : Fin n,
          v j ∈ Iᶜ → 0 < S.rootChargeRow r (v j) := by
        simp only [ae_all_iff]
        intro j
        have hc := PhysicalPrimal.coordinate_marginal_absolutelyContinuous_of_balance
          P.laws _ P.feasible.1 P.feasible.2.1 P.feasible.2.2.2 n j
        have hd := (PhysicalPrimal.graphDemand_fst_le μ
          {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true}).absolutelyContinuous
        exact ae_of_ae_map (measurable_pi_apply j).aemeasurable ((hc.trans hd).ae_le hstarμ)
      filter_upwards [hρ.ae_le hvertices, hnone] with v hv hn j
      exact hv j (hn j)
    have hfalse : ∀ᵐ p ∂ν.prod ρ, False := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hνI,
        Measure.quasiMeasurePreserving_snd.ae hnone,
        Measure.quasiMeasurePreserving_snd.ae hpositive,
        Measure.quasiMeasurePreserving_snd.ae (hρ.ae_le (P.feasible.2.2.1 n)),
        Measure.quasiMeasurePreserving_snd.ae (hρ.ae_le (P.tight_physical n)),
        hlicenseProd, hfactsProd] with p hp hnoro hpstar hc ht hlic hfact
      have hnew (i : Fin n) : G (p.1, p.2 i) = true := by
        have h := hfact 0 i.succ (Fin.succ_ne_zero i).symm
        change (S.ρ p.1 = r.val → (G (p.1, p.2 i) = true ↔ p.2 i ∉ I)) ∧ _ at h
        exact (h.1 hp).mpr (hnoro i)
      have hnewstar (i : Fin n) : 0 < Y (p.1, p.2 i) := by
        have h := hfact 0 i.succ (Fin.succ_ne_zero i).symm
        change _ ∧ (S.ρ p.1 = r.val → Y (p.1, p.2 i) = S.rootChargeRow r (p.2 i)) at h
        rw [h.2 hp]
        exact hpstar i
      have hcl : PhysicalCliqueRepresentative.Clique G (Fin.cons p.1 p.2) := by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j => exact hnew j
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            change PhysicalRepresentative.adjacency W m (p.2 i) p.1 = true
            rw [PhysicalRepresentative.adjacency_symm W m (p.2 i) p.1]
            exact hnew i
          | succ j => exact hc i j (fun h => hij (congrArg Fin.succ h))
      have hsum : 0 < ∑ i : Fin n, Y (p.1, p.2 i) := by
        let i : Fin n := ⟨0, by omega⟩
        exact (hnewstar i).trans_le (Finset.single_le_sum
          (fun j _ => (hnewstar j).le) (Finset.mem_univ i))
      have hcap := hlic hcl
      have he := PhysicalTriangleExposure.charge_cons Y
        (PhysicalRepresentative.charge_symm W m) p.2 p.1
      have hgt : 1 < PhysicalPrimal.charge Y (Fin.cons p.1 p.2) := by
        rw [he, ht]
        linarith
      exact (not_lt_of_ge hcap) hgt
    have hz : (ν.prod ρ) univ = 0 := by simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
    have hmass : (ν.prod ρ) univ = ρ univ := by
      rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    have hρzero : ρ = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans hz)
    exact hρzero
  · have hn' : n ≤ 1 := by omega
    interval_cases n <;> simp [P.feasible.1, P.feasible.2.1, PhysicalRootReplacement.noRootLaw]
theorem ae_has_combined_root (P : S.PrivatePhysicalPrimal r p c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = r.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = r.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = r.val} <
      3 * (2 * (c - m * d) + m))
    (n : ℕ) : ∀ᵐ v ∂P.laws n, ∃ j,
      S.ρ (v j) = r.val ∨ S.ρ (v j) = p.val := by
  have hz := congrArg (fun ν : Measure (Fin n → Ω) => ν univ)
    (P.noRootLaw_eq_zero hW hd hgap hpeak hhigh hprivate hA hell hmargin n)
  simp only [PhysicalRootReplacement.noRootLaw, Measure.restrict_apply_univ,
    Measure.coe_zero, Pi.zero_apply] at hz
  have hn := measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hn] with v hv
  simpa only [Set.mem_union, Set.mem_ofPred_eq, not_forall, not_not] using hv
theorem law_two_eq_zero (P : S.PrivatePhysicalPrimal r p c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = r.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = r.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = r.val} <
      3 * (2 * (c - m * d) + m))
    (hunsat : ∀ u : S.I, p ≠ u → ¬S.IsSaturatedAtomPair p u) :
    P.laws 2 = 0 := by
  let I := {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}
  have hI : MeasurableSet I :=
    (S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1
  have hle := PhysicalPrimal.mass_le_orderFirstOccupation_of_has_root 2 (P.laws 2) I
    hI (P.ae_has_combined_root hW hd hgap hpeak hhigh hprivate hA hell hmargin 2)
  have hfirst := P.orderRootLeaves_two_first_eq_zero hW hd hgap hell.2 hhigh
  have hsecond := P.orderRootLeaves_two_second_eq_zero hW hd hgap hell.2 hunsat
  have hsum := PhysicalPrimal.orderRootLeaves_union 2 (P.laws 2)
    {x | S.ρ x = r.val} {x | S.ρ x = p.val}
    (S.hfibers p.val p.property).1
    (by
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hr : S.ρ x = r.val := hx
      have hp : S.ρ x = p.val := hy
      exact P.distinct_roots (Subtype.ext (hr.symm.trans hp)))
  have hz : PhysicalPrimal.orderRootLeaves 2 (P.laws 2) I = 0 := by
    rw [hsum, hfirst, hsecond, add_zero]
  have hz' := congrArg (fun η : Measure Ω => η univ) hz
  rw [PhysicalPrimal.orderRootLeaves_mass 2 (P.laws 2) I hI] at hz'
  norm_num only [Nat.reduceSub, Nat.cast_one, one_mul] at hz'
  rw [hz'] at hle
  exact Measure.measure_univ_eq_zero.mp (le_antisymm hle zero_le)
theorem objective_le_half_private_quota (P : S.PrivatePhysicalPrimal r p c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = r.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = r.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = r.val} <
      3 * (2 * (c - m * d) + m))
    (hunsat : ∀ u : S.I, p ≠ u → ¬S.IsSaturatedAtomPair p u) :
    2 * c ≤
      (μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = p.val}) *
        (1 - μ.real {x | S.ρ x = r.val} - μ.real {x | S.ρ x = p.val}) -
        μ.real {x | S.ρ x = p.val} *
          μ.real (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ \
            S.rootNeighborhood p) := by
  let Ir := {x | S.ρ x = r.val}
  let Ip := {x | S.ρ x = p.val}
  let I := Ir ∪ Ip
  have hr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hp : MeasurableSet Ip := (S.hfibers p.val p.property).1
  have hI : MeasurableSet I := hr.union hp
  have hdis : Disjoint Ir Ip := Set.disjoint_left.mpr (by
    intro x hx hy
    exact P.distinct_roots (Subtype.ext (hx.symm.trans hy)))
  have hleaves : PhysicalPrimal.rootLeaves P.laws I =
      PhysicalPrimal.rootLeaves P.laws Ir + PhysicalPrimal.rootLeaves P.laws Ip := by
    unfold PhysicalPrimal.rootLeaves
    calc
      Measure.sum (fun n => PhysicalPrimal.orderRootLeaves n (P.laws n) I) =
          Measure.sum (fun n => PhysicalPrimal.orderRootLeaves n (P.laws n) Ir +
            PhysicalPrimal.orderRootLeaves n (P.laws n) Ip) := by
              congr 1
              funext n
              exact PhysicalPrimal.orderRootLeaves_union n (P.laws n) Ir Ip hp hdis
      _ = _ := (Measure.sum_add_sum _ _).symm
  have hquota : PhysicalPrimal.rootLeaves P.laws I =
      μ Ir • μ.restrict Iᶜ + μ Ip • μ.restrict (S.rootNeighborhood p) := by
    rw [hleaves, P.leaves_first, P.leaves_second]
  have : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hfirstfinite : IsFiniteMeasure (μ Ir • μ.restrict Iᶜ) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (measure_ne_top μ Ir) (measure_ne_top μ Iᶜ))
  have hsecondfinite : IsFiniteMeasure
      (μ Ip • μ.restrict (S.rootNeighborhood p)) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (measure_ne_top μ Ip)
        (measure_ne_top μ (S.rootNeighborhood p)))
  have : IsFiniteMeasure (PhysicalPrimal.rootLeaves P.laws I) := by
    constructor
    rw [hquota, Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hfirstfinite.1, hsecondfinite.1⟩
  have hsmall : ∀ n, n < 3 → P.laws n = 0 := by
    intro n hn
    interval_cases n
    · exact P.feasible.1
    · exact P.feasible.2.1
    · exact P.law_two_eq_zero hW hd hgap hpeak hhigh hprivate hA hell hmargin hunsat
  have hroot (n : ℕ) : ∀ᵐ v ∂P.laws n, ∃ j : Fin n, v j ∈ I := by
    simpa only [Ir, Ip, I, Set.mem_union, Set.mem_ofPred_eq] using
      P.ae_has_combined_root hW hd hgap hpeak hhigh hprivate hA hell hmargin n
  have hcost := PhysicalPrimal.cost_le_half_rootLeaves_mass P.laws I hI hsmall hroot
  rw [P.cost] at hcost
  have hN := private_neighbor_mass S r p P.distinct_roots hW hd hgap hprivate
  have hquotaReal : (PhysicalPrimal.rootLeaves P.laws I).real univ =
      μ.real Ir * μ.real Iᶜ + μ.real Ip * μ.real (S.rootNeighborhood p) := by
    rw [hquota, measureReal_add_apply hfirstfinite.1.ne hsecondfinite.1.ne]
    simp only [measureReal_def, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.toReal_mul]
  rw [hquotaReal] at hcost
  have hV : μ.real Iᶜ = 1 - μ.real Ir - μ.real Ip := by
    rw [measureReal_compl hI, probReal_univ, measureReal_union hdis hp]
    ring
  change μ.real (S.rootNeighborhood p) =
    1 - μ.real Ir - μ.real Ip - μ.real (Iᶜ \ S.rootNeighborhood p) at hN
  change 2 * c ≤ (μ.real Ir + μ.real Ip) *
    (1 - μ.real Ir - μ.real Ip) - μ.real Ip * μ.real (Iᶜ \ S.rootNeighborhood p)
  rw [hV, hN] at hcost
  linarith only [hcost]
end PrivatePhysicalPrimal
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem unsaturated_private_objective_le_half_quota
    (S : SelectedHighLowStructure W m) (r p : S.I) (hrp : r ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = r.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = r.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = r.val} <
      3 * (2 * (c - m * d) + m))
    (hunsat : ∀ u : S.I, p ≠ u → ¬S.IsSaturatedAtomPair p u) :
    2 * c ≤
      (μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = p.val}) *
        (1 - μ.real {x | S.ρ x = r.val} - μ.real {x | S.ρ x = p.val}) -
        μ.real {x | S.ρ x = p.val} *
          μ.real (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ \
            S.rootNeighborhood p) := by
  obtain ⟨P⟩ := S.exists_private_physical_primal r p hrp hW hd hgap hprivate
  exact P.objective_le_half_private_quota hW hd hgap hpeak hhigh hprivate
    hA hell hmargin hunsat
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
