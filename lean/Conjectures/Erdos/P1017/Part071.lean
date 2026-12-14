import Conjectures.Erdos.P1017.CoverBase
import Conjectures.Erdos.P1017.Part065
import Conjectures.Erdos.P1017.Part070

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedMiddleLargeUniversalSystem
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
def middleLargeUniversalPoint (S : SelectedHighLowStructure W m) (r p : S.I) (q : ℝ) :
    MiddleE2LargeUniversal.Point :=
  ⟨q, S.originalAtomMass r, S.originalAtomMass p,
    μ.real (S.universalPartnerCommonRegion r p)⟩
private theorem large_family_parameters (q : ℝ) :
    MiddleE2LargeUniversal.ellq q = LowerE2Scalar.multiplier q ∧
      MiddleE2LargeUniversal.gq q = LowerE2Scalar.gapFloor q ∧
      MiddleE2LargeUniversal.hq q = LowerE2Scalar.missingMass q ∧
      MiddleE2LargeUniversal.yq q = 9 * q / (2 * LowerE2Scalar.denominator q) ∧
      MiddleE2LargeUniversal.kq q = LowerE2Scalar.universalPeakGapFloor q := by
  have hR : MiddleE2LargeUniversal.rq q = LowerE2Scalar.denominator q := by
    unfold MiddleE2LargeUniversal.rq LowerE2Scalar.denominator
    ring
  unfold MiddleE2LargeUniversal.ellq MiddleE2LargeUniversal.gq MiddleE2LargeUniversal.hq
    MiddleE2LargeUniversal.yq MiddleE2LargeUniversal.kq LowerE2Scalar.multiplier
    LowerE2Scalar.gapFloor LowerE2Scalar.missingMass LowerE2Scalar.universalPeakGapFloor
  rw [hR]
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · ring
  constructor
  · rfl
  · ring
private theorem large_gap_min_identity {A b eta u K T y : ℝ}
    (hmass : A + b + eta + u = 1) :
    eta - min (min (1 - 2 * A - b) (A - b - K)) (T - b) =
        max (max (A - u) (1 - 2 * A - u + K)) (1 - A - u - T) ∧
      eta - min (min (1 - 2 * A - b) (A - b - K)) (T - b) - (y - u) =
        max (max (A - y) (1 - 2 * A - y + K)) (1 - A - T - y) := by
  constructor
  · rw [← max_sub_sub_left, ← max_sub_sub_left]
    congr 1
    · congr 1 <;> linarith only [hmass]
    · linarith only [hmass]
  · rw [show eta - min (min (1 - 2 * A - b) (A - b - K)) (T - b) - (y - u) =
        (eta - (y - u)) - min (min (1 - 2 * A - b) (A - b - K)) (T - b) by ring]
    rw [← max_sub_sub_left, ← max_sub_sub_left]
    congr 1
    · congr 1 <;> linarith only [hmass]
    · linarith only [hmass]
private theorem large_pair_gap_of_reserve {A b ell delta gamma q : ℝ}
    (hA : 1 / 3 < A) (hb : b ≤ 1 - 2 * A) (hell : 0 < ell)
    (hdelta : 0 < delta) (hdeq : delta = 1 - ell) (hq : 157 / 1000 < q)
    (hqmul : ell * q ≤ delta) (hgamma : delta * (631 / 2000) < gamma)
    (hreserve : gamma + ell * (A ^ 2 + b ^ 2) ≤ 2 * A ^ 2) :
    3 / 200 < A - b := by
  by_cases hlarge : 17 / 50 ≤ A
  · linarith only [hlarge, hb]
  have hAhi : A ≤ 17 / 50 := (lt_of_not_ge hlarge).le
  have hbA : b ≤ A := by linarith only [hb, hA]
  have hA2 : A ^ 2 ≤ (17 / 50 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hA]) hAhi 2
  have hscaled := mul_nonneg hdelta.le (sub_nonneg.mpr hA2)
  have hbase : delta * (843 / 10000) < ell * (A ^ 2 - b ^ 2) := by
    nlinarith only [hgamma, hreserve, hscaled, hdeq]
  by_contra hn
  have hgap : A - b ≤ 3 / 200 := le_of_not_gt hn
  have hprod := mul_nonneg (sub_nonneg.mpr hbA)
    (show 0 ≤ 17 / 25 - (A + b) by linarith only [hAhi, hbA])
  have hprodEll := mul_nonneg hell.le hprod
  have hgapEll := mul_nonneg hell.le (sub_nonneg.mpr hgap)
  have hupper : ell * (A ^ 2 - b ^ 2) ≤ ell * (51 / 5000) := by
    nlinarith only [hprodEll, hgapEll]
  have hqStrict := mul_pos hell (sub_pos.mpr hq)
  have hdeltaStrict : ell * (157 / 1000) < delta := by linarith only [hqmul, hqStrict]
  have hmargin := mul_pos (sub_pos.mpr hdeltaStrict) (by norm_num : (0 : ℝ) < 843 / 10000)
  nlinarith only [hbase, hupper, hmargin, hell]
private theorem large_whole_degree_add_closed_missing (S : SelectedHighLowStructure W m)
    (j : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    wholeRowDegree j.val + S.originalAtomMass j +
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) = 1 := by
  have hdegree := ae_degree_eq_wholeRowDegree W m S.ρ S.hrow
    (hW.strict_gap_structure hd hgap).strict_support
  obtain ⟨x, hx, ⟨hdeg, hdec⟩, hout⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j.val j.property).2.1.ne'
    (((ae_restrict_of_ae hdegree).and (ae_restrict_of_ae
      (S.ae_missing_mass_decomposition hW hd hgap))).and
      (S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW j j.property))
  rw [hx] at hdeg
  rw [hdeg, S.ownIndependentMass_eq_fiber j j.property x hx, hout] at hdec
  change 1 - wholeRowDegree j.val = S.originalAtomMass j +
    μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) at hdec
  linarith only [hdec]
private theorem large_universal_head_whole_degrees (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    wholeRowDegree r.val = 1 - S.originalAtomMass r ∧
      wholeRowDegree p.val = S.originalAtomMass r +
        μ.real (S.universalPartnerCommonRegion r p) := by
  have hIr := S.hfibers r.val r.property
  have hNr : μ.real (S.rootNeighborhood r) = μ.real {x | S.ρ x = r.val}ᶜ := by
    apply measureReal_congr
    filter_upwards [S.ae_universal_rootNeighborhood_iff r hW hd hgap hN] with x hx
    exact hx
  have hdegR : wholeRowDegree r.val = 1 - S.originalAtomMass r := by
    rw [S.wholeRowDegree_eq_neighborhood_mass r, hNr, measureReal_compl hIr.1, probReal_univ]
    rfl
  have hSAT := (ae_restrict_iff' hIr.1).mp hpair.symm.row_on_other
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hsets : KernelOperator.wholeFiberMissingSet S.ρ p.val =ᵐ[μ]
      S.universalPartnerHoleRegion r p := by
    filter_upwards [hSAT] with x hx

    constructor
    · intro hmissing
      have hnotr : S.ρ x ≠ r.val := by
        intro he
        have hp := hx he
        linarith only [hp, hmissing.2, hmneg]
      intro hbad
      rcases hbad with (hr | hp) | hn
      · exact hnotr hr
      · exact hmissing.1 hp
      · exact (not_lt_of_ge hmissing.2) hn.2
    · intro hxH
      refine ⟨fun he => hxH (Or.inl (Or.inr he)), ?_⟩
      apply le_of_not_gt
      intro hp
      exact hxH (Or.inr ⟨fun he => hxH (Or.inl (Or.inr he)), hp⟩)
  have hmissing : μ.real (KernelOperator.wholeFiberMissingSet S.ρ p.val) =
      μ.real (S.universalPartnerHoleRegion r p) := measureReal_congr hsets
  have hdegP := S.large_whole_degree_add_closed_missing p hW hd hgap
  rw [hmissing] at hdegP
  have hmass := S.universalPartner_regions_mass r p hpair.1
  exact ⟨hdegR, by linarith only [hdegP, hmass]⟩
private theorem large_closed_hole_le_two_head_cap (S : SelectedHighLowStructure W m)
    (r p j : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hj : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.universalPartnerHoleRegion r p) :
    S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤
      1 - 2 * S.originalAtomMass r := by
  have hrowDegree : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      (∫ z, adjacencyKernel W x z ∂μ) = wholeRowDegree j.val := by
    filter_upwards [(S.hfibers j.val j.property).2.2.2.rows] with x hx
    exact integral_congr_ae hx.2.1
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hdegree := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_degree_ge_twice_mass r p hpair hW hd hgap hell hN)
  obtain ⟨x, _, hxH, hxDegree, hxRow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j.val j.property).2.1.ne'
    (hj.and ((ae_restrict_of_ae hdegree).and hrowDegree))
  have hlow := hxDegree hxH
  rw [hxRow] at hlow
  have hclosed := S.large_whole_degree_add_closed_missing j hW hd hgap
  change 2 * S.originalAtomMass r ≤ wholeRowDegree j.val at hlow
  linarith only [hlow, hclosed]
private theorem large_high_closed_le_peak_gap (S : SelectedHighLowStructure W m)
    (r j : S.I) (hjr : j ≠ r) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H) :
    S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤
      S.originalAtomMass r - forwardPeakGap d c m := by
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∉ S.L :=
    hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨f, hf, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap r
  have hredirect := hf.atomRedirect_of_stationary hW j j.property hhigh
  have hne : (j : Lp ℝ 2 μ) ≠ r := fun he => hjr (Subtype.ext he)
  have hstill := S.atomRedirect_avoids j r hne f havoid
  have hret := hredirect.classMass_eq_original_of_avoids_nonlow r hnonlow hstill
  have hmassJ : S.forwardClassMass (S.atomRedirect j f) j =
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
    rw [S.forwardClassMass_eq_fiber]
    exact hf.atomRedirect_endpoint_mass hW j j.property hhigh
  have hsep := (hpeak (S.atomRedirect j f) hredirect).2.2 j hjr
  rw [hret, hmassJ] at hsep
  change S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) +
    forwardPeakGap d c m ≤ S.originalAtomMass r at hsep
  change _ ≤ S.originalAtomMass r - forwardPeakGap d c m
  linarith only [hsep]
theorem universal_hole_tangent_floor_of_closed_caps
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hy : 1 / 3 ≤ (1 - m - 4 * (c - m * d)) / (1 + m)) {C : ℝ}
    (hclosed : ∀ j : S.I, (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) →
        S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤
          S.originalAtomMass p + C) :
    let eta := μ.real (S.universalPartnerHoleRegion r p)
    let u := μ.real (S.universalPartnerCommonRegion r p)
    let v := 1 - 2 * (1 - 2 * d) - u
    0 < v ∧ ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      0 < S.universalPartnerHoleMissingMass r p x →
        (1 + m) * (max (eta - C) 0 / (3 * v)) ≤ S.universalRootDeficit r x := by
  dsimp only
  let eta := μ.real (S.universalPartnerHoleRegion r p)
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let v := 1 - 2 * (1 - 2 * d) - u
  let delta := 1 + m
  let Delta := 1 - m - 4 * (c - m * d)
  obtain ⟨hdegR, hdegP⟩ := S.large_universal_head_whole_degrees r p hpair hW hd hgap hN
  have hvRaw := hpair.degree_sum_lt_four_density_of_multiplier_lt_one hW hd hgap hell
  rw [hdegR, hdegP] at hvRaw
  have hv : 0 < v := by dsimp only [v, u]; linarith only [hvRaw]
  have hdelta : 0 < delta := by dsimp only [delta]; linarith only [hell]
  have hDelta : delta / 3 ≤ Delta := by
    have hh := (le_div_iff₀ hdelta).mp hy
    change (1 / 3 : ℝ) * delta ≤ Delta at hh
    linarith only [hh]
  refine ⟨hv, ?_⟩
  filter_upwards [S.ae_universalPartnerHole_atom_of_missing_mass_pos
    r p hpair hW hd hgap hell] with x hx hpos
  obtain ⟨j, _, hj, _, hconst⟩ := hx hpos
  obtain ⟨hgapPos, _, htangent⟩ :=
    hpair.universal_atomic_deficit_tangent j hW hd hgap hell hN hj
  have hdegreeJ := S.large_whole_degree_add_closed_missing j hW hd hgap
  have hjcap := hclosed j hj
  have hmass := S.universalPartner_regions_mass r p hpair.1
  change S.originalAtomMass r + S.originalAtomMass p + eta + u = 1 at hmass
  have hgapLower : eta - C ≤ wholeRowDegree j.val - wholeRowDegree p.val := by
    rw [hdegP]
    linarith only [hdegreeJ, hjcap, hmass]
  have hgapMax : max (eta - C) 0 ≤ wholeRowDegree j.val - wholeRowDegree p.val :=
    max_le hgapLower hgapPos.le
  have hJpos : 0 < S.originalAtomMass j :=
    ENNReal.toReal_pos (S.hfibers j.val j.property).2.1.ne' (measure_ne_top μ _)
  have haverage : (S.originalAtomMass j)⁻¹ *
      (∫ z in {z | S.ρ z = j.val}, S.universalRootDeficit r z ∂μ) =
        S.universalRootDeficit r x := by
    rw [integral_congr_ae hconst, setIntegral_const, smul_eq_mul]
    change (S.originalAtomMass j)⁻¹ * (S.originalAtomMass j * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hJpos.ne', one_mul]
  change Delta * (wholeRowDegree j.val - wholeRowDegree p.val) /
    (4 * d - wholeRowDegree r.val - wholeRowDegree p.val) ≤
      (S.originalAtomMass j)⁻¹ *
        (∫ z in {z | S.ρ z = j.val}, S.universalRootDeficit r z ∂μ) at htangent
  have hdenEq : 4 * d - wholeRowDegree r.val - wholeRowDegree p.val = v := by
    rw [hdegR, hdegP]
    dsimp only [v, u]
    ring
  rw [haverage, hdenEq] at htangent
  have hfirst := mul_nonneg (sub_nonneg.mpr hDelta) hgapPos.le
  have hsecond := mul_nonneg hdelta.le (sub_nonneg.mpr hgapMax)
  have hscalar : delta * max (eta - C) 0 / 3 ≤
      Delta * (wholeRowDegree j.val - wholeRowDegree p.val) := by
    nlinarith only [hfirst, hsecond]
  calc
    delta * (max (eta - C) 0 / (3 * v)) =
        (delta * max (eta - C) 0 / 3) / v := by field_simp
    _ ≤ (Delta * (wholeRowDegree j.val - wholeRowDegree p.val)) / v :=
      div_le_div_of_nonneg_right hscalar hv.le
    _ ≤ S.universalRootDeficit r x := htangent
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem large_hole_partner_mass_le_outside
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.originalAtomMass p ≤ S.outsideSectionMass x := by
  filter_upwards [S.ae_partner_row_zero_on_universalHole r p hW,
    ae_restrict_of_ae (S.ae_atomMass_le_outsideSectionMass_on_missing hW p),
    ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)] with x hx hb hxH
  apply hb
  exact ⟨fun he => hxH (Or.inl (Or.inr he)), by rw [hx]⟩
theorem universal_hole_refined_deficit_necessary
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hyLower : 1 / 3 ≤ (1 - m - 4 * (c - m * d)) / (1 + m)) {C ybar : ℝ}
    (hy : (1 - m - 4 * (c - m * d)) / (1 + m) ≤ ybar) (hC : 0 ≤ C)
    (hb : S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r)
    (hclosed : ∀ j : S.I, (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) →
        S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤
          S.originalAtomMass p + C) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let eta := μ.real (S.universalPartnerHoleRegion r p)
    let u := μ.real (S.universalPartnerCommonRegion r p)
    let v := 1 - 2 * (1 - 2 * d) - u
    let P := ybar - u
    let t0 := max (eta - C) 0 / (3 * v)
    let tf := if 0 < eta - 2 * C then max t0 (max 0 ((eta - C - P) / (eta - 2 * C))) else t0
    let Qcap := min (min (C * eta) (eta ^ 2)) (1 - 2 * d - A ^ 2 - b ^ 2 - 2 * b * eta)
    0 < v ∧ min (eta / 2) (eta - C) ≤ P ∧
      min (eta / 2) (eta - C + (2 * C - eta) * min (1 / 2) t0) ≤ P ∧
      0 ≤ Qcap ∧ (1 - A - b - ybar) ^ 2 - (ybar - A) * P - max 0 (1 - 2 * tf) * Qcap ≤ 0 := by
  dsimp only
  let H := S.universalPartnerHoleRegion r p
  let eta := μ.real H
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let D := S.universalRootDeficit r
  let a := S.universalPartnerHoleMissingMass r p
  let delta := 1 + m
  let P := ybar - u
  let Q := ∫ x in H, a x ∂μ
  let T := ∫ x in H, a x * D x ∂μ
  let L := ∫ x in H, S.universalPartnerCommonMissingMass r p x ∂μ
  let t0 := max (eta - C) 0 / (3 * (1 - 2 * (1 - 2 * d) - u))
  let tf := if 0 < eta - 2 * C then max t0 (max 0 ((eta - C - P) / (eta - 2 * C))) else t0
  let Qcap := min (min (C * eta) (eta ^ 2))
    (1 - 2 * d - (S.originalAtomMass r) ^ 2 - (S.originalAtomMass p) ^ 2 -
      2 * S.originalAtomMass p * eta)
  have hdelta : 0 < delta := by dsimp only [delta]; linarith only [hell]
  obtain ⟨hv, htangent⟩ := S.universal_hole_tangent_floor_of_closed_caps
    r p hpair hW hd hgap hell hN hyLower hclosed
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hbOutside := (ae_restrict_iff' hH).mp (S.large_hole_partner_mass_le_outside r p hW)
  have hparts : ∀ j : S.I, (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ H) →
      S.originalAtomMass j ≤ C := by
    intro j hj
    obtain ⟨x, _, hxH, hxb, hxEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers j.val j.property).2.1.ne'
      (hj.and ((ae_restrict_of_ae hbOutside).and
        (S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW j j.property)))
    have hbmissing : S.originalAtomMass p ≤
        μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
      rw [← hxEq]
      exact hxb hxH
    linarith only [hclosed j hj, hbmissing]
  have htriangle := S.ae_universalPartnerHole_integrated_triangle r p hpair hW hd hgap hell hN
  have hacap := S.ae_universalPartnerHole_missing_mass_le r p hpair hW hd hgap hell hC hparts
  have hrows : ∀ᵐ x ∂μ.restrict H, 0 ≤ D x ∧ a x ≤ C ∧
      delta * ((μ.restrict H).real univ - a x) ≤
        ((μ.restrict H).real univ - 2 * a x) * D x + ∫ y in H, D y ∂μ := by
    filter_upwards [htriangle, hacap] with x hx ha
    exact ⟨(S.universalRootDeficit_mem_Icc r x).1, ha,
      by simpa only [measureReal_restrict_apply_univ] using hx⟩
  have hD : IntegrableOn D H μ := (S.integrable_universalRootDeficit r).integrableOn
  have ha : IntegrableOn a H μ := (S.integrable_universalPartnerHoleMissingMass r p).integrableOn
  have haD : IntegrableOn (fun x => a x * D x) H μ := by
    have hh := Integrable.bdd_mul ha
      (S.measurable_universalRootDeficit r).aestronglyMeasurable (c := 4)
    apply (by simpa only [mul_comm] using hh)
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.universalRootDeficit_mem_Icc r x).1]
      exact (S.universalRootDeficit_mem_Icc r x).2)
  have hcap : (∫ x in H, D x ∂μ) ≤ delta * P := by
    have hy' := (div_le_iff₀ hdelta).mp hy
    have hh := S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN
    change (∫ x in H, D x ∂μ) ≤ _ at hh
    dsimp only [delta, P, u]
    nlinarith only [hy', hh]
  have hbasic := UniversalDeficit.complete_part_lower_of_integrated_rows D a hD hdelta hrows
  have hrefined := UniversalDeficit.refined_complete_part_lower D a hD hdelta hrows htangent
  have hweighted := UniversalDeficit.refined_weighted_atomic_floor D a hD ha haD hdelta hrows
    (Eventually.of_forall (fun x => S.universalPartnerHoleMissingMass_nonneg r p x)) htangent hcap
  simp only [measureReal_restrict_apply_univ] at hbasic hrefined hweighted
  have hPcap : (∫ x in H, D x ∂μ) / delta ≤ P :=
    (div_le_iff₀ hdelta).mpr (by simpa only [mul_comm] using hcap)
  have hbasicP : min (eta / 2) (eta - C) ≤ P :=
    (mul_le_mul_iff_right₀ hdelta).mp (hbasic.trans hcap)
  have hrefinedP : min (eta / 2) (eta - C + (2 * C - eta) * min (1 / 2) t0) ≤ P :=
    hrefined.trans hPcap
  have hQC : Q ≤ C * eta := by
    have hh := integral_mono_ae ha (integrable_const C) hacap
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] using hh
  have hQeta : Q ≤ eta ^ 2 := S.universalHoleSquareMoment_le_mass_sq r p
  have hQmissing := S.universalPartnerHole_square_le_missing_residual r p hpair hW hd hgap hN
  have hQcap : Q ≤ Qcap := le_min (le_min hQC hQeta) hQmissing
  have hQ : 0 ≤ Q := integral_nonneg (fun x => S.universalPartnerHoleMissingMass_nonneg r p x)
  have hL : 0 ≤ L := integral_nonneg (fun x => S.universalPartnerCommonMissingMass_nonneg r p x)
  have hmass := S.universalPartner_regions_mass r p hpair.1
  have hcoef : 0 ≤ eta + u - S.originalAtomMass r := by linarith only [hmass, hb]
  have hjoint := S.universal_integrated_deficit_joint r p hpair hW hd hgap hell hN hy
  have hnecessary := UniversalDeficit.refined_joint_necessary hdelta hcoef hQ hL hcap hQcap
    hweighted hjoint
  have heq : (1 - S.originalAtomMass r - S.originalAtomMass p - ybar) ^ 2 -
      (ybar - S.originalAtomMass r) * P = eta ^ 2 - (2 * eta + u - S.originalAtomMass r) * P := by
    have hw : 1 - S.originalAtomMass r - S.originalAtomMass p - ybar = eta - P := by
      dsimp only [P]
      linarith only [hmass]
    rw [hw]
    dsimp only [P]
    ring
  refine ⟨hv, hbasicP, hrefinedP, hQ.trans hQcap, ?_⟩
  change _ - _ - max 0 (1 - 2 * tf) * Qcap ≤ 0
  rw [heq, max_comm]
  linarith only [hnecessary]
private theorem large_middle_closed_cap_data
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c r)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hq : q ∈ Ioc (157 / 1000 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hm : m = -LowerE2Scalar.multiplier q) (hell : -m < 1)
    (hA : S.originalAtomMass r ∈ Ioo (1 / 3 : ℝ) (369 / 1000))
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hycap : (1 - m - 4 * (c - m * d)) / (1 + m) < 369 / 1000)
    (hb : S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r)
    (hholes : 0 < μ (S.universalPartnerHoleRegion r p)) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let D2 := (-1 + 6 * A - (5 + 3 * (-m)) * A ^ 2) / 3
    let sc := (D2 - LowerE2Scalar.gapFloor q) / (-m - 4 / 5)
    let T := Real.sqrt sc
    let K := LowerE2Scalar.universalPeakGapFloor q
    let C := min (min (1 - 2 * A - b) (A - b - K)) (T - b)
    0 ≤ sc ∧ 0 ≤ C ∧ b ≤ T ∧ ∀ j : S.I,
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.universalPartnerHoleRegion r p) →
        S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤ b + C := by
  dsimp only
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let gamma := 2 * (c - m * d) + m
  let delta := 1 + m
  let D2 := (-1 + 6 * A - (5 + 3 * (-m)) * A ^ 2) / 3
  let sc := (D2 - LowerE2Scalar.gapFloor q) / (-m - 4 / 5)
  let T := Real.sqrt sc
  let K := LowerE2Scalar.universalPeakGapFloor q
  let C := min (min (1 - 2 * A - b) (A - b - K)) (T - b)
  have hq0 : 0 < q := by linarith only [hq.1]
  have hell45 : 4 / 5 < -m := by
    rw [hm, neg_neg]
    unfold LowerE2Scalar.multiplier
    apply (lt_div_iff₀ (by linarith only [hq0])).mpr
    linarith only [hq.2]
  have hcoef : 0 < -m - 4 / 5 := sub_pos.mpr hell45
  have hdelta : 0 < delta := by dsimp only [delta]; linarith only [hell]
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∉ S.L :=
    hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  have hAbox : S.originalAtomMass r ∈ Icc (1 / 3 : ℝ) (2 / 5) :=
    ⟨hA.1.le, by linarith only [hA.2]⟩
  have hD2 : gamma ≤ D2 :=
    S.large_middle_common_peak_sharp_gap_bound r hW hd hgap hpeak hnonlow hAbox hell45.le
  have hsc : 0 < sc := div_pos (by linarith only [hD2, hgamma]) hcoef
  have hT : 0 < T := Real.sqrt_pos.mpr hsc
  have hTsq : T ^ 2 = sc := Real.sq_sqrt hsc.le
  have hidentity : (-m - 4 / 5) * T ^ 2 = D2 - LowerE2Scalar.gapFloor q := by
    rw [hTsq]
    exact mul_div_cancel₀ _ hcoef.ne'
  have hmargin : D2 < gamma + (-m - 4 / 5) * T ^ 2 := by
    linarith only [hidentity, hgamma]
  have hatomic : ∀ j : S.I, j ≠ r →
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H) →
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤ T := by
    intro j hjr hjH
    have hbudget := S.large_middle_high_atom_closed_missing_sq_bound
      r j hjr hW hd hgap hpeak hnonlow hjH hAbox hell45.le
    change gamma + (-m - 4 / 5) * _ ≤ D2 at hbudget
    have hscaled : (-m - 4 / 5) *
        (S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) ^ 2 <
          (-m - 4 / 5) * T ^ 2 := by linarith only [hbudget, hmargin]
    have hsquare := (mul_lt_mul_iff_right₀ hcoef).mp hscaled
    nlinarith only [hsquare, hT]
  have hyid : delta * ((1 - m - 4 * (c - m * d)) / (1 + m)) = delta - 2 * gamma := by
    dsimp only [delta, gamma]
    rw [mul_div_cancel₀ _ hdelta.ne']
    ring
  have hgammaLower : delta * (631 / 2000) < gamma := by
    have hscaled := mul_pos hdelta (sub_pos.mpr hycap)
    nlinarith only [hyid, hscaled]
  have hguard : 2 * delta * A ^ 2 < gamma := by
    have hA0 : 0 ≤ A := by dsimp only [A]; linarith only [hA.1]
    have hA2 : A ^ 2 ≤ (369 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hA0 hA.2.le 2
    have hscaled := mul_nonneg hdelta.le (sub_nonneg.mpr hA2)
    nlinarith only [hgammaLower, hscaled, hdelta]
  have hdiffuse : ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ T := by
    by_cases hTA : T ≤ A
    · exact S.ae_large_middle_diffuse_high_outside_le r hW hd hgap hpeak hnonlow hAbox
        hell45.le hT hTA hmargin
    · obtain ⟨i, _, _, hi, _, _, _, _, _, hconditional⟩ :=
        S.exists_conditional_missing_mass_cap hW hd hgap
      obtain ⟨hDelta, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
      have hir : i = r := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
        (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
      subst i
      obtain ⟨hRadius, hdiffuse, _⟩ := hconditional hguard
      filter_upwards [hdiffuse] with x hx hxD hxH
      exact (hx hxD hxH).trans (hRadius.le.trans (lt_of_not_ge hTA).le)
  have hrecipients := S.ae_nonpeak_high_outside_le hW r T hatomic hdiffuse
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hHhigh := S.ae_universalPartnerHole_high r p hpair hW hd hgap hell
  have hbT : b ≤ T := by
    obtain ⟨x, hxH, hxb, hxHigh, hxCap⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hholes.ne'
      ((S.large_hole_partner_mass_le_outside r p hW).and
        (hHhigh.and (ae_restrict_of_ae hrecipients)))
    exact hxb.trans (hxCap hxHigh (fun he => hxH (Or.inl (Or.inl he))))
  obtain ⟨hDelta, i, _, _, hi, _, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hir : i = r := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst i
  have hfinite := Summable.sum_le_tsum (s := {r, p})
    (fun j _ => sq_nonneg (S.originalAtomMass j)) S.originalAtomMass_sq_summable
  rw [Finset.sum_pair hpair.1] at hfinite
  have hpaid := mul_le_mul_of_nonneg_left hfinite (show 0 ≤ -m by linarith only [hell45])
  have hpairReserve : gamma + (-m) * (A ^ 2 + b ^ 2) ≤ 2 * A ^ 2 := by
    dsimp only [gamma, A, b]
    linarith only [hreserve, hpaid]
  have hqmul : (-m) * q ≤ delta := by
    change (-m) * q ≤ 1 + m
    rw [hm]
    simpa only [neg_neg, sub_eq_add_neg] using
      LowerE2Scalar.multiplier_gap_ge_parameter hq0.le
  have hgapPair := large_pair_gap_of_reserve hA.1 hb
    (show 0 < -m by linarith only [hell45]) hdelta
    (by dsimp only [delta]; ring) hq.1 hqmul hgammaLower hpairReserve
  have hKbound : K ≤ 54 / 3721 := by
    have hh := LowerE2Scalar.universalPeakGapFloor_strictMonoOn.monotoneOn
      (show q ∈ Icc (0 : ℝ) (1 / 5) from ⟨hq0.le, hq.2⟩)
      (by norm_num : (1 / 5 : ℝ) ∈ Icc (0 : ℝ) (1 / 5)) hq.2
    have he : LowerE2Scalar.universalPeakGapFloor (1 / 5) = 54 / 3721 := by
      norm_num [LowerE2Scalar.universalPeakGapFloor, LowerE2Scalar.denominator]
    rwa [he] at hh
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact le_min (le_min (by linarith only [hb])
      (by linarith only [hgapPair, hKbound])) (sub_nonneg.mpr hbT)
  have hmissing : 1 - 2 * d = LowerE2Scalar.missingMass q := by rw [hdq]; ring
  have hKsharp : K < 2 * c - (1 - 2 * d) := by
    have he := LowerE2Scalar.universalPeakGapFloor_eq_benchmark ⟨hq0, hq.2⟩
    rw [← hdq, ← hmissing] at he
    dsimp only [K]
    linarith only [he, hgap]
  have hgapEq : forwardPeakGap d c m = 2 * c - (1 - 2 * d) := by
    simp [forwardPeakGap, ForwardPeak.peakGap, show ¬1 ≤ -m from not_le.mpr hell]
  refine ⟨hsc.le, hC, hbT, ?_⟩
  intro j hj
  obtain ⟨x, hxj, hxH⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers j.val j.property).2.1.ne' hj
  have hjr : j ≠ r := fun he => hxH (Or.inl (Or.inl
    (hxj.trans (congrArg Subtype.val he))))
  have hjH : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H := by
    have hh := (ae_restrict_iff' hH).mp hHhigh
    filter_upwards [hj, ae_restrict_of_ae hh] with x hx hxHigh
    exact hxHigh hx
  have hfirst := S.large_closed_hole_le_two_head_cap r p j hpair hW hd hgap hell hN hj
  have hsecond := S.large_high_closed_le_peak_gap r j hjr hW hd hgap hpeak hN hjH
  rw [hgapEq] at hsecond
  have hthird := hatomic j hjr hjH
  have hmin : S.originalAtomMass j +
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) - b ≤ C := by
    dsimp only [C]
    exact le_min (le_min (by linarith only [hfirst])
      (by linarith only [hsecond, hKsharp])) (by linarith only [hthird])
  linarith only [hmin]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
open MiddleE2LargeUniversal
theorem middle_large_universal_necessary_system
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1) :
    ∃ (_P : S.UniversalPhysicalPrimal r c) (R : S.ReverseRecovery), R.plateau = {p} ∧
      0 < μ (S.reverseCompulsorySource {p}) ∧
      (S.middleLargeUniversalPoint r p q).InBox ∧
      (S.middleLargeUniversalPoint r p q).Necessary := by
  let X := S.middleLargeUniversalPoint r p q
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let eta := μ.real (S.universalPartnerHoleRegion r p)
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let ell := -m
  let gamma := 2 * (c - m * d) + m
  let delta := 1 + m
  let g := LowerE2Scalar.gapFloor q
  let Y := 9 * q / (2 * LowerE2Scalar.denominator q)
  let K := LowerE2Scalar.universalPeakGapFloor q
  let D2 := (-1 + 6 * A - (5 + 3 * ell) * A ^ 2) / 3
  let sc := (D2 - g) / (ell - 4 / 5)
  let T := Real.sqrt sc
  let C := min (min (1 - 2 * A - b) (A - b - K)) (T - b)
  let RC := min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * g) / ell)
  let Pcap := Y - u
  let v := 1 - 2 * (1 - 2 * d) - u
  let t0 := max (eta - C) 0 / (3 * v)
  let tf := if 0 < eta - 2 * C then max t0 (max 0 ((eta - C - Pcap) / (eta - 2 * C))) else t0
  let Qcap := min (min (C * eta) (eta ^ 2)) (1 - 2 * d - A ^ 2 - b ^ 2 - 2 * b * eta)
  obtain ⟨P, hcut, hA, hholes, hm, hell, hgamma, hAy, hyupper, hratio,
      hbMass, hb, hu, _, hmargin⟩ :=
    S.middle_large_universal_initial_guards r p hpair hW hq hdq hgap hglobal hpeak huniv
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith only [hq.1], hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq'
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hycap : (1 - m - 4 * (c - m * d)) / (1 + m) < 369 / 1000 := by
    linarith only [hyupper, hratio]
  have hyLower : 1 / 3 ≤ (1 - m - 4 * (c - m * d)) / (1 + m) := by
    linarith only [hA.1, hAy]
  have hAY : A ≤ Y := hAy.trans hyupper.le
  obtain ⟨R, hr, hsource, _, hkappa, huMargin⟩ :=
    S.middle_large_universal_partner_recovery r p hpair hW hq hdq hgap hglobal hpeak huniv hA.1
  have huR : u < 1 - 2 * A := by
    change u + _ < 1 - 2 * A at huMargin
    linarith only [huMargin, hkappa]
  have huThird : u < 1 / 3 := by linarith only [huR, hA.1]
  have hAhalf : S.originalAtomMass r ≤ 1 / 2 := by linarith only [hA.2]
  have hellHalf : -m ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hell.1], hell.2⟩
  have hnegative := P.middle_large_universal_negative_region_pos_of_ratio
    S R r p hpair hW hd hgap hr hN hA.1 hA.2 hell hycap hmargin
  have hnegativeCap := P.ae_universal_upperE2_negative_missing_le
    S r p hpair hW hd hgap hN hA.1 hAhalf hellHalf hmargin huR
  have hGint : Integrable (fun z : Ω × Ω => adjacencyKernel W z.1 z.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  obtain ⟨x, _, hxCap, hxG⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hnegative.ne'
    (hnegativeCap.and (ae_restrict_of_ae hGint.prod_right_ae))
  have hxMissing : 0 ≤ 1 - ∫ z, adjacencyKernel W x z ∂μ := by
    have hh := integral_mono_ae hxG (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun z => (adjacency_moment_mem W (x, z)).2))
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_nonneg] using hh
  have hRCactual : 0 ≤ min (1 - 3 * A + b) ((1 - u - 2 * ell * A - 3 * gamma) / ell) := by
    have hh := hxMissing.trans hxCap
    change 0 ≤ min (1 - 3 * A + b) ((1 - u + 2 * m * A - 3 * gamma) / ell) at hh
    have he : 1 - u + 2 * m * A - 3 * gamma = 1 - u - 2 * ell * A - 3 * gamma := by
      dsimp only [ell]
      ring
    rwa [he] at hh
  have hB0 : 0 ≤ 1 - 3 * A + b := hRCactual.trans (min_le_left _ _)
  have hbLower : 3 * A - 1 ≤ b := by linarith only [hB0]
  have hell0 : 0 < ell := by dsimp only [ell]; linarith only [hell.1]
  have hrowActual : 0 ≤ (1 - u - 2 * ell * A - 3 * gamma) / ell :=
    hRCactual.trans (min_le_right _ _)
  have hrowNum := mul_nonneg hrowActual hell0.le
  rw [div_mul_cancel₀ _ hell0.ne'] at hrowNum
  have hRC : 0 ≤ RC := le_min hB0 (div_nonneg
    (by linarith only [hrowNum, hgamma] : 0 ≤ 1 - u - 2 * ell * A - 3 * g) hell0.le)
  have huRow := P.negative_common_mass_lt
    S r p hpair hW hd hgap hN hA.1 hAhalf hellHalf hmargin hnegative
  have huRowRelax : u ≤ 1 - 2 * ell * A - 3 * g := by
    dsimp only [u, ell, A, g]
    nlinarith only [huRow, hgamma]
  have hresources := (S.universal_partner_common_good_resources r p hpair hW hd hgap hN).1
  have hRP : ell * (1 - A) - A + g ≤ 2 * ell * u := by
    dsimp only [ell, A, u, g]
    nlinarith only [hresources, hgamma]
  obtain ⟨hsc, hC, _, hclosed⟩ := S.large_middle_closed_cap_data
    r p hpair hW hd hgap hpeak hN ⟨hcut, hq.2.le⟩ hdq hm hell.2 hA hgamma hycap hb hholes
  change 0 ≤ sc at hsc
  change 0 ≤ C at hC
  change ∀ j : S.I, (∀ᵐ z ∂μ.restrict {z | S.ρ z = j.val},
    z ∈ S.universalPartnerHoleRegion r p) →
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤
        b + C at hclosed
  have hCsecond : C ≤ A - b - K := (min_le_left _ _).trans (min_le_right _ _)
  have hbK : b ≤ A - K := by linarith only [hC, hCsecond]
  obtain ⟨hv, hbasic, hlpf, hQ, hjoint⟩ := S.universal_hole_refined_deficit_necessary
    r p hpair hW hd hgap hell.2 hN hyLower hyupper.le hC hb hclosed
  have hmass := S.universalPartner_regions_mass r p hpair.1
  change A + b + eta + u = 1 at hmass
  have heta : 0 ≤ eta := measureReal_nonneg
  obtain ⟨heq, hgq, hhq, hyq, hkq⟩ := large_family_parameters q
  have he : X.ell = ell := by
    change ellq q = -m
    rw [heq, hm]
    ring
  have hde : X.de = delta := by
    change 1 - ellq q = 1 + m
    rw [heq, hm]
    ring
  have hg : X.g = g := hgq
  have hh : X.h = 1 - 2 * d := by
    change MiddleE2LargeUniversal.hq q = 1 - 2 * d
    rw [hhq, hdq]
    ring
  have hY : X.y = Y := hyq
  have hK : X.K = K := hkq
  have hscX : X.sc = sc := by
    dsimp only [Point.sc]
    rw [hde, hg]
    change ((-1 + 6 * A - (8 - 3 * delta) * A ^ 2) / 3 - g) / (1 / 5 - delta) = sc
    dsimp only [sc, D2, ell, delta]
    congr 1 <;> ring
  have hT : X.T = T := congrArg Real.sqrt hscX
  have hCX : X.C = C := by
    dsimp only [Point.C, Point.r0]
    rw [hK, hT]
    rfl
  have hetaX : X.eta = eta := by
    change 1 - A - b - u = eta
    linarith only [hmass]
  have hQX : X.Q = Qcap := by
    dsimp only [Point.Q]
    rw [hCX, hetaX, hh]
    rfl
  have hpX : X.p = Pcap := by dsimp only [Point.p]; rw [hY]; rfl
  have hvX : X.v = v := by dsimp only [Point.v]; rw [hh]; rfl
  obtain ⟨hgapMin, hdgapMin⟩ := large_gap_min_identity (K := K) (T := T) (y := Y) hmass
  have hgapX : X.gap = eta - C := by
    dsimp only [Point.gap]
    rw [hK, hT]
    exact hgapMin.symm
  have ht0X : X.t0 = t0 := by
    dsimp only [Point.t0]
    rw [hgapX, hvX, max_comm (0 : ℝ) (eta - C)]
  have hdenX : X.den = eta - 2 * C := by
    dsimp only [Point.den]
    rw [hgapX, hetaX]
    ring
  have hdgapX : X.dgap = eta - C - Pcap := by
    dsimp only [Point.dgap]
    rw [hY, hK, hT]
    exact hdgapMin.symm
  have htfX : X.tf = tf := by
    dsimp only [Point.tf]
    rw [hdenX, ht0X, hdgapX]
  have hlpfX : X.lpf = min (eta / 2) (eta - C + (2 * C - eta) * min (1 / 2) t0) := by
    dsimp only [Point.lpf]
    rw [hetaX, hgapX, ht0X]
    congr 1
    ring
  have hjointX : X.joint = (1 - A - b - Y) ^ 2 - (Y - A) * Pcap -
      max 0 (1 - 2 * tf) * Qcap := by
    dsimp only [Point.joint]
    rw [hY, hpX, htfX, hQX]
    rfl
  have hRPX : X.RP = ell * (1 - A) - A + g := by
    dsimp only [Point.RP]
    rw [he, hg]
    rfl
  have hRCX : X.RC = RC := by
    dsimp only [Point.RC]
    rw [he, hg]
    rfl
  have hr0X : X.r0 = 1 - 2 * A := rfl
  have hbox : X.InBox := by
    change 157 / 1000 ≤ q ∧ q ≤ 1 / 5 ∧ 1 / 3 ≤ A ∧ A ≤ 369 / 1000 ∧
      0 ≤ b ∧ b ≤ 1 / 3 ∧ 0 ≤ u ∧ u ≤ 1 / 3
    exact ⟨hcut.le, hq.2.le, hA.1.le, hA.2.le, hbMass.1.le, hbMass.2.le, hu, huThird.le⟩
  have hnecessary : X.Necessary := by
    dsimp only [Point.Necessary]
    rw [hY, hr0X, hK, hRPX, he, hg, hetaX, hRCX, hscX, hCX, hQX, hpX, hvX, hlpfX, hjointX]
    exact ⟨hAY, hbLower, hb, hbK, hRP, huR.le, huRowRelax, heta, hRC, hsc, hC,
      hQ, hbasic, hv, hlpf, hjoint⟩
  exact ⟨P, R, hr, hsource, hbox, hnecessary⟩
theorem ae_middle_large_universal_hole_missing_le_cap
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤ (S.middleLargeUniversalPoint r p q).C := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let D2 := (-1 + 6 * A - (5 + 3 * (-m)) * A ^ 2) / 3
  let sc := (D2 - LowerE2Scalar.gapFloor q) / (-m - 4 / 5)
  let T := Real.sqrt sc
  let K := LowerE2Scalar.universalPeakGapFloor q
  let C := min (min (1 - 2 * A - b) (A - b - K)) (T - b)
  obtain ⟨_, hcut, hA, hholes, hm, hell, hgamma, _, hyupper, hratio,
      _, hb, _, _, _⟩ :=
    S.middle_large_universal_initial_guards r p hpair hW hq hdq hgap hglobal hpeak huniv
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸
    Benchmark.e2_density_mem ⟨by linarith only [hq.1], hq.2.le⟩
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hycap : (1 - m - 4 * (c - m * d)) / (1 + m) < 369 / 1000 := by
    linarith only [hyupper, hratio]
  obtain ⟨_, hC, _, hclosed⟩ := S.large_middle_closed_cap_data
    r p hpair hW hd hgap hpeak hN ⟨hcut, hq.2.le⟩ hdq hm hell.2 hA hgamma hycap hb hholes
  change 0 ≤ C at hC
  change ∀ j : S.I, (∀ᵐ z ∂μ.restrict {z | S.ρ z = j.val},
    z ∈ S.universalPartnerHoleRegion r p) →
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) ≤
        b + C at hclosed
  have hH := S.measurableSet_universalPartnerHoleRegion r p
  have hbOutside := (ae_restrict_iff' hH).mp (S.large_hole_partner_mass_le_outside r p hW)
  have hparts : ∀ j : S.I, (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) → S.originalAtomMass j ≤ C := by
    intro j hj
    obtain ⟨x, _, hxH, hxb, hxEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers j.val j.property).2.1.ne'
      (hj.and ((ae_restrict_of_ae hbOutside).and
        (S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW j j.property)))
    have hbmissing : b ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
      rw [← hxEq]
      exact hxb hxH
    linarith only [hclosed j hj, hbmissing]
  have hcap := S.ae_universalPartnerHole_missing_mass_le r p hpair hW hd hgap hell.2 hC hparts
  obtain ⟨heq, hgq, _, _, hkq⟩ := large_family_parameters q
  have hneg : LowerE2Scalar.multiplier q = -m := by linarith only [hm]
  have hscEq :
      ((-1 + 6 * A - (8 - 3 * (1 + m)) * A ^ 2) / 3 - LowerE2Scalar.gapFloor q) /
        (1 / 5 - (1 + m)) = sc := by
    dsimp only [sc, D2]
    congr 1 <;> ring
  have hCX : (S.middleLargeUniversalPoint r p q).C = C := by
    dsimp only [Point.C, Point.r0, Point.T, Point.sc, Point.de, deq, Point.g, Point.K,
      middleLargeUniversalPoint]
    rw [heq, hgq, hkq, hneg, sub_neg_eq_add]
    change min (min (1 - 2 * A - b) (A - b - K))
      (Real.sqrt (((-1 + 6 * A - (8 - 3 * (1 + m)) * A ^ 2) / 3 -
        LowerE2Scalar.gapFloor q) / (1 / 5 - (1 + m))) - b) = C
    rw [hscEq]
  rw [hCX]
  exact hcap
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleLargeUniversalPriceBounds
section
noncomputable section
namespace Erdos1017.MiddleE2LargeUniversal.Point
theorem price_pole_eq (X : Point) : X.pole = X.A - X.RC - X.C := by
  have hRC : X.RC ≤ 1 - 3 * X.A + X.b := min_le_left _ _
  have hC : X.C ≤ 1 - 2 * X.A - X.b := by
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hid : X.A - X.RC - X.C =
      max (max (3 * X.A + X.b - 1 - X.RC) (X.b + X.K - X.RC))
        (X.A + X.b - X.T - X.RC) := by
    dsimp only [C, r0]
    rw [← max_sub_sub_left, ← max_sub_sub_left]
    congr 1
    · congr 1 <;> ring
    · ring
  have hlast : 6 * X.A - 2 ≤ X.A - X.RC - X.C := by
    linarith only [hRC, hC]
  unfold pole
  rw [← max_assoc, ← hid, max_eq_left hlast]
theorem actual_price_licenses {X : Point} {gamma DH : ℝ}
    (hnecessary : X.Necessary) (htests : X.PriceTests)
    (hA : 0 < X.A) (hgamma : X.g ≤ gamma)
    (hDH : 0 ≤ DH) (hbudget : DH ≤ X.de * X.p) :
    let theta := 3 * gamma / X.A - X.de
    0 < X.A - X.RC - X.C ∧ 0 < X.A - X.RC ∧ 0 < theta ∧
      DH < theta * (X.A - X.RC) ∧ max 0 (1 - 2 * theta) * X.RC < gamma := by
  rcases hnecessary with ⟨_, _, _, _, _, _, _, _, hRC, _, hC, _⟩
  rcases htests with ⟨hpole, _, _, hmoment, hzero, _⟩
  let theta := 3 * gamma / X.A - X.de
  have htheta : X.theta ≤ theta := by
    exact sub_le_sub_right
      (div_le_div_of_nonneg_right (by linarith only [hgamma]) hA.le) X.de
  rw [price_pole_eq] at hpole
  have hk : 0 < X.A - X.RC := by linarith only [hpole, hC]
  have hpaid : DH < theta * (X.A - X.RC) := by
    have hscale := mul_le_mul_of_nonneg_right htheta hk.le
    dsimp only [moment] at hmoment
    linarith only [hmoment, hbudget, hscale]
  have htheta0 : 0 < theta :=
    (mul_pos_iff_of_pos_right hk).mp (hDH.trans_lt hpaid)
  have hmax : max 0 (1 - 2 * theta) ≤ max 0 (1 - 2 * X.theta) :=
    max_le_max le_rfl (by linarith only [htheta])
  have hzero' : max 0 (1 - 2 * theta) * X.RC < gamma := by
    have hscale := mul_le_mul_of_nonneg_right hmax hRC
    dsimp only [zeroprice] at hzero
    linarith only [hscale, hzero, hgamma]
  exact ⟨hpole, hk, htheta0, hpaid, hzero'⟩
theorem actual_price_bill_le {X : Point} {gamma error : ℝ}
    (htests : X.PriceTests) (heta : 0 ≤ X.eta)
    (hgamma : X.g ≤ gamma) (herror : error ≤ X.E) :
    max 0 (X.b * X.ell - gamma) * X.eta / X.pole +
      X.ell * (X.RC - X.A + X.b) - gamma + error ≤ X.G := by
  have hmax : max 0 (X.b * X.ell - gamma) ≤ max 0 (X.b * X.ell - X.g) :=
    max_le_max le_rfl (by linarith only [hgamma])
  have hscaled := mul_le_mul_of_nonneg_right hmax heta
  have hdiv := div_le_div_of_nonneg_right hscaled htests.1.le
  dsimp only [G]
  linarith only [hdiv, hgamma, herror]
private theorem error_le_row_cap {A ell gamma u kappa good : ℝ}
    (hA : 0 < A) (hRR : 0 < (2 * ell - 1) * A + 3 * gamma)
    (hu : 0 < u) (hkappa : 0 ≤ kappa) (hgood0 : 0 ≤ good)
    (hmargin : u + kappa ≤ 1 - 2 * A)
    (hgood : (ell + (3 * gamma / A - (1 - ell))) * good ≤
      2 * ell * u - (ell + gamma - (1 + ell) * A)) :
    let theta := 3 * gamma / A - (1 - ell)
    let RP := ell + gamma - (1 + ell) * A
    let RR := (2 * ell - 1) * A + 3 * gamma
    kappa * max (ell - theta) 0 * good / u ≤
      max 0 (A - 3 * gamma) / RR * (1 - 2 * A - u) * max 0 (2 * ell - RP / u) := by
  let theta := 3 * gamma / A - (1 - ell)
  let RP := ell + gamma - (1 + ell) * A
  let RR := (2 * ell - 1) * A + 3 * gamma
  let T := A - 3 * gamma
  let r0 := 1 - 2 * A
  have hucap : u ≤ r0 := by dsimp only [r0]; linarith only [hmargin, hkappa]
  by_cases htau : 0 < ell - theta
  · have hTidentity : A * (ell - theta) = T := by
      dsimp only [theta, T]
      field_simp [hA.ne']
      ring
    have hT : 0 < T := hTidentity ▸ mul_pos hA htau
    have hRidentity : A * (ell + theta) = RR := by
      dsimp only [theta, RR]
      field_simp [hA.ne']
      ring
    have hgoodscaled := mul_le_mul_of_nonneg_left hgood hA.le
    have hRscaled := congrArg (fun x : ℝ => x * good) hRidentity
    have hgood' : RR * good ≤ A * (2 * ell * u - RP) := by
      dsimp only [theta, RP] at *
      nlinarith only [hgoodscaled, hRscaled]
    have hw : 0 ≤ 2 * ell * u - RP := by
      have hnonnegative : 0 ≤ A * (2 * ell * u - RP) :=
        (mul_nonneg hRR.le hgood0).trans hgood'
      exact (mul_nonneg_iff_of_pos_left hA).mp hnonnegative
    have hscaled := mul_le_mul_of_nonneg_left hgood' (mul_nonneg hkappa htau.le)
    have hTscaled := congrArg (fun x : ℝ => kappa * x * (2 * ell * u - RP)) hTidentity
    have hkpaid := mul_nonneg
      (show 0 ≤ r0 - u - kappa by dsimp only [r0]; linarith only [hmargin])
      (mul_nonneg hT.le hw)
    have hrow : kappa * (ell - theta) * good * RR ≤
        T * (r0 - u) * (2 * ell * u - RP) := by
      nlinarith only [hscaled, hTscaled, hkpaid]
    have hratio : kappa * (ell - theta) * good / u ≤
        T / RR * (r0 - u) * (2 * ell - RP / u) := by
      have heq : T / RR * (r0 - u) * (2 * ell - RP / u) =
          T * (r0 - u) * (2 * ell * u - RP) / (RR * u) := by
        field_simp [hRR.ne', hu.ne']
      rw [heq]
      apply (div_le_div_iff₀ hu (mul_pos hRR hu)).mpr
      have h := mul_le_mul_of_nonneg_right hrow hu.le
      nlinarith only [h]
    have heqrow : (2 * ell * u - RP) / u = 2 * ell - RP / u := by
      field_simp [hu.ne']
    have hrow0 : 0 ≤ 2 * ell - RP / u := by
      rw [← heqrow]
      exact div_nonneg hw hu.le
    change kappa * max (ell - theta) 0 * good / u ≤
      max 0 T / RR * (r0 - u) * max 0 (2 * ell - RP / u)
    rw [max_eq_left htau.le, max_eq_right hT.le, max_eq_right hrow0]
    exact hratio
  · change kappa * max (ell - theta) 0 * good / u ≤ _
    rw [max_eq_right (le_of_not_gt htau), mul_zero, zero_mul, zero_div]
    exact mul_nonneg
      (mul_nonneg (div_nonneg (le_max_left _ _) hRR.le)
        (show 0 ≤ 1 - 2 * A - u by linarith only [hucap]))
      (le_max_left _ _)
theorem actual_error_le {X : Point} {gamma kappa good : ℝ}
    (hA : 0 < X.A) (hell : 1 / 2 < X.ell) (hg : 0 < X.g) (hu : 0 < X.u)
    (hgamma : X.g ≤ gamma) (hkappa : 0 ≤ kappa) (hgood0 : 0 ≤ good)
    (hmargin : X.u + kappa ≤ X.r0)
    (hresource : (X.ell + (3 * gamma / X.A - X.de)) * good ≤
      2 * X.ell * X.u - (X.ell + gamma - (1 + X.ell) * X.A)) :
    kappa * max (X.ell - (3 * gamma / X.A - X.de)) 0 * good / X.u ≤ X.E := by
  have htheta : 3 * X.g / X.A - X.de ≤ 3 * gamma / X.A - X.de := by
    exact sub_le_sub_right
      (div_le_div_of_nonneg_right (by linarith only [hgamma]) hA.le) X.de
  have hscale := mul_le_mul_of_nonneg_right htheta hgood0
  have hresource0 : (X.ell + (3 * X.g / X.A - (1 - X.ell))) * good ≤
      2 * X.ell * X.u - (X.ell + X.g - (1 + X.ell) * X.A) := by
    change (X.ell + (3 * X.g / X.A - X.de)) * good ≤ _
    linarith only [hresource, hscale, hgamma]
  have hRR : 0 < (2 * X.ell - 1) * X.A + 3 * X.g := by
    have hcoef : 0 < 2 * X.ell - 1 := by linarith only [hell]
    positivity
  have hbound := error_le_row_cap hA hRR hu hkappa hgood0 hmargin hresource0
  dsimp only at hbound
  have hRP : X.ell + X.g - (1 + X.ell) * X.A = X.RP := by
    dsimp only [RP]
    ring
  rw [hRP] at hbound
  change kappa * max (X.ell - (3 * X.g / X.A - X.de)) 0 * good / X.u ≤ X.E at hbound
  have htau : max (X.ell - (3 * gamma / X.A - X.de)) 0 ≤
      max (X.ell - (3 * X.g / X.A - X.de)) 0 :=
    max_le_max (by linarith only [htheta]) le_rfl
  have hnum := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htau hkappa) hgood0
  exact (div_le_div_of_nonneg_right hnum hu.le).trans hbound
theorem actual_radius_le {X : Point} {gamma : ℝ}
    (hell : 0 < X.ell) (hgamma : X.g ≤ gamma) :
    min (1 - 3 * X.A + X.b)
      ((1 - X.u - 2 * X.ell * X.A - 3 * gamma) / X.ell) ≤ X.RC := by
  exact min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith only [hgamma]) hell.le)
end Erdos1017.MiddleE2LargeUniversal.Point
end
end
-- SelectedMiddleLargeUniversalPrice
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem middle_integrated_price_positive
    {A b gamma ell Ecap price chi R N n TB Zd : ℝ}
    (hell : 0 < ell) (hE : Ecap < gamma) (hN : 0 < N) (hNn : N < ell * n)
    (hchi : chi ≤ ell) (hZd : 0 ≤ Zd) (hstock : TB + Zd ≤ R * N)
    (hcopy : ell * ((A - b) * N - TB + gamma * n) ≤
      price * N + chi * Zd + ell * Ecap * n) :
    0 < price + ell * (R - A + b) - gamma + Ecap := by
  have hweighted : ell * TB + chi * Zd ≤ ell * R * N := by
    have hchiZd := mul_le_mul_of_nonneg_right hchi hZd
    have hpaid := mul_le_mul_of_nonneg_left hstock hell.le
    nlinarith only [hchiZd, hpaid]
  have hstrict := mul_lt_mul_of_pos_left hNn (sub_pos.mpr hE)
  have hcombined : (gamma - Ecap) * N <
      (price + ell * (R - A + b)) * N := by
    nlinarith only [hcopy, hweighted, hstrict]
  exact (mul_pos_iff_of_pos_right hN).mp (by nlinarith only [hcombined])
private theorem middle_coarse_price_endpoint
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell' : -m < 1)
    (theta R C ax j v b gamma ell : ℝ)
    (htheta : 0 ≤ theta) (hC : 0 ≤ C)
    (hpole : 0 < S.originalAtomMass r - R - C)
    (hDH : (∫ x in S.universalPartnerHoleRegion r p,
      S.universalRootDeficit r x ∂μ) < theta * (S.originalAtomMass r - R))
    (hax : ax ≤ R)
    (ha : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤ C)
    (hDmax : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalRootDeficit r x ≤ 1 - theta)
    (hell : 0 < ell) (hv : v ∈ Icc (0 : ℝ) ell)
    (hj : 0 ≤ j) (hjR : j ≤ R)
    (hzero : max (1 - 2 * theta) 0 * R < gamma) :
    let DH := ∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ
    let chi := if theta < 1 / 2 then
      DH * (1 - 2 * theta) / ((S.originalAtomMass r - R) * (1 - theta) - DH) else 0
    UniversalSignedPrice.priceFunction μ (S.universalPartnerHoleRegion r p)
      (S.universalPartnerHoleMissingMass r p) (S.universalRootDeficit r)
      (S.originalAtomMass r) b gamma theta ax j v ≤ v / ell *
        (max (b * ell - gamma) 0 *
          (μ.real (S.universalPartnerHoleRegion r p) / (S.originalAtomMass r - R - C)) +
            j * chi) := by
  let H := S.universalPartnerHoleRegion r p
  let a := S.universalPartnerHoleMissingMass r p
  let D := S.universalRootDeficit r
  let A := S.originalAtomMass r
  let DH := ∫ x in H, D x ∂μ
  let chi := if theta < 1 / 2 then
    DH * (1 - 2 * theta) / ((A - R) * (1 - theta) - DH) else 0
  have hk : 0 < A - R := by linarith only [hpole, hC]
  have hCk : C < A - R := by linarith only [hpole]
  have hCax : C < A - ax := by linarith only [hpole, hax]
  have hden : ∀ᵐ x ∂μ.restrict H, 0 < A - a x - ax := by
    filter_upwards [ha] with x hx
    dsimp only [a, A] at *
    linarith only [hpole, hax, hx]
  have hrec := S.integrable_hole_reciprocal r p ax C hCax ha
  have hdef := S.integrable_hole_positive_deficit_ratio r p theta ax C htheta hCax ha
  have hrecBound : (∫ x in H, 1 / (A - a x - ax) ∂μ) ≤
      μ.real H / (A - R - C) := by
    have hmono := integral_mono_ae hrec
      (integrable_const (μ := μ.restrict H) (1 / (A - R - C))) (by
        filter_upwards [ha] with x hx
        apply one_div_le_one_div_of_le hpole
        change S.universalPartnerHoleMissingMass r p x ≤ C at hx
        linarith only [hx, hax])
    rw [setIntegral_const, smul_eq_mul] at hmono
    simpa only [div_eq_mul_inv, one_mul] using hmono
  have hdefBound : (∫ x in H, max (D x - theta) 0 / (A - a x - ax) ∂μ) ≤ chi := by
    by_cases hhalf : theta < 1 / 2
    · simp only [chi, ite_eq_left hhalf]
      exact S.hole_positive_deficit_ratio_le_shared r p hpair hW hd hgap hell'
        theta R ax C htheta hhalf hk hDH hax hCk ha hDmax
    · have hzero := UniversalSignedPrice.nonpositive_deficit_integral_eq_zero
        μ H a D theta (A - ax) (le_of_not_gt hhalf) hDmax
      have hzero' : (∫ x in H, max (D x - theta) 0 / (A - a x - ax) ∂μ) = 0 := by
        convert hzero using 1
        congr 1
        funext x
        ring
      simp only [chi, ite_eq_right hhalf]
      exact hzero'.le
  have hpriceV := S.integrable_universalSignedPrice r p theta ax C j v b gamma
    htheta hj hCax ha
  have hpriceEll := S.integrable_universalSignedPrice r p theta ax C j ell b gamma
    htheta hj hCax ha
  have hpoint : ∀ᵐ x ∂μ.restrict H, D x ≤ 1 - theta ∧ 0 < A - a x - ax :=
    hDmax.and hden
  have hchord := UniversalSignedPrice.priceFunction_chord μ H a D A b gamma theta
    ax j R v ell hell hv hj hjR hzero hpoint hpriceV hpriceEll
  have hendpoint := UniversalSignedPrice.priceFunction_endpoint_le μ H a D A b gamma
    theta ax j ell (μ.real H / (A - R - C)) chi hj hden hpriceEll hrec hdef
    hrecBound hdefBound
  exact hchord.trans (mul_le_mul_of_nonneg_left hendpoint (div_nonneg hv.1 hell.le))
private theorem middle_deficit_coefficient_bound {theta k DH : ℝ}
    (hk : 0 < k) (hDHk : DH < theta * k) :
    (if theta < 1 / 2 then DH * (1 - 2 * theta) / (k * (1 - theta) - DH) else 0) ≤
      1 / 2 := by
  by_cases hhalf : theta < 1 / 2
  · rw [ite_eq_left hhalf]
    have hden : 0 < k * (1 - theta) - DH := by
      have hpaid := mul_pos hk (show 0 < 1 - 2 * theta by linarith only [hhalf])
      nlinarith only [hDHk, hpaid]
    have hbound : DH * (1 - 2 * theta) / (k * (1 - theta) - DH) ≤ theta := by
      apply (div_le_iff₀ hden).mpr
      have hpaid := mul_nonneg (sub_nonneg.mpr hDHk.le)
        (show 0 ≤ 1 - theta by linarith only [hhalf])
      nlinarith only [hpaid]
    exact hbound.trans hhalf.le
  · rw [ite_eq_right hhalf]
    norm_num
private theorem UniversalPhysicalPrimal.middle_signed_price_necessary
    (S : SelectedHighLowStructure W m) (Rec : S.ReverseRecovery) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) (hr : Rec.plateau = {p})
    (hu : 0 < μ.real (S.universalPartnerCommonRegion r p))
    (hucap : μ.real (S.universalPartnerCommonRegion r p) < 1 - 2 * S.originalAtomMass r)
    (hBpos : 0 < μ (S.universalNegativeRegion r p))
    (Rcap C Ecap : ℝ) (hC : 0 ≤ C)
    (hRcap : min (1 - 3 * S.originalAtomMass r + S.originalAtomMass p)
      ((1 - μ.real (S.universalPartnerCommonRegion r p) + 2 * m * S.originalAtomMass r -
        3 * (2 * (c - m * d) + m)) / (-m)) ≤ Rcap)
    (ha : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤ C)
    (hpole : 0 < S.originalAtomMass r - Rcap - C)
    (hDH : (∫ x in S.universalPartnerHoleRegion r p,
      S.universalRootDeficit r x ∂μ) <
        (3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)) *
          (S.originalAtomMass r - Rcap))
    (hzero : max (1 - 2 * (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
      (1 + m))) 0 * Rcap < 2 * (c - m * d) + m)
    (hErrBudget : μ.real (S.universalExtraHoleRegion r p) *
      max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m))) 0 *
        μ.real (S.universalGoodCommonRegion r p d c) /
          μ.real (S.universalPartnerCommonRegion r p) ≤ Ecap)
    (hE : Ecap < 2 * (c - m * d) + m) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let ell := -m
    let gamma := 2 * (c - m * d) + m
    0 < max (b * ell - gamma) 0 * μ.real (S.universalPartnerHoleRegion r p) /
      (A - Rcap - C) + ell * (Rcap - A + b) - gamma + Ecap := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let ell := -m
  let gamma := 2 * (c - m * d) + m
  let theta := 3 * gamma / A - (1 + m)
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalNegativeRegion r p
  let DH := ∫ x in H, S.universalRootDeficit r x ∂μ
  let chi := if theta < 1 / 2 then
    DH * (1 - 2 * theta) / ((A - Rcap) * (1 - theta) - DH) else 0
  let price := max (b * ell - gamma) 0 * (μ.real H / (A - Rcap - C))
  have htheta : 0 ≤ theta := by
    have hApos : 0 < A := by linarith only [hA]
    have hscaled : (1 + m) * A < 3 * gamma := by
      have hpositive := mul_pos hApos (show 0 < 1 + m by linarith only [hell.2])
      change 2 * A * (1 + m) < 3 * gamma at hmargin
      nlinarith only [hmargin, hpositive]
    have hdiv := (lt_div_iff₀ hApos).mpr hscaled
    dsimp only [theta]
    linarith only [hdiv]
  have hk : 0 < A - Rcap := by linarith only [hpole, hC]
  have hchi : chi ≤ ell := (middle_deficit_coefficient_bound hk hDH).trans
    (by linarith only [hell.1])
  have hactual := P.ae_negative_shared_hole_cap S r p hpair hW hd hgap hN hA hAhalf
    hell hmargin hucap
  have hcap : ∀ᵐ x ∂μ.restrict B,
      S.universalOwnMass x + S.universalGoodMissingMass r p d c x ≤ Rcap :=
    hactual.mono (fun _ hx => hx.trans hRcap)
  have hown : ∀ᵐ x ∂μ.restrict B, S.universalOwnMass x ≤ Rcap := by
    filter_upwards [hcap] with x hx
    linarith only [hx, S.universalGoodMissingMass_nonneg r p d c x]
  have halphaAE : ∀ᵐ x ∂μ.restrict B, C < A - S.universalOwnMass x := by
    filter_upwards [hown] with x hx
    linarith only [hpole, hx]
  have hrow := P.ae_universal_negative_price_row S r p hpair Rec hW hd hgap hN hA
    hAhalf hell hmargin hr hu hucap theta C htheta rfl ha halphaAE
  have hDmax := P.ae_hole_deficit_le_one_sub_threshold S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin
  have hnegative := S.ae_universalNegativeCharge_mem_Ioo r p hW hd hgap hN
  have hendpoint : ∀ᵐ x ∂μ.restrict B,
      UniversalSignedPrice.priceFunction μ H (S.universalPartnerHoleMissingMass r p)
        (S.universalRootDeficit r) A b gamma theta (S.universalOwnMass x)
        (S.universalGoodMissingMass r p d c x) (-S.rootChargeRow r x) ≤
          (-S.rootChargeRow r x) / ell *
            (price + S.universalGoodMissingMass r p d c x * chi) := by
    filter_upwards [hcap, hown, hnegative] with x hx hax hv
    have hj : S.universalGoodMissingMass r p d c x ≤ Rcap := by
      linarith only [hx, (S.universalOwnMass_mem_Icc x).1]
    exact middle_coarse_price_endpoint S r p hpair hW hd hgap hell.2 theta Rcap C
      (S.universalOwnMass x) (S.universalGoodMissingMass r p d c x) (-S.rootChargeRow r x)
      b gamma ell htheta hC hpole hDH hax ha hDmax
      (by linarith only [hell.1]) ⟨hv.1.le, hv.2.le⟩
      (S.universalGoodMissingMass_nonneg r p d c x) hj hzero
  have hpartner := P.ae_partner_copy_lower_row S r p hpair hW hd hgap hN hA hAhalf
    hell hmargin
  have hErr := P.integrable_universalExtraHoleCopyError S r p hpair Rec hW hd hgap hN
    hA hAhalf hell hmargin hr hu
  have hErrBound := P.ae_universalExtraHoleCopyError_le S r p hpair Rec hW hd hgap hN
    hA hAhalf hell hmargin hr hu
  have hErrAE : ∀ᵐ x ∂μ.restrict B, S.universalExtraHoleCopyError r p d c x ≤ Ecap := by
    filter_upwards [hErrBound] with x hx
    have hbound : S.universalExtraHoleCopyError r p d c x ≤
        μ.real (S.universalExtraHoleRegion r p) * max (ell - theta) 0 *
          μ.real (S.universalGoodCommonRegion r p d c) /
            μ.real (S.universalPartnerCommonRegion r p) := by
      convert hx.2 using 1
      dsimp only [ell, theta, gamma, A]
      ring
    exact hbound.trans hErrBudget
  have hpoint : ∀ᵐ x ∂μ.restrict B,
      (A - b) * (-S.rootChargeRow r x) -
        S.universalOwnMass x * (-S.rootChargeRow r x) + gamma ≤
          (price * (-S.rootChargeRow r x) +
            chi * ((-S.rootChargeRow r x) * S.universalGoodMissingMass r p d c x)) /
              ell + S.universalExtraHoleCopyError r p d c x := by
    filter_upwards [hpartner, hrow, hendpoint] with x hp hrw he
    have hfirst : (A - b) * (-S.rootChargeRow r x) -
        S.universalOwnMass x * (-S.rootChargeRow r x) + gamma ≤
          S.universalHoleChargeRow r p x := by
      change (A - b - S.universalOwnMass x) * (-S.rootChargeRow r x) + gamma ≤
        S.universalHoleChargeRow r p x at hp
      nlinarith only [hp]
    have hbound := (hfirst.trans hrw).trans
      (add_le_add_left he (S.universalExtraHoleCopyError r p d c x))
    convert hbound using 1
    ring
  have hjInt : IntegrableOn (fun x => -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x) B μ := by
    convert (S.integrable_universalWeightedGoodMissing r p d c).integrableOn using 1
    ext x
    ring
  have hcopy := UniversalSignedPrice.integrated_signed_copy B
    (fun x => -S.rootChargeRow r x) S.universalOwnMass
    (S.universalGoodMissingMass r p d c) (S.universalExtraHoleCopyError r p d c)
    A b gamma ell price chi (by linarith only [hell.1])
    ((S.integrable_universalNegativeCharge r).integrableOn)
    ((S.integrable_universalWeightedOwn r).integrableOn) hjInt hErr.1 hpoint
  have hswap : (∫ x in B, -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x ∂μ) =
      S.universalWeightedGoodMissingMoment r p d c := by
    change (∫ x in B, -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x ∂μ) =
      ∫ x in B, S.universalGoodMissingMass r p d c x * (-S.rootChargeRow r x) ∂μ
    congr 1
    funext x
    ring
  rw [hswap] at hcopy
  have hErrInt : (∫ x in B, S.universalExtraHoleCopyError r p d c x ∂μ) ≤
      Ecap * μ.real B := by
    have hmono := integral_mono_ae hErr.1
      (integrable_const (μ := μ.restrict B) Ecap) hErrAE
    rw [setIntegral_const, smul_eq_mul] at hmono
    simpa only [mul_comm] using hmono
  have hcopy' : ell * ((A - b) * S.universalNegativeChargeMass r p -
    S.universalWeightedOwnMoment r p + gamma * μ.real B) ≤
      price * S.universalNegativeChargeMass r p +
        chi * S.universalWeightedGoodMissingMoment r p d c + ell * Ecap * μ.real B := by
    have hscaled := mul_le_mul_of_nonneg_left hErrInt
      (show 0 ≤ ell by linarith only [hell.1])
    change ell * ((A - b) * S.universalNegativeChargeMass r p -
      S.universalWeightedOwnMoment r p + gamma * μ.real B) ≤
        price * S.universalNegativeChargeMass r p +
          chi * S.universalWeightedGoodMissingMoment r p d c +
            ell * (∫ x in B, S.universalExtraHoleCopyError r p d c x ∂μ) at hcopy
    nlinarith only [hcopy, hscaled]
  have hstock := S.universalWeightedHoleInventory_le r p d c Rcap hcap
  have hZd : 0 ≤ S.universalWeightedGoodMissingMoment r p d c := by
    apply integral_nonneg_of_ae
    filter_upwards [hnegative] with x hx
    exact mul_nonneg (S.universalGoodMissingMass_nonneg r p d c x) hx.1.le
  have hNpos := S.universalNegativeChargeMass_pos r p hW hd hgap hN hBpos
  have hNn := S.universalNegativeChargeMass_lt_multiplier_mass r p hW hd hgap hN hBpos
  have hpositive := middle_integrated_price_positive (by linarith only [hell.1]) hE
    hNpos hNn hchi hZd hstock hcopy'
  convert hpositive using 1
  dsimp only [price]
  ring
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem no_middle_large_universal_of_price_tests
    (S : SelectedHighLowStructure W m) (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1)
    (hnecessary : (S.middleLargeUniversalPoint r p q).Necessary)
    (htests : (S.middleLargeUniversalPoint r p q).PriceTests) : False := by
  let X := S.middleLargeUniversalPoint r p q
  let A := S.originalAtomMass r
  let gamma := 2 * (c - m * d) + m
  let H := S.universalPartnerHoleRegion r p
  let DH := ∫ x in H, S.universalRootDeficit r x ∂μ
  obtain ⟨P, _, hA, _, hm, hell45, hgamma, _, hyupper, hymax,
    _, _, _, _, hmargin⟩ :=
    S.middle_large_universal_initial_guards r p hpair hW hq hdq hgap hglobal hpeak huniv
  obtain ⟨Rec, hr, _, _, _, hstrict⟩ :=
    S.middle_large_universal_partner_recovery r p hpair hW hq hdq hgap hglobal
      hpeak huniv hA.1
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸
    Benchmark.e2_density_mem ⟨by linarith only [hq.1], hq.2.le⟩
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hycap : (1 - m - 4 * (c - m * d)) / (1 + m) < 369 / 1000 := by
    linarith only [hyupper, hymax]
  have hBpos := P.middle_large_universal_negative_region_pos_of_ratio S Rec r p hpair
    hW hd hgap hr hN hA.1 hA.2 hell45 hycap hmargin
  have hell : -m ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hell45.1], hell45.2⟩
  have hAhalf : A ≤ 1 / 2 := by linarith only [hA.2]
  have hApos : 0 < X.A := by change 0 < A; linarith only [hA.1]
  have hellEq : X.ell = -m := by
    change MiddleE2LargeUniversal.ellq q = -m
    rw [hm, neg_neg]
    rfl
  have hgEq : X.g = LowerE2Scalar.gapFloor q := by
    change MiddleE2LargeUniversal.gq q = LowerE2Scalar.gapFloor q
    simp only [MiddleE2LargeUniversal.gq, MiddleE2LargeUniversal.rq,
      LowerE2Scalar.gapFloor, LowerE2Scalar.denominator, pow_two]
  have hyEq : X.y = 9 * q / (2 * LowerE2Scalar.denominator q) := by
    change MiddleE2LargeUniversal.yq q = _
    simp only [MiddleE2LargeUniversal.yq, MiddleE2LargeUniversal.rq,
      LowerE2Scalar.denominator, pow_two]
  have hdeEq : X.de = 1 + m := by
    change 1 - X.ell = 1 + m
    rw [hellEq]
    ring
  have hgammaFloor : X.g ≤ gamma := by rw [hgEq]; exact hgamma.le
  have hgpos : 0 < X.g := by
    rw [hgEq]
    have hqpos : 0 < q := by linarith only [hq.1]
    unfold LowerE2Scalar.gapFloor LowerE2Scalar.denominator
    positivity
  have hdelta : 0 < 1 + m := by linarith only [hell.2]
  have hDH0 : 0 ≤ DH :=
    integral_nonneg (fun x => (S.universalRootDeficit_mem_Icc r x).1)
  have hbudget : DH ≤ X.de * X.p := by
    have hcap := S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN
    have hratio := (div_lt_iff₀ hdelta).mp hyupper
    rw [← hyEq] at hratio
    rw [hdeEq]
    dsimp only [MiddleE2LargeUniversal.Point.p]
    change DH ≤ (1 + m) * (X.y - μ.real (S.universalPartnerCommonRegion r p))
    change DH ≤ _ at hcap
    nlinarith only [hcap, hratio]
  have hlicenses := MiddleE2LargeUniversal.Point.actual_price_licenses hnecessary htests
    hApos hgammaFloor hDH0 hbudget
  dsimp only at hlicenses
  rw [hdeEq] at hlicenses
  obtain ⟨hpole, _, _, hDH, hzero⟩ := hlicenses
  have ⟨_, hu, _, _, _, hEgap, hG⟩ := htests
  have ⟨_, _, _, _, _, _, _, heta, _, _, hC, _⟩ := hnecessary
  have hCcap := S.ae_middle_large_universal_hole_missing_le_cap r p hpair hW hq hdq
    hgap hglobal hpeak huniv
  have hRcap := MiddleE2LargeUniversal.Point.actual_radius_le
    (show 0 < X.ell by rw [hellEq]; linarith only [hell.1]) hgammaFloor
  rw [hellEq] at hRcap
  have hRcap' : min (1 - 3 * S.originalAtomMass r + S.originalAtomMass p)
      ((1 - μ.real (S.universalPartnerCommonRegion r p) + 2 * m * S.originalAtomMass r -
        3 * gamma) / (-m)) ≤ X.RC := by
    convert hRcap using 1
    change min (1 - 3 * A + X.b) ((1 - X.u + 2 * m * A - 3 * gamma) / (-m)) =
      min (1 - 3 * A + X.b) ((1 - X.u - 2 * (-m) * A - 3 * gamma) / (-m))
    congr 1
    ring
  have hmassMargin : X.u + μ.real (S.universalExtraHoleRegion r p) ≤ X.r0 := by
    rw [S.universal_extra_hole_mass_eq r p hpair hW hd hgap hell.2]
    exact hstrict.le
  have hresource : (X.ell + (3 * gamma / X.A - X.de)) *
      μ.real (S.universalGoodCommonRegion r p d c) ≤
        2 * X.ell * X.u - (X.ell + gamma - (1 + X.ell) * X.A) := by
    rw [hellEq, hdeEq]
    have hresources := (S.universal_partner_common_good_resources r p hpair hW hd hgap hN).2
    convert hresources using 1 <;> dsimp only [gamma, X, middleLargeUniversalPoint]
    ring
  have herror := MiddleE2LargeUniversal.Point.actual_error_le hApos
    (show 1 / 2 < X.ell by rw [hellEq]; exact hell.1) hgpos hu hgammaFloor
    (measureReal_nonneg (μ := μ) (s := S.universalExtraHoleRegion r p))
    (measureReal_nonneg (μ := μ) (s := S.universalGoodCommonRegion r p d c))
    hmassMargin hresource
  rw [hellEq, hdeEq] at herror
  have hucap : μ.real (S.universalPartnerCommonRegion r p) < 1 - 2 * A := by
    have hnonneg : 0 ≤ μ.real H - μ.real (S.reverseCompulsorySource {p}) := by
      rw [← S.universal_extra_hole_mass_eq r p hpair hW hd hgap hell.2]
      exact measureReal_nonneg
    linarith only [hstrict, hnonneg]
  have hzero' : max (1 - 2 * (3 * gamma / A - (1 + m))) 0 * X.RC < gamma := by
    simpa only [X, A, middleLargeUniversalPoint, max_comm] using hzero
  have hE : X.E < gamma := by linarith only [hEgap, hgammaFloor]
  have hpositive := P.middle_signed_price_necessary S Rec r p hpair hW hd hgap hN
    hA.1 hAhalf hell hmargin hr hu hucap hBpos X.RC X.C X.E hC hRcap' hCcap
    hpole hDH hzero' herror hE
  have hmass : μ.real H = X.eta := by
    have hmass := S.universalPartner_regions_mass r p hpair.1
    dsimp only [MiddleE2LargeUniversal.Point.eta, X, middleLargeUniversalPoint, H]
    linarith only [hmass]
  have hbill := MiddleE2LargeUniversal.Point.actual_price_bill_le htests heta hgammaFloor
    (le_rfl : X.E ≤ X.E)
  rw [MiddleE2LargeUniversal.Point.price_pole_eq] at hbill
  rw [hmass] at hpositive
  have hpositive' : 0 < max 0 (X.b * X.ell - gamma) * X.eta / (X.A - X.RC - X.C) +
      X.ell * (X.RC - X.A + X.b) - gamma + X.E := by
    rw [hellEq]
    simpa only [X, middleLargeUniversalPoint, gamma, max_comm] using hpositive
  linarith only [hpositive', hbill, hG]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddleE2LargeUniversalCertificatePartition
section
noncomputable section
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint
private theorem seg_even_endpoint (width : ℤ) (i k : ℕ) :
    width * ((2 * i : ℕ) : ℤ) / ((2 ^ (k + 1) : ℕ) : ℤ) =
      width * (i : ℤ) / ((2 ^ k : ℕ) : ℤ) := by
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_succ]
  calc
    width * (2 * (i : ℤ)) / ((2 : ℤ) ^ k * 2) =
        (width * (i : ℤ)) * 2 / ((2 : ℤ) ^ k * 2) := by congr 1; ring
    _ = _ := Int.mul_ediv_mul_of_pos_left _ _ (by decide : (0 : ℤ) < 2)
theorem seg_split_cover (off width : ℤ) (i k : ℕ) {x : ℝ}
    (hx : SMem x (seg off width i k)) :
    SMem x (seg off width (2 * i) (k + 1)) ∨
      SMem x (seg off width (2 * i + 1) (k + 1)) := by
  have hlo : (seg off width (2 * i) (k + 1)).lo = (seg off width i k).lo := by
    change off + _ = off + _
    rw [seg_even_endpoint]
  have hhi : (seg off width (2 * i + 1) (k + 1)).hi = (seg off width i k).hi := by
    change off + width * (((2 * i + 1) + 1 : ℕ) : ℤ) / ((2 ^ (k + 1) : ℕ) : ℤ) = _
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, seg_even_endpoint]
    rfl
  have hmid : (seg off width (2 * i) (k + 1)).hi =
      (seg off width (2 * i + 1) (k + 1)).lo := rfl
  rcases le_total (x * (S : ℝ)) ((seg off width (2 * i) (k + 1)).hi : ℝ) with hm | hm
  · left
    constructor
    · rw [hlo]
      exact hx.1
    · exact hm
  · right
    constructor
    · rw [← hmid]
      exact hm
    · rw [hhi]
      exact hx.2
theorem seg_bounds (off width : ℤ) (i k : ℕ) (hw : 0 ≤ width) (hi : i < 2 ^ k) :
    off ≤ (seg off width i k).lo ∧ (seg off width i k).hi ≤ off + width := by
  have hD : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have hi' : (i : ℤ) + 1 ≤ ((2 ^ k : ℕ) : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt hi
  have hlo : 0 ≤ width * (i : ℤ) / ((2 ^ k : ℕ) : ℤ) :=
    Int.ediv_nonneg (mul_nonneg hw (Int.natCast_nonneg i)) hD.le
  have hhi : width * ((i : ℤ) + 1) / ((2 ^ k : ℕ) : ℤ) ≤ width :=
    Int.ediv_le_of_le_mul hD (mul_le_mul_of_nonneg_left hi' hw)
  constructor <;> dsimp only [seg] <;> omega
private theorem child_index_lt {i k : ℕ} (hi : i < 2 ^ k) :
    2 * i < 2 ^ (k + 1) ∧ 2 * i + 1 < 2 ^ (k + 1) := by
  rw [pow_succ]
  omega
namespace IBox
def Contains (B : IBox) (X : Point) : Prop :=
  SMem X.q B.qI ∧ SMem X.A B.AI ∧ SMem X.b B.bI ∧ SMem X.u B.uI
def Valid (B : IBox) : Prop :=
  B.iq < 2 ^ B.kq ∧ B.iA < 2 ^ B.kA ∧ B.ib < 2 ^ B.kb ∧ B.iu < 2 ^ B.ku
theorem root_valid : root.Valid := by norm_num [Valid, root]
theorem valid_split {B : IBox} (hB : B.Valid) : B.split.1.Valid ∧ B.split.2.Valid := by
  obtain ⟨hq, hA, hb, hu⟩ := hB
  obtain ⟨hql, hqr⟩ := child_index_lt hq
  obtain ⟨hAl, hAr⟩ := child_index_lt hA
  obtain ⟨hbl, hbr⟩ := child_index_lt hb
  obtain ⟨hul, hur⟩ := child_index_lt hu
  unfold split
  split_ifs
  · exact ⟨⟨hql, hA, hb, hu⟩, ⟨hqr, hA, hb, hu⟩⟩
  · exact ⟨⟨hq, hAl, hb, hu⟩, ⟨hq, hAr, hb, hu⟩⟩
  · exact ⟨⟨hq, hA, hbl, hu⟩, ⟨hq, hA, hbr, hu⟩⟩
  · exact ⟨⟨hq, hA, hb, hul⟩, ⟨hq, hA, hb, hur⟩⟩
theorem endpoint_bounds {B : IBox} (hB : B.Valid) :
    qOff ≤ B.qI.lo ∧ B.qI.hi ≤ qOff + qW ∧
      0 ≤ B.AI.lo ∧ B.AI.hi ≤ aOff + aW ∧
      0 ≤ B.bI.lo ∧ B.bI.hi ≤ bW ∧ 0 ≤ B.uI.lo ∧ B.uI.hi ≤ bW := by
  obtain ⟨hq, hA, hb, hu⟩ := hB
  have hqBounds := seg_bounds qOff qW B.iq B.kq (by norm_num [qW]) hq
  have hABounds := seg_bounds aOff aW B.iA B.kA (by norm_num [aW]) hA
  have hbBounds := seg_bounds 0 bW B.ib B.kb (by norm_num [bW]) hb
  have huBounds := seg_bounds 0 bW B.iu B.ku (by norm_num [bW]) hu
  refine ⟨hqBounds.1, hqBounds.2, ?_, hABounds.2, hbBounds.1, ?_, huBounds.1, ?_⟩
  · exact le_trans (by norm_num [aOff]) hABounds.1
  · simpa only [bI, zero_add] using hbBounds.2
  · simpa only [uI, zero_add] using huBounds.2
theorem split_cover {B : IBox} {X : Point} (hX : B.Contains X) :
    B.split.1.Contains X ∨ B.split.2.Contains X := by
  obtain ⟨hq, hA, hb, hu⟩ := hX
  unfold split
  split_ifs
  · rcases seg_split_cover qOff qW B.iq B.kq hq with h | h
    · exact Or.inl ⟨h, hA, hb, hu⟩
    · exact Or.inr ⟨h, hA, hb, hu⟩
  · rcases seg_split_cover aOff aW B.iA B.kA hA with h | h
    · exact Or.inl ⟨hq, h, hb, hu⟩
    · exact Or.inr ⟨hq, h, hb, hu⟩
  · rcases seg_split_cover 0 bW B.ib B.kb hb with h | h
    · exact Or.inl ⟨hq, hA, h, hu⟩
    · exact Or.inr ⟨hq, hA, h, hu⟩
  · rcases seg_split_cover 0 bW B.iu B.ku hu with h | h
    · exact Or.inl ⟨hq, hA, hb, h⟩
    · exact Or.inr ⟨hq, hA, hb, h⟩
theorem root_contains {X : Point} (hX : X.InBox) : root.Contains X := by
  obtain ⟨hqlo, hqhi, hAlo, hAhi, hblo, hbhi, hulo, huhi⟩ := hX
  norm_num [Contains, SMem, qI, AI, bI, uI, root, seg, qOff, qW, aOff, aW, bW, S]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith only [hqlo, hqhi, hAlo, hAhi, hblo, hbhi, hulo, huhi]
end IBox
end Erdos1017.MiddleE2LargeUniversal.FixedPoint
end
end
-- MiddleE2LargeUniversalCertificateContraction
section
noncomputable section
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint
private theorem mem_narrowHi {x y : ℝ} {a c : FI}
    (hx : SMem x a) (hy : SMem y c) (hxy : x ≤ y) :
    SMem x (narrowHi a c) := by
  refine ⟨hx.1, ?_⟩
  change x * S ≤ ((min a.hi c.hi : ℤ) : ℝ)
  rw [Int.cast_min]
  exact le_min hx.2 ((mul_le_mul_of_nonneg_right hxy S_posR.le).trans hy.2)
private theorem mem_narrowLo {x y : ℝ} {a c : FI}
    (hx : SMem x a) (hy : SMem y c) (hyx : y ≤ x) :
    SMem x (narrowLo a c) := by
  refine ⟨?_, hx.2⟩
  change ((max a.lo c.lo : ℤ) : ℝ) ≤ x * S
  rw [Int.cast_max]
  exact max_le hx.1 (hy.1.trans (mul_le_mul_of_nonneg_right hyx S_posR.le))
theorem cA_sound {P : Point} {q A b : FI} (hN : P.Necessary)
    (hA : SMem P.A A) (hb : SMem P.b b) (hy : SMem P.y (yB q)) :
    SMem P.A (cA q A b) := by
  have h1 := mem_narrowHi hA hy hN.1
  have h3 := mem_fdivn 3 (by decide) (mem_fadd (mem_fint 1) hb)
  norm_num only [Int.cast_one, Nat.cast_ofNat] at h3
  have h2 := mem_narrowHi h1 h3 (show P.A ≤ (1 + P.b) / 3 by linarith [hN.2.1])
  have hdiv2 := mem_fdivn 2 (by decide) (mem_fsub (mem_fint 1) hb)
  exact mem_narrowHi h2 hdiv2 (by have := hN.2.2.1; unfold Point.r0 at this; linarith)
theorem cb_sound {P : Point} {q A b : FI} (hN : P.Necessary)
    (hA : SMem P.A A) (hb : SMem P.b b) (hK : SMem P.K (KB q)) :
    SMem P.b (cb q A b) := by
  have hlo := mem_fsub (mem_fnsmul 3 hA) (mem_fint 1)
  have h1 := mem_narrowLo hb hlo (by simpa using hN.2.1)
  have hhi := mem_fsub (mem_fint 1) (mem_fnsmul 2 hA)
  have h2 := mem_narrowHi h1 hhi (by simpa [Point.r0] using hN.2.2.1)
  exact mem_narrowHi h2 (mem_fsub hA hK) hN.2.2.2.1
theorem cu_sound {P : Point} {q A u : FI} (hN : P.Necessary)
    (hA : SMem P.A A) (hu : SMem P.u u) (hl : SMem P.ell (ellB q))
    (hg : SMem P.g (gB q)) (hRP : SMem P.RP (RPB q A))
    (hell : 0 < (ellB q).lo) : SMem P.u (cu q A u) := by
  have hellR : 0 < P.ell := hl.pos_of_lo hell
  have hden : 0 < (fnsmul 2 (ellB q)).lo := by
    change 0 < (2 : ℤ) * (ellB q).lo
    positivity
  have hrow := mem_fdiv hRP (mem_fnsmul 2 hl) hden
  have h1 := mem_narrowLo hu hrow (by
    apply (div_le_iff₀ (show 0 < 2 * P.ell by positivity)).mpr
    nlinarith only [hN.2.2.2.2.1])
  have hhi := mem_fsub (mem_fint 1) (mem_fnsmul 2 hA)
  have h2 := mem_narrowHi h1 hhi (by simpa [Point.r0] using hN.2.2.2.2.2.1)
  have hlast := mem_fsub (mem_fsub (mem_fint 1) (mem_fnsmul 2 (mem_fmul hl hA)))
    (mem_fnsmul 3 hg)
  exact mem_narrowHi h2 hlast (by simpa only [Nat.cast_ofNat, Int.cast_one, mul_assoc]
    using hN.2.2.2.2.2.2.1)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint
end
end
-- MiddleE2LargeUniversalCertificateSound
section
noncomputable section
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint
private def val (n : ℤ) : ℝ := n / (S : ℝ)
private theorem mem_bounds {x : ℝ} {a : FI} (h : SMem x a) :
    val a.lo ≤ x ∧ x ≤ val a.hi := by
  exact ⟨(div_le_iff₀ S_posR).mpr h.1, (le_div_iff₀ S_posR).mpr h.2⟩
private theorem span_mem {x y z : ℝ} {a b : FI} (hx : SMem x a) (hy : SMem y b)
    (hxz : x ≤ z) (hzy : z ≤ y) : SMem z ⟨a.lo, b.hi⟩ :=
  ⟨hx.1.trans (mul_le_mul_of_nonneg_right hxz S_posR.le),
    (mul_le_mul_of_nonneg_right hzy S_posR.le).trans hy.2⟩
private theorem mem_rAt (Q : ℤ) : SMem (rq (val Q)) (rAt Q) := by
  simpa [rAt, rq, val] using
    mem_fadd (mem_fadd (mem_fint 1) (mem_fnsmul 7 (mem_fpt Q)))
      (mem_fmul (mem_fpt Q) (mem_fpt Q))
private theorem at_guards {Q : ℤ} (h : atOK Q = true) :
    0 < (fadd (fint 2) (fpt Q)).lo ∧ 0 < (fnsmul 2 (rAt Q)).lo ∧
      0 < (rAt Q).lo := by
  simpa only [atOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
private theorem mem_ellAt {Q : ℤ} (h : atOK Q = true) :
    SMem (ellq (val Q)) (ellAt Q) := by
  simpa [ellAt, ellq, val] using mem_fdiv
    (mem_fsub (mem_fint 2) (mem_fpt Q)) (mem_fadd (mem_fint 2) (mem_fpt Q))
    (at_guards h).1
private theorem mem_gAt {Q : ℤ} (h : atOK Q = true) :
    SMem (gq (val Q)) (gAt Q) := by
  simpa [gAt, gq, val] using mem_fdiv
    (mem_fmul (mem_fpt Q) (mem_fadd (mem_fint 1) (mem_fnsmul 2 (mem_fpt Q))))
    (mem_fnsmul 2 (mem_rAt Q)) (at_guards h).2.1
private theorem mem_yAt {Q : ℤ} (h : atOK Q = true) :
    SMem (yq (val Q)) (yAt Q) := by
  simpa [yAt, yq, val] using mem_fdiv (mem_fnsmul 9 (mem_fpt Q))
    (mem_fnsmul 2 (mem_rAt Q)) (at_guards h).2.1
private theorem mem_f1At {Q : ℤ} (h : atOK Q = true) :
    SMem (f1q (val Q)) (f1At Q) := by
  simpa [f1At, f1q, val] using mem_fdiv (mem_fadd (mem_fpt Q) (mem_fint 2))
    (mem_rAt Q) (at_guards h).2.2
private theorem mem_f2At {Q : ℤ} (h : atOK Q = true) :
    SMem (f2q (val Q)) (f2At Q) := by
  simpa [f2At, f2q, val] using mem_fdiv (mem_fpt Q) (mem_rAt Q) (at_guards h).2.2
private theorem mem_pAt (Q : ℤ) : SMem (pq (val Q)) (pAt Q) := by
  simpa [pAt, pq, val, mul_assoc] using
    mem_fadd (mem_fadd (mem_fint 1) (mem_fnsmul 4 (mem_fpt Q)))
      (mem_fnsmul 13 (mem_fmul (mem_fpt Q) (mem_fpt Q)))
private theorem mem_rpAt {Q : ℤ} (h : atOK Q = true) (A : ℤ) :
    SMem (rpq (val Q) (val A)) (rpAt Q A) := by
  simpa [rpAt, rpq, val] using
    mem_fadd (mem_fsub (mem_fmul (mem_ellAt h) (mem_fsub (mem_fint 1) (mem_fpt A)))
      (mem_fpt A)) (mem_gAt h)
private theorem mem_surAt {Q : ℤ} (h : atOK Q = true) (A : ℤ) :
    SMem (surq (val A) (val Q)) (surAt Q A) := by
  simpa [surAt, surq, deq, val] using mem_fsub
    (mem_fdivn 3 (by decide) (mem_fsub (mem_fadd (mem_fint (-1))
      (mem_fnsmul 6 (mem_fpt A))) (mem_fmul
      (mem_fsub (mem_fint 8) (mem_fnsmul 3 (mem_fsub (mem_fint 1) (mem_ellAt h))))
      (mem_fsq (mem_fpt A))))) (mem_gAt h)
private structure Params (P : Point) (q : FI) : Prop where
  qmem : SMem P.q q
  lo_window : QWindow (val q.lo)
  hi_window : QWindow (val q.hi)
  lo_ok : atOK q.lo = true
  hi_ok : atOK q.hi = true
private theorem Params.window {P : Point} {q : FI} (c : Params P q) : QWindow P.q :=
  ⟨c.lo_window.1.trans (mem_bounds c.qmem).1,
    (mem_bounds c.qmem).2.trans c.hi_window.2⟩
private theorem Params.ell {P : Point} {q : FI} (c : Params P q) :
    SMem P.ell (ellB q) := by
  exact span_mem (mem_ellAt c.hi_ok) (mem_ellAt c.lo_ok)
    (ellq_anti (by linarith [c.window.1]) (mem_bounds c.qmem).2)
    (ellq_anti (by linarith [c.lo_window.1]) (mem_bounds c.qmem).1)
private theorem Params.de {P : Point} {q : FI} (c : Params P q) :
    SMem P.de (deB q) := by
  simpa only [deB, Point.de, deq, Point.ell, Int.cast_one] using mem_fsub (mem_fint 1) c.ell
private theorem Params.g {P : Point} {q : FI} (c : Params P q) : SMem P.g (gB q) :=
  span_mem (mem_gAt c.lo_ok) (mem_gAt c.hi_ok)
    (gq_mono (by linarith [c.lo_window.1]) (mem_bounds c.qmem).1)
    (gq_mono (by linarith [c.window.1]) (mem_bounds c.qmem).2)
private theorem Params.y {P : Point} {q : FI} (c : Params P q) : SMem P.y (yB q) :=
  span_mem (mem_yAt c.lo_ok) (mem_yAt c.hi_ok)
    (yq_mono (by linarith [c.lo_window.1]) (mem_bounds c.qmem).1 (by linarith [c.window.2]))
    (yq_mono (by linarith [c.window.1]) (mem_bounds c.qmem).2 (by linarith [c.hi_window.2]))
private theorem Params.f1 {P : Point} {q : FI} (c : Params P q) :
    SMem (f1q P.q) (f1B q) :=
  span_mem (mem_f1At c.hi_ok) (mem_f1At c.lo_ok)
    (f1q_anti (by linarith [c.window.1]) (mem_bounds c.qmem).2)
    (f1q_anti (by linarith [c.lo_window.1]) (mem_bounds c.qmem).1)
private theorem Params.f2 {P : Point} {q : FI} (c : Params P q) :
    SMem (f2q P.q) (f2B q) :=
  span_mem (mem_f2At c.lo_ok) (mem_f2At c.hi_ok)
    (f2q_mono (by linarith [c.lo_window.1]) (mem_bounds c.qmem).1 (by linarith [c.window.2]))
    (f2q_mono (by linarith [c.window.1]) (mem_bounds c.qmem).2 (by linarith [c.hi_window.2]))
private theorem Params.poly {P : Point} {q : FI} (c : Params P q) :
    SMem (pq P.q) (pB q) :=
  span_mem (mem_pAt q.lo) (mem_pAt q.hi)
    (pq_mono (by linarith [c.lo_window.1]) (mem_bounds c.qmem).1)
    (pq_mono (by linarith [c.window.1]) (mem_bounds c.qmem).2)
private theorem Params.h {P : Point} {q : FI} (c : Params P q) : SMem P.h (hB q) := by
  exact (mem_fdivn 8 (by decide) (mem_fmul (mem_fmul c.f1 c.f1) c.poly)).of_eq
    (hq_eq (by linarith [c.window.1])).symm
private theorem Params.K {P : Point} {q : FI} (c : Params P q) : SMem P.K (KB q) := by
  apply (mem_fmul (mem_frat 9 4 (by decide)) (mem_fmul (mem_fmul c.f2 c.f2)
    (mem_fsub (mem_fint 1) (mem_fmul c.qmem c.qmem)))).of_eq
  rw [Point.K, kq_eq (by linarith [c.window.1])]
  push_cast
  ring
private theorem Params.RP {P : Point} {q A : FI} (c : Params P q)
    (hA : SMem P.A A) (hP : P.InBox) : SMem P.RP (RPB q A) := by
  apply span_mem (mem_rpAt c.hi_ok A.hi) (mem_rpAt c.lo_ok A.lo)
  · exact (rpq_anti_A c.hi_window (mem_bounds hA).2).trans
      (rpq_anti_q c.window c.hi_window (mem_bounds c.qmem).2 hP.2.2.2.1)
  · exact (rpq_anti_q c.lo_window c.window (mem_bounds c.qmem).1 hP.2.2.2.1).trans
      (rpq_anti_A c.lo_window (mem_bounds hA).1)
private theorem Params.sur {P : Point} {q A : FI} (c : Params P q)
    (hA : SMem P.A A) (hP : P.InBox)
    (hlo : 0 ≤ val A.lo) (hhi : val A.hi ≤ 369 / 1000) :
    SMem (surq P.A P.q) (surB q A) := by
  have hPA : 0 ≤ P.A := by linarith [hP.2.2.1]
  apply span_mem (mem_surAt c.hi_ok A.lo) (mem_surAt c.lo_ok A.hi)
  · exact (surq_mono_A c.hi_window hlo (mem_bounds hA).1 hP.2.2.2.1).trans
      (surq_anti_q c.window c.hi_window (mem_bounds c.qmem).2 hPA hP.2.2.2.1)
  · exact (surq_anti_q c.lo_window c.window (mem_bounds c.qmem).1 hPA hP.2.2.2.1).trans
      (surq_mono_A c.lo_window hPA (mem_bounds hA).2 hhi)
private structure Ctx (P : Point) (q A b u : FI) : Prop where
  params : Params P q
  hA : SMem P.A A
  hb : SMem P.b b
  hu : SMem P.u u
  box : P.InBox
  nec : P.Necessary
  Alo : 0 ≤ val A.lo
  Ahi : val A.hi ≤ 369 / 1000
private theorem fnsmul_lo_pos (n : ℕ) (hn : 0 < n) {a : FI} (ha : 0 < a.lo) :
    0 < (fnsmul n a).lo := mul_pos (by exact_mod_cast hn) ha
section Enclosures
variable {P : Point} {q A b u : FI}
private theorem Ctx.eta (c : Ctx P q A b u) : SMem P.eta (etaF A b u) := by
  simpa only [Point.eta, etaF, Int.cast_one] using
    mem_fsub (mem_fsub (mem_fsub (mem_fint 1) c.hA) c.hb) c.hu
private theorem Ctx.r0 (c : Ctx P q A b u) : SMem P.r0 (r0F A) := by
  simpa only [Point.r0, r0F, Int.cast_one, Nat.cast_ofNat] using
    mem_fsub (mem_fint 1) (mem_fnsmul 2 c.hA)
private theorem Ctx.RC (c : Ctx P q A b u) (hl : 0 < (ellB q).lo) :
    SMem P.RC (RCF q A b u) := by
  simpa only [Point.RC, RCF, Int.cast_one, Nat.cast_ofNat, mul_assoc] using
    mem_fmin (mem_fadd (mem_fsub (mem_fint 1) (mem_fnsmul 3 c.hA)) c.hb)
      (mem_fdiv (mem_fsub (mem_fsub (mem_fsub (mem_fint 1) c.hu)
        (mem_fnsmul 2 (mem_fmul c.params.ell c.hA))) (mem_fnsmul 3 c.params.g))
        c.params.ell hl)
private theorem Ctx.sden (c : Ctx P q A b u) : SMem (1 / 5 - P.de) (sdenF q) := by
  simpa [sdenF] using mem_fsub (mem_frat 1 5 (by decide)) c.params.de
private theorem Ctx.sc (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem P.sc (scF q A) := by
  exact mem_fdiv (c.params.sur c.hA c.box c.Alo c.Ahi) c.sden hs
private theorem Ctx.T (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem P.T (TF q A) := mem_fsqrt (c.sc hs)
private theorem Ctx.C (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem P.C (CF q A b) :=
  mem_fmin (mem_fmin (mem_fsub c.r0 c.hb) (mem_fsub (mem_fsub c.hA c.hb) c.params.K))
    (mem_fsub (c.T hs) c.hb)
private theorem Ctx.Q (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem P.Q (QF q A b u) := by
  simpa only [Point.Q, QF, Nat.cast_ofNat, mul_assoc] using
    mem_fmin (mem_fmin (mem_fmul (c.C hs) c.eta) (mem_fsq c.eta))
      (mem_fsub (mem_fsub (mem_fsub c.params.h (mem_fsq c.hA)) (mem_fsq c.hb))
        (mem_fnsmul 2 (mem_fmul c.hb c.eta)))
private theorem Ctx.p (c : Ctx P q A b u) : SMem P.p (pF q u) := mem_fsub c.params.y c.hu
private theorem Ctx.lp0 (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem (P.p - min (P.eta / 2) (P.eta - P.C)) (lp0F q A b u) :=
  mem_fsub c.p (mem_fmin (mem_fdivn 2 (by decide) c.eta) (mem_fsub c.eta (c.C hs)))
private theorem Ctx.v (c : Ctx P q A b u) : SMem P.v (vF q u) := by
  simpa only [Point.v, vF, Int.cast_one, Nat.cast_ofNat] using
    mem_fsub (mem_fsub (mem_fint 1) (mem_fnsmul 2 c.params.h)) c.hu
private theorem Ctx.gap (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem P.gap (gapF q A u) := by
  simpa only [Point.gap, gapF, Int.cast_one, Nat.cast_ofNat] using
    mem_fmax (mem_fmax (mem_fsub c.hA c.hu)
      (mem_fadd (mem_fsub (mem_fsub (mem_fint 1) (mem_fnsmul 2 c.hA)) c.hu) c.params.K))
      (mem_fsub (mem_fsub (mem_fsub (mem_fint 1) c.hA) c.hu) (c.T hs))
private theorem Ctx.t0 (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo)
    (hv : 0 < (vF q u).lo) : SMem P.t0 (t0F q A u) := by
  simpa only [Point.t0, t0F, Int.cast_zero, Nat.cast_ofNat] using
    mem_fdiv (mem_fmax (mem_fint 0) (c.gap hs)) (mem_fnsmul 3 c.v)
      (fnsmul_lo_pos 3 (by decide) hv)
private theorem Ctx.lpf (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo)
    (hv : 0 < (vF q u).lo) : SMem P.lpf (lpfF q A b u) := by
  simpa only [Point.lpf, lpfF, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat] using
    mem_fmin (mem_fdivn 2 (by decide) c.eta) (mem_fadd (c.gap hs)
      (mem_fmul (mem_fsub c.eta (mem_fnsmul 2 (c.gap hs)))
        (mem_fmin (mem_frat 1 2 (by decide)) (c.t0 hs hv))))
private theorem Ctx.den (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem P.den (denF q A b u) := mem_fsub (mem_fnsmul 2 (c.gap hs)) c.eta
private theorem Ctx.dgap (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) :
    SMem P.dgap (dgapF q A) := by
  simpa only [Point.dgap, dgapF, Int.cast_one, Nat.cast_ofNat] using
    mem_fmax (mem_fmax (mem_fsub c.hA c.params.y)
      (mem_fadd (mem_fsub (mem_fsub (mem_fint 1) (mem_fnsmul 2 c.hA)) c.params.y) c.params.K))
      (mem_fsub (mem_fsub (mem_fsub (mem_fint 1) c.hA) (c.T hs)) c.params.y)
private theorem Ctx.tf_lower (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo)
    (hv : 0 < (vF q u).lo) : (tfLo q A b u : ℝ) ≤ P.tf * S := by
  have ht0 := c.t0 hs hv
  unfold tfLo Point.tf
  split_ifs with h1 h2 h2
  · simpa only [Int.cast_zero] using
      (mem_fmax ht0 (mem_fmax (mem_fint 0) (mem_fdiv (c.dgap hs) (c.den hs) h1))).1
  · exact absurd ((c.den hs).pos_of_lo h1) h2
  · exact ht0.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) S_posR.le)
  · exact ht0.1
private theorem Ctx.joint_lower (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo)
    (hv : 0 < (vF q u).lo) : (jointLo q A b u : ℝ) ≤ P.joint * S := by
  have hw := mem_fsub (mem_fsub (mem_fsub (mem_fint 1) c.hA) c.hb) c.params.y
  have hx := mem_fsub (mem_fsq hw) (mem_fmul (mem_fsub c.params.y c.hA) c.p)
  have ht := c.tf_lower hs hv
  have hQ := c.Q hs
  have hQ0 : 0 ≤ P.Q := c.nec.2.2.2.2.2.2.2.2.2.2.2.1
  have hfactor : max 0 (1 - 2 * P.tf) * S ≤ (max 0 (S - 2 * tfLo q A b u) : ℤ) := by
    push_cast
    rw [max_mul_of_nonneg _ _ S_posR.le, zero_mul]
    apply max_le_max le_rfl
    nlinarith
  have hf0 : 0 ≤ max 0 (1 - 2 * P.tf) * (S : ℝ) :=
    mul_nonneg (le_max_left _ _) S_posR.le
  have hprod := mul_le_mul hfactor hQ.2 (mul_nonneg hQ0 S_posR.le) (hf0.trans hfactor)
  have hce := le_ce (n := max 0 (S - 2 * tfLo q A b u) * (QF q A b u).hi) S_pos
  have hprod' : max 0 (1 - 2 * P.tf) * P.Q * S ≤
      (ce (max 0 (S - 2 * tfLo q A b u) * (QF q A b u).hi) S : ℝ) := by
    apply le_trans _ hce
    rw [le_div_iff₀ S_posR]
    push_cast at hprod ⊢
    nlinarith only [hprod]
  unfold jointLo
  push_cast
  change _ ≤ ((1 - P.A - P.b - P.y) ^ 2 - (P.y - P.A) * P.p -
    max 0 (1 - 2 * P.tf) * P.Q) * S
  norm_num only [Int.cast_one] at hx
  linarith [hx.1]
private theorem Ctx.pole (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo)
    (hl : 0 < (ellB q).lo) : SMem P.pole (poleF q A b u) := by
  simpa only [Point.pole, poleF, Nat.cast_ofNat, Int.cast_one, Int.cast_ofNat] using
    mem_fmax (mem_fmax (mem_fsub (mem_fsub (mem_fadd (mem_fnsmul 3 c.hA) c.hb)
      (mem_fint 1)) (c.RC hl)) (mem_fsub (mem_fadd c.hb c.params.K) (c.RC hl)))
      (mem_fmax (mem_fsub (mem_fsub (mem_fadd c.hA c.hb) (c.T hs)) (c.RC hl))
        (mem_fsub (mem_fnsmul 6 c.hA) (mem_fint 2)))
private theorem Ctx.eden (c : Ctx P q A b u) :
    SMem ((2 * P.ell - 1) * P.A + 3 * P.g) (edenF q A) := by
  simpa only [edenF, Nat.cast_ofNat, Int.cast_one] using
    mem_fadd (mem_fmul (mem_fsub (mem_fnsmul 2 c.params.ell) (mem_fint 1)) c.hA)
      (mem_fnsmul 3 c.params.g)
private theorem Ctx.theta (c : Ctx P q A b u) (hA : 0 < A.lo) :
    SMem P.theta (thetaF q A) :=
  mem_fsub (mem_fdiv (mem_fnsmul 3 c.params.g) c.hA hA) c.params.de
private theorem Ctx.moment (c : Ctx P q A b u) (hA : 0 < A.lo) (hl : 0 < (ellB q).lo) :
    SMem P.moment (momentF q A b u) :=
  mem_fsub (mem_fmul (c.theta hA) (mem_fsub c.hA (c.RC hl))) (mem_fmul c.params.de c.p)
private theorem Ctx.zeroprice (c : Ctx P q A b u) (hA : 0 < A.lo) (hl : 0 < (ellB q).lo) :
    SMem P.zeroprice (zeropriceF q A b u) := by
  simpa only [Point.zeroprice, zeropriceF, Int.cast_zero, Int.cast_one, Nat.cast_ofNat] using
    mem_fsub c.params.g (mem_fmul (mem_fmax (mem_fint 0)
      (mem_fsub (mem_fint 1) (mem_fnsmul 2 (c.theta hA)))) (c.RC hl))
private theorem Ctx.E (c : Ctx P q A b u) (he : 0 < (edenF q A).lo) (hu : 0 < u.lo) :
    SMem P.E (EF q A b u) := by
  simpa only [Point.E, EF, Int.cast_zero, Nat.cast_ofNat] using
    mem_fmul (mem_fmul (mem_fdiv (mem_fmax (mem_fint 0)
      (mem_fsub c.hA (mem_fnsmul 3 c.params.g))) c.eden he) (mem_fsub c.r0 c.hu))
      (mem_fmax (mem_fint 0) (mem_fsub (mem_fnsmul 2 c.params.ell)
        (mem_fdiv (c.params.RP c.hA c.box) c.hu hu)))
private theorem Ctx.G (c : Ctx P q A b u) (hs : 0 < (sdenF q).lo) (hl : 0 < (ellB q).lo)
    (hp : 0 < (poleF q A b u).lo) (he : 0 < (edenF q A).lo) (hu : 0 < u.lo) :
    SMem P.G (GF q A b u) := by
  simpa only [Point.G, GF, Int.cast_zero] using mem_fadd
    (mem_fsub (mem_fadd (mem_fdiv (mem_fmul (mem_fmax (mem_fint 0)
      (mem_fsub (mem_fmul c.hb c.params.ell) c.params.g)) c.eta) (c.pole hs hl) hp)
      (mem_fmul c.params.ell (mem_fadd (mem_fsub (c.RC hl) c.hA) c.hb))) c.params.g)
    (c.E he hu)
end Enclosures
section LeafTests
variable {P : Point} {q A b u : FI}
private theorem necFail_false (c : Ctx P q A b u) (hl : 0 < (ellB q).lo)
    (hs : 0 < (sdenF q).lo) : necFail q A b u ≠ true := by
  intro hf
  obtain ⟨nAy, _, nbr, _, nRP, nur, _, neta, nRC, nsc, nC, nQ, nlp0, nv, nlp1, njoint⟩ := c.nec
  simp only [necFail, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | ⟨hv, h⟩ | ⟨hv, h⟩
  · have := (mem_fsub c.params.y c.hA).neg_of_hi h
    linarith
  · have := c.eta.neg_of_hi h
    linarith
  · have := (mem_fsub c.r0 c.hb).neg_of_hi h
    linarith
  · have := (mem_fsub c.r0 c.hu).neg_of_hi h
    linarith
  · have hh := (mem_fsub (mem_fnsmul 2 (mem_fmul c.params.ell c.hu))
      (c.params.RP c.hA c.box)).neg_of_hi h
    norm_num only [Nat.cast_ofNat] at hh
    nlinarith
  · have := (c.RC hl).neg_of_hi h
    linarith
  · have := (c.sc hs).neg_of_hi h
    linarith
  · have := (c.C hs).neg_of_hi h
    linarith
  · have := (c.Q hs).neg_of_hi h
    linarith
  · have := (c.lp0 hs).neg_of_hi h
    linarith
  · have := c.v.nonpos_of_hi h
    linarith
  · have := (mem_fsub c.p (c.lpf hs hv)).neg_of_hi h
    linarith
  · have hh : (0 : ℝ) < jointLo q A b u := by exact_mod_cast h
    have hj := c.joint_lower hs hv
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg njoint S_posR.le
    linarith
private theorem priceOK_sound (c : Ctx P q A b u) (hl : 0 < (ellB q).lo)
    (hs : 0 < (sdenF q).lo) (h : priceOK q A b u = true) : P.PriceTests := by
  simp only [priceOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hp, hu, hRP, he, hA, hm, hz, hE, hG⟩ := h
  exact ⟨(c.pole hs hl).pos_of_lo hp, c.hu.pos_of_lo hu,
    (c.params.RP c.hA c.box).pos_of_lo hRP, (c.moment hA hl).pos_of_lo hm,
    (c.zeroprice hA hl).pos_of_lo hz,
    (mem_fsub c.params.g (c.E he hu)).pos_of_lo hE, (c.G hs hl hp he hu).neg_of_hi hG⟩
private theorem tests_sound (c : Ctx P q A b u) (h : tests q A b u = true) :
    P.PriceTests := by
  simp only [tests, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hs⟩, hf | hp⟩ := h
  · exact False.elim (necFail_false c hl hs hf)
  · exact priceOK_sound c hl hs hp
private theorem empty_false {x : ℝ} {a : FI} (hx : SMem x a) : empty a ≠ true := by
  intro h
  exact not_lt.mpr hx.le (of_decide_eq_true h)
end LeafTests
private theorem cA_hi_le (q A b : FI) : (cA q A b).hi ≤ A.hi :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
private theorem contracted_context {P : Point} {q A b u : FI} (c : Ctx P q A b u)
    (hl : 0 < (ellB q).lo) :
    Ctx P q (cA q A b) (cb q (cA q A b) b) (cu q (cA q A b) u) := by
  have hA := cA_sound c.nec c.hA c.hb c.params.y
  have hb := cb_sound c.nec hA c.hb c.params.K
  have hu := cu_sound c.nec hA c.hu c.params.ell c.params.g (c.params.RP hA c.box) hl
  refine ⟨c.params, hA, hb, hu, c.box, c.nec, c.Alo, ?_⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast cA_hi_le q A b) S_posR.le).trans c.Ahi
private theorem leafAfter_sound {P : Point} {q A b u : FI} (c : Ctx P q A b u)
    (hl : 0 < (ellB q).lo) (h : leafAfter q A b u = true) : P.PriceTests := by
  let A1 := cA q A b
  let b1 := cb q A1 b
  let u1 := cu q A1 u
  let A2 := cA q A1 b1
  let b2 := cb q A2 b1
  let u2 := cu q A2 u1
  have c1 : Ctx P q A1 b1 u1 := contracted_context c hl
  have c2 : Ctx P q A2 b2 u2 := contracted_context c1 hl
  change empty A1 || empty b1 || empty u1 || empty A2 || empty b2 || empty u2 ||
    tests q A2 b2 u2 = true at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h
  · exact False.elim (empty_false c1.hA h)
  · exact False.elim (empty_false c1.hb h)
  · exact False.elim (empty_false c1.hu h)
  · exact False.elim (empty_false c2.hA h)
  · exact False.elim (empty_false c2.hb h)
  · exact False.elim (empty_false c2.hu h)
  · exact tests_sound c2 h
private theorem initial_context {P : Point} {B : IBox} (hB : B.Valid)
    (hin : B.Contains P) (hP : P.InBox) (hN : P.Necessary)
    (hlo : atOK B.qI.lo = true) (hhi : atOK B.qI.hi = true) :
    Ctx P B.qI B.AI B.bI B.uI := by
  obtain ⟨hqlo, hqhi, hAlo, hAhi, _⟩ := B.endpoint_bounds hB
  have hq0 : 157 / 1000 ≤ val B.qI.lo := by
    calc
      157 / 1000 = val qOff := by norm_num [val, qOff, S]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hqlo) S_posR.le
  have hq1 : val B.qI.hi ≤ 1 / 5 := by
    calc
      _ ≤ val (qOff + qW) := div_le_div_of_nonneg_right (by exact_mod_cast hqhi) S_posR.le
      _ = _ := by norm_num [val, qOff, qW, S]
  have hqmem := mem_bounds hin.1
  refine ⟨⟨hin.1, ⟨hq0, hqmem.1.trans (hqmem.2.trans hq1)⟩,
    ⟨(hq0.trans hqmem.1).trans hqmem.2, hq1⟩, hlo, hhi⟩,
    hin.2.1, hin.2.2.1, hin.2.2.2, hP, hN, ?_, ?_⟩
  · exact div_nonneg (by exact_mod_cast hAlo) S_posR.le
  · calc
      _ ≤ val (aOff + aW) := div_le_div_of_nonneg_right (by exact_mod_cast hAhi) S_posR.le
      _ = _ := by norm_num [val, aOff, aW, S]
theorem leafOK_sound {P : Point} {B : IBox} (hB : B.Valid) (hin : B.Contains P)
    (hP : P.InBox) (hN : P.Necessary) (h : leafOK B = true) : P.PriceTests := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hlo, hhi, hl, ht⟩ := h
  exact leafAfter_sound (initial_context hB hin hP hN hlo hhi) hl ht
theorem cover_sound {P : Point} (hP : P.InBox) (hN : P.Necessary) :
    ∀ (n : ℕ) (B : IBox), B.Valid → B.Contains P → cover n B = true → P.PriceTests := by
  intro n
  induction n with
  | zero =>
    intro B hB hin h
    exact leafOK_sound hB hin hP hN h
  | succ n ih =>
    intro B hB hin h
    simp only [cover, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact leafOK_sound hB hin hP hN h
    · rcases B.split_cover hin with hleft | hright
      · exact ih _ (B.valid_split hB).1 hleft h1
      · exact ih _ (B.valid_split hB).2 hright h2
theorem priceTests_of_cover (hcover : cover 80 IBox.root = true) {P : Point}
    (hP : P.InBox) (hN : P.Necessary) : P.PriceTests :=
  cover_sound hP hN 80 IBox.root IBox.root_valid (IBox.root_contains hP) hcover
end Erdos1017.MiddleE2LargeUniversal.FixedPoint
end
end
-- SelectedMiddleE2Exclusion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
theorem no_middle_e2_contact_of_cover (S : SelectedHighLowStructure W m)
    (hcover : MiddleE2LargeUniversal.FixedPoint.cover 80
      MiddleE2LargeUniversal.FixedPoint.IBox.root = true)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  obtain ⟨i, hpeak, hcases⟩ := S.exists_middle_saturated_dichotomy hW hq hdq hvalue
    hderiv hgap hglobal
  rcases hcases with ⟨p, hpair, _, _, huniv⟩ |
      ⟨p, u, hpair, hip, hiu, _, _, _, _, _, _, hprivate⟩
  · obtain ⟨_, _, _, _, hbox, hnecessary⟩ := S.middle_large_universal_necessary_system
      i p hpair hW hq hdq hgap hglobal hpeak huniv
    have htests := MiddleE2LargeUniversal.FixedPoint.priceTests_of_cover hcover hbox hnecessary
    exact S.no_middle_large_universal_of_price_tests i p hpair hW hq hdq hgap hglobal
      hpeak huniv hnecessary htests
  · exact S.no_middle_saturated_private_contact p u i hpair hip hiu hW hq hdq hvalue
      hderiv hgap hglobal hpeak hprivate
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2UniversalExclusion
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c q : ℝ} {S : SelectedHighLowStructure W m}
theorem no_upper_e2_one_center_positive_source (R : S.ReverseRecovery)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 1)
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau)) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    have hm := UpperE2Parameter.missingMass_mem hq
    constructor <;> linarith only [hm.1, hm.2]
  obtain ⟨r, p, hr, _, hpeak, _, hpair, huniv, _⟩ :=
    R.exists_upper_e2_one_center_universal_sat_peak hW hq hdq hvalue hderiv
      hgap hglobal hcard hsource
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  obtain ⟨P⟩ := S.exists_universal_physical_primal r hW hd hgap hN
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) :=
    ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  have hnonnegative := bodyPositiveEnergy_nonnegative W {x | S.ρ x = r.val}
  have hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} ≠ 0 := fun hz =>
    S.no_e2_zero_body r hW hq' hdq hvalue hderiv hgap hglobal hz
  have hpositive := lt_of_le_of_ne hnonnegative (Ne.symm hzero)
  rw [hr] at hsource
  exact P.no_upper_e2_universal_positive_source S R r p hpair hW hq hdq hvalue
    hderiv hgap hglobal hr hsource huniv hpeak hpositive
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
