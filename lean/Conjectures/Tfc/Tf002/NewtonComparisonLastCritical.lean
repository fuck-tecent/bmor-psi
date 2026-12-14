import Conjectures.Tfc.Tf002.NewtonComparisonPropagation
import Conjectures.Tfc.Tf002.NewtonInteriorIdentity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual G5 last-critical-point exclusion

The last zero of the actual derivative is selected on a genuine compact
interval, using the actual negative smaller-center derivative limit.
Its right-hand slope cannot be positive; the actual critical second
formula and original transverse-zero theorem force a positive radius
critical point, which the proved Delta propagation excludes. No critical
configuration, derivative sign, noncrossing or topology conclusion is an
input to an original-ground consumer.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonComparisonLastCritical

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIdentity
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing TfcTf000.NewtonComparisonPropagation

private theorem last_zero_before_negative_endpoint {g : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hcont : ContinuousOn g (Ioo a b))
    (hneg : ∀ᶠ t in 𝓝[<] b, g t < 0) (hzero : g c = 0) :
    ∃ z ∈ Ioo a b, g z = 0 ∧ ∀ t ∈ Ioo z b, g t < 0 := by
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hc.2).mp hneg
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have hcs : c < s := hl.1.trans_lt hls
  have hgs : g s < 0 := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn g (Icc c s) := hcont.mono
    (fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  let Z : Set ℝ := Icc c s ∩ g ⁻¹' {0}
  have hZclosed : IsClosed Z := hseg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hcZ : c ∈ Z := ⟨⟨le_rfl, hcs.le⟩, mem_singleton_iff.mpr hzero⟩
  obtain ⟨z, hz, hmax⟩ := hZcompact.exists_isMaxOn ⟨c, hcZ⟩ continuous_id.continuousOn
  have hzc : c ≤ z := hz.1.1
  have hzs : z ≤ s := hz.1.2
  have hgzero : g z = 0 := mem_singleton_iff.mp hz.2
  refine ⟨z, ⟨hc.1.trans_le hzc, hzs.trans_lt hsb⟩, hgzero, ?_⟩
  intro t ht
  by_cases hts : t ≤ s
  · by_contra hnt
    have hgt : 0 ≤ g t := le_of_not_gt hnt
    have htseg : ContinuousOn g (Icc t s) := hcont.mono
      (fun _ hu => ⟨(hc.1.trans_le hzc).trans_le (ht.1.le.trans hu.1), hu.2.trans_lt hsb⟩)
    obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc' hts htseg ⟨hgs.le, hgt⟩
    have hkZ : k ∈ Z := ⟨⟨hzc.trans (ht.1.le.trans hk.1), hk.2⟩, mem_singleton_iff.mpr hgk⟩
    have hkz : k ≤ z := hmax hkZ
    exact (ht.1.trans_le hk.1).not_ge hkz
  · exact hln ⟨hls.trans (lt_of_not_ge hts), ht.2⟩

private theorem derivative_nonpos_of_negative_on_right {g : ℝ → ℝ} {c b k : ℝ}
    (hcb : c < b) (hd : HasDerivAt g k c) (hzero : g c = 0)
    (hneg : ∀ t ∈ Ioo c b, g t < 0) : k ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htc htb
  have hct : c < t := mem_Ioi.mp htc
  rw [slope_def_field, hzero, sub_zero]
  exact (div_neg_of_neg_of_pos (hneg t ⟨hct, htb⟩) (sub_pos.mpr hct)).le

private theorem ground_radiusDifference_deriv_continuousOn {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) (hA : potential params u1 0 < potential params u2 0) :
    ContinuousOn (deriv (radiusDifference params u1 u2 theta1 theta2))
      (Ioo (sourceLevel params) (potential params u1 0)) := by
  intro t ht
  have hC : ContinuousAt (deriv (radiusDifference params u1 u2 theta1 theta2)) t := by
    apply ((ground_inverseRadius_hasDerivAt_deriv hu1 hN ha w1 theta1 ht.1 ht.2).continuousAt.sub
      (ground_inverseRadius_hasDerivAt_deriv hu2 hN ha w2 theta2 ht.1 (ht.2.trans hA)).continuousAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2 hs.1 hs.2 (hs.2.trans hA)
  exact hC.continuousWithinAt

/-- The original G5 critical-point equation, actual center signs and
positive-Delta contradiction force d'<0 throughout the common interior.
This statement derives the sign rather than assuming a last zero or a
positive component of either d or d'. -/
theorem ground_radiusDifference_deriv_neg_all {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    ∀ t ∈ Ioo (sourceLevel params) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
  have hcont := ground_radiusDifference_deriv_continuousOn hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hneg := ground_radiusDifference_deriv_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  intro t ht
  by_contra hn
  have htD : 0 ≤ deriv (radiusDifference params u1 u2 theta1 theta2) t := le_of_not_gt hn
  have hev : ∀ᶠ s in 𝓝[<] potential params u1 0,
      t < s ∧ s < potential params u1 0 ∧ deriv (radiusDifference params u1 u2 theta1 theta2) s < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds ht.2).filter_mono nhdsWithin_le_nhds] with s hs hsA hts
    exact ⟨hts, mem_Iio.mp hsA, hs⟩
  obtain ⟨s, hts, hsA, hsD⟩ := hev.exists
  have hseg : ContinuousOn (deriv (radiusDifference params u1 u2 theta1 theta2)) (Icc t s) :=
    hcont.mono (fun _ hk => ⟨ht.1.trans_le hk.1, hk.2.trans_lt hsA⟩)
  obtain ⟨c, hc, hcD⟩ := intermediate_value_Icc' hts.le hseg ⟨hsD.le, htD⟩
  have hcint : c ∈ Ioo (sourceLevel params) (potential params u1 0) :=
    ⟨ht.1.trans_le hc.1, hc.2.trans_lt hsA⟩
  obtain ⟨z, hz, hzD, hafter⟩ := last_zero_before_negative_endpoint hcint hcont hneg hcD
  have hnonpos : deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) z ≤ 0 := by
    have hd := ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2 theta1 theta2
      hz.1 hz.2 (hz.2.trans hA) hzD
    exact derivative_nonpos_of_negative_on_right hz.2 hd.differentiableAt.hasDerivAt hzD hafter
  have hdpos : 0 < radiusDifference params u1 u2 theta1 theta2 z := by
    rcases lt_trichotomy (radiusDifference params u1 u2 theta1 theta2 z) 0 with hlt | heq | hgt
    · exact False.elim ((ground_radiusDifference_second_deriv_pos_at_negative_critical
        hu1 hu2 hN ha w1 w2 theta1 theta2 hz.1 hz.2 (hz.2.trans hA) hzD hlt).not_ge hnonpos)
    · have hr : inverseRadius params u1 theta1 z = inverseRadius params u2 theta2 z :=
        sub_eq_zero.mp heq
      have htrans := ground_inverseRadius_zero_transverse hu1 hu2 hN ha w1 w2 theta1 theta2
        hz.1 hz.2 (hz.2.trans hA) hne hr
      change deriv (radiusDifference params u1 u2 theta1 theta2) z ≠ 0 at htrans
      exact False.elim (htrans hzD)
    · exact hgt
  exact ground_no_positive_critical_with_deriv_neg_to_center hu1 hu2 hN ha w1 w2 theta1 theta2
    hA hz.1 hz.2 hzD hdpos hafter

/-- Original compact grounds with ordered actual centers cannot be distinct:
the derived all-interior negative derivative and the proved actual beta
integrating-factor contradiction close this original p>=2 comparison case. -/
theorem ground_compact_not_distinct_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : False :=
  ground_compact_not_deriv_neg_throughout hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA
    (ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne)

end TfcTf000.NewtonComparisonLastCritical
