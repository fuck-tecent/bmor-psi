import Conjectures.Tfc.Tf010.NewtonComparisonForcing
import Conjectures.Tfc.Tf010.NewtonInteriorIdentity
import Conjectures.Tfc.Tf010.NewtonInverseEndpoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual G5 integrating-factor propagation and endpoint contradictions

F027 / G5.3 and G5b. A genuine compact-interval integrating factor pays
positive Delta propagation. Actual original equations and closed source
continuity pay its inputs. No integration reaches a singular center;
actual negative center limits give the contradictions. No noncrossing or
successful-center uniqueness is assumed or asserted by this module.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonComparisonPropagation

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonPrimitive TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonCompactPohozaev
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing

private theorem positive_of_linear_forcing {f A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (A x * f x + B x) x)
    (hB : ∀ x ∈ Ioo a b, 0 < B x) (ha : 0 ≤ f a) : 0 < f b := by
  let P : ℝ → ℝ := fun x => ∫ s in a..x, A s
  let weight : ℝ → ℝ := fun x => Real.exp (-P x)
  have hi : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab.le
  have hP : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hweight : ContinuousOn weight (Icc a b) := by
    simpa only [weight, Function.comp_def, Pi.neg_apply] using Real.continuous_exp.comp_continuousOn hP.neg
  have hweighted : ∀ x ∈ Ioo a b,
      HasDerivAt (fun s : ℝ => weight s * f s) (weight x * B x) x := by
    intro x hx
    have hix : IntervalIntegrable A volume a x :=
      (hA.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hdx : HasDerivAt P (A x) x := intervalIntegral.integral_hasDerivAt_right hix
      ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hA.integrableOn_Icc.aestronglyMeasurable⟩
      ((hA x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))
    apply (hdx.neg.exp.mul (hd x hx)).congr_deriv
    dsimp only [weight, Pi.neg_apply]
    ring
  have hm : StrictMonoOn (fun x : ℝ => weight x * f x) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hweight.mul hf)
    intro x hx
    have hxi : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
    change 0 < deriv (fun s : ℝ => weight s * f s) x
    rw [(hweighted x hxi).deriv]
    exact mul_pos (Real.exp_pos _) (hB x hxi)
  have hg : 0 < weight b * f b :=
    (mul_nonneg (Real.exp_pos (-P a)).le ha).trans_lt
      (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-P b))).mp hg

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, if_neg hp2] using ht)

private theorem ground_comparison_inputs_interior {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b : ℝ}
    (ha0 : sourceLevel params < a) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) :
    ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u1 theta1 t) ^ 2) (Icc a b) ∧
      ContinuousOn (pohozaevDifference params u1 u2 theta1 theta2) (Icc a b) := by
  constructor
  · intro t ht
    have hst := ha0.trans_le ht.1
    have ht0 := ground_level_pos hu1 w1 theta1 hst
    have hw := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 (ht.2.trans_lt hb1)
    exact ((sourceReaction_contDiffAt hu1.isAdmissible hst).continuousAt.div
      ((ground_inverseSpeed_hasDerivAt hu1 hN ha w1 theta1 hst (ht.2.trans_lt hb1)).continuousAt.pow 2)
      (pow_ne_zero 2 hw.ne')).continuousWithinAt
  · intro t ht
    exact (ground_pohozaevDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2
      (ha0.trans_le ht.1) (ht.2.trans_lt hb1) (ht.2.trans_lt hb2)).continuousAt.continuousWithinAt

/-- Positive forcing propagates an actual nonnegative Delta datum through
any actual compact interior interval where d'<0. -/
theorem ground_pohozaevDifference_pos_after_interior {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b : ℝ}
    (ha0 : sourceLevel params < a) (hab : a < b)
    (hb1 : b < potential params u1 0) (hb2 : b < potential params u2 0)
    (hd : ∀ t ∈ Ioo a b, deriv (radiusDifference params u1 u2 theta1 theta2) t < 0)
    (hDelta : 0 ≤ pohozaevDifference params u1 u2 theta1 theta2 a) :
    0 < pohozaevDifference params u1 u2 theta1 theta2 b := by
  have hc := ground_comparison_inputs_interior hu1 hu2 hN ha w1 w2 theta1 theta2 ha0 hb1 hb2
  exact positive_of_linear_forcing hab hc.1 hc.2
    (fun t ht => ground_pohozaevDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2
      (ha0.trans ht.1) (ht.2.trans hb1) (ht.2.trans hb2))
    (fun t ht => ground_comparison_forcing_pos_of_radiusDifference_deriv_neg hu1 hu2 hN ha w1 w2
      theta1 theta2 (ha0.trans ht.1) (ht.2.trans hb1) (ht.2.trans hb2) (hd t ht)) hDelta

/-- G5 excludes a positive critical point followed by d'<0 up to the
smaller actual center. No integration is performed at that center. -/
theorem ground_no_positive_critical_with_deriv_neg_to_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) {b : ℝ}
    (hb0 : sourceLevel params < b) (hb1 : b < potential params u1 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) b = 0)
    (hdb : 0 < radiusDifference params u1 u2 theta1 theta2 b)
    (hd : ∀ t ∈ Ioo b (potential params u1 0), deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    False := by
  have hDelta := ground_pohozaevDifference_pos_at_positive_critical hu1 hu2 hN ha w1 w2 theta1 theta2
    hb0 hb1 (hb1.trans hA) hc hdb
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hg : ∀ᶠ t in 𝓝[<] potential params u1 0,
      b < t ∧ t < potential params u1 0 ∧ pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds hb1).filter_mono nhdsWithin_le_nhds] with t ht htA hbt
    exact ⟨hbt, mem_Iio.mp htA, ht⟩
  obtain ⟨t, hbt, htA, htDelta⟩ := hg.exists
  have hp := ground_pohozaevDifference_pos_after_interior hu1 hu2 hN ha w1 w2 theta1 theta2
    hb0 hbt htA (htA.trans hA) (fun s hs => hd s ⟨hs.1, hs.2.trans htA⟩) hDelta.le
  exact hp.not_ge htDelta.le

private theorem ground_comparison_inputs_compact {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {b : ℝ} (hb : b < potential params u 0) :
    ContinuousOn (actualInverseY params u theta) (Icc (sourceLevel params) b) ∧
      ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u theta t) ^ 2)
        (Icc (sourceLevel params) b) := by
  have hsl : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hbeta : 0 < sourceLevel params := by
    rw [hsl]
    exact ground_compact_level_pos hu w hp2 theta
  have hr : ContinuousOn (inverseRadius params u theta) (Icc (sourceLevel params) b) := by
    intro t ht
    exact (ground_inverseRadius_hasDerivAt hu hN ha w theta (hbeta.trans_le ht.1)
      (ht.2.trans_lt hb)).continuousAt.continuousWithinAt
  have hw : ContinuousOn (inverseSpeed params u theta) (Icc (sourceLevel params) b) := by
    intro t ht
    exact (ground_inverseSpeed_continuousAt hu hN ha w theta (hbeta.trans_le ht.1)
      (ht.2.trans_lt hb)).continuousWithinAt
  have hnz : ∀ t ∈ Icc (sourceLevel params) b, inverseSpeed params u theta t ≠ 0 :=
    fun t ht => (ground_inverseSpeed_pos hu hN ha w theta (hbeta.trans_le ht.1) (ht.2.trans_lt hb)).ne'
  have hH : ContinuousOn (sourcePrimitive params) (Icc (sourceLevel params) b) :=
    (sourcePrimitive_continuousOn hu.isAdmissible).mono (fun _ ht => mem_Ici.mpr ht.1)
  have hK : ContinuousOn (sourceRatio params) (Icc (sourceLevel params) b) :=
    (sourceRatio_continuousOn_compact hu.isAdmissible hp2).mono (fun _ ht => mem_Ici.mpr ht.1)
  have hF : ContinuousOn (sourceReaction params) (Icc (sourceLevel params) b) :=
    (sourceReaction_continuousOn hu.isAdmissible).mono (fun _ ht => mem_Ici.mpr ht.1)
  constructor
  · exact (((hr.mul hw).div_const 2).add ((hr.mul hH).div hw hnz)).sub (hK.const_mul (params.N : ℝ))
  · exact hF.div (hw.pow 2) (fun t ht => pow_ne_zero 2 (hnz t ht))

/-- G5b's actual closed source endpoint Delta(beta)=0 and continuous
coefficients pay strict interior positivity whenever d'<0. This includes
the p=2 F(beta)=0 endpoint without a time Lipschitz assumption. -/
theorem ground_pohozaevDifference_compact_pos_of_deriv_neg {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) {b : ℝ}
    (hb0 : sourceLevel params < b) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0)
    (hd : ∀ t ∈ Ioo (sourceLevel params) b,
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    0 < pohozaevDifference params u1 u2 theta1 theta2 b := by
  have hc1 := ground_comparison_inputs_compact hu1 hN ha w1 hp2 theta1 hb1
  have hc2 := ground_comparison_inputs_compact hu2 hN ha w2 hp2 theta2 hb2
  have hDelta : pohozaevDifference params u1 u2 theta1 theta2 (sourceLevel params) = 0 := by
    simp only [pohozaevDifference, ground_inverseY_compact_boundary hu1 hN ha w1 hp2 theta1,
      ground_inverseY_compact_boundary hu2 hN ha w2 hp2 theta2, sub_self]
  exact positive_of_linear_forcing hb0 hc1.2 (hc1.1.sub hc2.1)
    (fun t ht => ground_pohozaevDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2
      ht.1 (ht.2.trans hb1) (ht.2.trans hb2))
    (fun t ht => ground_comparison_forcing_pos_of_radiusDifference_deriv_neg hu1 hu2 hN ha w1 w2
      theta1 theta2 ht.1 (ht.2.trans hb1) (ht.2.trans hb2) (hd t ht)) (hDelta.symm.le)

/-- Actual compact original profiles cannot have d'<0 throughout their
common level interval after labeling their actual centers A1<A2. -/
theorem ground_compact_not_deriv_neg_throughout {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hd : ∀ t ∈ Ioo (sourceLevel params) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) : False := by
  have hbeta := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hg : ∀ᶠ t in 𝓝[<] potential params u1 0,
      sourceLevel params < t ∧ t < potential params u1 0 ∧
        pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht htA hbt
    exact ⟨hbt, mem_Iio.mp htA, ht⟩
  obtain ⟨t, hbt, htA, htDelta⟩ := hg.exists
  have hp := ground_pohozaevDifference_compact_pos_of_deriv_neg hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
    hbt htA (htA.trans hA) (fun s hs => hd s ⟨hs.1, hs.2.trans htA⟩)
  exact hp.not_ge htDelta.le

end TfcTf000.NewtonComparisonPropagation
end
end


section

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
end
end
