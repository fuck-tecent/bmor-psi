import Conjectures.Tfc.Tf026.NewtonSubcritical1
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

-- Adapted from Conjectures.Tfc.Tf002.* in Goldbach Proofs
-- (Apache-2.0, commit 243c7a8980cd5688cb28803d8a461ec88d290945),
-- adapted to build directly on Conjectures.Tfc.Tf007.

/-!
# Subcritical Newton ground-state uniqueness closure (Part 2)

Adapted from the subcritical branch of `Conjectures.Tfc.Tf002`
(`NewtonComparisonForcing`, `NewtonComparisonPropagation`,
`NewtonComparisonLastCritical`, `NewtonSubcriticalUniqueness`, and
`NewtonUniqueness`) to build directly on `Conjectures.Tfc.Tf007` and
`Conjectures.Tfc.Tf000.OriginalSymmetry`. Exports
`TF026.newton_ground_eq_ae_weakRadial` and
`TF026.newton_ground_translationEquivalent`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TF026.Subcritical

open TfcTf000
open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonSubcriticalPohozaev
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonTail
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonInverseSecondTail

/-! ## Section 6: Positive forcing and smaller-center signs -/

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, hp2, ↓reduceIte] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, hp2, ↓reduceIte] using ht)

/-- The actual homogeneous comparison coefficient is positive inside. -/
theorem ground_comparison_coefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < sourceReaction params t / (inverseSpeed params u theta t) ^ 2 := by
  have ht0 := ground_level_pos hu w theta ht
  exact div_pos (sourceReaction_pos hu.isAdmissible ht)
    (pow_pos (ground_inverseSpeed_pos hu hN ha w theta ht0 htA) 2)

/-- Actual Y2 positivity and actual speed ordering give positive forcing. -/
theorem ground_comparison_forcing_pos_of_radiusDifference_deriv_neg {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hd : deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    0 < sourceReaction params t * actualInverseY params u2 theta2 t *
      (1 / (inverseSpeed params u1 theta1 t) ^ 2 -
        1 / (inverseSpeed params u2 theta2 t) ^ 2) := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  have hlt :=
    (ground_radiusDifference_deriv_neg_iff hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).mp hd
  have hsq := (sq_lt_sq₀ hw1.le hw2.le).mpr hlt
  have hinv := one_div_lt_one_div_of_lt (pow_pos hw1 2) hsq
  exact mul_pos (mul_pos (sourceReaction_pos hu1.isAdmissible ht)
    (ground_inverseY_pos hu2 hN ha w2 theta2 ht ht2)) (sub_pos.mpr hinv)

/-- The actual difference is positive at a positive critical radius difference. -/
theorem ground_pohozaevDifference_pos_at_positive_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : 0 < radiusDifference params u1 u2 theta1 theta2 t) :
    0 < pohozaevDifference params u1 u2 theta1 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  rw [ground_pohozaevDifference_eq_at_critical hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2 hc]
  exact mul_pos hd (add_pos (div_pos hw1 (by norm_num))
    (div_pos (sourcePrimitive_pos hu1.isAdmissible ht) hw1))

/-- Limit of the Pohozaev difference at the smaller center height. -/
theorem ground_pohozaevDifference_tendsto_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    Tendsto (pohozaevDifference params u1 u2 theta1 theta2)
      (𝓝[<] potential params u1 0)
      (𝓝 (-actualInverseY params u2 theta2 (potential params u1 0))) := by
  have hsource := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have h2 : Tendsto (actualInverseY params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (actualInverseY params u2 theta2 (potential params u1 0))) :=
    (ground_inverseY_hasDerivAt hu2 hN ha w2 theta2 hsource hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  change Tendsto (fun t : ℝ => actualInverseY params u1 theta1 t - actualInverseY params u2 theta2 t)
    (𝓝[<] potential params u1 0) (𝓝 (-actualInverseY params u2 theta2 (potential params u1 0)))
  simpa only [zero_sub] using (ground_inverseY_tendsto_center hu1 hN ha w1 theta1).sub h2

/-- Actual Delta is strictly negative near the smaller center. -/
theorem ground_pohozaevDifference_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
  have hpos := ground_inverseY_pos hu2 hN ha w2 theta2
    (ground_center_above_sourceLevel hu1 hN ha w1 theta1) hA
  exact (ground_pohozaevDifference_tendsto_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2
    hA).eventually (eventually_lt_nhds (neg_lt_zero.mpr hpos))

/-- The actual radius difference is negative near the smaller center. -/
theorem ground_radiusDifference_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0, radiusDifference params u1 u2 theta1 theta2 t < 0 := by
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have h2 : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h : Tendsto (radiusDifference params u1 u2 theta1 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (-inverseRadius params u2 theta2 (potential params u1 0))) := by
    change Tendsto (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t)
      (𝓝[<] potential params u1 0) (𝓝 (-inverseRadius params u2 theta2 (potential params u1 0)))
    simpa only [zero_sub] using (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).sub h2
  exact h.eventually (eventually_lt_nhds (neg_lt_zero.mpr
    (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA)))

/-- The derivative of the radius difference is strictly negative near the smaller center. -/
theorem ground_radiusDifference_deriv_eventually_neg_at_smaller_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) :
    ∀ᶠ t in 𝓝[<] potential params u1 0,
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
  have hsource := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 hA
  have h2 : Tendsto (inverseSpeed params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseSpeed params u2 theta2 (potential params u1 0))) :=
    (ground_inverseSpeed_hasDerivAt hu2 hN ha w2 theta2 hsource hA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => inverseSpeed params u1 theta1 t - inverseSpeed params u2 theta2 t)
      (𝓝[<] potential params u1 0) (𝓝 (-inverseSpeed params u2 theta2 (potential params u1 0))) := by
    simpa only [zero_sub] using (ground_inverseSpeed_tendsto_center hu1 hN ha w1 theta1).sub h2
  have hlt := h.eventually (eventually_lt_nhds (neg_lt_zero.mpr hw2))
  filter_upwards [hlt, self_mem_nhdsWithin,
    (eventually_gt_nhds hsource).filter_mono nhdsWithin_le_nhds] with t hwt htA hst
  exact (ground_radiusDifference_deriv_neg_iff hu1 hu2 hN ha w1 w2 theta1 theta2 hst
    (mem_Iio.mp htA) ((mem_Iio.mp htA).trans hA)).mpr (sub_neg.mp hwt)

/-! ## Section 7: Integrating-factor propagation -/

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
    simpa only [weight, Function.comp_def, Pi.neg_apply] using
      Real.continuous_exp.comp_continuousOn hP.neg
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

private theorem ground_comparison_inputs_interior {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b : ℝ}
    (ha0 : sourceLevel params < a) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) :
    ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u1 theta1 t) ^ 2)
        (Icc a b) ∧
      ContinuousOn (pohozaevDifference params u1 u2 theta1 theta2) (Icc a b) := by
  constructor
  · intro t ht
    have hst := ha0.trans_le ht.1
    have ht0 := ground_level_pos hu1 w1 theta1 hst
    have hw := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 (ht.2.trans_lt hb1)
    exact ((sourceReaction_contDiffAt hu1.isAdmissible hst).continuousAt.div
      ((ground_inverseSpeed_hasDerivAt hu1 hN ha w1 theta1 hst
        (ht.2.trans_lt hb1)).continuousAt.pow 2)
      (pow_ne_zero 2 hw.ne')).continuousWithinAt
  · intro t ht
    exact (ground_pohozaevDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2
      (ha0.trans_le ht.1) (ht.2.trans_lt hb1) (ht.2.trans_lt hb2)).continuousAt.continuousWithinAt

/-- Positive forcing propagates an actual nonnegative Delta datum through
any compact interior interval where d' < 0. -/
theorem ground_pohozaevDifference_pos_after_interior {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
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

/-- Excludes a positive critical point followed by d' < 0 up to the smaller actual center. -/
theorem ground_no_positive_critical_with_deriv_neg_to_center {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0) {b : ℝ}
    (hb0 : sourceLevel params < b) (hb1 : b < potential params u1 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) b = 0)
    (hdb : 0 < radiusDifference params u1 u2 theta1 theta2 b)
    (hd : ∀ t ∈ Ioo b (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0) :
    False := by
  have hDelta := ground_pohozaevDifference_pos_at_positive_critical hu1 hu2 hN ha w1 w2 theta1
    theta2 hb0 hb1 (hb1.trans hA) hc hdb
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2
    theta1 theta2 hA
  have hg : ∀ᶠ t in 𝓝[<] potential params u1 0,
      b < t ∧ t < potential params u1 0 ∧ pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds hb1).filter_mono nhdsWithin_le_nhds] with t ht htA hbt
    exact ⟨hbt, mem_Iio.mp htA, ht⟩
  obtain ⟨t, hbt, htA, htDelta⟩ := hg.exists
  have hp := ground_pohozaevDifference_pos_after_interior hu1 hu2 hN ha w1 w2 theta1 theta2
    hb0 hbt htA (htA.trans hA) (fun s hs => hd s ⟨hs.1, hs.2.trans htA⟩) hDelta.le
  exact hp.not_ge htDelta.le

/-! ## Section 8: Last-critical-point exclusion -/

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
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) (hA : potential params u1 0 < potential params u2 0) :
    ContinuousOn (deriv (radiusDifference params u1 u2 theta1 theta2))
      (Ioo (sourceLevel params) (potential params u1 0)) := by
  intro t ht
  have hC : ContinuousAt (deriv (radiusDifference params u1 u2 theta1 theta2)) t := by
    apply ((ground_inverseRadius_hasDerivAt_deriv hu1 hN ha w1 theta1 ht.1 ht.2).continuousAt.sub
      (ground_inverseRadius_hasDerivAt_deriv hu2 hN ha w2 theta2 ht.1
        (ht.2.trans hA)).continuousAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2
      hs.1 hs.2 (hs.2.trans hA)
  exact hC.continuousWithinAt

/-- Critical-point exclusion forces d' < 0 throughout the common interior in `p < 2`. -/
theorem ground_radiusDifference_deriv_neg_all_subcritical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    ∀ t ∈ Ioo (sourceLevel params) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
  have hcont := ground_radiusDifference_deriv_continuousOn hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hneg := ground_radiusDifference_deriv_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2
    theta1 theta2 hA
  intro t ht
  by_contra hn
  have htD : 0 ≤ deriv (radiusDifference params u1 u2 theta1 theta2) t := le_of_not_gt hn
  have hev : ∀ᶠ s in 𝓝[<] potential params u1 0,
      t < s ∧ s < potential params u1 0 ∧
        deriv (radiusDifference params u1 u2 theta1 theta2) s < 0 := by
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
    have hd := ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2 theta1
      theta2 hz.1 hz.2 (hz.2.trans hA) hzD
    exact derivative_nonpos_of_negative_on_right hz.2 hd.differentiableAt.hasDerivAt hzD hafter
  have hdpos : 0 < radiusDifference params u1 u2 theta1 theta2 z := by
    rcases lt_trichotomy (radiusDifference params u1 u2 theta1 theta2 z) 0 with hlt | heq | hgt
    · exact False.elim ((ground_radiusDifference_second_deriv_pos_at_negative_critical
        hu1 hu2 hN ha w1 w2 theta1 theta2 hz.1 hz.2 (hz.2.trans hA) hzD hlt).not_ge hnonpos)
    · have hr : inverseRadius params u1 theta1 z = inverseRadius params u2 theta2 z :=
        sub_eq_zero.mp heq
      have htrans := ground_inverseRadius_zero_transverse_subcritical hu1 hu2 hN ha w1 w2 hp2
        theta1 theta2 hz.1 hz.2 (hz.2.trans hA) hne hr
      change deriv (radiusDifference params u1 u2 theta1 theta2) z ≠ 0 at htrans
      exact False.elim (htrans hzD)
    · exact hgt
  exact ground_no_positive_critical_with_deriv_neg_to_center hu1 hu2 hN ha w1 w2 theta1 theta2
    hA hz.1 hz.2 hzD hdpos hafter

/-! ## Section 9: Subcritical comparison closure -/

private theorem ground_radiusDifference_strictAnti_subcritical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    StrictAntiOn (radiusDifference params u1 u2 theta1 theta2)
      (Ioo (0 : ℝ) (potential params u1 0)) := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
    simpa only [sourceLevel, hp2, ↓reduceIte] using
      (ground_radiusDifference_deriv_neg_all_subcritical hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
        hA hne)
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht).ne).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ioo] at ht
  exact hd t ht

/-- Actual ordered centers force the weak order of actual Newton tail coefficients. -/
theorem ground_tailCoefficient_ge_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    tailCoefficient params u2 ≤ tailCoefficient params u1 := by
  let m : ℝ := (params.N : ℝ) - 2
  let b : ℝ := potential params u1 0 / 2
  have hm : 0 < m := by
    dsimp only [m]
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hb0 : 0 < b := half_pos hA0
  have hbA : b < potential params u1 0 := by dsimp only [b]; linarith
  have hmono := ground_radiusDifference_strictAnti_subcritical hu1 hu2 hN ha w1 w2 hp2 theta1
    theta2 hA hne
  have hdiff : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t)
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u1) ^ (1 / m) -
        (tailCoefficient params u2) ^ (1 / m))) := by
    have h := (ground_inverse_radius_power_scaled_tendsto hu1 hN ha w1 theta1 (1 : ℝ)).sub
      (ground_inverse_radius_power_scaled_tendsto hu2 hN ha w2 theta2 (1 : ℝ))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Real.rpow_one, radiusDifference]
    ring
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (ht.rpow_const_nhds_zero (one_div_pos.mpr hm)).mul_const
      (radiusDifference params u1 u2 theta1 theta2 b)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b ≤
        t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb0).filter_mono nhdsWithin_le_nhds] with t ht htb
    have ht0 := mem_Ioi.mp ht
    exact mul_le_mul_of_nonneg_left (hmono ⟨ht0, htb.trans hbA⟩ ⟨hb0, hbA⟩ htb).le
      (Real.rpow_nonneg ht0.le _)
  have hc := le_of_tendsto_of_tendsto hlow hdiff he
  exact (Real.rpow_le_rpow_iff
    (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
    (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le
    (one_div_pos.mpr hm)).mp (sub_nonneg.mp hc)

/-- Distinct subcritical ground states cannot have strictly ordered center heights. -/
theorem ground_subcritical_not_distinct_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : False := by
  have hge := ground_tailCoefficient_ge_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA hne
  have hellne : tailCoefficient params u1 ≠ tailCoefficient params u2 := fun heq =>
    hne (ground_eq_ae_subcritical_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 heq)
  have hell : tailCoefficient params u2 < tailCoefficient params u1 := lt_of_le_of_ne hge hellne.symm
  have hm : 0 < (params.N : ℝ) - 2 :=
    sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hpw : (tailCoefficient params u2) ^ (2 / ((params.N : ℝ) - 2)) <
      (tailCoefficient params u1) ^ (2 / ((params.N : ℝ) - 2)) :=
    (Real.rpow_lt_rpow_iff (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
      (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le
      (div_pos zero_lt_two hm)).mpr hell
  have hcpos :=
    mul_pos (source_second_pohozaev_coefficient_pos hu1.isAdmissible hN ha hp2) (sub_pos.mpr hpw)
  have hpos := (ground_pohozaevDifference_second_tail_tendsto hu1 hu2 hN ha w1 w2 hp2 theta1
    theta2).eventually (eventually_gt_nhds hcpos)
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < potential params u1 0 ∧
      0 < pohozaevDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA0).filter_mono nhdsWithin_le_nhds, hpos] with t ht htA htDelta
    have ht0 := mem_Ioi.mp ht
    exact ⟨ht0, htA, (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht0 _)).mp htDelta⟩
  obtain ⟨a, ha0, haA, hDelta⟩ := hsmall.exists
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2
    theta1 theta2 hA
  have hnear : ∀ᶠ t in 𝓝[<] potential params u1 0,
      a < t ∧ t < potential params u1 0 ∧ pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds haA).filter_mono nhdsWithin_le_nhds, hneg] with t ht htA htDelta
    exact ⟨htA, mem_Iio.mp ht, htDelta⟩
  obtain ⟨b, hab, hbA, hbDelta⟩ := hnear.exists
  have hd := ground_radiusDifference_deriv_neg_all_subcritical hu1 hu2 hN ha w1 w2 hp2 theta1
    theta2 hA hne
  have haLevel : sourceLevel params < a := by simpa only [sourceLevel, hp2, ↓reduceIte] using ha0
  have hfinal := ground_pohozaevDifference_pos_after_interior hu1 hu2 hN ha w1 w2 theta1 theta2
    haLevel hab hbA (hbA.trans hA)
    (fun t ht => hd t ⟨haLevel.trans ht.1, ht.2.trans hbA⟩) hDelta.le
  exact hfinal.not_ge hbDelta.le

/-- Centered nonnegative nonincreasing radial ground states are unique a.e.
throughout the strict subcritical Newton parameter range. -/
theorem ground_eq_ae_subcritical {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_subcritical_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_subcritical_of_center_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_subcritical_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1
      hgt hnes

end TF026.Subcritical

namespace TF026

open MeasureTheory

/-- Centered weak-radial subcritical Newton ground-state uniqueness. -/
theorem newton_ground_eq_ae_weakRadial {params : TfcTf000.Parameters}
    {u1 u2 : TfcTf000.Profile params.N}
    (hu1 : TfcTf000.IsGroundState params u1) (hu2 : TfcTf000.IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p < 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1)
    (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2) :
    u1 =ᵐ[TfcTf000.lebesgue params.N] u2 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : TfcTf000.NewtonRepresentation.UnitSphere params.N :=
    ⟨TfcTf000.ReflectionCenter.axis i, by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        TfcTf000.ReflectionCenter.axis_norm i⟩
  exact TF026.Subcritical.ground_eq_ae_subcritical hu1 hu2 hN ha w1 w2 hp2 theta theta

/-- Subcritical Newton ground states are unique up to translation. -/
theorem newton_ground_translationEquivalent {params : TfcTf000.Parameters}
    {u1 u2 : TfcTf000.Profile params.N}
    (hu1 : TfcTf000.IsGroundState params u1) (hu2 : TfcTf000.IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (hp2 : params.p < 2) :
    TfcTf000.TranslationEquivalent u1 u2 := by
  obtain ⟨v1, hv1, htrans1, hw1⟩ :=
    TfcTf000.OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu1
  obtain ⟨v2, hv2, htrans2, hw2⟩ :=
    TfcTf000.OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu2
  obtain ⟨w1⟩ := hw1
  obtain ⟨w2⟩ := hw2
  have hae : v1 =ᵐ[TfcTf000.lebesgue params.N] v2 :=
    newton_ground_eq_ae_weakRadial hv1 hv2 hN ha hp2 w1 w2
  have htrans : TfcTf000.TranslationEquivalent v1 v2 := by
    refine ⟨(0 : TfcTf000.Space params.N), ?_⟩
    rw [TfcTf000.translate_zero]
    exact hae
  exact htrans1.trans (htrans.trans htrans2.symm)

end TF026
