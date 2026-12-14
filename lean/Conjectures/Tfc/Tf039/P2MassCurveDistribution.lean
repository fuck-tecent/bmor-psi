import Conjectures.Tfc.Tf039.P2MassCurveHeight
import Conjectures.Tfc.Tf039.P2MassHeightSlopes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# The actual superlevel volumes and height slopes are continuous

The domination near a positive level uses the finite superlevel set at
half that level. Level nullness pays the pointwise indicator limit. This
is a genuine continuity proof for the actual height slope, and does not
assume a bounded derivative at s=1 or impose H1 on an original ground.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem superlevelVolume_continuousAt {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma)
    {h : ℝ} (hh : 0 < h) (hlevel : lebesgue N {x | sigma x = h} = 0) :
    ContinuousAt (fun t : ℝ => (lebesgue N).real {x | t < sigma x}) h := by
  classical
  let S : Set (Space N) := {x | h / 2 < sigma x}
  let B : Profile N := S.indicator (fun _ => (1 : ℝ))
  let F : ℝ → Space N → ℝ := fun t => {x | t < sigma x}.indicator (fun _ => (1 : ℝ))
  have hSm : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  have hBI : Integrable B (lebesgue N) :=
    (integrable_indicator_iff hSm).mpr
      (integrableOn_const (hsigma.measure_gt_lt_top (by linarith : 0 < h / 2)).ne)
  have hFm : ∀ᶠ t in 𝓝 h, AEStronglyMeasurable (F t) (lebesgue N) :=
    Eventually.of_forall fun t =>
      aestronglyMeasurable_const.indicator (isOpen_lt continuous_const hcont).measurableSet
  have hbound : ∀ᶠ t in 𝓝 h, ∀ᵐ x ∂lebesgue N, ‖F t x‖ ≤ B x := by
    filter_upwards [eventually_gt_nhds (by linarith : h / 2 < h)] with t ht
    exact Eventually.of_forall fun x => by
      by_cases hx : t < sigma x
      · have hSx : x ∈ S := ht.trans hx
        have hxmem : x ∈ {x : Space N | t < sigma x} := hx
        simp only [F, B, indicator_of_mem hxmem, indicator_of_mem hSx, norm_one, le_refl]
      · have hxout : x ∉ {x : Space N | t < sigma x} := hx
        rw [show F t x = 0 from indicator_of_notMem hxout _]
        simpa only [norm_zero] using
          (show 0 ≤ B x from indicator_nonneg (fun _ _ => zero_le_one) x)
  have hne : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hc : ∀ᵐ x ∂lebesgue N, ContinuousAt (fun t => F t x) h := by
    filter_upwards [hne] with x hx
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => F h x) h).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne hx with hxh | hhx
    · filter_upwards [eventually_gt_nhds hxh] with t ht
      have htout : x ∉ {x | t < sigma x} := not_lt.mpr ht.le
      have hhout : x ∉ {x | h < sigma x} := not_lt.mpr hxh.le
      simp only [F, indicator_of_notMem htout, indicator_of_notMem hhout]
    · filter_upwards [eventually_lt_nhds hhx] with t ht
      have htmem : x ∈ {x : Space N | t < sigma x} := ht
      have hhmem : x ∈ {x : Space N | h < sigma x} := hhx
      simp only [F, indicator_of_mem htmem, indicator_of_mem hhmem]
  have hdct := continuousAt_of_dominated hFm hbound hBI hc
  have heq : (fun t => ∫ x, F t x ∂lebesgue N) =
      (fun t => (lebesgue N).real {x | t < sigma x}) := by
    funext t
    exact integral_indicator_one (isOpen_lt continuous_const hcont).measurableSet
  rwa [heq] at hdct

theorem heightSlope_continuousAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ContinuousAt (heightSlope sigma) s := by
  have hh := height_mem_open hsigma hcont hzero hmax hs
  have hV := superlevelVolume_continuousAt hsigma.2.1 hcont hh.1 (hlevels _ hh)
  exact (hV.comp (height_continuousAt hsigma hcont hzero hmax hs)).inv₀
    (superlevelVolume_pos hsigma.2.1 hcont hh.1 hh.2).ne'

theorem unitSlope_continuousOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    ContinuousOn (unitSlope sigma) (Ioo (0 : ℝ) 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply (heightSlope_continuousAt hsigma hcont hzero hmax hlevels hs).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with a ha
  exact indicator_of_mem ha _

theorem ballRadius_continuousAt {N : ℕ} {k : ℝ → ℝ} {s : ℝ}
    (hk : ContinuousAt k s) (hpos : 0 < k s) :
    ContinuousAt (fun a => ballRadius N (k a)) s := by
  exact (continuousAt_const.mul hk).rpow_const
    (Or.inl (mul_pos (unitBallMass_pos N) hpos).ne')

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Genuine superlevel balls of the intermediate density

At an interior height, the balls after that height contribute a positive
tail at every point strictly inside the current ball. Continuity of the
actual radius supplies a nonempty interval of such balls. Outside it,
monotonicity makes the whole tail zero. The resulting superlevel equality
is an identity for layerCurve, rather than a distribution-law premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

private theorem curveLayer_row_integrable {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (x : Space N) :
    IntegrableOn (fun a => ballLayer N k a x) (Ioo (0 : ℝ) 1) := by
  apply hi.mono'
    (((ballLayer_measurable hk).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  change ‖ballLayer N k a x‖ ≤ k a
  unfold ballLayer
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (hpos a ha)]
  · simpa only [norm_zero] using (hpos a ha).le

private theorem curveLayer_split {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    layerCurve N k x = (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) +
      ∫ a in Ioo s 1, ballLayer N k a x := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr (curveLayer_row_integrable hk hi hpos x)
  have hleft := hint.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨ha.1, ha.2.trans hs.2.le⟩)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hs.2.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨hs.1.le.trans ha.1, ha.2⟩)
  simpa only [intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, layerCurve] using
      (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm

theorem layerCurve_gt_curvePrimitive_iff {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hc : ContinuousAt k s) (x : Space N) :
    curvePrimitive k s < layerCurve N k x ↔ ‖x‖ < ballRadius N (k s) := by
  have hleftsub : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hrightsub : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨hs.1.trans ha.1, ha.2⟩
  have hsplit := curveLayer_split hk hi hpos hs x
  by_cases hb : ‖x‖ < ballRadius N (k s)
  · have hprefix : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) = curvePrimitive k s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hr := ballRadius_antitone (N := N) (hpos a (hleftsub ha))
        (hmono (hleftsub ha) hs ha.2.le)
      exact if_pos (hb.trans_le hr)
    have hn : ∀ᶠ a in 𝓝 s, ‖x‖ < ballRadius N (k a) ∧ a ∈ Ioo (0 : ℝ) 1 :=
      ((ballRadius_continuousAt hc (hpos s hs)).tendsto.eventually
        (eventually_gt_nhds hb)).and (Ioo_mem_nhds hs.1 hs.2)
    obtain ⟨l, u, hsu, hinterval⟩ := hn.exists_Ioo_subset
    have hsupport : Ioo s u ⊆ Function.support (fun a => ballLayer N k a x) ∩ Ioo s 1 := by
      intro a ha
      have hgood := hinterval ⟨hsu.1.trans ha.1, ha.2⟩
      refine ⟨?_, ha.1, hgood.2.2⟩
      change ballLayer N k a x ≠ 0
      rw [ballLayer, if_pos hgood.1]
      exact (hpos a hgood.2).ne'
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo s 1)] (fun a => ballLayer N k a x) := by
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact (hpos a (hrightsub ha)).le
      · exact le_rfl
    have htail : 0 < ∫ a in Ioo s 1, ballLayer N k a x :=
      (setIntegral_pos_iff_support_of_nonneg_ae hnn
        ((curveLayer_row_integrable hk hi hpos x).mono_set hrightsub)).mpr
          ((show 0 < (volume : Measure ℝ) (Ioo s u) by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hsu.2)).trans_le (measure_mono hsupport))
    rw [hsplit, hprefix]
    exact ⟨fun _ => hb, fun _ => lt_add_of_pos_right _ htail⟩
  · have htail : (∫ a in Ioo s 1, ballLayer N k a x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      have hr := ballRadius_antitone (N := N) (hpos s hs)
        (hmono hs (hrightsub ha) ha.1.le)
      exact if_neg (fun hx => hb (hx.trans_le hr))
    have hle : layerCurve N k x ≤ curvePrimitive k s := by
      rw [hsplit, htail, add_zero]
      apply integral_mono_ae
        ((curveLayer_row_integrable hk hi hpos x).mono_set hleftsub) (hi.mono_set hleftsub)
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact le_rfl
      · exact (hpos a (hleftsub ha)).le
    exact ⟨fun h => False.elim ((not_lt_of_ge hle) h), fun h => False.elim (hb h)⟩

theorem layerCurve_superlevel_ball {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hc : ContinuousAt k s) :
    {x | curvePrimitive k s < layerCurve N k x} =
      Metric.ball (0 : Space N) (ballRadius N (k s)) := by
  ext x
  simpa only [mem_setOf_eq, Metric.mem_ball, dist_zero_right] using
    layerCurve_gt_curvePrimitive_iff hk hi hpos hmono hs hc x

theorem layerCurve_superlevel_volume {N : ℕ} (hN : 1 ≤ N) {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hc : ContinuousAt k s) :
    (lebesgue N).real {x | curvePrimitive k s < layerCurve N k x} = (k s)⁻¹ := by
  rw [layerCurve_superlevel_ball hk hi hpos hmono hs hc]
  exact ballRadius_ball_mass hN (hpos s hs)

end TfcTf000.P2Mass
end
end
