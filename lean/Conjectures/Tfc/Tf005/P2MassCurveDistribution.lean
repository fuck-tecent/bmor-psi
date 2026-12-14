import Conjectures.Tfc.Tf005.P2MassCurveHeight
import Conjectures.Tfc.Tf005.P2MassHeightSlopeContinuity

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
