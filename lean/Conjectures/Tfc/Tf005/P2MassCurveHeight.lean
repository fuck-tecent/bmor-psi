import Conjectures.Tfc.Tf005.P2MassHeightSlopes
import Conjectures.Tfc.Tf005.P2MassHeightEntropy

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual intermediate curve has the prescribed clipped height

For a positive nondecreasing slope the balls are nested. This proves the
pointwise minimum formula and then the actual clipped-mass identity by
finite-product Fubini. Thus the interpolated height is attached to the
literal probability density curve; this is not an assumed profile law.
Strict interaction convexity and original uniqueness remain separate.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

def curvePrimitive (k : ℝ → ℝ) (s : ℝ) : ℝ := ∫ a in Ioo (0 : ℝ) s, k a

private theorem ballLayer_row_integrable {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (x : Space N) :
    IntegrableOn (fun a => ballLayer N k a x) (Ioo (0 : ℝ) 1) := by
  have hm : AEStronglyMeasurable (fun a => ballLayer N k a x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  apply hi.mono' hm
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  unfold ballLayer
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (hpos a ha)]
  · simpa only [norm_zero] using (hpos a ha).le

private theorem split_row {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    layerCurve N k x = (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) +
      ∫ a in Ioo s 1, ballLayer N k a x := by
  have hrow := ballLayer_row_integrable hk hi hpos x
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr hrow
  have hleft := hint.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨ha.1, ha.2.trans hs.2.le⟩)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hs.2.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨hs.1.le.trans ha.1, ha.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  simpa only [intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, layerCurve] using hsplit.symm

/-- Nested actual balls give a true pointwise clipping identity. -/
theorem layerCurve_min_curvePrimitive {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    min (layerCurve N k x) (curvePrimitive k s) =
      ∫ a in Ioo (0 : ℝ) s, ballLayer N k a x := by
  have hsplit := split_row hk hi hpos hs x
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hrightsubset : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨hs.1.trans ha.1, ha.2⟩
  by_cases hb : ‖x‖ < ballRadius N (k s)
  · have hprefix : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) = curvePrimitive k s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hradius := ballRadius_antitone (N := N) (hpos a (hsubset ha))
        (hmono (hsubset ha) hs ha.2.le)
      exact if_pos (hb.trans_le hradius)
    have hrightnn : 0 ≤ ∫ a in Ioo s 1, ballLayer N k a x := by
      apply integral_nonneg_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact (hpos a (hrightsubset ha)).le
      · exact le_rfl
    have hle : curvePrimitive k s ≤ layerCurve N k x := by rw [hsplit, hprefix]; linarith
    rw [min_eq_right hle, hprefix]
  · have htail : (∫ a in Ioo s 1, ballLayer N k a x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      have hradius := ballRadius_antitone (N := N) (hpos s hs)
        (hmono hs (hrightsubset ha) ha.1.le)
      exact if_neg (fun hx => hb (hx.trans_le hradius))
    have hrowleft := (ballLayer_row_integrable hk hi hpos x).mono_set hsubset
    have hkileft := hi.mono_set hsubset
    have hle : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) ≤ curvePrimitive k s := by
      apply integral_mono_ae hrowleft hkileft
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact le_rfl
      · exact (hpos a (hsubset ha)).le
    rw [hsplit, htail, add_zero, min_eq_left hle]

/-- Fubini follows genuine product finiteness. This is the actual
S_sigma_t(h_t(s))=s relation used by the source path construction. -/
theorem heightMass_layerCurve_curvePrimitive {params : Parameters} (hN : 1 ≤ params.N)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ a ∈ Ioo (0 : ℝ) 1, L ≤ k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    heightMass (layerCurve params.N k) (curvePrimitive k s) = s := by
  have hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a := fun a ha => hL.trans_le (hlower a ha)
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hprod := (ballLayer_integrable_prod (N := params.N) hk hi hL hlower).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set volume hsubset) le_rfl)
  have hswap := integral_integral_swap
    (f := fun (a : ℝ) (x : Space params.N) => ballLayer params.N k a x) hprod
  unfold heightMass clippedDensity
  calc
    _ = ∫ x : Space params.N, (∫ a in Ioo (0 : ℝ) s,
        ballLayer params.N k a x) ∂lebesgue params.N := by
      apply integral_congr_ae
      exact Eventually.of_forall (layerCurve_min_curvePrimitive hk hi hpos hmono hs)
    _ = ∫ a : ℝ in Ioo (0 : ℝ) s, ∫ x : Space params.N,
        ballLayer params.N k a x ∂lebesgue params.N := hswap.symm
    _ = ∫ a in Ioo (0 : ℝ) s, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      exact ballLayer_row_mass hN k (hpos a (hsubset ha))
    _ = s := by norm_num [setIntegral_const, measureReal_def, hs.1.le]

end TfcTf000.P2Mass
