import Conjectures.Tfc.Tf005.P2MassHeightPrimitive
import Conjectures.Tfc.Tf005.P2MassBallLayers
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual heights pay the ball-curve slope hypotheses

Positive nondecreasing slopes come from inverse superlevel volume. Their
measurable extension is zero outside (0,1), preserving the true derivative
there. Compact original density support gives a positive lower slope bound.
Affine combinations of these actual slopes are therefore legal probability
ball curves by BallLayers. Strict interaction convexity remains unproved.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def unitSlope {N : ℕ} (sigma : Profile N) : ℝ → ℝ :=
  (Ioo (0 : ℝ) 1).indicator (heightSlope sigma)

theorem heightSlope_pos {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < heightSlope sigma s := by
  unfold heightSlope
  have hh := height_mem_open hsigma hcont hzero hmax hs
  exact inv_pos.mpr (superlevelVolume_pos hsigma.2.1 hcont hh.1 hh.2)

theorem heightSlope_monotoneOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    MonotoneOn (heightSlope sigma) (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hha := height_mem_open hsigma hcont hzero hmax ha
  have hhb := height_mem_open hsigma hcont hzero hmax hb
  have hh := (height_strictMonoOn hsigma hcont hzero hmax).monotoneOn
    ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab
  have hsubset : {x | height sigma b < sigma x} ⊆ {x | height sigma a < sigma x} :=
    fun x hx => hh.trans_lt hx
  have hmeasure := measureReal_mono hsubset (hsigma.2.1.measure_gt_lt_top hha.1).ne
  unfold heightSlope
  exact (inv_le_inv₀ (superlevelVolume_pos hsigma.2.1 hcont hha.1 hha.2)
    (superlevelVolume_pos hsigma.2.1 hcont hhb.1 hhb.2)).mpr hmeasure

theorem unitSlope_measurable {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    Measurable (unitSlope sigma) := by
  have hmono : Monotone ((Ioo (0 : ℝ) 1).domRestrict (heightSlope sigma)) := by
    intro a b hab
    exact heightSlope_monotoneOn hsigma hcont hzero hmax a.2 b.2 hab
  apply measurable_of_restrict_of_restrict_compl measurableSet_Ioo
  · have hEq : ((Ioo (0 : ℝ) 1).domRestrict (unitSlope sigma)) =
        ((Ioo (0 : ℝ) 1).domRestrict (heightSlope sigma)) := by
      funext s
      simp only [Set.domRestrict, unitSlope, indicator_of_mem s.2]
    rw [hEq]
    exact hmono.measurable
  · have heq : ((Ioo (0 : ℝ) 1)ᶜ).domRestrict (unitSlope sigma) =
        (fun _ : ↥((Ioo (0 : ℝ) 1)ᶜ) => (0 : ℝ)) := by
      funext s
      exact indicator_of_notMem s.2 _
    rw [heq]
    exact measurable_const

theorem unitSlope_integrableOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    IntegrableOn (unitSlope sigma) (Ioo (0 : ℝ) 1) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mp
      (heightSlope_intervalIntegrable hsigma hcont hzero hmax hlevels)
  apply hi.congr
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  exact (indicator_of_mem hs (heightSlope sigma)).symm

/-- The positive lower bound is derived from actual compact support and
the exact original finite superlevel measure, not a profile-height bound. -/
theorem unitSlope_lower_bound {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    {R : ℝ} (hR : 0 < R)
    (hsupport : ∀ x, x ∉ Metric.ball (0 : Space params.N) R → sigma x = 0) :
    0 < ((lebesgue params.N).real (Metric.ball (0 : Space params.N) R))⁻¹ ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        ((lebesgue params.N).real (Metric.ball (0 : Space params.N) R))⁻¹ ≤ unitSlope sigma s := by
  have hVR : 0 < (lebesgue params.N).real (Metric.ball (0 : Space params.N) R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue params.N) 0 hR).ne'
      measure_ball_lt_top.ne
  refine ⟨inv_pos.mpr hVR, ?_⟩
  intro s hs
  have hh := height_mem_open hsigma hcont hzero hmax hs
  have hVS := superlevelVolume_pos hsigma.2.1 hcont hh.1 hh.2
  have hsubset : {x | height sigma s < sigma x} ⊆ Metric.ball (0 : Space params.N) R := by
    intro x hx
    by_contra hnot
    change height sigma s < sigma x at hx
    rw [hsupport x hnot] at hx
    exact (not_lt_of_ge hh.1.le) hx
  have hvolume := measureReal_mono (μ := lebesgue params.N) hsubset measure_ball_lt_top.ne
  rw [unitSlope, indicator_of_mem hs]
  unfold heightSlope
  exact (inv_le_inv₀ hVR hVS).mpr hvolume

theorem affineSlope_densityDomain {params : Parameters} (hN : 1 ≤ params.N)
    {k0 k1 : ℝ → ℝ} (hm0 : Measurable k0) (hm1 : Measurable k1)
    (hi0 : IntegrableOn k0 (Ioo (0 : ℝ) 1))
    (hi1 : IntegrableOn k1 (Ioo (0 : ℝ) 1))
    {L0 L1 : ℝ} (hL0 : 0 < L0) (hL1 : 0 < L1)
    (hl0 : ∀ s ∈ Ioo (0 : ℝ) 1, L0 ≤ k0 s)
    (hl1 : ∀ s ∈ Ioo (0 : ℝ) 1, L1 ≤ k1 s)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    DensityDomain params (layerCurve params.N (fun s => (1 - t) * k0 s + t * k1 s)) := by
  have hL : 0 < min L0 L1 := lt_min hL0 hL1
  apply layerCurve_densityDomain hN
    ((measurable_const.mul hm0).add (measurable_const.mul hm1))
    ((hi0.const_mul (1 - t)).add (hi1.const_mul t)) hL
  intro s hs
  change min L0 L1 ≤ (1 - t) * k0 s + t * k1 s
  have h0 : min L0 L1 ≤ k0 s := (min_le_left _ _).trans (hl0 s hs)
  have h1 : min L0 L1 ≤ k1 s := (min_le_right _ _).trans (hl1 s hs)
  have ha := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2)
  have hb := mul_le_mul_of_nonneg_left h1 ht.1
  nlinarith

end TfcTf000.P2Mass
