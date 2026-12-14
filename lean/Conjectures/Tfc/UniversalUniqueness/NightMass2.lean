import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightMass1

-- TF005 quadratic mass comparison, sharing the TF027 scaling definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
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
end

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

open RadialBoundary

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem ball_real_mass {N : ℕ} {r : ℝ} (hr : 0 < r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) = r ^ N * unitBallMass N := by
  have hv := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hr
  change (lebesgue N (Metric.ball 0 r)).toReal =
    r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using congrArg ENNReal.toReal hv

theorem ballRadius_eq_of_ball_mass {N : ℕ} (hN : 1 ≤ N) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hvolume : (lebesgue N).real (Metric.ball (0 : Space N) r) = a⁻¹) :
    ballRadius N a = r := by
  have hrad := ballRadius_pos (N := N) ha
  have hp : ballRadius N a ^ N * unitBallMass N = r ^ N * unitBallMass N := by
    rw [← ball_real_mass hrad, ← ball_real_mass hr,
      ballRadius_ball_mass hN ha, hvolume]
  have heq := mul_right_cancel₀ (unitBallMass_pos N).ne' hp
  exact (pow_left_inj₀ hrad.le hr.le
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))).mp heq

theorem superlevel_is_ball {N : ℕ} {sigma : Profile N} {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hfcont : ContinuousOn f (Icc 0 R))
    (hfanti : StrictAntiOn f (Icc 0 R))
    (hout : ∀ r, R ≤ r → f r = 0) (hrep : ∀ x, sigma x = f ‖x‖)
    {h : ℝ} (hh : h ∈ Ioo 0 (sigma 0)) :
    ∃ r ∈ Ioo 0 R, {x | h < sigma x} = Metric.ball (0 : Space N) r := by
  have hfR : f R = 0 := hout R le_rfl
  have hf0 : f 0 = sigma 0 := by simpa only [norm_zero] using (hrep 0).symm
  have hhf : h ∈ Icc (f R) (f 0) := by
    rw [hfR, hf0]
    exact ⟨hh.1.le, hh.2.le⟩
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hR.le hfcont hhf
  have hr0 : 0 < r := by
    by_contra hnot
    have hz : r = 0 := le_antisymm (le_of_not_gt hnot) hr.1
    rw [hz, hf0] at hfr
    exact hh.2.ne hfr.symm
  have hrR : r < R := by
    by_contra hnot
    have hz : r = R := le_antisymm hr.2 (le_of_not_gt hnot)
    rw [hz, hfR] at hfr
    exact hh.1.ne hfr
  refine ⟨r, ⟨hr0, hrR⟩, ?_⟩
  ext x
  simp only [mem_setOf_eq, Metric.mem_ball, dist_zero_right]
  rw [hrep x]
  constructor
  · intro hx
    have hxR : ‖x‖ < R := by
      by_contra hnot
      rw [hout _ (le_of_not_gt hnot)] at hx
      exact (not_lt_of_ge hh.1.le) hx
    by_contra hnot
    have hf := hfanti.antitoneOn hr ⟨norm_nonneg x, hxR.le⟩ (le_of_not_gt hnot)
    rw [hfr] at hf
    exact (not_le_of_gt hx) hf
  · intro hx
    have hf := hfanti ⟨norm_nonneg x, (hx.trans hrR).le⟩ hr hx
    rwa [hfr] at hf

theorem height_superlevel_ball {params : Parameters} {sigma : Profile params.N}
    (hN : 1 ≤ params.N) (hsigma : DensityDomain params sigma)
    (hcont : Continuous sigma) (hzero : 0 ≤ sigma 0)
    (hmax : ∀ x, sigma x ≤ sigma 0) {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hfcont : ContinuousOn f (Icc 0 R))
    (hfanti : StrictAntiOn f (Icc 0 R))
    (hout : ∀ r, R ≤ r → f r = 0) (hrep : ∀ x, sigma x = f ‖x‖)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    {x | height sigma s < sigma x} =
      Metric.ball (0 : Space params.N) (ballRadius params.N (heightSlope sigma s)) := by
  have hh := height_mem_open hsigma hcont hzero hmax hs
  obtain ⟨r, hr, hset⟩ := superlevel_is_ball hR hfcont hfanti hout hrep hh
  have hvolume : (lebesgue params.N).real (Metric.ball (0 : Space params.N) r) =
      (heightSlope sigma s)⁻¹ := by
    rw [← hset]
    simp only [heightSlope, inv_inv]
  have hradius := ballRadius_eq_of_ball_mass hN
    (heightSlope_pos hsigma hcont hzero hmax hs) hr.1 hvolume
  rw [hset, hradius]

theorem ballLayer_unitSlope_eq {params : Parameters} {sigma : Profile params.N}
    (hN : 1 ≤ params.N) (hsigma : DensityDomain params sigma)
    (hcont : Continuous sigma) (hzero : 0 ≤ sigma 0)
    (hmax : ∀ x, sigma x ≤ sigma 0) {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hfcont : ContinuousOn f (Icc 0 R))
    (hfanti : StrictAntiOn f (Icc 0 R))
    (hout : ∀ r, R ≤ r → f r = 0) (hrep : ∀ x, sigma x = f ‖x‖)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (x : Space params.N) :
    ballLayer params.N (unitSlope sigma) s x =
      if height sigma s < sigma x then heightSlope sigma s else 0 := by
  have hset := height_superlevel_ball hN hsigma hcont hzero hmax
    hR hfcont hfanti hout hrep hs
  have hmem : (height sigma s < sigma x) ↔
      ‖x‖ < ballRadius params.N (heightSlope sigma s) := by
    have hm : x ∈ {x | height sigma s < sigma x} ↔
        x ∈ Metric.ball (0 : Space params.N) (ballRadius params.N (heightSlope sigma s)) := by
      rw [hset]
    simpa only [mem_setOf_eq, Metric.mem_ball, dist_zero_right] using hm
  simp only [ballLayer, unitSlope, indicator_of_mem hs, ← hmem]

theorem layerCurve_unitSlope_eq {params : Parameters} {sigma : Profile params.N}
    (hN : 1 ≤ params.N) (hsigma : DensityDomain params sigma)
    (hcont : Continuous sigma) (hnonnegative : ∀ x, 0 ≤ sigma x)
    (hmax : ∀ x, sigma x ≤ sigma 0) (hlevels : NullPositiveLevels sigma)
    {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hfcont : ContinuousOn f (Icc 0 R)) (hfanti : StrictAntiOn f (Icc 0 R))
    (hout : ∀ r, R ≤ r → f r = 0) (hrep : ∀ x, sigma x = f ‖x‖) :
    layerCurve params.N (unitSlope sigma) = sigma := by
  funext x
  calc
    _ = heightLayerDensity sigma x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact ballLayer_unitSlope_eq hN hsigma hcont (hnonnegative 0) hmax
        hR hfcont hfanti hout hrep hs x
    _ = sigma x := heightLayerDensity_eq hsigma hcont (hnonnegative 0) hmax
      hlevels x (hnonnegative x)

theorem canonicalDensity_layerCurve {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    layerCurve params.N (unitSlope (canonicalDensity (params := params) w)) =
      canonicalDensity (params := params) w := by
  obtain ⟨hdom, hcont, hnonneg, hmax, hlevels⟩ := original_ground_height_inputs hu hp2 w
  let i : Fin params.N := ⟨0, hu.isAdmissible.N_pos⟩
  let theta := ReflectionCenter.axis i
  have htheta : ‖theta‖ = 1 := ReflectionCenter.axis_norm i
  have hR := (OriginalPositiveInverse.ground_support_p_eq_two w hu hp2).1
  have hfcont : ContinuousOn (canonicalRadialDensity (params := params) w theta)
      (Icc 0 w.supportRadius) :=
    (hcont.comp (continuous_id.smul continuous_const)).continuousOn
  exact layerCurve_unitSlope_eq hu.isAdmissible.1 hdom hcont hnonneg hmax hlevels
    hR hfcont (canonicalRadialDensity_strictAntiOn hu hp2 w htheta)
    (fun r hr => canonicalRadialDensity_zero_outside w htheta hR hr)
    (canonicalDensity_radial hu hp2 w htheta)

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def radialCapPrimitive (N : ℕ) (r R : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..R, s ^ N * ballCapVolume N r 1 s

theorem radialCap_intervalIntegrable_pos (N : ℕ) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    IntervalIntegrable (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) volume 0 R := by
  have hi := (integrableOn_fun_norm_addHaar (lebesgue (N + 1))).mp
    (ballPair_cap_radial_integrable N R r)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
  simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, smul_eq_mul] using hi

theorem ballPairInteraction_eq_radialCap {N : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ballPairInteraction (N + 1) R r =
      1 - ((N + 1 : ℕ) : ℝ) / (unitBallMass (N + 1) * r ^ (N + 1) * R ^ (N + 1)) *
        radialCapPrimitive N r R := by
  rw [ballPairInteraction_eq_one_sub_near hR hr,
    ballPairNear_eq_radial_cap, ball_real_mass hR, ball_real_mass hr]
  unfold radialCapPrimitive
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', hR.ne']

theorem radialCapPrimitive_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (radialCapPrimitive N r) (R ^ N * ballCapVolume N r 1 R) R := by
  let U : Set ℝ := Ioo |r - 1| (r + 1)
  have hlocal : ∀ s ∈ U, ContinuousAt (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) s := by
    intro s hs
    have hs0 : 0 < s := (abs_nonneg _).trans_lt hs.1
    exact (continuousAt_id.pow N).mul
      (ballCapVolume_hasDerivAt_distance hN hr hs0 hs.1 hs.2).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (radialCap_intervalIntegrable_pos N hR r)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hlocal R ⟨hlow, hupp⟩)
    (hlocal R ⟨hlow, hupp⟩)

theorem ballPairInteraction_hasDerivAt_radius {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) t r)
      (((N + 1 : ℕ) : ℝ) /
        (unitBallMass (N + 1) * r ^ (N + 1) * R ^ (N + 2)) *
        (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N r R -
          R ^ (N + 1) * ballCapVolume N r 1 R)) R := by
  let A : ℝ := ((N + 1 : ℕ) : ℝ) / (unitBallMass (N + 1) * r ^ (N + 1))
  have hJ := radialCapPrimitive_hasDerivAt hN hR hr hlow hupp
  have hmodel := ((hJ.const_mul A).div ((hasDerivAt_id R).pow (N + 1))
    (pow_ne_zero _ hR.ne')).const_sub 1
  have heq : (fun t => ballPairInteraction (N + 1) t r) =ᶠ[𝓝 R]
      (fun t => 1 - A * radialCapPrimitive N r t / t ^ (N + 1)) := by
    filter_upwards [eventually_gt_nhds hR] with t ht
    rw [ballPairInteraction_eq_radialCap ht hr]
    dsimp [A]
    field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', ht.ne']
  have hphysical := hmodel.congr_of_eventuallyEq heq
  apply hphysical.congr_deriv
  dsimp [A]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', hR.ne']
  ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def exteriorCapPrimitive (N : ℕ) (r R : ℝ) : ℝ :=
  ∫ s in R..(r + 1), s ^ N * ballCapVolume N r 1 s

theorem ballPairNear_total_row {N : ℕ} {r : ℝ} (hr : 0 < r) (y : Space N) :
    (∫ x, (ballPairNearSet N (r + 1) r).indicator (fun _ => (1 : ℝ)) (x, y)
      ∂lebesgue N) =
        (Metric.ball (0 : Space N) r).indicator (fun _ => unitBallMass N) y := by
  classical
  by_cases hy : y ∈ Metric.ball (0 : Space N) r
  · rw [indicator_of_mem hy]
    have hynorm : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have heq : (fun x => (ballPairNearSet N (r + 1) r).indicator
        (fun _ => (1 : ℝ)) (x, y)) = (Metric.ball y 1).indicator (fun _ => (1 : ℝ)) := by
      funext x
      have hmem : (x, y) ∈ ballPairNearSet N (r + 1) r ↔ x ∈ Metric.ball y 1 := by
        constructor
        · intro h
          have hxy := h.2
          change ‖x - y‖ < 1 at hxy
          simpa only [Metric.mem_ball, dist_eq_norm] using hxy
        · intro h
          have hxy : ‖x - y‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using h
          have hxn : ‖x‖ < r + 1 := by
            have hnorm : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa only [sub_add_cancel] using norm_add_le (x - y) y
            linarith
          have hx : x ∈ Metric.ball (0 : Space N) (r + 1) := by
            simpa only [Metric.mem_ball, dist_zero_right] using hxn
          exact ⟨⟨hx, hy⟩, hxy⟩
      by_cases hx : x ∈ Metric.ball y 1
      · simp only [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
      · have hout : (x, y) ∉ ballPairNearSet N (r + 1) r := fun h => hx (hmem.mp h)
        simp only [indicator_of_notMem hx, indicator_of_notMem hout]
    rw [heq]
    have hm := Measure.addHaar_ball_of_pos (lebesgue N) y (zero_lt_one : (0 : ℝ) < 1)
    have hreal : (lebesgue N).real (Metric.ball y 1) = unitBallMass N := by
      simpa [measureReal_def, unitBallMass] using congrArg ENNReal.toReal hm
    exact (integral_indicator_one measurableSet_ball).trans hreal
  · rw [indicator_of_notMem hy]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    have hmem : (x, y) ∉ ballPairNearSet N (r + 1) r := by
      intro h
      have h3 : y ∈ Metric.ball (0 : Space N) r := by
        have h4 : x ∈ Metric.ball (0 : Space N) (r + 1) ∧
            y ∈ Metric.ball (0 : Space N) r := by
          simpa only [ballPairNearSet, ballPairDomain, mem_inter_iff, Set.mem_prod,
            mem_setOf_eq] using h.1
        exact h4.2
      exact hy h3
    simpa only [Pi.zero_apply] using
      (indicator_of_notMem (s := ballPairNearSet N (r + 1) r) (f := fun _ => (1 : ℝ)) hmem)

theorem ballPairNear_total {N : ℕ} {r : ℝ} (hr : 0 < r) :
    ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N (r + 1) r) =
      unitBallMass N ^ 2 * r ^ N := by
  have hi := ballPairNear_indicator_integrable N (r + 1) r
  calc
    _ = ∫ z, (ballPairNearSet N (r + 1) r).indicator (fun _ => (1 : ℝ)) z
        ∂((lebesgue N).prod (lebesgue N)) :=
      (integral_indicator_one (ballPairNearSet_measurable N (r + 1) r)).symm
    _ = ∫ y, ∫ x, (ballPairNearSet N (r + 1) r).indicator (fun _ => (1 : ℝ)) (x, y)
        ∂lebesgue N ∂lebesgue N := integral_prod_symm _ hi
    _ = ∫ y, (Metric.ball (0 : Space N) r).indicator (fun _ => unitBallMass N) y
        ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall (ballPairNear_total_row hr)
    _ = unitBallMass N ^ 2 * r ^ N := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        ball_real_mass hr]
      ring

theorem radialCapPrimitive_total (N : ℕ) {r : ℝ} (hr : 0 < r) :
    radialCapPrimitive N r (r + 1) =
      unitBallMass (N + 1) * r ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
  have h := ballPairNear_eq_radial_cap N (r + 1) r
  rw [ballPairNear_total hr] at h
  have hR : 0 < r + 1 := add_pos hr zero_lt_one
  have hj : (∫ s in Ioo (0 : ℝ) (r + 1), s ^ N * ballCapVolume N r 1 s) =
      radialCapPrimitive N r (r + 1) := by
    unfold radialCapPrimitive
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  rw [hj] at h
  have hn : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  apply (eq_div_iff hn.ne').mpr
  apply mul_left_cancel₀ (unitBallMass_pos (N + 1)).ne'
  calc
    _ = ((N + 1 : ℕ) : ℝ) * unitBallMass (N + 1) * radialCapPrimitive N r (r + 1) := by ring
    _ = unitBallMass (N + 1) ^ 2 * r ^ (N + 1) := h.symm
    _ = _ := by ring

theorem radialCapPrimitive_add_exterior {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    radialCapPrimitive N r R + exteriorCapPrimitive N r R =
      radialCapPrimitive N r (r + 1) := by
  have hI := radialCap_intervalIntegrable_pos N (add_pos hr zero_lt_one) r
  have hleft := radialCap_intervalIntegrable_pos N hR r
  have hright := hI.mono_set (by
    rw [uIcc_of_le hupp.le, uIcc_of_le (add_pos hr zero_lt_one).le]
    exact fun s hs => ⟨hR.le.trans hs.1, hs.2⟩)
  exact intervalIntegral.integral_add_adjacent_intervals hleft hright

theorem ballPairInteraction_eq_exteriorCap {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    ballPairInteraction (N + 1) R r = 1 - (R ^ (N + 1))⁻¹ +
      ((N + 1 : ℕ) : ℝ) /
        (unitBallMass (N + 1) * R ^ (N + 1) * r ^ (N + 1)) * exteriorCapPrimitive N r R := by
  have hsum := radialCapPrimitive_add_exterior (N := N) hR hr hupp
  rw [radialCapPrimitive_total N hr] at hsum
  have hJ : radialCapPrimitive N r R = unitBallMass (N + 1) * r ^ (N + 1) /
      ((N + 1 : ℕ) : ℝ) - exteriorCapPrimitive N r R := by linarith only [hsum]
  rw [ballPairInteraction_eq_radialCap hR hr, hJ]
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne', hr.ne', hn]
  ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

theorem coordinateInsert_axis_continuous (N : ℕ) :
    Continuous (fun d : ℝ => coordinateInsert N d (0 : Space N)) := by
  unfold coordinateInsert
  fun_prop

theorem ballCapVolume_joint_continuousAt (N : ℕ) {r : ℝ} (hr : 0 < r) (d : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => ballCapVolume N z.1 1 z.2) (r, d) := by
  let F : (ℝ × ℝ) → Space (N + 1) → ℝ := fun z =>
    (Metric.ball 0 z.1 ∩ Metric.ball (coordinateInsert N z.2 0) 1).indicator
      (fun _ => (1 : ℝ))
  let B : Space (N + 1) → ℝ :=
    (Metric.ball (0 : Space (N + 1)) (r + 1)).indicator (fun _ => (1 : ℝ))
  have hB : Integrable B (lebesgue (N + 1)) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hmeas : ∀ᶠ z in 𝓝 (r, d), AEStronglyMeasurable (F z) (lebesgue (N + 1)) :=
    Eventually.of_forall fun z =>
      ((measurable_const : Measurable (fun _ : Space (N + 1) => (1 : ℝ))).indicator
        (measurableSet_ball.inter measurableSet_ball)).aestronglyMeasurable
  have hbound : ∀ᶠ z in 𝓝 (r, d), ∀ᵐ y ∂lebesgue (N + 1), ‖F z y‖ ≤ B y := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually
      (eventually_lt_nhds (show r < r + 1 by linarith))] with z hz
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ Metric.ball (0 : Space (N + 1)) z.1 ∩
          Metric.ball (coordinateInsert N z.2 0) 1
      · have hyB : y ∈ Metric.ball (0 : Space (N + 1)) (r + 1) :=
          lt_trans hy.1 hz
        simp only [F, B, indicator_of_mem hy, indicator_of_mem hyB, norm_one, le_refl]
      · simp only [F, indicator_of_notMem hy, norm_zero]
        by_cases hyB : y ∈ Metric.ball (0 : Space (N + 1)) (r + 1)
        · simp only [B, indicator_of_mem hyB, zero_le_one]
        · simp only [B, indicator_of_notMem hyB, le_refl]
  have hneR : ∀ᵐ y ∂lebesgue (N + 1), ‖y‖ ≠ r := by
    have hs : {y : Space (N + 1) | ‖y‖ = r} = Metric.sphere 0 r := by
      ext y
      simp only [mem_setOf_eq, Metric.mem_sphere, dist_zero_right]
    rw [ae_iff]
    simpa only [not_not, hs] using
      Measure.addHaar_sphere_of_ne_zero (lebesgue (N + 1)) 0 hr.ne'
  have hneD : ∀ᵐ y ∂lebesgue (N + 1), ‖y - coordinateInsert N d 0‖ ≠ 1 := by
    have hs : {y : Space (N + 1) | ‖y - coordinateInsert N d 0‖ = 1} =
        Metric.sphere (coordinateInsert N d 0) 1 := by
      ext y
      simp only [mem_setOf_eq, Metric.mem_sphere, dist_eq_norm]
    rw [ae_iff]
    simpa only [not_not, hs] using
      Measure.addHaar_sphere_of_ne_zero (lebesgue (N + 1))
        (coordinateInsert N d 0) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hcont : ∀ᵐ y ∂lebesgue (N + 1), ContinuousAt (fun z => F z y) (r, d) := by
    filter_upwards [hneR, hneD] with y hyR hyD
    have hfirst : ∀ᶠ z : ℝ × ℝ in 𝓝 (r, d), (‖y‖ < z.1 ↔ ‖y‖ < r) := by
      by_cases hy : ‖y‖ < r
      · filter_upwards [continuous_fst.continuousAt.tendsto.eventually
          (eventually_gt_nhds hy)] with z hz
        simp only [hy, hz]
      · have hlt : r < ‖y‖ := lt_of_le_of_ne (not_lt.mp hy) hyR.symm
        filter_upwards [continuous_fst.continuousAt.tendsto.eventually
          (eventually_lt_nhds hlt)] with z hz
        have hz' : ¬‖y‖ < z.1 := not_lt_of_ge hz.le
        simp only [hy, hz']
    have hc : Continuous (fun z : ℝ × ℝ => ‖y - coordinateInsert N z.2 0‖) :=
      (continuous_const.sub ((coordinateInsert_axis_continuous N).comp continuous_snd)).norm
    have hsecond : ∀ᶠ z : ℝ × ℝ in 𝓝 (r, d),
        (‖y - coordinateInsert N z.2 0‖ < 1 ↔ ‖y - coordinateInsert N d 0‖ < 1) := by
      by_cases hy : ‖y - coordinateInsert N d 0‖ < 1
      · filter_upwards [hc.continuousAt.tendsto.eventually (eventually_lt_nhds hy)] with z hz
        simp only [hy, hz]
      · have hlt : 1 < ‖y - coordinateInsert N d 0‖ :=
          lt_of_le_of_ne (not_lt.mp hy) hyD.symm
        filter_upwards [hc.continuousAt.tendsto.eventually (eventually_gt_nhds hlt)] with z hz
        have hz' : ¬‖y - coordinateInsert N z.2 0‖ < 1 := not_lt_of_ge hz.le
        simp only [hy, hz']
    have heq : (fun z => F z y) =ᶠ[𝓝 (r, d)] (fun _ => F (r, d) y) := by
      filter_upwards [hfirst, hsecond] with z hz₁ hz₂
      simp only [F, indicator, mem_inter_iff, Metric.mem_ball, dist_eq_norm,
        sub_zero, hz₁, hz₂]
    exact continuousAt_const.congr_of_eventuallyEq heq
  have hc := continuousAt_of_dominated hmeas hbound hB hcont
  apply hc.congr_of_eventuallyEq
  exact Eventually.of_forall fun z =>
    (integral_indicator_one (measurableSet_ball.inter measurableSet_ball)).symm

theorem ballCapVolume_joint_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => ballCapVolume N z.1 1 z.2) {z | 0 < z.1} :=
  fun z hz => (ballCapVolume_joint_continuousAt N hz z.2).continuousWithinAt

theorem ballCapVolume_distance_continuous (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Continuous (ballCapVolume N r 1) :=
  continuous_iff_continuousAt.mpr fun d =>
    (ballCapVolume_joint_continuousAt N hr d).comp
      (continuousAt_const.prodMk continuousAt_id)

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capWeightedPrimitive (N : ℕ) (r s : ℝ) : ℝ :=
  unitBallMass N * s ^ (N + 1) * capPrimitive N (s - capPlane r s)

def capCancellationModel (N : ℕ) (r s : ℝ) : ℝ :=
  unitBallMass N * s ^ N * (((N + 1 : ℕ) : ℝ) * capPrimitive N (s - capPlane r s) -
    capPlane r s * capCrossSection N r s)

theorem capPrimitive_continuous (N : ℕ) : Continuous (capPrimitive N) :=
  continuous_iff_continuousAt.mpr fun a => (capPrimitive_hasDerivAt N a).continuousAt

theorem capWeightedPrimitive_hasDerivAt (N : ℕ) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (capWeightedPrimitive N r) (capCancellationModel N r s) s := by
  have hp := capPlane_hasDerivAt_distance (r := r) hs.ne'
  have hJ := (capPrimitive_hasDerivAt N (s - capPlane r s)).comp s
    ((hasDerivAt_id s).sub hp)
  have h := (((hasDerivAt_id s).pow (N + 1)).mul hJ).const_mul (unitBallMass N)
  have heq : capWeightedPrimitive N r =ᶠ[𝓝 s]
      (fun y => unitBallMass N * (y ^ (N + 1) * capPrimitive N (y - capPlane r y))) := by
    exact Eventually.of_forall fun y => by unfold capWeightedPrimitive; ring
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  unfold capCancellationModel
  rw [capCrossSection_eq_first (N := N) (r := r) hs.ne']
  simp only [Nat.add_sub_cancel, mul_one, id_eq, Pi.pow_apply, Pi.sub_apply,
    Function.comp_apply, pow_succ]
  field_simp [hs.ne']
  ring

theorem capCancellationModel_continuousOn (N : ℕ) (r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (capCancellationModel N r) (Icc a b) := by
  have hp : ContinuousOn (capPlane r) (Icc a b) :=
    continuousOn_of_forall_continuousAt fun s hs =>
      (capPlane_hasDerivAt_distance (r := r) (ha.trans_le hs.1).ne').continuousAt
  have hJ : ContinuousOn (fun s => capPrimitive N (s - capPlane r s)) (Icc a b) :=
    (capPrimitive_continuous N).comp_continuousOn (continuousOn_id.sub hp)
  have hC : ContinuousOn (capCrossSection N r) (Icc a b) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ) / 2)).comp_continuousOn
      (continuousOn_const.sub (hp.pow 2))
  exact (continuousOn_const.mul (continuousOn_id.pow N)).mul
    ((continuousOn_const.mul hJ).sub (hp.mul hC))

theorem capCancellationModel_eq_physical {N : ℕ} (hN : 1 ≤ N) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hlow : |r - 1| < s) (hupp : s < r + 1) :
    s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
      r * deriv (fun t => ballCapVolume N t 1 s) r) = capCancellationModel N r s := by
  rw [(ballCapVolume_hasDerivAt_radius hN hr hs hlow hupp).deriv,
    ballCapVolume_eq_capPrimitive hN hr hs hlow hupp]
  unfold capCancellationModel
  rw [pow_succ]
  field_simp [hr.ne']
  ring

theorem physical_cap_cancellation {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    IntervalIntegrable (fun s : ℝ => s ^ N *
      (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r)) volume R (r + 1) ∧
    (∫ s in R..(r + 1), s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
      r * deriv (fun t => ballCapVolume N t 1 s) r)) =
        -unitBallMass N * R ^ (N + 1) * capPrimitive N (R - capPlane r R) := by
  let G := capCancellationModel N r
  have hGI : IntervalIntegrable G volume R (r + 1) :=
    (capCancellationModel_continuousOn N r hR).intervalIntegrable_of_Icc hupp.le
  have hE : ContinuousOn (capWeightedPrimitive N r) (Icc R (r + 1)) :=
    continuousOn_of_forall_continuousAt fun s hs =>
      (capWeightedPrimitive_hasDerivAt N r (hR.trans_le hs.1)).continuousAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hupp.le hE
    (fun s hs => capWeightedPrimitive_hasDerivAt N r (hR.trans hs.1)) hGI
  have hplane : capPlane r (r + 1) = r := by
    unfold capPlane
    field_simp [(add_pos hr zero_lt_one).ne']
    ring
  have hupper : capWeightedPrimitive N r (r + 1) = 0 := by
    unfold capWeightedPrimitive
    rw [hplane, show r + 1 - r = (1 : ℝ) by ring]
    simp only [capPrimitive, intervalIntegral.integral_same, mul_zero]
  have hEq : ∀ s ∈ Ioo R (r + 1),
      s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r) = G s := by
    intro s hs
    exact capCancellationModel_eq_physical hN hr (hR.trans hs.1) (hlow.trans hs.1) hs.2
  have hactualI : IntervalIntegrable (fun s : ℝ => s ^ N *
      (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r)) volume R (r + 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mp hGI).congr_fun
      (fun s hs => (hEq s hs).symm) measurableSet_Ioo
  refine ⟨hactualI, ?_⟩
  calc
    _ = ∫ s in R..(r + 1), G s := by
      simp only [intervalIntegral.integral_of_le hupp.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hEq
    _ = capWeightedPrimitive N r (r + 1) - capWeightedPrimitive N r R := hFTC
    _ = _ := by rw [hupper]; unfold capWeightedPrimitive; ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

def capModelRadiusGradient (N : ℕ) (r d : ℝ) : ℝ :=
  unitBallMass N *
    ((1 - (d - capPlane r d) ^ 2) ^ ((N : ℝ) / 2) * r / d +
      ((N + 1 : ℕ) : ℝ) * r ^ N * capPrimitive N (capPlane r d / r) -
      r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) *
        (d⁻¹ - capPlane r d / r ^ 2))

def capModelDistanceGradient (N : ℕ) (r d : ℝ) : ℝ :=
  unitBallMass N *
    (-((1 - (d - capPlane r d) ^ 2) ^ ((N : ℝ) / 2)) * (capPlane r d / d) -
      r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) *
        ((1 - capPlane r d / d) / r))

theorem capFormula_hasDerivAt (N : ℕ) {r d : ℝ → ℝ} {r' d' x : ℝ}
    (hr : HasDerivAt r r' x) (hd : HasDerivAt d d' x)
    (hr0 : r x ≠ 0) (hd0 : d x ≠ 0) :
    HasDerivAt (fun t => capFormula N (r t) (d t))
      (capModelRadiusGradient N (r x) (d x) * r' +
        capModelDistanceGradient N (r x) (d x) * d') x := by
  have hp : HasDerivAt (fun t => capPlane (r t) (d t))
      (r x / d x * r' + (1 - capPlane (r x) (d x) / d x) * d') x := by
    have h := (((hd.pow 2).add (hr.pow 2)).sub_const 1).div
      (hd.const_mul 2) (mul_ne_zero two_ne_zero hd0)
    apply h.congr_deriv
    unfold capPlane
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp [hd0] <;> ring
  have hJ0 := (capPrimitive_hasDerivAt N (d x - capPlane (r x) (d x))).comp x (hd.sub hp)
  have hJ1 := (capPrimitive_hasDerivAt N (capPlane (r x) (d x) / r x)).comp
    (h := fun t => capPlane (r t) (d t) / r t) x (hp.div hr hr0)
  have hmodel := (hJ0.add ((hr.pow (N + 1)).mul hJ1)).const_mul (unitBallMass N)
  apply hmodel.congr_deriv
  unfold capModelRadiusGradient capModelDistanceGradient
  simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply, Function.comp_apply]
  field_simp [hr0, hd0] <;> ring

theorem capFormula_hasDerivAt_radius (N : ℕ) {r d : ℝ} (hr : r ≠ 0) (hd : d ≠ 0) :
    HasDerivAt (fun t => capFormula N t d) (capModelRadiusGradient N r d) r := by
  simpa only [mul_one, mul_zero, add_zero, id_eq] using
    capFormula_hasDerivAt N (hasDerivAt_id r) (hasDerivAt_const r d) hr hd

theorem capFormula_hasDerivAt_distance (N : ℕ) {r d : ℝ} (hr : r ≠ 0) (hd : d ≠ 0) :
    HasDerivAt (capFormula N r) (capModelDistanceGradient N r d) d := by
  simpa only [mul_zero, zero_add, mul_one, id_eq] using
    capFormula_hasDerivAt N (hasDerivAt_const d r) (hasDerivAt_id d) hr hd

theorem capModelGradients_continuousOn (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capModelRadiusGradient N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} ∧
    ContinuousOn (fun z : ℝ × ℝ => capModelDistanceGradient N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
  let U : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}
  have hr0 : ∀ z ∈ U, z.1 ≠ 0 := fun z hz => hz.1.ne'
  have hd0 : ∀ z ∈ U, z.2 ≠ 0 := fun z hz => hz.2.ne'
  have hp : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2) U :=
    (((continuousOn_snd.pow 2).add (continuousOn_fst.pow 2)).sub continuousOn_const).div
      (continuousOn_const.mul continuousOn_snd)
      (fun z hz => mul_ne_zero (two_ne_zero) (hd0 z hz))
  have hb : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2 / z.1) U :=
    hp.div continuousOn_fst hr0
  have hC0 : ContinuousOn (fun z : ℝ × ℝ =>
      (1 - (z.2 - capPlane z.1 z.2) ^ 2) ^ ((N : ℝ) / 2)) U :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ) / 2)).comp_continuousOn
      (continuousOn_const.sub ((continuousOn_snd.sub hp).pow 2))
  have hC1 : ContinuousOn (fun z : ℝ × ℝ =>
      (1 - (capPlane z.1 z.2 / z.1) ^ 2) ^ ((N : ℝ) / 2)) U :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ) / 2)).comp_continuousOn
      (continuousOn_const.sub (hb.pow 2))
  have hJ := (capPrimitive_continuous N).comp_continuousOn hb
  have hpr : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2 / z.1 ^ 2) U :=
    hp.div (continuousOn_fst.pow 2) (fun z hz => pow_ne_zero _ (hr0 z hz))
  have hpd : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2 / z.2) U :=
    hp.div continuousOn_snd hd0
  have hdInv : ContinuousOn (fun z : ℝ × ℝ => z.2⁻¹) U :=
    continuousOn_snd.inv₀ hd0
  constructor
  · exact continuousOn_const.mul
      ((((hC0.mul continuousOn_fst).div continuousOn_snd hd0).add
        ((continuousOn_const.mul (continuousOn_fst.pow N)).mul hJ)).sub
          (((continuousOn_fst.pow (N + 1)).mul hC1).mul (hdInv.sub hpr)))
  · exact continuousOn_const.mul
      (((hC0.neg.mul hpd).sub
        (((continuousOn_fst.pow (N + 1)).mul hC1).mul
          ((continuousOn_const.sub hpd).div continuousOn_fst hr0))))

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capTailUnitIntegrand (N : ℕ) (R r a : ℝ) : ℝ :=
  let s := R + (r + 1 - R) * a
  s ^ N * capFormula N r s

def capTailUnitGradient (N : ℕ) (R r a : ℝ) : ℝ :=
  let s := R + (r + 1 - R) * a
  (N : ℝ) * s ^ (N - 1) * a * capFormula N r s + s ^ N *
    (capModelRadiusGradient N r s + capModelDistanceGradient N r s * a)

private theorem capFormula_joint_continuousOn (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capFormula N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
  let U : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}
  have hp : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2) U :=
    (((continuousOn_snd.pow 2).add (continuousOn_fst.pow 2)).sub continuousOn_const).div
      (continuousOn_const.mul continuousOn_snd)
      (fun z hz => mul_ne_zero two_ne_zero hz.2.ne')
  have hJ0 := (capPrimitive_continuous N).comp_continuousOn (continuousOn_snd.sub hp)
  have hJ1 := (capPrimitive_continuous N).comp_continuousOn
    (hp.div continuousOn_fst (fun z hz => hz.1.ne'))
  exact continuousOn_const.mul (hJ0.add ((continuousOn_fst.pow (N + 1)).mul hJ1))

private theorem capTailUnit_joint_continuousOn (N : ℕ) {R a b : ℝ}
    (hR : 0 < R) (ha : 0 < a) (haR : R < a + 1) :
    ContinuousOn (fun z : ℝ × ℝ => capTailUnitIntegrand N R z.1 z.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) ∧
    ContinuousOn (fun z : ℝ × ℝ => capTailUnitGradient N R z.1 z.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  let s : ℝ × ℝ → ℝ := fun z => R + (z.1 + 1 - R) * z.2
  have hs : ContinuousOn s K := by fun_prop
  have htheta : ContinuousOn (fun z : ℝ × ℝ => (z.1, s z)) K := continuousOn_fst.prodMk hs
  have hmap : MapsTo (fun z : ℝ × ℝ => (z.1, s z)) K
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
    intro z hz
    have hr : 0 < z.1 := ha.trans_le hz.1.1
    have hL : 0 ≤ z.1 + 1 - R := by linarith [hz.1.1]
    have hs0 : 0 < s z := hR.trans_le (le_add_of_nonneg_right (mul_nonneg hL hz.2.1))
    exact ⟨hr, hs0⟩
  have hC := (capFormula_joint_continuousOn N).comp htheta hmap
  have hgr := (capModelGradients_continuousOn N).1.comp htheta hmap
  have hgd := (capModelGradients_continuousOn N).2.comp htheta hmap
  constructor
  · exact (hs.pow N).mul hC
  · exact (((continuousOn_const.mul (hs.pow (N - 1))).mul continuousOn_snd).mul hC).add
      ((hs.pow N).mul (hgr.add (hgd.mul continuousOn_snd)))

theorem capTailUnitIntegrand_hasDerivAt (N : ℕ) {R r a : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => capTailUnitIntegrand N R t a) (capTailUnitGradient N R r a) r := by
  have hs0 : 0 < R + (r + 1 - R) * a :=
    hR.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hupp.le) ha.1))
  have hs := (((hasDerivAt_id r).add_const 1).sub_const R).mul_const a |>.const_add R
  have hC := capFormula_hasDerivAt N (hasDerivAt_id r) hs hr.ne' hs0.ne'
  have h := (hs.pow N).mul hC
  apply h.congr_deriv
  dsimp only [capTailUnitGradient]
  simp only [id_eq, Pi.pow_apply, mul_one, one_mul]

private theorem fixedInterval_hasDerivAt {F G : ℝ × ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hG : ContinuousOn G (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hD : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a b,
      HasDerivAt (fun u => F (u, y)) (G (t, y)) t) :
    HasDerivAt (fun t => ∫ y in Ioo (0 : ℝ) 1, F (t, y))
      (∫ y in Ioo (0 : ℝ) 1, G (x, y)) x := by
  let K := Icc a b ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hG).isBounded.exists_norm_le
  have hFrow (t : ℝ) (ht : t ∈ Icc a b) :
      ContinuousOn (fun y => F (t, y)) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht, hy⟩)
  have hGrow : ContinuousOn (fun y => G (x, y)) (Icc (0 : ℝ) 1) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨⟨hx.1.le, hx.2.le⟩, hy⟩)
  have hBI : Integrable (fun _ : ℝ => C) (volume.restrict (Icc (0 : ℝ) 1)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hFmeas : ∀ᶠ t in 𝓝 x,
      AEStronglyMeasurable (fun y => F (t, y)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (hFrow t ⟨ht.1.le, ht.2.le⟩).aestronglyMeasurable measurableSet_Icc
  have hbound : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ t ∈ Ioo a b, ‖G (t, y)‖ ≤ C := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    intro t ht
    exact hC _ ⟨(t, y), ⟨⟨ht.1.le, ht.2.le⟩, hy⟩, rfl⟩
  have hdiff : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ t ∈ Ioo a b, HasDerivAt (fun u => F (u, y)) (G (t, y)) t := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    exact hD y hy
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hx.1 hx.2)
    hFmeas (hFrow x ⟨hx.1.le, hx.2.le⟩).integrableOn_Icc
    (hGrow.aestronglyMeasurable measurableSet_Icc) hbound hBI hdiff).2
  simpa only [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] using h

theorem capTailUnitIntegral_hasDerivAt (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    HasDerivAt (fun t => ∫ a in Ioo (0 : ℝ) 1, capTailUnitIntegrand N R t a)
      (∫ a in Ioo (0 : ℝ) 1, capTailUnitGradient N R r a) r := by
  let e := min r (r + 1 - R) / 2
  let a := r - e
  let b := r + 1
  have he : 0 < e := div_pos (lt_min hr (sub_pos.mpr hupp)) two_pos
  have her : e ≤ r / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have heR : e ≤ (r + 1 - R) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have ha : 0 < a := by dsimp [a]; linarith
  have haR : R < a + 1 := by dsimp [a]; linarith
  have hx : r ∈ Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
  have hc := capTailUnit_joint_continuousOn N (b := b) hR ha haR
  apply fixedInterval_hasDerivAt hx hc.1 hc.2
  intro y hy t ht
  exact capTailUnitIntegrand_hasDerivAt N hR (ha.trans ht.1) (by linarith [ht.1]) hy

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capTailModelPrimitive (N : ℕ) (r R : ℝ) : ℝ :=
  ∫ s in R..(r + 1), s ^ N * capFormula N r s

private theorem affine_interval_eq_unit (f : ℝ → ℝ) (R b : ℝ) :
    (∫ s in R..b, f s) =
      (b - R) * ∫ a in Ioo (0 : ℝ) 1, f (R + (b - R) * a) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (f := f)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (b - R) R
  have he : R + (b - R) * 1 = b := by ring
  simpa only [smul_eq_mul, mul_zero, add_zero, he,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using h.symm

private theorem capFormula_tangent_zero (N : ℕ) {r : ℝ} (hr : 0 < r) :
    capFormula N r (r + 1) = 0 := by
  have hp : capPlane r (r + 1) = r := by
    unfold capPlane
    field_simp [(add_pos hr zero_lt_one).ne'] <;> ring
  unfold capFormula
  rw [hp, show r + 1 - r = (1 : ℝ) by ring, div_self hr.ne']
  simp only [capPrimitive, intervalIntegral.integral_same, mul_zero, zero_add]

theorem capTailModelPrimitive_eq_unit (N : ℕ) (r R : ℝ) :
    capTailModelPrimitive N r R =
      (r + 1 - R) * ∫ a in Ioo (0 : ℝ) 1, capTailUnitIntegrand N R r a :=
  affine_interval_eq_unit (fun s => s ^ N * capFormula N r s) R (r + 1)

set_option maxHeartbeats 1200000 in
theorem capTailModelRadiusGradient_intervalIntegrable (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    IntervalIntegrable (fun s => s ^ N * capModelRadiusGradient N r s)
      volume R (r + 1) := by
  have hgeneric (f : ℝ × ℝ → ℝ)
      (hf : ContinuousOn f {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}) :
      IntervalIntegrable (fun s : ℝ => s ^ N * f (r, s)) volume R (r + 1) := by
    have htheta : ContinuousOn (fun s : ℝ => (r, s)) (Icc R (r + 1)) :=
      continuousOn_const.prodMk continuousOn_id
    have hmap : MapsTo (fun s : ℝ => (r, s)) (Icc R (r + 1))
        {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := fun s hs => ⟨hr, hR.trans_le hs.1⟩
    have hc : ContinuousOn (fun s : ℝ => f (r, s)) (Icc R (r + 1)) :=
      hf.comp htheta hmap
    have hpow : ContinuousOn (fun s : ℝ => s ^ N) (Icc R (r + 1)) :=
      continuousOn_id.pow N
    have hmul : ContinuousOn (fun s : ℝ => s ^ N * f (r, s)) (Icc R (r + 1)) :=
      hpow.mul hc
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mpr
    exact hmul.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact hgeneric (fun z => capModelRadiusGradient N z.1 z.2)
    (capModelGradients_continuousOn N).1

theorem capTailModelPrimitive_hasDerivAt (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    HasDerivAt (fun t => capTailModelPrimitive N t R)
      (∫ s in R..(r + 1), s ^ N * capModelRadiusGradient N r s) r := by
  let L := r + 1 - R
  let s : ℝ → ℝ := fun a => R + L * a
  let F : ℝ → ℝ := capTailUnitIntegrand N R r
  let G : ℝ → ℝ := capTailUnitGradient N R r
  let H : ℝ → ℝ := fun a => s a ^ N * capModelRadiusGradient N r (s a)
  have hL : 0 < L := sub_pos.mpr hupp
  have hs0 (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : 0 < s a :=
    hR.trans_le (le_add_of_nonneg_right (mul_nonneg hL.le ha.1))
  have hs (a : ℝ) := ((hasDerivAt_id a).const_mul L).const_add R
  have hCF (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :=
    capFormula_hasDerivAt N (hasDerivAt_const a r) (hs a) hr.ne' (hs0 a ha).ne'
  have hFderiv (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :=
    ((hs a).pow N).mul (hCF a ha)
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun a ha => (hFderiv a ha).continuousAt
  have hsC : ContinuousOn s (Icc (0 : ℝ) 1) := by fun_prop
  have hmap : MapsTo (fun a => (r, s a)) (Icc (0 : ℝ) 1)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := fun a ha => ⟨hr, hs0 a ha⟩
  have htheta : ContinuousOn (fun a : ℝ => (r, s a)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.prodMk hsC
  have hgr := (capModelGradients_continuousOn N).1.comp htheta hmap
  have hgd := (capModelGradients_continuousOn N).2.comp htheta hmap
  have hC : ContinuousOn (fun a => capFormula N r (s a)) (Icc (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun a ha => (hCF a ha).continuousAt
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (((continuousOn_const.mul (hsC.pow (N - 1))).mul continuousOn_id).mul hC).add
      ((hsC.pow N).mul (hgr.add (hgd.mul continuousOn_id)))
  have hH : ContinuousOn H (Icc (0 : ℝ) 1) := (hsC.pow N).mul hgr
  have hBderiv (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun b => b * F b) (F a + L * (G a - H a)) a := by
    have h := (hasDerivAt_id a).mul (hFderiv a ⟨ha.1.le, ha.2.le⟩)
    apply h.congr_deriv
    simp only [id_eq, Pi.mul_apply, Pi.pow_apply, one_mul, mul_one]
    change s a ^ N * capFormula N r (s a) + a *
      ((N : ℝ) * s a ^ (N - 1) * L * capFormula N r (s a) + s a ^ N *
        (capModelRadiusGradient N r (s a) * 0 + capModelDistanceGradient N r (s a) * L)) =
      s a ^ N * capFormula N r (s a) + L *
        ((N : ℝ) * s a ^ (N - 1) * a * capFormula N r (s a) + s a ^ N *
          (capModelRadiusGradient N r (s a) + capModelDistanceGradient N r (s a) * a) -
            s a ^ N * capModelRadiusGradient N r (s a))
    ring
  have hBI : IntervalIntegrable (fun a => F a + L * (G a - H a)) volume 0 1 :=
    (hF.add (continuousOn_const.mul (hG.sub hH))).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuousOn_id.mul hF) hBderiv hBI
  have hs1 : s 1 = r + 1 := by dsimp only [s, L]; ring
  have hF1 : F 1 = 0 := by
    change s 1 ^ N * capFormula N r (s 1) = 0
    rw [hs1, capFormula_tangent_zero N hr, mul_zero]
  have hzero : (∫ a in Ioo (0 : ℝ) 1, F a + L * (G a - H a)) = 0 := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Pi.mul_apply, id_eq, hF1, mul_zero, zero_mul, sub_zero] using hFTC
  have hFI : Integrable F (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hGI : Integrable G (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hG.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hHI : Integrable H (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hH.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hLsubI : Integrable (fun a => L * (G a - H a))
      (volume.restrict (Ioo (0 : ℝ) 1)) := (hGI.sub hHI).const_mul L
  rw [integral_add hFI hLsubI, integral_const_mul, integral_sub hGI hHI] at hzero
  have hD := ((((hasDerivAt_id r).add_const 1).sub_const R).mul
    (capTailUnitIntegral_hasDerivAt N hR hr hupp))
  have heq : (fun t => capTailModelPrimitive N t R) =ᶠ[𝓝 r]
      (fun t => (t + 1 - R) * ∫ a in Ioo (0 : ℝ) 1, capTailUnitIntegrand N R t a) :=
    Eventually.of_forall fun t => capTailModelPrimitive_eq_unit N t R
  have hphysical := hD.congr_of_eventuallyEq heq
  have hchange := affine_interval_eq_unit
    (fun y => y ^ N * capModelRadiusGradient N r y) R (r + 1)
  apply hphysical.congr_deriv
  rw [hchange]
  simp only [one_mul]
  change (∫ a in Ioo (0 : ℝ) 1, F a) + L * (∫ a in Ioo (0 : ℝ) 1, G a) =
    L * (∫ a in Ioo (0 : ℝ) 1, H a)
  nlinarith only [hzero]

theorem exteriorCapPrimitive_eq_model {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    exteriorCapPrimitive N r R = capTailModelPrimitive N r R := by
  unfold exteriorCapPrimitive capTailModelPrimitive
  simp only [intervalIntegral.integral_of_le hupp.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change s ^ N * ballCapVolume N r 1 s = s ^ N * capFormula N r s
  rw [ballCapVolume_eq_capPrimitive hN hr (hR.trans hs.1) (hlow.trans hs.1) hs.2]
  rfl

theorem capModelRadiusGradient_eq_physical {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    capModelRadiusGradient N r d = deriv (fun t => ballCapVolume N t 1 d) r := by
  have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
  have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
  have heq : (fun t => ballCapVolume N t 1 d) =ᶠ[𝓝 r] (fun t => capFormula N t d) := by
    filter_upwards [eventually_gt_nhds hr,
      hlcont.tendsto.eventually (eventually_lt_nhds hlow),
      hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htl htu
    exact ballCapVolume_eq_capPrimitive hN ht hd htl htu
  exact ((capFormula_hasDerivAt_radius N hr.ne' hd.ne').congr_of_eventuallyEq heq).deriv.symm

theorem exteriorCapPrimitive_hasDerivAt_radius {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    IntervalIntegrable (fun s => s ^ N * deriv (fun t => ballCapVolume N t 1 s) r)
      volume R (r + 1) ∧
    HasDerivAt (fun t => exteriorCapPrimitive N t R)
      (∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) r := by
  have hI := capTailModelRadiusGradient_intervalIntegrable N hR hr hupp
  have hEq : ∀ s ∈ Ioo R (r + 1),
      s ^ N * deriv (fun t => ballCapVolume N t 1 s) r =
        s ^ N * capModelRadiusGradient N r s := by
    intro s hs
    rw [capModelRadiusGradient_eq_physical hN hr (hR.trans hs.1) (hlow.trans hs.1) hs.2]
  have hactualI : IntervalIntegrable
      (fun s => s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) volume R (r + 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mp hI).congr_fun
      (fun s hs => (hEq s hs).symm) measurableSet_Ioo
  have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
  have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
  have heq : (fun t => exteriorCapPrimitive N t R) =ᶠ[𝓝 r]
      (fun t => capTailModelPrimitive N t R) := by
    filter_upwards [eventually_gt_nhds hr,
      hlcont.tendsto.eventually (eventually_lt_nhds hlow),
      hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htl htu
    exact exteriorCapPrimitive_eq_model hN hR ht htl htu
  refine ⟨hactualI, ?_⟩
  apply ((capTailModelPrimitive_hasDerivAt N hR hr hupp).congr_of_eventuallyEq heq).congr_deriv
  simp only [intervalIntegral.integral_of_le hupp.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => (hEq s hs).symm)

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballPairLensDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ |z.2 - 1| < z.1 ∧ z.1 < z.2 + 1}

theorem ballPairLensDomain_isOpen : IsOpen ballPairLensDomain := by
  have h1 : IsOpen ({z : ℝ × ℝ | 0 < z.1}) :=
    isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst
  have h2 : IsOpen ({z : ℝ × ℝ | 0 < z.2}) :=
    isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd
  have h3 : IsOpen ({z : ℝ × ℝ | |z.2 - 1| < z.1}) :=
    isOpen_lt ((continuous_snd.sub (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ))).abs) continuous_fst
  have h4 : IsOpen ({z : ℝ × ℝ | z.1 < z.2 + 1}) :=
    isOpen_lt continuous_fst (continuous_snd.add (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)))
  simpa only [ballPairLensDomain, Set.setOf_and] using h1.inter (h2.inter (h3.inter h4))

theorem ballPairLensDomain_swap {R r : ℝ} (h : (R, r) ∈ ballPairLensDomain) :
    (r, R) ∈ ballPairLensDomain := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h.2.2.1
  exact ⟨h.2.1, h.1, abs_lt.mpr ⟨by linarith, by linarith [h.2.2.2]⟩,
    by linarith⟩

theorem capFormula_joint_hasStrictFDerivAt (N : ℕ) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => capFormula N z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (capModelRadiusGradient N r d)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (capModelDistanceGradient N r d))) (r, d) := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  let U : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}
  have hU : IsOpen U := by
    have h1 : IsOpen ({z : ℝ × ℝ | 0 < z.1}) :=
      isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst
    have h2 : IsOpen ({z : ℝ × ℝ | 0 < z.2}) :=
      isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd
    simpa only [U, Set.setOf_and] using h1.inter h2
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun r d =>
    ContinuousLinearMap.toSpanSingleton ℝ (capModelRadiusGradient N r d)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun r d =>
    ContinuousLinearMap.toSpanSingleton ℝ (capModelDistanceGradient N r d)
  have df₁ : ∀ᶠ z in 𝓝 (r, d), HasFDerivAt (fun t => capFormula N t z.2)
      (f₁ z.1 z.2) z.1 := by
    filter_upwards [hU.mem_nhds ⟨hr, hd⟩] with z hz
    exact (capFormula_hasDerivAt_radius N hz.1.ne' hz.2.ne').hasFDerivAt
  have df₂ : ∀ᶠ z in 𝓝 (r, d), HasFDerivAt (capFormula N z.1)
      (f₂ z.1 z.2) z.2 := by
    filter_upwards [hU.mem_nhds ⟨hr, hd⟩] with z hz
    exact (capFormula_hasDerivAt_distance N hz.1.ne' hz.2.ne').hasFDerivAt
  have cf₁ : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1 z.2) (r, d) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((capModelGradients_continuousOn N).1.continuousAt (hU.mem_nhds ⟨hr, hd⟩))
  have cf₂ : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1 z.2) (r, d) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((capModelGradients_continuousOn N).2.continuousAt (hU.mem_nhds ⟨hr, hd⟩))
  have hraw := hasStrictFDerivAt_uncurry_coprod
    (u := (r, d)) (f := capFormula N) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  simpa only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
    Function.hasUncurryBase, id_eq, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      HasFDerivAtFilter.isLittleOTVS hraw

theorem capFormula_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capFormula N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
  continuousOn_of_forall_continuousAt fun z hz =>
    (capFormula_joint_hasStrictFDerivAt N hz.1 hz.2).continuousAt

theorem capTailModelPrimitive_continuousOn (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capTailModelPrimitive N z.2 z.1)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 < z.2 + 1} := by
  let U : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 < z.2 + 1}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst).inter
      ((isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd).inter
        (isOpen_lt continuous_fst (continuous_snd.add (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)))))
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let clip : ℝ → ℝ := fun a => max 0 (min 1 a)
  let s : U × ℝ → ℝ := fun z =>
    z.1.val.1 + (z.1.val.2 + 1 - z.1.val.1) * clip z.2
  let F : U → ℝ → ℝ := fun z a =>
    s (z, a) ^ N * capFormula N z.val.2 (s (z, a))
  have hs : Continuous s := by unfold s clip; fun_prop
  have hs0 (z : U × ℝ) : 0 < s z := by
    have hL : 0 ≤ z.1.val.2 + 1 - z.1.val.1 :=
      sub_nonneg.mpr z.1.property.2.2.le
    exact z.1.property.1.trans_le
      (le_add_of_nonneg_right (mul_nonneg hL (le_max_left _ _)))
  have htheta : Continuous (fun z : U × ℝ => (z.1.val.2, s z)) :=
    (continuous_subtype_val.comp continuous_fst).snd.prodMk hs
  have hC : Continuous (fun z : U × ℝ => capFormula N z.1.val.2 (s z)) :=
    ContinuousOn.comp_continuous
      (f := fun z : U × ℝ => (z.1.val.2, s z))
      (g := fun w : ℝ × ℝ => capFormula N w.1 w.2)
      (s := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2})
      (capFormula_continuousOn_positive N) htheta
      (fun z => ⟨z.1.property.2.1, hs0 z⟩)
  have hF : Continuous F.uncurry := (hs.pow N).mul hC
  have hInt : Continuous (fun z : U => ∫ a in Icc (0 : ℝ) 1, F z a) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  have hL : Continuous (fun z : U => z.val.2 + 1 - z.val.1) := by fun_prop
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun z : U => capTailModelPrimitive N z.val.2 z.val.1)
  apply (hL.mul hInt).congr
  intro z
  change (z.val.2 + 1 - z.val.1) * (∫ a in Icc (0 : ℝ) 1, F z a) =
    capTailModelPrimitive N z.val.2 z.val.1
  rw [capTailModelPrimitive_eq_unit]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro a ha
  have hclip : clip a = a := by
    dsimp only [clip]
    rw [min_eq_right ha.2.le, max_eq_right ha.1.le]
  change (z.val.1 + (z.val.2 + 1 - z.val.1) * clip a) ^ N *
      capFormula N z.val.2 (z.val.1 + (z.val.2 + 1 - z.val.1) * clip a) =
    (z.val.1 + (z.val.2 + 1 - z.val.1) * a) ^ N *
      capFormula N z.val.2 (z.val.1 + (z.val.2 + 1 - z.val.1) * a)
  rw [hclip]

theorem exteriorCapPrimitive_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => exteriorCapPrimitive N z.2 z.1)
      ballPairLensDomain := by
  have hsub : ballPairLensDomain ⊆
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 < z.2 + 1} :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.2⟩
  have h := (capTailModelPrimitive_continuousOn N).mono hsub
  apply h.congr
  intro z hz
  exact exteriorCapPrimitive_eq_model hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

theorem radialCapPrimitive_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => radialCapPrimitive N z.2 z.1)
      ballPairLensDomain := by
  have hpoly : ContinuousOn (fun z : ℝ × ℝ =>
      unitBallMass (N + 1) * z.2 ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) ballPairLensDomain :=
    (continuousOn_const.mul (continuousOn_snd.pow (N + 1))).div_const _
  apply (hpoly.sub (exteriorCapPrimitive_continuousOn_lens hN)).congr
  intro z hz
  have hsum := radialCapPrimitive_add_exterior (N := N) hz.1 hz.2.1 hz.2.2.2
  rw [radialCapPrimitive_total N hz.2.1] at hsum
  change radialCapPrimitive N z.2 z.1 =
    unitBallMass (N + 1) * z.2 ^ (N + 1) / ((N + 1 : ℕ) : ℝ) -
      exteriorCapPrimitive N z.2 z.1
  linarith only [hsum]

theorem ballCapVolume_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => ballCapVolume N z.2 1 z.1)
      ballPairLensDomain := by
  have h := (capFormula_continuousOn_positive N).comp
    (continuous_snd.prodMk continuous_fst).continuousOn
    (fun z hz => ⟨hz.2.1, hz.1⟩ : MapsTo (fun z : ℝ × ℝ => (z.2, z.1))
      ballPairLensDomain {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2})
  apply h.congr
  intro z hz
  change ballCapVolume N z.2 1 z.1 = capFormula N z.2 z.1
  exact ballCapVolume_eq_capPrimitive hN hz.2.1 hz.1 hz.2.2.1 hz.2.2.2

theorem ballPairInteraction_symm (N : ℕ) (R r : ℝ) :
    ballPairInteraction N R r = ballPairInteraction N r R := by
  have hswap : Prod.swap ⁻¹' ballPairClosedTailSet N r R = ballPairClosedTailSet N R r := by
    ext z
    have hn : ‖z.2 - z.1‖ = ‖z.1 - z.2‖ := norm_sub_rev _ _
    simp only [mem_preimage, ballPairClosedTailSet, ballPairDomain, Set.mem_sdiff,
      mem_prod, mem_setOf_eq, Prod.fst_swap, Prod.snd_swap, hn]
    tauto
  have hm : MeasurableSet (ballPairClosedTailSet N r R) :=
    (measurableSet_ball.prod measurableSet_ball).diff
      (isOpen_lt (continuous_fst.sub continuous_snd).norm
        (continuous_const : Continuous fun _ : Space N × Space N => (1 : ℝ))).measurableSet
  have hv : ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
      ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N r R) := by
    unfold Measure.real
    rw [← hswap, ← Measure.map_apply measurable_swap hm, Measure.prod_swap]
  unfold ballPairInteraction
  rw [hv, mul_comm ((lebesgue N).real (Metric.ball (0 : Space N) R))
    ((lebesgue N).real (Metric.ball (0 : Space N) r))]

theorem ballPairInteraction_radiusDeriv_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1) ballPairLensDomain := by
  have hden : ContinuousOn (fun z : ℝ × ℝ =>
      unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2)) ballPairLensDomain :=
    (continuousOn_const.mul (continuousOn_snd.pow (N + 1))).mul
      (continuousOn_fst.pow (N + 2))
  have hquot : ContinuousOn (fun z : ℝ × ℝ => ((N + 1 : ℕ) : ℝ) /
      (unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2))) ballPairLensDomain :=
    continuousOn_const.div hden (fun z hz =>
      mul_ne_zero (mul_ne_zero (unitBallMass_pos (N + 1)).ne'
        (pow_ne_zero (N + 1) hz.2.1.ne')) (pow_ne_zero (N + 2) hz.1.ne'))
  have hnum : ContinuousOn (fun z : ℝ × ℝ =>
      ((N + 1 : ℕ) : ℝ) * radialCapPrimitive N z.2 z.1 -
        z.1 ^ (N + 1) * ballCapVolume N z.2 1 z.1) ballPairLensDomain :=
    (continuousOn_const.mul (radialCapPrimitive_continuousOn_lens hN)).sub
      ((continuousOn_fst.pow (N + 1)).mul (ballCapVolume_continuousOn_lens hN))
  apply (hquot.mul hnum).congr
  intro z hz
  change deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1 =
    ((N + 1 : ℕ) : ℝ) /
      (unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2)) *
        (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N z.2 z.1 -
          z.1 ^ (N + 1) * ballCapVolume N z.2 1 z.1)
  exact (ballPairInteraction_hasDerivAt_radius hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).deriv

theorem ballPairInteraction_secondRadius_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (ballPairInteraction (N + 1) R)
      (deriv (ballPairInteraction (N + 1) R) r) r := by
  have hswap := ballPairLensDomain_swap (show (R, r) ∈ ballPairLensDomain from
    ⟨hR, hr, hlow, hupp⟩)
  have h := ballPairInteraction_hasDerivAt_radius hN hr hR hswap.2.2.1 hswap.2.2.2
  have heq : (fun t => ballPairInteraction (N + 1) t R) = ballPairInteraction (N + 1) R := by
    funext t
    exact ballPairInteraction_symm (N + 1) t R
  rw [heq] at h
  exact h.congr_deriv h.deriv.symm

theorem ballPairInteraction_secondRadiusDeriv_continuousOn_lens {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (ballPairInteraction (N + 1) z.1) z.2)
      ballPairLensDomain := by
  have hgeneric (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f ballPairLensDomain) :
      ContinuousOn (fun z : ℝ × ℝ => f (z.2, z.1)) ballPairLensDomain := by
    have htheta : ContinuousOn (fun z : ℝ × ℝ => (z.2, z.1)) ballPairLensDomain :=
      continuous_swap.continuousOn
    have hmap : MapsTo (fun z : ℝ × ℝ => (z.2, z.1))
        ballPairLensDomain ballPairLensDomain := fun z hz => ballPairLensDomain_swap hz
    exact hf.comp htheta hmap
  have hsymDeriv (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = f b a) (a b : ℝ) :
      deriv (f a) b = deriv (fun t => f t a) b := by
    exact congrArg (fun g : ℝ → ℝ => deriv g b) (funext fun t => hf a t)
  have h := hgeneric (fun z => deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1)
    (ballPairInteraction_radiusDeriv_continuousOn_lens hN)
  apply h.congr
  intro z _
  exact hsymDeriv (ballPairInteraction (N + 1))
    (ballPairInteraction_symm (N + 1)) z.1 z.2

theorem ballPairInteraction_joint_hasStrictFDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => ballPairInteraction (N + 1) z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv (fun t => ballPairInteraction (N + 1) t r) R)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (ballPairInteraction (N + 1) R) r)))
      (R, r) := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  have hmem : (R, r) ∈ ballPairLensDomain := ⟨hR, hr, hlow, hupp⟩
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun R r => ContinuousLinearMap.toSpanSingleton ℝ
    (deriv (fun t => ballPairInteraction (N + 1) t r) R)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun R r => ContinuousLinearMap.toSpanSingleton ℝ
    (deriv (ballPairInteraction (N + 1) R) r)
  have df₁ : ∀ᶠ z in 𝓝 (R, r), HasFDerivAt
      (fun t => ballPairInteraction (N + 1) t z.2) (f₁ z.1 z.2) z.1 := by
    filter_upwards [ballPairLensDomain_isOpen.mem_nhds hmem] with z hz
    have h := ballPairInteraction_hasDerivAt_radius hN hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    exact (h.congr_deriv h.deriv.symm).hasFDerivAt
  have df₂ : ∀ᶠ z in 𝓝 (R, r), HasFDerivAt
      (ballPairInteraction (N + 1) z.1) (f₂ z.1 z.2) z.2 := by
    filter_upwards [ballPairLensDomain_isOpen.mem_nhds hmem] with z hz
    exact (ballPairInteraction_secondRadius_hasDerivAt hN
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).hasFDerivAt
  have cf₁ : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1 z.2) (R, r) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((ballPairInteraction_radiusDeriv_continuousOn_lens hN).continuousAt
        (ballPairLensDomain_isOpen.mem_nhds hmem))
  have cf₂ : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1 z.2) (R, r) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
      ((ballPairInteraction_secondRadiusDeriv_continuousOn_lens hN).continuousAt
        (ballPairLensDomain_isOpen.mem_nhds hmem))
  have hraw := hasStrictFDerivAt_uncurry_coprod
    (u := (R, r)) (f := ballPairInteraction (N + 1)) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  simpa only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
    Function.hasUncurryBase, id_eq, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      HasFDerivAtFilter.isLittleOTVS hraw

theorem ballPairInteraction_path_hasDerivAt {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ → ℝ} {R' r' x : ℝ} (hR : HasDerivAt R R' x) (hr : HasDerivAt r r' x)
    (hR0 : 0 < R x) (hr0 : 0 < r x) (hlow : |r x - 1| < R x) (hupp : R x < r x + 1) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) (R t) (r t))
      (deriv (fun t => ballPairInteraction (N + 1) t (r x)) (R x) * R' +
        deriv (ballPairInteraction (N + 1) (R x)) (r x) * r') x := by
  have h := (ballPairInteraction_joint_hasStrictFDerivAt hN hR0 hr0 hlow hupp).hasFDerivAt
    |>.comp_hasDerivAt x (hR.prodMk hr)
  apply h.congr_deriv
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def ballPairPositiveDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2}

theorem ballPairPositiveDomain_isOpen : IsOpen ballPairPositiveDomain := by
  have h1 : IsOpen ({z : ℝ × ℝ | 0 < z.1}) := isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_fst
  have h2 : IsOpen ({z : ℝ × ℝ | 0 < z.2}) := isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)) continuous_snd
  simpa only [ballPairPositiveDomain, Set.setOf_and] using h1.inter h2

theorem radialCapPrimitive_eq_unit (N : ℕ) (r R : ℝ) :
    radialCapPrimitive N r R =
      R * (∫ s in (0 : ℝ)..1, (R * s) ^ N * ballCapVolume N r 1 (R * s)) := by
  simpa only [radialCapPrimitive, smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left
      (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) R (a := 0) (b := 1)).symm

theorem radialCapPrimitive_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => radialCapPrimitive N z.2 z.1)
      ballPairPositiveDomain := by
  let U := ballPairPositiveDomain
  letI : LocallyCompactSpace U := ballPairPositiveDomain_isOpen.locallyCompactSpace
  let s : U × ℝ → ℝ := fun z => z.1.val.1 * z.2
  let F : U → ℝ → ℝ := fun z a =>
    s (z, a) ^ N * ballCapVolume N z.val.2 1 (s (z, a))
  have hs : Continuous s := by unfold s; fun_prop
  have htheta : Continuous (fun z : U × ℝ => (z.1.val.2, s z)) :=
    (continuous_subtype_val.comp continuous_fst).snd.prodMk hs
  have hC : Continuous (fun z : U × ℝ => ballCapVolume N z.1.val.2 1 (s z)) :=
    ContinuousOn.comp_continuous
      (f := fun z : U × ℝ => (z.1.val.2, s z))
      (g := fun w : ℝ × ℝ => ballCapVolume N w.1 1 w.2)
      (s := {z : ℝ × ℝ | 0 < z.1})
      (ballCapVolume_joint_continuousOn_positive N) htheta
      (fun z => z.1.property.2)
  have hF : Continuous F.uncurry := (hs.pow N).mul hC
  have hInt : Continuous (fun z : U => ∫ a in Icc (0 : ℝ) 1, F z a) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  have hR : Continuous (fun z : U => z.val.1) := by fun_prop
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun z : U => radialCapPrimitive N z.val.2 z.val.1)
  apply (hR.mul hInt).congr
  intro z
  change z.val.1 * (∫ a in Icc (0 : ℝ) 1, F z a) =
    radialCapPrimitive N z.val.2 z.val.1
  rw [radialCapPrimitive_eq_unit]
  congr 1
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

theorem radialCapPrimitive_hasDerivAt_positive (N : ℕ) {R r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialCapPrimitive N r) (R ^ N * ballCapVolume N r 1 R) R := by
  have hc : Continuous (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) :=
    (continuous_id.pow N).mul (ballCapVolume_distance_continuous N hr)
  exact (hc.integral_hasStrictDerivAt 0 R).hasDerivAt

def globalBallPairRadiusGradient (N : ℕ) (R r : ℝ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) /
    (unitBallMass (N + 1) * r ^ (N + 1) * R ^ (N + 2)) *
      (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N r R -
        R ^ (N + 1) * ballCapVolume N r 1 R)

theorem ballPairInteraction_hasDerivAt_radius_positive (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) t r)
      (globalBallPairRadiusGradient N R r) R := by
  let A : ℝ := ((N + 1 : ℕ) : ℝ) / (unitBallMass (N + 1) * r ^ (N + 1))
  have hJ := radialCapPrimitive_hasDerivAt_positive N (R := R) hr
  have hmodel := ((hJ.const_mul A).div ((hasDerivAt_id R).pow (N + 1))
    (pow_ne_zero _ hR.ne')).const_sub 1
  have heq : (fun t => ballPairInteraction (N + 1) t r) =ᶠ[𝓝 R]
      (fun t => 1 - A * radialCapPrimitive N r t / t ^ (N + 1)) := by
    filter_upwards [eventually_gt_nhds hR] with t ht
    rw [ballPairInteraction_eq_radialCap ht hr]
    dsimp [A]
    field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', ht.ne']
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  dsimp [A, globalBallPairRadiusGradient]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', hR.ne']
  ring

theorem globalBallPairRadiusGradient_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => globalBallPairRadiusGradient N z.1 z.2)
      ballPairPositiveDomain := by
  have hJ := radialCapPrimitive_continuousOn_positive N
  have hC : ContinuousOn (fun z : ℝ × ℝ => ballCapVolume N z.2 1 z.1)
      ballPairPositiveDomain :=
    by
      intro z hz
      have hc : ContinuousAt (fun w : ℝ × ℝ => ballCapVolume N w.1 1 w.2)
          (z.2, z.1) := ballCapVolume_joint_continuousAt N hz.2 z.1
      have htheta : ContinuousAt (fun w : ℝ × ℝ => (w.2, w.1)) z :=
        continuous_swap.continuousAt
      exact (ContinuousAt.comp (f := fun w : ℝ × ℝ => (w.2, w.1)) (x := z)
        hc htheta).continuousWithinAt
  have hden : ContinuousOn (fun z : ℝ × ℝ =>
      unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2))
      ballPairPositiveDomain :=
    (continuousOn_const.mul (continuousOn_snd.pow (N + 1))).mul
      (continuousOn_fst.pow (N + 2))
  have hnum : ContinuousOn (fun z : ℝ × ℝ =>
      ((N + 1 : ℕ) : ℝ) * radialCapPrimitive N z.2 z.1 -
        z.1 ^ (N + 1) * ballCapVolume N z.2 1 z.1) ballPairPositiveDomain :=
    (continuousOn_const.mul hJ).sub ((continuousOn_fst.pow (N + 1)).mul hC)
  have hquot : ContinuousOn (fun z : ℝ × ℝ => ((N + 1 : ℕ) : ℝ) /
      (unitBallMass (N + 1) * z.2 ^ (N + 1) * z.1 ^ (N + 2)))
      ballPairPositiveDomain :=
    continuousOn_const.div hden (fun z hz =>
      mul_ne_zero (mul_ne_zero (unitBallMass_pos (N + 1)).ne'
        (pow_ne_zero (N + 1) hz.2.ne')) (pow_ne_zero (N + 2) hz.1.ne'))
  exact hquot.mul hnum

theorem ballPairInteraction_radiusDeriv_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1) ballPairPositiveDomain := by
  apply (globalBallPairRadiusGradient_continuousOn_positive N).congr
  intro z hz
  exact (ballPairInteraction_hasDerivAt_radius_positive N hz.1 hz.2).deriv

theorem ballPairInteraction_hasDerivAt_secondRadius_positive (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (ballPairInteraction (N + 1) R)
      (globalBallPairRadiusGradient N r R) r := by
  have heq : ballPairInteraction (N + 1) R =
      (fun t => ballPairInteraction (N + 1) t R) :=
    funext fun t => ballPairInteraction_symm (N + 1) R t
  rw [heq]
  exact ballPairInteraction_hasDerivAt_radius_positive N hr hR

theorem ballPairInteraction_secondRadiusDeriv_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (ballPairInteraction (N + 1) z.1) z.2)
      ballPairPositiveDomain := by
  have hgeneric (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f ballPairPositiveDomain) :
      ContinuousOn (fun z : ℝ × ℝ => f (z.2, z.1)) ballPairPositiveDomain :=
    hf.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  have hsymDeriv (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = f b a) (a b : ℝ) :
      deriv (f a) b = deriv (fun t => f t a) b :=
    congrArg (fun g : ℝ → ℝ => deriv g b) (funext fun t => hf a t)
  have h := hgeneric (fun z => deriv (fun t => ballPairInteraction (N + 1) t z.2) z.1)
    (ballPairInteraction_radiusDeriv_continuousOn_positive N)
  apply h.congr
  intro z _
  exact hsymDeriv (ballPairInteraction (N + 1))
    (ballPairInteraction_symm (N + 1)) z.1 z.2

theorem ballPairInteraction_joint_hasStrictFDerivAt_positive (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    HasStrictFDerivAt (fun z : ℝ × ℝ => ballPairInteraction (N + 1) z.1 z.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (globalBallPairRadiusGradient N R r)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (globalBallPairRadiusGradient N r R)))
      (R, r) := by
  have hgeneric (f g₁ g₂ : ℝ → ℝ → ℝ) (x y : ℝ)
      (d₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y),
        HasDerivAt (fun t => f t z.2) (g₁ z.1 z.2) z.1)
      (d₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (x, y), HasDerivAt (f z.1) (g₂ z.1 z.2) z.2)
      (c₁ : ContinuousAt (fun z : ℝ × ℝ => g₁ z.1 z.2) (x, y))
      (c₂ : ContinuousAt (fun z : ℝ × ℝ => g₂ z.1 z.2) (x, y)) :
      HasStrictFDerivAt (fun z : ℝ × ℝ => f z.1 z.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (g₁ x y)).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (g₂ x y))) (x, y) := by
    letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
    let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y =>
      ContinuousLinearMap.toSpanSingleton ℝ (g₁ x y)
    let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y =>
      ContinuousLinearMap.toSpanSingleton ℝ (g₂ x y)
    have df₁ : ∀ᶠ z in 𝓝 (x, y), HasFDerivAt (fun t => f t z.2)
        (f₁ z.1 z.2) z.1 := by
      filter_upwards [d₁] with z hz
      exact hz.hasFDerivAt
    have df₂ : ∀ᶠ z in 𝓝 (x, y), HasFDerivAt (f z.1) (f₂ z.1 z.2) z.2 := by
      filter_upwards [d₂] with z hz
      exact hz.hasFDerivAt
    have cf₁ : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1 z.2) (x, y) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp c₁
    have cf₂ : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1 z.2) (x, y) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp c₂
    have hraw := hasStrictFDerivAt_uncurry_coprod
      (u := (x, y)) (f := f) (f₁ := f₁) (f₂ := f₂) df₁ df₂ cf₁ cf₂
    refine HasFDerivAtFilter.of_isLittleOTVS ?_
    simpa only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
      Function.hasUncurryBase, id_eq, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
        HasFDerivAtFilter.isLittleOTVS hraw
  have d₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (R, r),
      HasDerivAt (fun t => ballPairInteraction (N + 1) t z.2)
        (globalBallPairRadiusGradient N z.1 z.2) z.1 := by
    filter_upwards [ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩] with z hz
    exact ballPairInteraction_hasDerivAt_radius_positive N hz.1 hz.2
  have d₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (R, r),
      HasDerivAt (ballPairInteraction (N + 1) z.1)
        (globalBallPairRadiusGradient N z.2 z.1) z.2 := by
    filter_upwards [ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩] with z hz
    exact ballPairInteraction_hasDerivAt_secondRadius_positive N hz.1 hz.2
  have c₁ : ContinuousAt (fun z : ℝ × ℝ => globalBallPairRadiusGradient N z.1 z.2)
      (R, r) :=
    (globalBallPairRadiusGradient_continuousOn_positive N).continuousAt
      (ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩)
  have hgenericSwap (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g ballPairPositiveDomain) :
      ContinuousOn (fun z : ℝ × ℝ => g (z.2, z.1)) ballPairPositiveDomain :=
    hg.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  have c₂ : ContinuousAt (fun z : ℝ × ℝ => globalBallPairRadiusGradient N z.2 z.1)
      (R, r) :=
    (hgenericSwap (fun z => globalBallPairRadiusGradient N z.1 z.2)
      (globalBallPairRadiusGradient_continuousOn_positive N)).continuousAt
        (ballPairPositiveDomain_isOpen.mem_nhds ⟨hR, hr⟩)
  exact hgeneric (ballPairInteraction (N + 1)) (globalBallPairRadiusGradient N)
    (fun R r => globalBallPairRadiusGradient N r R) R r d₁ d₂ c₁ c₂

theorem ballPairInteraction_continuousOn_positive (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => ballPairInteraction (N + 1) z.1 z.2)
      ballPairPositiveDomain :=
  continuousOn_of_forall_continuousAt fun z hz =>
    (ballPairInteraction_joint_hasStrictFDerivAt_positive N hz.1 hz.2).continuousAt

theorem ballPairInteraction_path_hasDerivAt_positive (N : ℕ)
    {R r : ℝ → ℝ} {R' r' x : ℝ} (hR : HasDerivAt R R' x) (hr : HasDerivAt r r' x)
    (hR0 : 0 < R x) (hr0 : 0 < r x) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) (R t) (r t))
      (globalBallPairRadiusGradient N (R x) (r x) * R' +
        globalBallPairRadiusGradient N (r x) (R x) * r') x := by
  have h := (ballPairInteraction_joint_hasStrictFDerivAt_positive N hR0 hr0).hasFDerivAt
    |>.comp_hasDerivAt x (hR.prodMk hr)
  apply h.congr_deriv
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def ballPairHeron (R r : ℝ) : ℝ :=
  (R + r + 1) * (-R + r + 1) * (R - r + 1) * (R + r - 1)

def ballPairWeightedRadiusGradient (N : ℕ) (r R : ℝ) : ℝ :=
  R ^ (N + 2) * r ^ (N + 2) *
    deriv (fun t => ballPairInteraction (N + 1) t r) R

theorem ballPairHeron_pos {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) : 0 < ballPairHeron R r := by
  have ha := abs_lt.mp hlow
  have h1 : 0 < R + r + 1 := by linarith
  have h2 : 0 < -R + r + 1 := by linarith
  have h3 : 0 < R - r + 1 := by linarith [ha.2]
  have h4 : 0 < R + r - 1 := by linarith [ha.1]
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4

theorem capCrossSection_eq_Heron {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    capCrossSection N r R =
      ballPairHeron R r ^ ((N : ℝ) / 2) / ((2 : ℝ) ^ N * R ^ N) := by
  have hS := ballPairHeron_pos hR hr hlow hupp
  have hpoly : r ^ 2 - capPlane r R ^ 2 = ballPairHeron R r / (4 * R ^ 2) := by
    unfold capPlane ballPairHeron
    field_simp [hR.ne']
    ring
  have hden : (4 * R ^ 2) ^ ((N : ℝ) / 2) = (2 : ℝ) ^ N * R ^ N := by
    rw [show (4 : ℝ) * R ^ 2 = (2 * R) ^ 2 by ring,
      ← Real.rpow_two, ← Real.rpow_mul (by positivity : 0 ≤ 2 * R)]
    have he : (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by ring
    rw [he, Real.rpow_natCast, mul_pow]
  unfold capCrossSection
  rw [hpoly, Real.div_rpow hS.le (by positivity), hden]

theorem ballPairWeightedRadiusGradient_hasDerivAt {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (ballPairWeightedRadiusGradient N r)
      (((N + 1 : ℕ) : ℝ) / unitBallMass (N + 1) * r * R ^ (N + 1) *
        unitBallMass N * capCrossSection N r R) R := by
  have hJ := radialCapPrimitive_hasDerivAt hN hR hr hlow hupp
  have hA := ballCapVolume_hasDerivAt_distance hN hr hR hlow hupp
  have hpow := (hasDerivAt_id R).pow (N + 1)
  have hmodel := ((hJ.const_mul ((N + 1 : ℕ) : ℝ)).sub (hpow.mul hA)).const_mul
    (((N + 1 : ℕ) : ℝ) / unitBallMass (N + 1) * r)
  have heq : ballPairWeightedRadiusGradient N r =ᶠ[𝓝 R]
      (fun t => ((N + 1 : ℕ) : ℝ) / unitBallMass (N + 1) * r *
        (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N r t -
          t ^ (N + 1) * ballCapVolume N r 1 t)) := by
    filter_upwards [eventually_gt_nhds hlow, eventually_lt_nhds hupp] with t htl htu
    have ht0 : 0 < t := (abs_nonneg _).trans_lt htl
    unfold ballPairWeightedRadiusGradient
    rw [(ballPairInteraction_hasDerivAt_radius hN ht0 hr htl htu).deriv]
    field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', ht0.ne']
    ring
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  simp only [Nat.add_sub_cancel, mul_one, id_eq, Pi.pow_apply]
  ring

theorem ballPairWeightedRadiusGradient_hasDerivAt_Heron {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (ballPairWeightedRadiusGradient N r)
      (((N + 1 : ℕ) : ℝ) * unitBallMass N /
        ((2 : ℝ) ^ N * unitBallMass (N + 1)) * R * r *
          ballPairHeron R r ^ ((N : ℝ) / 2)) R := by
  have h := ballPairWeightedRadiusGradient_hasDerivAt hN hR hr hlow hupp
  rw [capCrossSection_eq_Heron hR hr hlow hupp] at h
  apply h.congr_deriv
  rw [pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne']

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def ballPairMixedGradient (N : ℕ) (R r : ℝ) : ℝ :=
  R ^ (N + 2) * r ^ (N + 2) *
    deriv (fun t => deriv (fun u => ballPairInteraction (N + 1) u t) R) r

private theorem physical_exterior_intervalIntegrable (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    IntervalIntegrable (fun s => s ^ N * ballCapVolume N r 1 s) volume R (r + 1) := by
  apply (radialCap_intervalIntegrable_pos N (add_pos hr zero_lt_one) r).mono_set
  rw [uIcc_of_le hupp.le, uIcc_of_le (add_pos hr zero_lt_one).le]
  exact fun s hs => ⟨hR.le.trans hs.1, hs.2⟩

theorem physical_cap_cancellation_linear {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ((N + 1 : ℕ) : ℝ) * exteriorCapPrimitive N r R -
      r * (∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) =
        -unitBallMass N * R ^ (N + 1) * capPrimitive N (R - capPlane r R) := by
  have hAI := physical_exterior_intervalIntegrable N hR hr hupp
  have hDI := (exteriorCapPrimitive_hasDerivAt_radius hN hR hr hlow hupp).1
  calc
    _ = ∫ s in R..(r + 1), ((N + 1 : ℕ) : ℝ) * (s ^ N * ballCapVolume N r 1 s) -
        r * (s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) := by
      rw [intervalIntegral.integral_sub (hAI.const_mul _) (hDI.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    _ = ∫ s in R..(r + 1), s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := (physical_cap_cancellation hN hR hr hlow hupp).2

theorem radialCapPrimitive_hasDerivAt_smaller_radius {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (fun t => radialCapPrimitive N t R)
      (unitBallMass (N + 1) * r ^ N -
        (∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r)) r := by
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hT := (exteriorCapPrimitive_hasDerivAt_radius hN hR hr hlow hupp).2
  have hpoly := (((hasDerivAt_id r).pow (N + 1)).const_mul (unitBallMass (N + 1))).div_const
    ((N + 1 : ℕ) : ℝ)
  have heq : (fun t => radialCapPrimitive N t R) =ᶠ[𝓝 r]
      (fun t => unitBallMass (N + 1) * t ^ (N + 1) / ((N + 1 : ℕ) : ℝ) -
        exteriorCapPrimitive N t R) := by
    have hc : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
    filter_upwards [eventually_gt_nhds hr,
      hc.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htu
    have hsum := radialCapPrimitive_add_exterior (N := N) hR ht htu
    rw [radialCapPrimitive_total N ht] at hsum
    linarith only [hsum]
  apply ((hpoly.sub hT).congr_of_eventuallyEq heq).congr_deriv
  simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, mul_one]
  field_simp [hn] <;> ring

private theorem physical_cap_point_cancellation {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 R -
      r * deriv (fun t => ballCapVolume N t 1 R) r =
        unitBallMass N * (((N + 1 : ℕ) : ℝ) * capPrimitive N (R - capPlane r R) -
          capPlane r R * capCrossSection N r R) := by
  rw [(ballCapVolume_hasDerivAt_radius hN hr hR hlow hupp).deriv,
    ballCapVolume_eq_capPrimitive hN hr hR hlow hupp]
  rw [pow_succ]
  field_simp [hr.ne'] <;> ring

theorem ballPairInteraction_radius_deriv_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (fun t => deriv (fun u => ballPairInteraction (N + 1) u t) R)
      (-((N + 1 : ℕ) : ℝ) * unitBallMass N * R ^ (N + 1) *
        capPlane r R * capCrossSection N r R /
          (unitBallMass (N + 1) * R ^ (N + 2) * r ^ (N + 2))) r := by
  let n : ℝ := ((N + 1 : ℕ) : ℝ)
  let c : ℝ := unitBallMass (N + 1)
  let J : ℝ := radialCapPrimitive N r R
  let T : ℝ := exteriorCapPrimitive N r R
  let D : ℝ := ∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r
  let A : ℝ := ballCapVolume N r 1 R
  let B : ℝ := deriv (fun t => ballCapVolume N t 1 R) r
  have hn : n ≠ 0 := by dsimp only [n]; positivity
  have hc : c ≠ 0 := (unitBallMass_pos (N + 1)).ne'
  have hJ := radialCapPrimitive_hasDerivAt_smaller_radius hN hR hr hlow hupp
  have hA := ballCapVolume_hasDerivAt_radius hN hr hR hlow hupp
  have hA' := hA.congr_deriv hA.deriv.symm
  have hnum := ((hJ.const_mul n).sub (hA'.const_mul (R ^ (N + 1)))).const_mul n
  have hden := ((hasDerivAt_id r).pow (N + 1)).const_mul (c * R ^ (N + 2))
  have hmodel := hnum.div hden
    (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hR.ne')) (pow_ne_zero _ hr.ne'))
  have heq : (fun t => deriv (fun u => ballPairInteraction (N + 1) u t) R) =ᶠ[𝓝 r]
      (fun t => n * (n * radialCapPrimitive N t R - R ^ (N + 1) * ballCapVolume N t 1 R) /
        ((c * R ^ (N + 2)) * t ^ (N + 1))) := by
    have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
    have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
    filter_upwards [eventually_gt_nhds hr,
      hlcont.tendsto.eventually (eventually_lt_nhds hlow),
      hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htl htu
    rw [(ballPairInteraction_hasDerivAt_radius hN hR ht htl htu).deriv]
    dsimp only [n, c]
    field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne', ht.ne'] <;> ring
  have hsum := radialCapPrimitive_add_exterior (N := N) hR hr hupp
  rw [radialCapPrimitive_total N hr] at hsum
  have hJvalue : J = c * r ^ (N + 1) / n - T := by
    change J + T = c * r ^ (N + 1) / n at hsum
    linarith only [hsum]
  have hweightedJ : n * J = c * r ^ (N + 1) - n * T := by
    rw [hJvalue]
    field_simp [hn] <;> ring
  have hcancel := physical_cap_cancellation_linear hN hR hr hlow hupp
  have hpoint := physical_cap_point_cancellation hN hR hr hlow hupp
  change n * T - r * D = -unitBallMass N * R ^ (N + 1) *
    capPrimitive N (R - capPlane r R) at hcancel
  change n * A - r * B = unitBallMass N *
    (n * capPrimitive N (R - capPlane r R) - capPlane r R * capCrossSection N r R) at hpoint
  have hcancel' := congrArg (fun z : ℝ => n * z) hcancel
  have hpoint' := congrArg (fun z : ℝ => R ^ (N + 1) * z) hpoint
  have hcore : r * (n * (c * r ^ N - D) - R ^ (N + 1) * B) -
      n * (n * J - R ^ (N + 1) * A) =
        -unitBallMass N * R ^ (N + 1) * capPlane r R * capCrossSection N r R := by
    rw [hweightedJ, show r ^ (N + 1) = r ^ N * r by rw [pow_succ]]
    nlinarith only [hcancel', hpoint']
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, mul_one]
  change
    ((n * (n * (c * r ^ N - D) - R ^ (N + 1) * B)) *
        ((c * R ^ (N + 2)) * r ^ (N + 1)) -
      (n * (n * J - R ^ (N + 1) * A)) *
        ((c * R ^ (N + 2)) * (n * r ^ N))) /
        (((c * R ^ (N + 2)) * r ^ (N + 1)) ^ 2) = _
  calc
    _ = n / (c * R ^ (N + 2) * r ^ (N + 2)) *
        (r * (n * (c * r ^ N - D) - R ^ (N + 1) * B) -
          n * (n * J - R ^ (N + 1) * A)) := by
      simp only [pow_succ]
      field_simp [hc, hR.ne', hr.ne'] <;> ring
    _ = _ := by
      rw [hcore]
      dsimp only [n, c]
      ring

theorem ballPairMixedGradient_eq_Heron {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ballPairMixedGradient N R r =
      -((N + 1 : ℕ) : ℝ) * unitBallMass N /
        ((2 : ℝ) ^ (N + 1) * unitBallMass (N + 1)) *
          (R ^ 2 + r ^ 2 - 1) * ballPairHeron R r ^ ((N : ℝ) / 2) := by
  rw [ballPairMixedGradient, (ballPairInteraction_radius_deriv_hasDerivAt hN hR hr hlow hupp).deriv,
    capCrossSection_eq_Heron hR hr hlow hupp]
  unfold capPlane
  simp only [pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne', hr.ne',
    show (2 : ℝ) ^ N ≠ 0 by positivity] <;> ring

end TfcTf000.P2Mass
end

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem ballRadius_pow_succ {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    ballRadius N a ^ (N + 1) =
      (unitBallMass N * a) ^ (-(N : ℝ)⁻¹ - 1) := by
  have hn : (N : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)).ne'
  have hb : 0 < unitBallMass N * a := mul_pos (unitBallMass_pos N) ha
  rw [ballRadius, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  congr 1
  push_cast
  field_simp [hn] <;> ring

theorem ballRadius_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (ballRadius N)
      (-(unitBallMass N / (N : ℝ)) * ballRadius N a ^ (N + 1)) a := by
  have hb : 0 < unitBallMass N * a := mul_pos (unitBallMass_pos N) ha
  have h := ((hasDerivAt_id a).const_mul (unitBallMass N)).rpow_const
    (p := -(N : ℝ)⁻¹) (Or.inl hb.ne')
  apply h.congr_deriv
  simp only [id_eq, mul_one]
  rw [← ballRadius_pow_succ hN ha]
  ring

theorem ballRadius_affine_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a0 a1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) :
    HasDerivAt (fun s => ballRadius N ((1 - s) * a0 + s * a1))
      (-(unitBallMass N * (a1 - a0) / (N : ℝ)) *
        ballRadius N ((1 - t) * a0 + t * a1) ^ (N + 1)) t := by
  have hA := ((hasDerivAt_id t).const_sub 1).mul_const a0
    |>.add ((hasDerivAt_id t).mul_const a1)
  have h := (ballRadius_hasDerivAt hN ha).comp t hA
  apply h.congr_deriv
  simp only [id_eq, one_mul]
  ring

theorem ballRadius_affine_deriv_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a0 a1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) :
    HasDerivAt (fun s => deriv
      (fun x => ballRadius N ((1 - x) * a0 + x * a1)) s)
      (((N + 1 : ℕ) : ℝ) * (unitBallMass N * (a1 - a0) / (N : ℝ)) ^ 2 *
        ballRadius N ((1 - t) * a0 + t * a1) ^ (2 * N + 1)) t := by
  let K : ℝ := -(unitBallMass N * (a1 - a0) / (N : ℝ))
  have hR := ballRadius_affine_hasDerivAt hN ha
  have h := (hR.pow (N + 1)).const_mul K
  have hc : ContinuousAt (fun s : ℝ => (1 - s) * a0 + s * a1) t := by fun_prop
  have heq : (fun s => deriv (fun x => ballRadius N ((1 - x) * a0 + x * a1)) s)
      =ᶠ[𝓝 t] (fun s => K * ballRadius N ((1 - s) * a0 + s * a1) ^ (N + 1)) := by
    filter_upwards [hc.tendsto.eventually (eventually_gt_nhds ha)] with s hs
    exact (ballRadius_affine_hasDerivAt hN hs).deriv
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  simp only [Nat.add_sub_cancel, Pi.pow_apply]
  rw [show 2 * N + 1 = N + (N + 1) by omega, pow_add]
  dsimp only [K]
  ring

theorem ballRadius_affine_pos {N : ℕ} {a0 a1 t : ℝ}
    (h0 : 0 < a0) (h1 : 0 < a1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < ballRadius N ((1 - t) * a0 + t * a1) := by
  have hmin : 0 < min a0 a1 := lt_min h0 h1
  have he0 := mul_le_mul_of_nonneg_left (min_le_left a0 a1) (sub_nonneg.mpr ht.2)
  have he1 := mul_le_mul_of_nonneg_left (min_le_right a0 a1) ht.1
  apply ballRadius_pos
  nlinarith only [hmin, he0, he1]

end TfcTf000.P2Mass
end
