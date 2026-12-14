import Conjectures.Tfc.Tf039.P2MassGroundHeight
import Conjectures.Tfc.Tf039.P2MassHeightSlopes

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Original height layers are actual centered ball layers

Strict continuous radial decrease gives the exact superlevel balls. The
true inverse superlevel volume identifies their radii with ballRadius;
height reconstruction therefore identifies the literal ball-curve
endpoints with the original canonical densities. No geometric interaction
formula or strict convexity conclusion is assumed here.
-/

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

/-- This is equality of actual sets, including the strict inequality at
the radius; a superlevel-distribution identity is not a premise. -/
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

/-- The exact endpoint is the original canonical density, with every
radial height assumption discharged from the actual original ground. -/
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
