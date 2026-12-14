import Conjectures.Tfc.Tf000.BallRadial
import Conjectures.Tfc.Tf039.P2MassHeightPrimitive
import Conjectures.Tfc.Tf039.P2MassPotentialOrder
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Actual height-layer reconstruction and radial null levels

DYY Lemma 2.1's height-layer representation is proved from the actual
clipped-mass inverse and its primitive.  Positive level-nullness follows
from a genuine strictly decreasing radial profile and null Euclidean
spheres.  This does not yet establish strict radiality for original
grounds, nor the interpolated ball-layer interaction convexity.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

def heightLayerDensity {N : ℕ} (sigma : Profile N) : Profile N :=
  fun x => ∫ s in Ioo (0 : ℝ) 1,
    if height sigma s < sigma x then heightSlope sigma s else 0

/-- The level condition is converted to the actual clipped mass of the
point height; it is not an assumed distribution-function identity. -/
theorem height_lt_point_iff {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    {s : ℝ} (hs : s ∈ Ioo 0 1) {x : Space params.N} (hx : 0 ≤ sigma x) :
    height sigma s < sigma x ↔ s < heightMass sigma (sigma x) := by
  have hxH : sigma x ∈ Icc 0 (sigma 0) := ⟨hx, hmax x⟩
  have hxS : heightMass sigma (sigma x) ∈ Icc 0 1 :=
    ⟨heightMass_nonnegative hsigma hx, heightMass_le_one hsigma hx⟩
  constructor
  · intro hlt
    have h := (heightMass_strictMonoOn hsigma.2.1 hcont)
      (height_mem hsigma hcont hzero hmax ⟨hs.1.le, hs.2.le⟩) hxH hlt
    rwa [heightMass_height hsigma hcont hzero hmax ⟨hs.1.le, hs.2.le⟩] at h
  · intro hlt
    have h := (height_strictMonoOn hsigma hcont hzero hmax) ⟨hs.1.le, hs.2.le⟩ hxS hlt
    rwa [height_heightMass hsigma hcont hxH] at h

/-- Literal source reconstruction by integrating the true height derivative. -/
theorem heightLayerDensity_eq {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) (x : Space params.N) (hx : 0 ≤ sigma x) :
    heightLayerDensity sigma x = sigma x := by
  let t := heightMass sigma (sigma x)
  have ht : t ∈ Icc 0 1 := ⟨heightMass_nonnegative hsigma hx, heightMass_le_one hsigma hx⟩
  unfold heightLayerDensity
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (Iio t).indicator (heightSlope sigma) s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have heq := height_lt_point_iff hsigma hcont hzero hmax hs hx
      simp only [Set.indicator, mem_Iio, heq, t]
    _ = ∫ s in Ioo (0 : ℝ) t, heightSlope sigma s := by
      rw [setIntegral_indicator measurableSet_Iio]
      have hsets : Ioo (0 : ℝ) 1 ∩ Iio t = Ioo (0 : ℝ) t := by
        ext s
        simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        constructor
        · rintro ⟨⟨hs0, _⟩, hst⟩
          exact ⟨hs0, hst⟩
        · intro hs
          exact ⟨⟨hs.1, hs.2.trans_le ht.2⟩, hs.2⟩
      rw [hsets]
    _ = ∫ s in (0 : ℝ)..t, heightSlope sigma s := by
      rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le ht.1]
    _ = height sigma t := heightSlope_primitive hsigma hcont hzero hmax hlevels ht
    _ = sigma x := height_heightMass hsigma hcont ⟨hx, hmax x⟩

theorem nullPositiveLevels_of_strict_radial {N : ℕ} {sigma : Profile N} {f : ℝ → ℝ}
    {R : ℝ} (hR : 0 < R) (hf : StrictAntiOn f (Icc 0 R))
    (hout : ∀ r, R ≤ r → f r = 0) (hrep : ∀ x, sigma x = f ‖x‖) :
    NullPositiveLevels sigma := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  intro h hh
  by_cases hn : {x | sigma x = h}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hn
    have hrad : ∀ x, sigma x = h → ‖x‖ ∈ Icc 0 R := by
      intro x hx
      refine ⟨norm_nonneg _, ?_⟩
      by_contra! hxr
      have hz : sigma x = 0 := (hrep x).trans (hout _ hxr.le)
      exact hh.1.ne' (hx.symm.trans hz)
    have hx₀rad := hrad x₀ hx₀
    have hrzero : ‖x₀‖ ≠ 0 := by
      intro hz
      have hxo : x₀ = 0 := norm_eq_zero.mp hz
      subst x₀
      exact hh.2.ne (hx₀.symm)
    have hsubset : {x | sigma x = h} ⊆ Metric.sphere (0 : Space N) ‖x₀‖ := by
      intro x hx
      have hfx : f ‖x‖ = h := (hrep x).symm.trans hx
      have hf₀ : f ‖x₀‖ = h := (hrep x₀).symm.trans hx₀
      have heq := hf.injOn (hrad x hx) hx₀rad (hfx.trans hf₀.symm)
      simpa only [Metric.mem_sphere, dist_zero_right] using heq
    exact measure_mono_null hsubset (Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hrzero)
  · have hempty : {x | sigma x = h} = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hempty, measure_empty]

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Original p=2 grounds supply the actual height hypotheses

Continuous compact support, full radiality, strict radial decrease and
positive-level nullness are derived for the original canonical density.
The chosen weak witness's value at radius zero remains unconstrained.
This pays the original-input side of DYY Lemma 2.1; interaction convexity
along the interpolated ball layers is a separate unproved dependency.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization PolarizationOrbit OriginalPositiveInverse RadialBoundary

theorem original_potential_same_norm {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (w : WeakRadialWitness u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y := by
  by_cases heq : x = y
  · rw [heq]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space params.N)) heq (by simpa only [sub_zero] using hxy)
  simp only [inner_zero_right] at hswap
  have hcenter := (original_density_reflection_inputs hu hp w hn zero_lt_one).1
  let f : Profile params.N := fun z =>
    rieszKernel params.N params.alpha (x - z) * absPow params.p u z
  calc
    potential params u x = ∫ z, f (reflection n 0 z) ∂lebesgue params.N :=
      ((reflection_measurePreserving n 0).integral_comp
        (reflection_measurableEmbedding n 0) f).symm
    _ = ∫ z, rieszKernel params.N params.alpha (reflection n 0 x - z) *
        absPow params.p u z ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [hcenter] with z hz
      change absPow params.p u z = absPow params.p u (reflection n 0 z) at hz
      dsimp [f]
      rw [← kernel_reflection_left, ← hz]
    _ = potential params u y := by rw [hswap]; rfl

theorem quadraticGroundRepresentative_nonnegative {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (x : Space params.N) :
    0 ≤ quadraticGroundRepresentative (params := params) w x := by
  classical
  unfold quadraticGroundRepresentative
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx]
    exact Real.rpow_nonneg (le_max_right _ _) _
  · rw [indicator_of_notMem hx]

theorem quadraticGroundRepresentative_same_norm {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    quadraticGroundRepresentative (params := params) w x =
      quadraticGroundRepresentative (params := params) w y := by
  classical
  have hpot := original_potential_same_norm hu.isSolution hu.isAdmissible w hxy
  unfold quadraticGroundRepresentative
  have hball : (x ∈ Metric.ball (0 : Space params.N) w.supportRadius) ↔
      y ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
    simp only [Metric.mem_ball, dist_zero_right, hxy]
  by_cases hx : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
  · rw [indicator_of_mem hx, indicator_of_mem (hball.mp hx), hpot]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun hy => hx (hball.mpr hy))]

def canonicalDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  normalizedDensity (quadraticGroundRepresentative (params := params) w)

def canonicalRadialDensity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (theta : Space params.N) (r : ℝ) : ℝ :=
  canonicalDensity (params := params) w (r • theta)

theorem canonicalDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) := by
  have hae := (ground_canonical_p_eq_two w hu hp2).1
  exact ground_normalizedDensity_domain ((isGroundState_congr_ae hae).mp hu)

theorem canonicalDensity_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    Continuous (canonicalDensity (params := params) w) := by
  have hc := (ground_canonical_p_eq_two w hu hp2).2.1
  unfold canonicalDensity normalizedDensity
  exact continuous_const.mul (hc.abs.pow 2)

theorem canonicalDensity_nonnegative {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    (x : Space params.N) : 0 ≤ canonicalDensity (params := params) w x := by
  unfold canonicalDensity normalizedDensity
  exact mul_nonneg (inv_nonneg.mpr (massL2_nonneg _)) (sq_nonneg _)

theorem canonicalDensity_radial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) (x : Space params.N) :
    canonicalDensity (params := params) w x =
      canonicalRadialDensity (params := params) w theta ‖x‖ := by
  have hnorm : ‖‖x‖ • theta‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), htheta, mul_one]
  unfold canonicalRadialDensity canonicalDensity normalizedDensity
  rw [quadraticGroundRepresentative_same_norm hu hp2 w hnorm.symm]

theorem canonicalRadialDensity_zero_outside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {r : ℝ}
    (hR : 0 < w.supportRadius) (hr : w.supportRadius ≤ r) :
    canonicalRadialDensity (params := params) w theta r = 0 := by
  have hr0 := hR.le.trans hr
  have hnorm : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, htheta, mul_one]
  have hnot : r • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using not_lt.mpr hr
  simp only [canonicalRadialDensity, canonicalDensity, normalizedDensity,
    quadraticGroundRepresentative, indicator_of_notMem hnot, abs_zero, pow_two,
    zero_mul, mul_zero]

/-- Strict decrease includes the zero-trace support boundary and the
continuous center, using the actual original potential comparison. -/
theorem canonicalRadialDensity_strictAntiOn {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (canonicalRadialDensity (params := params) w theta)
      (Icc 0 w.supportRadius) := by
  have hcanonical := ground_canonical_p_eq_two w hu hp2
  let v := quadraticGroundRepresentative (params := params) w
  have hvground : IsGroundState params v := (isGroundState_congr_ae hcanonical.1).mp hu
  have hA := hvground.isPohozaevCompetitor.1.massL2_pos hvground.isPohozaevCompetitor.2.1
  have hR := (ground_support_p_eq_two w hu hp2).1
  intro a ha b hb hab
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, htheta, mul_one]
  have hapos : 0 < v (a • theta) :=
    (hcanonical.2.2.1 _).mpr (by rw [hnorm a ha.1]; exact hab.trans_le hb.2)
  have hbnonneg := quadraticGroundRepresentative_nonnegative w (b • theta)
  have haltn : v (b • theta) < v (a • theta) := by
    by_cases hbR : b = w.supportRadius
    · have hnot : b • theta ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right, hnorm b hb.1] using
          (not_lt.mpr (show w.supportRadius ≤ b from hbR.ge))
      change quadraticGroundRepresentative (params := params) w (b • theta) < _
      rw [quadraticGroundRepresentative, indicator_of_notMem hnot]
      exact hapos
    · have hbRlt : b < w.supportRadius := lt_of_le_of_ne hb.2 hbR
      have hva := hcanonical.2.2.2 (a • theta) (by rw [hnorm a ha.1]; exact hab.trans hbRlt)
      have hvb := hcanonical.2.2.2 (b • theta) (by rw [hnorm b hb.1]; exact hbRlt)
      have hpot := ground_potential_strictAntiOn_general hu w htheta ha.1 hb.1 hab
      have hmono := boundary_strictMonoOn_le_two hp2.le hu.isAdmissible.q_gt_p
      by_contra hnot
      have hbound := hmono.monotoneOn hapos.le hbnonneg (le_of_not_gt hnot)
      rw [hva, hvb] at hbound
      exact (not_le_of_gt hpot) hbound
  have hsq : |v (b • theta)| ^ 2 < |v (a • theta)| ^ 2 := by
    rw [abs_of_nonneg hbnonneg, abs_of_pos hapos]
    exact (sq_lt_sq₀ hbnonneg hapos.le).2 haltn
  exact mul_lt_mul_of_pos_left hsq (inv_pos.mpr hA)

theorem canonicalDensity_peak_and_null_levels {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  let i : Fin params.N := ⟨0, hu.isAdmissible.N_pos⟩
  let theta := ReflectionCenter.axis i
  have htheta : ‖theta‖ = 1 := ReflectionCenter.axis_norm i
  have hR := (ground_support_p_eq_two w hu hp2).1
  have hanti := canonicalRadialDensity_strictAntiOn hu hp2 w htheta
  have hrep := canonicalDensity_radial hu hp2 w htheta
  have hzero : canonicalRadialDensity (params := params) w theta 0 =
      canonicalDensity (params := params) w 0 := by simp [canonicalRadialDensity]
  refine ⟨?_, nullPositiveLevels_of_strict_radial hR hanti
    (fun r hr => canonicalRadialDensity_zero_outside w htheta hR hr) hrep⟩
  intro x
  rw [hrep x, ← hzero]
  by_cases hx : ‖x‖ ≤ w.supportRadius
  · exact hanti.antitoneOn ⟨le_rfl, hR.le⟩ ⟨norm_nonneg x, hx⟩ (norm_nonneg x)
  · rw [canonicalRadialDensity_zero_outside w htheta hR (le_of_not_ge hx)]
    rw [hzero]
    exact canonicalDensity_nonnegative hu hp2 w 0

/-- Every radial original p=2 ground supplies all analytic inputs used by
the actual clipped-mass inverse and layer reconstruction, with no profile
height or level-nullness hypothesis imposed on the original ground. -/
theorem original_ground_height_inputs {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (w : WeakRadialWitness u) :
    DensityDomain params (canonicalDensity (params := params) w) ∧
      Continuous (canonicalDensity (params := params) w) ∧
      (∀ x, 0 ≤ canonicalDensity (params := params) w x) ∧
      (∀ x, canonicalDensity (params := params) w x ≤ canonicalDensity (params := params) w 0) ∧
      NullPositiveLevels (canonicalDensity (params := params) w) := by
  obtain ⟨hpeak, hnull⟩ := canonicalDensity_peak_and_null_levels hu hp2 w
  exact ⟨canonicalDensity_domain hu hp2 w, canonicalDensity_continuous hu hp2 w,
    canonicalDensity_nonnegative hu hp2 w, hpeak, hnull⟩

end TfcTf000.P2Mass
end
end
