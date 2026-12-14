import Conjectures.Tfc.Tf006.P2MassHeightPrimitive
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
