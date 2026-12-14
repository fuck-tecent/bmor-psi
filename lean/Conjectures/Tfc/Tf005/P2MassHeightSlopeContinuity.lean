import Conjectures.Tfc.Tf005.P2MassHeightSlopes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
