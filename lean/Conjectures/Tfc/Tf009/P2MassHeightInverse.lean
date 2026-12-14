import Conjectures.Tfc.Tf009.P2MassDensity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# The actual DYY clipped-mass height inverse

The first part of DYY Lemma 2.1, specialized to continuous probability
densities with their maximum at zero.  The clipping integral and inverse
are actual functions.  This file supplies neither the layer reconstruction
nor a convexity or uniqueness assumption.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

def clippedDensity {N : ℕ} (sigma : Profile N) (h : ℝ) : Profile N :=
  fun x => min (sigma x) h

def heightMass {N : ℕ} (sigma : Profile N) (h : ℝ) : ℝ :=
  ∫ x, clippedDensity sigma h x ∂lebesgue N

/-- The inverse is chosen only on the actual physical height interval. -/
def height {N : ℕ} (sigma : Profile N) (s : ℝ) : ℝ :=
  Function.invFunOn (heightMass sigma) (Icc 0 (sigma 0)) s

theorem norm_min_le {a h : ℝ} (hh : 0 ≤ h) : ‖min a h‖ ≤ ‖a‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hah : a ≤ h
  · rw [min_eq_left hah]
  · have hha : h ≤ a := le_of_lt (lt_of_not_ge hah)
    rw [min_eq_right hha, abs_of_nonneg hh, abs_of_nonneg (hh.trans hha)]
    exact hha

theorem clippedDensity_measurable {N : ℕ} {sigma : Profile N}
    (hsigma : AEStronglyMeasurable sigma (lebesgue N)) (h : ℝ) :
    AEStronglyMeasurable (clippedDensity sigma h) (lebesgue N) :=
  (continuous_id.min continuous_const).comp_aestronglyMeasurable hsigma

theorem clippedDensity_integrable {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (clippedDensity sigma h) (lebesgue N) :=
  hsigma.mono (clippedDensity_measurable hsigma.1 h)
    (Filter.Eventually.of_forall (fun _ => norm_min_le hh))

theorem heightMass_continuousOn {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) :
    ContinuousOn (heightMass sigma) (Ici 0) := by
  unfold heightMass
  apply continuousOn_of_dominated
    (bound := fun x => ‖sigma x‖)
  · intro h _
    exact clippedDensity_measurable hsigma.1 h
  · intro h hh
    exact Filter.Eventually.of_forall (fun _ => norm_min_le hh)
  · exact hsigma.norm
  · exact Filter.Eventually.of_forall (fun x =>
      (continuous_const.min continuous_id).continuousOn)

theorem heightMass_zero {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) : heightMass sigma 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hsigma.1] with x hx
  exact min_eq_right hx

theorem heightMass_at_upper_bound {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {M : ℝ}
    (hM : ∀ᵐ x ∂lebesgue params.N, sigma x ≤ M) : heightMass sigma M = 1 := by
  calc
    heightMass sigma M = ∫ x, sigma x ∂lebesgue params.N := by
      apply integral_congr_ae
      filter_upwards [hM] with x hx
      exact min_eq_left hx
    _ = 1 := hsigma.2.2.1

theorem heightMass_monoOn {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) : MonotoneOn (heightMass sigma) (Ici 0) := by
  intro a ha b hb hab
  apply integral_mono (clippedDensity_integrable hsigma ha) (clippedDensity_integrable hsigma hb)
  intro x
  exact min_le_min_left (sigma x) hab

theorem heightMass_nonnegative {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ heightMass sigma h := by
  apply integral_nonneg_of_ae
  filter_upwards [hsigma.1] with x hx
  exact le_min hx hh

theorem heightMass_le_one {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {h : ℝ} (hh : 0 ≤ h) : heightMass sigma h ≤ 1 := by
  rw [← hsigma.2.2.1]
  apply integral_mono (clippedDensity_integrable hsigma.2.1 hh) hsigma.2.1
  intro x
  exact min_le_left _ _

/-- Strict increase follows from an actual positive clipping difference on
an open neighborhood of zero, using continuity and positive Lebesgue measure. -/
theorem heightMass_strictMonoOn {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma) :
    StrictMonoOn (heightMass sigma) (Icc 0 (sigma 0)) := by
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  intro a ha b hb hab
  have hint := (clippedDensity_integrable hsigma hb.1).sub (clippedDensity_integrable hsigma ha.1)
  have hdiffcont : Continuous (fun x => min (sigma x) b - min (sigma x) a) :=
    (hcont.min continuous_const).sub (hcont.min continuous_const)
  have hdiffnn : 0 ≤ (fun x => min (sigma x) b - min (sigma x) a) := by
    intro x
    exact sub_nonneg.mpr (min_le_min_left (sigma x) hab.le)
  have hdiff0 : min (sigma 0) b - min (sigma 0) a ≠ 0 := by
    rw [min_eq_right hb.2, min_eq_right ha.2]
    exact (sub_pos.mpr hab).ne'
  have hpos := integral_pos_of_integrable_nonneg_nonzero hdiffcont hint hdiffnn hdiff0
  change 0 < ∫ x, clippedDensity sigma b x - clippedDensity sigma a x ∂lebesgue N at hpos
  rw [integral_sub (clippedDensity_integrable hsigma hb.1)
    (clippedDensity_integrable hsigma ha.1)] at hpos
  exact sub_pos.mp hpos

theorem heightMass_surjOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    SurjOn (heightMass sigma) (Icc 0 (sigma 0)) (Icc 0 1) := by
  have hc : ContinuousOn (heightMass sigma) (Icc 0 (sigma 0)) :=
    (heightMass_continuousOn hsigma.2.1).mono (fun _ hx => hx.1)
  have hiv := intermediate_value_Icc hzero hc
  rw [heightMass_zero hsigma, heightMass_at_upper_bound hsigma
    (Filter.Eventually.of_forall hmax)] at hiv
  exact hiv

theorem height_mem {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    height sigma s ∈ Icc 0 (sigma 0) :=
  Function.invFunOn_mem (heightMass_surjOn hsigma hcont hzero hmax hs)

theorem heightMass_height {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    heightMass sigma (height sigma s) = s :=
  Function.invFunOn_eq (heightMass_surjOn hsigma hcont hzero hmax hs)

theorem height_heightMass {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    {h : ℝ} (hh : h ∈ Icc 0 (sigma 0)) : height sigma (heightMass sigma h) = h :=
  (heightMass_strictMonoOn hsigma.2.1 hcont).injOn.leftInvOn_invFunOn hh

theorem height_strictMonoOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    StrictMonoOn (height sigma) (Icc 0 1) := by
  intro s hs t ht hst
  by_contra! hrev
  have h := (heightMass_strictMonoOn hsigma.2.1 hcont).monotoneOn
    (height_mem hsigma hcont hzero hmax ht) (height_mem hsigma hcont hzero hmax hs) hrev
  rw [heightMass_height hsigma hcont hzero hmax ht,
    heightMass_height hsigma hcont hzero hmax hs] at h
  exact (not_le_of_gt hst) h

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Differentiating the actual clipped-mass integral

The derivative computation in DYY Lemma 2.1.  Its level-null input is an
explicit local property, later to be derived from a strictly decreasing
radial representative.  The derivative is the actual superlevel volume.
The domination is paid by a finite positive superlevel set of the L1
density, rather than by a globally nonintegrable constant bound.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem heightMass_hasDerivAt {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma)
    {h : ℝ} (hh : 0 < h) (hlevel : lebesgue N {x | sigma x = h} = 0) :
    HasDerivAt (heightMass sigma) ((lebesgue N).real {x | h < sigma x}) h := by
  let S : Set (Space N) := {x | h / 2 < sigma x}
  let B : Profile N := S.indicator (fun _ => (1 : ℝ))
  let F : ℝ → Space N → ℝ := fun t x => min (sigma x) t
  let F' : Profile N := {x | h < sigma x}.indicator (fun _ => (1 : ℝ))
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  have hS' : MeasurableSet {x | h < sigma x} := (isOpen_lt continuous_const hcont).measurableSet
  have hSfinite : lebesgue N S < ⊤ := hsigma.measure_gt_lt_top (by linarith : 0 < h / 2)
  have hBI : Integrable B (lebesgue N) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hSfinite.ne)
  have hFmeas : ∀ᶠ t in 𝓝 h, AEStronglyMeasurable (F t) (lebesgue N) :=
    Eventually.of_forall (fun t => clippedDensity_measurable hsigma.1 t)
  have hFI : Integrable (F h) (lebesgue N) := clippedDensity_integrable hsigma hh.le
  have hF'meas : AEStronglyMeasurable F' (lebesgue N) :=
    aestronglyMeasurable_const.indicator hS'
  have hLip : ∀ᵐ x ∂lebesgue N,
      LipschitzOnWith (Real.nnabs (B x)) (fun t => F t x) (Ioi (h / 2)) := by
    apply Eventually.of_forall
    intro x
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht u hu
    by_cases hx : x ∈ S
    · have hmin : dist (min (sigma x) t) (min (sigma x) u) ≤ dist t u := by
        simpa using ((LipschitzWith.const (sigma x)).min LipschitzWith.id).dist_le_mul t u
      simpa only [F, B, Set.indicator_of_mem hx, Real.coe_nnabs, abs_one, one_mul] using hmin
    · have hxle : sigma x ≤ h / 2 := le_of_not_gt hx
      have htmin : min (sigma x) t = sigma x := min_eq_left (hxle.trans ht.le)
      have humin : min (sigma x) u = sigma x := min_eq_left (hxle.trans hu.le)
      simp only [F, B, Set.indicator_of_notMem hx, htmin, humin, dist_self,
        Real.coe_nnabs, abs_zero, zero_mul, le_refl]
  have hne : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hdiff : ∀ᵐ x ∂lebesgue N, HasDerivAt (fun t => F t x) (F' x) h := by
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hxh | hhx
    · have hout : x ∉ {x | h < sigma x} := not_lt_of_ge hxh.le
      rw [show F' x = 0 by exact Set.indicator_of_notMem hout _]
      apply (hasDerivAt_const h (sigma x)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hxh] with t ht
      exact min_eq_left (mem_Ioi.mp ht).le
    · have hin : x ∈ {x | h < sigma x} := hhx
      rw [show F' x = 1 by exact Set.indicator_of_mem hin _]
      apply (hasDerivAt_id h).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hhx] with t ht
      exact min_eq_right (mem_Iio.mp ht).le
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := lebesgue N) (F := F) (F' := F') (bound := B)
    (Ioi_mem_nhds (by linarith : h / 2 < h)) hFmeas hFI hF'meas hLip hBI hdiff).2
  have hvalue : (∫ x, F' x ∂lebesgue N) = (lebesgue N).real {x | h < sigma x} :=
    integral_indicator_one hS'
  rw [hvalue] at hd
  exact hd

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# The actual interior height derivative

DYY Lemma 2.1: continuity of the genuine clipped-mass inverse and its
derivative equal to the inverse superlevel volume.  Level-nullness remains
an explicit geometric input for this local helper and is not certified
here for original grounds or substituted for the height-convexity proof.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem height_at_zero {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) : height sigma 0 = 0 := by
  have h := height_heightMass hsigma hcont (show (0 : ℝ) ∈ Icc 0 (sigma 0) from ⟨le_rfl, hzero⟩)
  rw [heightMass_zero hsigma] at h
  exact h

theorem height_at_one {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) : height sigma 1 = sigma 0 := by
  have h := height_heightMass hsigma hcont (show sigma 0 ∈ Icc 0 (sigma 0) from ⟨hzero, le_rfl⟩)
  rw [heightMass_at_upper_bound hsigma (Filter.Eventually.of_forall hmax)] at h
  exact h

theorem height_mem_open {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    height sigma s ∈ Ioo 0 (sigma 0) := by
  have hmono := height_strictMonoOn hsigma hcont hzero hmax
  have hlow := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨hs.1.le, hs.2.le⟩ hs.1
  have hupp := hmono ⟨hs.1.le, hs.2.le⟩ (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hs.2
  rw [height_at_zero hsigma hcont hzero] at hlow
  rw [height_at_one hsigma hcont hzero hmax] at hupp
  exact ⟨hlow, hupp⟩

theorem height_image {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    height sigma '' Icc 0 1 = Icc 0 (sigma 0) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact height_mem hsigma hcont hzero hmax hs
  · intro h hh
    refine ⟨heightMass sigma h, ?_, height_heightMass hsigma hcont hh⟩
    exact ⟨heightMass_nonnegative hsigma hh.1, heightMass_le_one hsigma hh.1⟩

theorem height_continuousAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ContinuousAt (height sigma) s := by
  apply (height_strictMonoOn hsigma hcont hzero hmax).continuousAt_of_image_mem_nhds
    (Icc_mem_nhds hs.1 hs.2)
  rw [height_image hsigma hcont hzero hmax]
  have hH := height_mem_open hsigma hcont hzero hmax hs
  exact Icc_mem_nhds hH.1 hH.2

theorem superlevelVolume_pos {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma)
    {h : ℝ} (hh : 0 < h) (htop : h < sigma 0) :
    0 < (lebesgue N).real {x | h < sigma x} := by
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  have hpos : 0 < lebesgue N {x | h < sigma x} :=
    IsOpen.measure_pos _ (isOpen_lt continuous_const hcont) ⟨0, htop⟩
  exact ENNReal.toReal_pos hpos.ne' (hsigma.measure_gt_lt_top hh).ne

theorem height_hasDerivAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hlevel : lebesgue params.N {x | sigma x = height sigma s} = 0) :
    HasDerivAt (height sigma)
      ((lebesgue params.N).real {x | height sigma s < sigma x})⁻¹ s := by
  have hH := height_mem_open hsigma hcont hzero hmax hs
  apply HasDerivAt.of_local_left_inverse (height_continuousAt hsigma hcont hzero hmax hs)
    (heightMass_hasDerivAt hsigma.2.1 hcont hH.1 hlevel)
    (superlevelVolume_pos hsigma.2.1 hcont hH.1 hH.2).ne'
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  exact heightMass_height hsigma hcont hzero hmax ht

end TfcTf000.P2Mass
end
end
