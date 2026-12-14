import Conjectures.Tfc.Tf039.P2MassDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.IntermediateValue

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
