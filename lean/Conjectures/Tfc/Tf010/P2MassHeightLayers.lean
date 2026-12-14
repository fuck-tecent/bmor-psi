import Conjectures.Tfc.Tf010.P2MassScaling
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# The actual fixed-common-mass minimum

Step 3 of the existing U-P2-MASS proof.  The scalar envelope is proved
using Bernoulli's inequality for the real exponent 0 < beta < 1.  Its
stationary coefficient is derived from the original equation and own-P
identity.  No convexity or fixed-mass minimum is an input assumption.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

/-- The source fixed-mass energy, omitting only the constant mass term. -/
def fixedMassEnergy (params : Parameters) (v : Profile params.N) : ℝ :=
  localLq params.q v / params.q - interaction params v / 4

theorem rpow_tangent_ratio {z B b : ℝ} (hz : 0 ≤ z) (hB : 0 < B)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    z ^ b / B ^ b ≤ 1 + b * (z / B - 1) := by
  have hs : -1 ≤ z / B - 1 := by have := div_nonneg hz hB.le; linarith
  have h := rpow_one_add_le_one_add_mul_self hs hb0 hb1
  have hadd : 1 + (z / B - 1) = z / B := by ring
  rw [hadd, Real.div_rpow hz hB.le] at h
  exact h

/-- The precise scalar minimum, including z=0. -/
theorem scalar_envelope_minimum {q b B D z : ℝ} (hq : 0 < q)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : 0 < B) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hstation : q * b * D = 4 * B) :
    B / q - D / 4 ≤ z / q - D / 4 * (z ^ b / B ^ b) := by
  have ht := rpow_tangent_ratio hz hB hb0 hb1
  have hd := mul_le_mul_of_nonneg_left ht hD
  have hexpand : D * (1 + b * (z / B - 1)) = D + 4 * (z / q - B / q) := by
    field_simp [hB.ne', hq.ne']
    linear_combination (z - B) * hstation
  rw [hexpand] at hd
  nlinarith

/-- All original grounds minimize F at their derived common L2 mass against
every real L2/Lq competitor.  The competitor need not satisfy own-P or the
equation, and no prescribed mass is assumed for the original grounds. -/
theorem ground_fixed_mass_minimizes {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q)
    (hv : AdmissibleFunction params v) (hmass : massL2 v = massL2 u) :
    fixedMassEnergy params u ≤ fixedMassEnergy params v := by
  have hparams := hu.isAdmissible
  have hunz := hu.isPohozaevCompetitor.2.1
  have hAu := hu.isPohozaevCompetitor.1.massL2_pos hunz
  have hBu := localLq_pos hu.isPohozaevCompetitor.1 hparams.q_pos hunz
  have hDu := hu.isPohozaevCompetitor.interaction_pos hparams
  have hAp : 0 < massL2 u ^ massExponent params := Real.rpow_pos_of_pos hAu _
  have hBp : 0 < localLq params.q u ^ beta params := Real.rpow_pos_of_pos hBu _
  have hsharp := ground_sharp_bound hu hp hq hv
  unfold sharpConstant momentProduct at hsharp
  rw [hmass] at hsharp
  have hrewrite : interaction params u /
      (massL2 u ^ massExponent params * localLq params.q u ^ beta params) *
      (massL2 u ^ massExponent params * localLq params.q v ^ beta params) =
      interaction params u *
        (localLq params.q v ^ beta params / localLq params.q u ^ beta params) := by
    field_simp [hAp.ne', hBp.ne']
    <;> ring
  rw [hrewrite] at hsharp
  have hstation : params.q * beta params * interaction params u =
      4 * localLq params.q u := by
    have hB := ground_localLq_eq_beta_interaction hu hp
    nlinarith
  have hscalar := scalar_envelope_minimum hparams.q_pos (beta_pos hparams).le
    (beta_lt_one hparams hq).le hBu hDu.le (localLq_nonneg params.q v) hstation
  unfold fixedMassEnergy
  exact hscalar.trans (by nlinarith [hsharp])

/-- In particular the two actual grounds share the same fixed-mass minimum. -/
theorem original_pair_common_fixed_mass_minimum {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp : params.p = 2) (hq : 4 ≤ params.q) :
    massL2 u = massL2 v ∧ fixedMassEnergy params u = fixedMassEnergy params v ∧
      ∀ w : Profile params.N, AdmissibleFunction params w → massL2 w = massL2 u →
        fixedMassEnergy params u ≤ fixedMassEnergy params w := by
  refine ⟨hu.common_massL2 hv, ?_, ?_⟩
  · unfold fixedMassEnergy
    rw [hu.common_localLq hv, hu.common_interaction hv]
  · intro w hw hm
    exact ground_fixed_mass_minimizes hu hp hq hw hm

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Probability densities and the actual square-root competitor

Step 4 of the existing U-P2-MASS proof.  The density domain below is the
literal nonnegative L1/L^(q/2) probability domain.  Every such density gives
an actual original real L2/Lq profile of the derived ground mass.  Finiteness
of the original Riesz interaction is then supplied by UniversalIntegrability.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace TfcTf000.P2Mass

def DensityDomain (params : Parameters) (sigma : Profile params.N) : Prop :=
  NonnegativeAE sigma ∧ Integrable sigma (lebesgue params.N) ∧
    (∫ x, sigma x ∂lebesgue params.N) = 1 ∧
    MemLp sigma (ENNReal.ofReal (entropyExponent params)) (lebesgue params.N)

def normalizedDensity {N : ℕ} (u : Profile N) : Profile N :=
  fun x => (massL2 u)⁻¹ * |u x| ^ 2

def liftDensity {N : ℕ} (A : ℝ) (sigma : Profile N) : Profile N :=
  fun x => Real.sqrt (A * sigma x)

theorem normalizedDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hnz : NonzeroAE u) :
    DensityDomain params (normalizedDensity u) := by
  have hA := hu.massL2_pos hnz
  refine ⟨Filter.Eventually.of_forall (fun x =>
    mul_nonneg (inv_nonneg.mpr hA.le) (sq_nonneg |u x|)),
    hu.massL2_integrable.const_mul _, ?_, ?_⟩
  · change (∫ x, (massL2 u)⁻¹ * |u x| ^ 2 ∂lebesgue params.N) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hA.ne'
  · have hexp : ENNReal.ofReal (entropyExponent params) = ENNReal.ofReal params.q / 2 := by
      unfold entropyExponent
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hpower : MemLp (fun x => |u x| ^ 2)
        (ENNReal.ofReal (entropyExponent params)) (lebesgue params.N) := by
      rw [hexp]
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two] using
        hu.2.norm_rpow_div (2 : ℝ≥0∞)
    exact hpower.const_mul _

theorem ground_normalizedDensity_domain {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) : DensityDomain params (normalizedDensity u) :=
  normalizedDensity_domain hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1

theorem density_entropy_integrable {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma) :
    Integrable (fun x => sigma x ^ entropyExponent params) (lebesgue params.N) := by
  have hm : 0 < entropyExponent params := by
    unfold entropyExponent
    exact div_pos hparams.q_pos two_pos
  have hint := hsigma.2.2.2.integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top
  apply hint.congr
  filter_upwards [hsigma.1] with x hx
  simp only [ENNReal.toReal_ofReal hm.le, Real.norm_eq_abs, abs_of_nonneg hx]

theorem liftDensity_nonnegative {N : ℕ} (A : ℝ) (sigma : Profile N) (x : Space N) :
    0 ≤ liftDensity A sigma x := Real.sqrt_nonneg _

theorem liftDensity_square {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    (fun x => liftDensity A sigma x ^ 2) =ᵐ[lebesgue params.N] fun x => A * sigma x := by
  filter_upwards [hsigma.1] with x hx
  exact Real.sq_sqrt (mul_nonneg hA hx)

theorem liftDensity_q_power {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    absPow params.q (liftDensity A sigma) =ᵐ[lebesgue params.N]
      fun x => A ^ entropyExponent params * sigma x ^ entropyExponent params := by
  filter_upwards [hsigma.1] with x hx
  unfold absPow liftDensity entropyExponent
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.rpow_div_two_eq_sqrt params.q (mul_nonneg hA hx), Real.mul_rpow hA hx]

/-- The full L2/Lq legality of the square-root competitor is proved. -/
theorem liftDensity_admissible {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 ≤ A) : AdmissibleFunction params (liftDensity A sigma) := by
  have hmeas : AEStronglyMeasurable (liftDensity A sigma) (lebesgue params.N) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hsigma.2.1.1.const_mul A)
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr ?_, ?_⟩
  · exact (hsigma.2.1.const_mul A).congr (liftDensity_square hsigma hA).symm
  · apply (integrable_norm_rpow_iff hmeas
      (ENNReal.ofReal_ne_zero_iff.mpr hparams.q_pos) ENNReal.ofReal_ne_top).mp
    have hint := (density_entropy_integrable hparams hsigma).const_mul
      (A ^ entropyExponent params)
    apply hint.congr
    have heq := liftDensity_q_power hsigma hA
    filter_upwards [heq] with x hx
    simpa only [ENNReal.toReal_ofReal hparams.q_pos.le, Real.norm_eq_abs, absPow] using hx.symm

theorem liftDensity_massL2 {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    massL2 (liftDensity A sigma) = A := by
  unfold massL2
  have heq := liftDensity_square hsigma hA
  have habs : (fun x => |liftDensity A sigma x| ^ 2) =ᵐ[lebesgue params.N]
      fun x => A * sigma x := by
    filter_upwards [heq] with x hx
    simpa only [sq_abs] using hx
  rw [integral_congr_ae habs, integral_const_mul, hsigma.2.2.1, mul_one]

theorem liftDensity_localLq {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 ≤ A) :
    localLq params.q (liftDensity A sigma) = A ^ entropyExponent params *
      ∫ x, sigma x ^ entropyExponent params ∂lebesgue params.N := by
  unfold localLq
  rw [integral_congr_ae (liftDensity_q_power hsigma hA), integral_const_mul]

theorem liftDensity_nonzero {params : Parameters} {sigma : Profile params.N}
    (hparams : params.IsAdmissible) (hsigma : DensityDomain params sigma)
    {A : ℝ} (hA : 0 < A) : NonzeroAE (liftDensity A sigma) := by
  intro hzero
  have hz := (liftDensity_admissible hparams hsigma hA.le).massL2_eq_zero_iff.mpr hzero
  rw [liftDensity_massL2 hsigma hA.le] at hz
  exact hA.ne' hz

theorem normalizedDensity_liftDensity {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) {A : ℝ} (hA : 0 < A) :
    normalizedDensity (liftDensity A sigma) =ᵐ[lebesgue params.N] sigma := by
  have hsq := liftDensity_square hsigma hA.le
  filter_upwards [hsq] with x hx
  unfold normalizedDensity
  rw [liftDensity_massL2 hsigma hA.le, sq_abs, hx]
  field_simp [hA.ne']

theorem liftDensity_normalizedDensity {N : ℕ} {u : Profile N}
    (hu : NonnegativeAE u) (hA : 0 < massL2 u) :
    liftDensity (massL2 u) (normalizedDensity u) =ᵐ[lebesgue N] u := by
  filter_upwards [hu] with x hx
  unfold liftDensity normalizedDensity
  have hcancel : massL2 u * ((massL2 u)⁻¹ * |u x| ^ 2) = |u x| ^ 2 := by
    field_simp [hA.ne']
  rw [hcancel, Real.sqrt_sq_eq_abs, abs_abs, abs_of_nonneg hx]

end TfcTf000.P2Mass
end
end
end


section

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
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Endpoint continuity and the genuine height primitive

The inverse of the actual clipped mass is continuous on the closed unit
interval.  Its positive derivative is integrable even if unbounded near
s=1, and its integral equals the actual maximum height.  Geometric
level-nullness is explicit and remains to be discharged for original
radial representatives; it is not a premise of a uniqueness theorem.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

def NullPositiveLevels {N : ℕ} (sigma : Profile N) : Prop :=
  ∀ h ∈ Ioo 0 (sigma 0), lebesgue N {x | sigma x = h} = 0

def heightSlope {N : ℕ} (sigma : Profile N) (s : ℝ) : ℝ :=
  ((lebesgue N).real {x | height sigma s < sigma x})⁻¹

theorem heightSlope_nonnegative {N : ℕ} (sigma : Profile N) (s : ℝ) :
    0 ≤ heightSlope sigma s := inv_nonneg.mpr ENNReal.toReal_nonneg

theorem height_continuousOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    ContinuousOn (height sigma) (Icc 0 1) := by
  letI : CompactSpace (Icc (0 : ℝ) (sigma 0)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) (sigma 0) ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun h => ⟨heightMass sigma h,
        ⟨heightMass_nonnegative hsigma h.2.1, heightMass_le_one hsigma h.2.1⟩⟩
      invFun := fun s => ⟨height sigma s, height_mem hsigma hcont hzero hmax s.2⟩
      left_inv := fun h => by
        apply Subtype.ext
        exact height_heightMass hsigma hcont h.2
      right_inv := fun s => by
        apply Subtype.ext
        exact heightMass_height hsigma hcont hzero hmax s.2 }
  have hc : Continuous e := by
    have hcI : ContinuousOn (heightMass sigma) (Icc 0 (sigma 0)) :=
      (heightMass_continuousOn hsigma.2.1).mono (fun _ hx => hx.1)
    have hcraw := hcI.restrict
    exact hcraw.subtype_mk _
  have hi : Continuous e.symm := hc.continuous_symm_of_equiv_compact_to_t2
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_subtype_val.comp hi

theorem height_hasDerivAt_slope {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (height sigma) (heightSlope sigma s) s :=
  height_hasDerivAt hsigma hcont hzero hmax hs
    (hlevels _ (height_mem_open hsigma hcont hzero hmax hs))

theorem heightSlope_intervalIntegrable {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    IntervalIntegrable (heightSlope sigma) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      height_continuousOn hsigma hcont hzero hmax
  · intro s hs
    simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hs
    exact height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs
  · intro s _
    exact heightSlope_nonnegative sigma s

/-- This also pays the total height mass; no bounded derivative near s=1
is required or silently introduced. -/
theorem heightSlope_integral {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    (∫ s in (0 : ℝ)..1, heightSlope sigma s) = sigma 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (height_continuousOn hsigma hcont hzero hmax)
    (fun s hs => height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs)
    (heightSlope_intervalIntegrable hsigma hcont hzero hmax hlevels),
    height_at_one hsigma hcont hzero hmax, height_at_zero hsigma hcont hzero, sub_zero]

theorem heightSlope_primitive {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..t, heightSlope sigma s) = height sigma t := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hint : IntervalIntegrable (heightSlope sigma) volume 0 t :=
    (heightSlope_intervalIntegrable hsigma hcont hzero hmax hlevels).mono_set (by
      simpa only [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hsub)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((height_continuousOn hsigma hcont hzero hmax).mono hsub)
    (fun s hs => height_hasDerivAt_slope hsigma hcont hzero hmax hlevels
      ⟨hs.1, hs.2.trans_le ht.2⟩) hint,
    height_at_zero hsigma hcont hzero, sub_zero]

end TfcTf000.P2Mass
end
end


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
end
