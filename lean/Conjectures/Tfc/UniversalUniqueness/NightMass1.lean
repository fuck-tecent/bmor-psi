import Mathlib
import Conjectures.Tfc.Tf000.BallRadial
import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf000.FixedCostInteraction
import Conjectures.Tfc.Tf039.P2MassPotentialOrder
import Conjectures.Tfc.Tf027.P2MassScaling

-- TF005 quadratic mass comparison, sharing the TF027 scaling definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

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

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

def clippedDensity {N : ℕ} (sigma : Profile N) (h : ℝ) : Profile N :=
  fun x => min (sigma x) h

def heightMass {N : ℕ} (sigma : Profile N) (h : ℝ) : ℝ :=
  ∫ x, clippedDensity sigma h x ∂lebesgue N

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

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

def heightLayerDensity {N : ℕ} (sigma : Profile N) : Profile N :=
  fun x => ∫ s in Ioo (0 : ℝ) 1,
    if height sigma s < sigma x then heightSlope sigma s else 0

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

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def unitBallMass (N : ℕ) : ℝ := (lebesgue N).real (Metric.ball (0 : Space N) 1)

def ballRadius (N : ℕ) (a : ℝ) : ℝ :=
  (unitBallMass N * a) ^ (-((N : ℝ)⁻¹))

def ballLayer (N : ℕ) (k : ℝ → ℝ) (s : ℝ) (x : Space N) : ℝ :=
  if ‖x‖ < ballRadius N (k s) then k s else 0

def layerCurve (N : ℕ) (k : ℝ → ℝ) : Profile N :=
  fun x => ∫ s in Ioo (0 : ℝ) 1, ballLayer N k s x

theorem unitBallMass_pos (N : ℕ) : 0 < unitBallMass N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem ballRadius_pos {N : ℕ} {a : ℝ} (ha : 0 < a) : 0 < ballRadius N a :=
  Real.rpow_pos_of_pos (mul_pos (unitBallMass_pos N) ha) _

theorem ballRadius_ball_mass {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    (lebesgue N).real (Metric.ball (0 : Space N) (ballRadius N a)) = a⁻¹ := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)).ne'
  have hb : 0 < unitBallMass N * a := mul_pos (unitBallMass_pos N) ha
  have hp : ballRadius N a ^ N = (unitBallMass N * a)⁻¹ := by
    unfold ballRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    have he : -(N : ℝ)⁻¹ * (N : ℝ) = -1 := by field_simp
    rw [he, Real.rpow_neg_one]
  have hv0 := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) (ballRadius_pos (N := N) ha)
  have hv : (lebesgue N).real (Metric.ball (0 : Space N) (ballRadius N a)) =
      ballRadius N a ^ N * unitBallMass N := by
    change (lebesgue N (Metric.ball 0 (ballRadius N a))).toReal =
      ballRadius N a ^ N * (lebesgue N (Metric.ball 0 1)).toReal
    simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (ballRadius_pos ha).le _)] using
        congrArg ENNReal.toReal hv0
  rw [hv, hp]
  change (unitBallMass N * a)⁻¹ * unitBallMass N = a⁻¹
  field_simp [(unitBallMass_pos N).ne', ha.ne']

theorem ballRadius_antitone {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ballRadius N b ≤ ballRadius N a := by
  unfold ballRadius
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (unitBallMass_pos N) ha)
    (mul_le_mul_of_nonneg_left hab (unitBallMass_pos N).le) (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))

theorem ballLayer_row_mass {N : ℕ} (hN : 1 ≤ N) (k : ℝ → ℝ) {s : ℝ} (hs : 0 < k s) :
    (∫ x, ballLayer N k s x ∂lebesgue N) = 1 := by
  have heq : ballLayer N k s =
      (Metric.ball (0 : Space N) (ballRadius N (k s))).indicator (fun _ => k s) := by
    funext x
    simp only [ballLayer, indicator, Metric.mem_ball, dist_zero_right]
  rw [heq, integral_indicator_const _ measurableSet_ball, smul_eq_mul,
    ballRadius_ball_mass hN hs, inv_mul_cancel₀ hs.ne']

theorem ballLayer_measurable {N : ℕ} {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (fun z : ℝ × Space N => ballLayer N k z.1 z.2) := by
  have hr : Measurable (fun s => ballRadius N (k s)) := by
    unfold ballRadius
    fun_prop
  have hset : MeasurableSet {z : ℝ × Space N | ‖z.2‖ < ballRadius N (k z.1)} :=
    measurableSet_lt (measurable_norm.comp measurable_snd) (hr.comp measurable_fst)
  convert (hk.comp measurable_fst).indicator hset using 1
  funext z
  by_cases hz : ‖z.2‖ < ballRadius N (k z.1) <;>
    simp [ballLayer, indicator, hset, hz, Function.comp_def]

theorem ballLayer_integrable_prod {N : ℕ} {k : ℝ → ℝ} (hk : Measurable k)
    (hki : IntegrableOn k (Ioo (0 : ℝ) 1)) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) :
    Integrable (fun z : ℝ × Space N => ballLayer N k z.1 z.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (lebesgue N)) := by
  let S := Metric.ball (0 : Space N) (ballRadius N L)
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) (lebesgue N) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hmajor := hki.mul_prod hi
  apply hmajor.mono' (ballLayer_measurable hk).aestronglyMeasurable
  have hs : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), s ∈ Ioo (0 : ℝ) 1 :=
    self_mem_ae_restrict measurableSet_Ioo
  have hsprod := Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := lebesgue N) |>.ae hs
  filter_upwards [hsprod] with z hz
  have hkpos : 0 < k z.1 := hL.trans_le (hlower z.1 hz)
  by_cases hb : ‖z.2‖ < ballRadius N (k z.1)
  · have hS : z.2 ∈ S := by
      simpa only [S, Metric.mem_ball, dist_zero_right] using
        hb.trans_le (ballRadius_antitone hL (hlower z.1 hz))
    simp only [ballLayer, if_pos hb, Real.norm_eq_abs, abs_of_pos hkpos,
      indicator_of_mem hS, mul_one, le_refl]
  · simp only [ballLayer, if_neg hb, norm_zero]
    exact mul_nonneg hkpos.le (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem layerCurve_bounds_and_support {N : ℕ} {k : ℝ → ℝ} (hk : Measurable k)
    (hki : IntegrableOn k (Ioo (0 : ℝ) 1)) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) (x : Space N) :
    0 ≤ layerCurve N k x ∧ layerCurve N k x ≤ ∫ s in Ioo (0 : ℝ) 1, k s ∧
      (x ∉ Metric.ball (0 : Space N) (ballRadius N L) → layerCurve N k x = 0) := by
  have hmeas : AEStronglyMeasurable (fun s => ballLayer N k s x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hs : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), s ∈ Ioo (0 : ℝ) 1 :=
    self_mem_ae_restrict measurableSet_Ioo
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ ballLayer N k s x ∧ ballLayer N k s x ≤ k s := by
    intro s hss
    have hkp : 0 < k s := hL.trans_le (hlower s hss)
    unfold ballLayer
    split_ifs
    · exact ⟨hkp.le, le_rfl⟩
    · exact ⟨le_rfl, hkp.le⟩
  have hrow : Integrable (fun s => ballLayer N k s x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hki.mono' hmeas (hs.mono fun s hss => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoint s hss).1]
      exact (hpoint s hss).2)
  refine ⟨integral_nonneg_of_ae (hs.mono fun s hss => (hpoint s hss).1),
    integral_mono_ae hrow hki (hs.mono fun s hss => (hpoint s hss).2), ?_⟩
  intro hx
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with s hss
  have hnot : ¬ ‖x‖ < ballRadius N (k s) := by
    intro hb
    apply hx
    simpa only [Metric.mem_ball, dist_zero_right] using
      hb.trans_le (ballRadius_antitone hL (hlower s hss))
  exact if_neg hnot

theorem layerCurve_mass_one {N : ℕ} (hN : 1 ≤ N) {k : ℝ → ℝ} (hk : Measurable k)
    (hki : IntegrableOn k (Ioo (0 : ℝ) 1)) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) :
    (∫ x, layerCurve N k x ∂lebesgue N) = 1 := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hprod := ballLayer_integrable_prod (N := N) hk hki hL hlower
  have hswap := integral_integral_swap
    (f := fun (s : ℝ) (x : Space N) => ballLayer N k s x) hprod
  unfold layerCurve
  rw [← hswap]
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact ballLayer_row_mass hN k (hL.trans_le (hlower s hs))
    _ = 1 := by norm_num [setIntegral_const, measureReal_def]

theorem layerCurve_densityDomain {params : Parameters} (hN : 1 ≤ params.N)
    {k : ℝ → ℝ} (hk : Measurable k) (hki : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s) :
    DensityDomain params (layerCurve params.N k) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hprod := ballLayer_integrable_prod (N := params.N) hk hki hL hlower
  have hcurve := hprod.integral_prod_right
  let H := ∫ s in Ioo (0 : ℝ) 1, k s
  have hb := layerCurve_bounds_and_support (N := params.N) hk hki hL hlower
  have hall (p : ℝ≥0∞) : MemLp (layerCurve params.N k) p (lebesgue params.N) := by
    let S := Metric.ball (0 : Space params.N) (ballRadius params.N L)
    have hc := memLp_indicator_const (μ := lebesgue params.N) p (s := S)
      measurableSet_ball.nullMeasurableSet H (Or.inr measure_ball_lt_top.ne)
    apply hc.mono' hcurve.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖layerCurve params.N k x‖ ≤ S.indicator (fun _ => H) x
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (hb x).2.1
    · rw [indicator_of_notMem hx, (hb x).2.2 hx]
  exact ⟨Eventually.of_forall fun x => (hb x).1,
    hcurve, layerCurve_mass_one hN hk hki hL hlower, hall _⟩

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def coordinateInsert (N : ℕ) (s : ℝ) (y : Space N) : Space (N + 1) :=
  WithLp.toLp 2 (Fin.cons s (WithLp.ofLp y))

def coordinateSplit (N : ℕ) : Space (N + 1) ≃ᵐ ℝ × Space N :=
  (((MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin N → ℝ)))

theorem coordinateSplit_measurePreserving (N : ℕ) :
    MeasurePreserving (coordinateSplit N) (lebesgue (N + 1))
      ((volume : Measure ℝ).prod (lebesgue N)) := by
  unfold coordinateSplit lebesgue
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (N + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0)).trans
        ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin N)))

theorem coordinateSplit_symm_apply (N : ℕ) (s : ℝ) (y : Space N) :
    (coordinateSplit N).symm (s, y) = coordinateInsert N s y := by
  change WithLp.toLp 2 (@Fin.insertNth N (fun _ : Fin (N + 1) => ℝ)
    (0 : Fin (N + 1)) s (WithLp.ofLp y)) =
    WithLp.toLp 2 (Fin.cons s (WithLp.ofLp y))
  rw [Fin.insertNth_zero']

theorem coordinateInsert_norm_sq (N : ℕ) (s : ℝ) (y : Space N) :
    ‖coordinateInsert N s y‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  simp only [coordinateInsert, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ]

theorem coordinateInsert_sub_axis (N : ℕ) (s d : ℝ) (y : Space N) :
    coordinateInsert N s y - coordinateInsert N d 0 = coordinateInsert N (s - d) y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [coordinateInsert]

def ballSectionRadius (r R d s : ℝ) : ℝ :=
  min (Real.sqrt (r ^ 2 - s ^ 2)) (Real.sqrt (R ^ 2 - (s - d) ^ 2))

def ballCapVolume (N : ℕ) (r R d : ℝ) : ℝ :=
  (lebesgue (N + 1)).real
    (Metric.ball (0 : Space (N + 1)) r ∩
      Metric.ball (coordinateInsert N d 0) R)

theorem ballSectionRadius_nonnegative (r R d s : ℝ) : 0 ≤ ballSectionRadius r R d s :=
  le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem ball_intersection_section {N : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (d s : ℝ) :
    {y : Space N | coordinateInsert N s y ∈
      Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball (coordinateInsert N d 0) R} =
      Metric.ball (0 : Space N) (ballSectionRadius r R d s) := by
  ext y
  have hfirst : ‖coordinateInsert N s y‖ < r ↔ ‖y‖ ^ 2 < r ^ 2 - s ^ 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, coordinateInsert_norm_sq]
    constructor <;> intro h <;> linarith
  have hsecond : ‖coordinateInsert N s y - coordinateInsert N d 0‖ < R ↔
      ‖y‖ ^ 2 < R ^ 2 - (s - d) ^ 2 := by
    rw [coordinateInsert_sub_axis, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
      coordinateInsert_norm_sq]
    constructor <;> intro h <;> linarith
  simp only [mem_setOf_eq, mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
    ballSectionRadius, lt_min_iff, hfirst, hsecond, Real.lt_sqrt (norm_nonneg y)]

private theorem ball_real_mass_nonnegative {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) = r ^ N * unitBallMass N := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · have hz : r = 0 := hr0.symm
    rw [hz, Metric.ball_eq_empty.mpr le_rfl, measureReal_empty,
      zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)), zero_mul]
  · have hv := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hrpos
    change (lebesgue N (Metric.ball 0 r)).toReal =
      r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
    simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hrpos.le _)] using congrArg ENNReal.toReal hv

theorem ballCapVolume_eq_slice_integral {N : ℕ} (hN : 1 ≤ N)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (d : ℝ) :
    ballCapVolume N r R d =
      ∫ s : ℝ, ballSectionRadius r R d s ^ N * unitBallMass N := by
  let S := Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball (coordinateInsert N d 0) R
  have hSm : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have hSf : lebesgue (N + 1) S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) (lebesgue (N + 1)) :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const hSf)
  let e := coordinateSplit N
  have he := coordinateSplit_measurePreserving N
  have hprod : Integrable (fun z : ℝ × Space N =>
      S.indicator (fun _ => (1 : ℝ)) (e.symm z))
      ((volume : Measure ℝ).prod (lebesgue N)) :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  calc
    ballCapVolume N r R d = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂lebesgue (N + 1) :=
      (integral_indicator_one hSm).symm
    _ = ∫ z : ℝ × Space N, S.indicator (fun _ => (1 : ℝ)) (e.symm z)
        ∂((volume : Measure ℝ).prod (lebesgue N)) := (he.symm.integral_comp' _).symm
    _ = ∫ s : ℝ, ∫ y, S.indicator (fun _ => (1 : ℝ))
        (coordinateInsert N s y) ∂lebesgue N := by
      rw [integral_prod _ hprod]
      simp only [e, coordinateSplit_symm_apply]
    _ = ∫ s : ℝ, ballSectionRadius r R d s ^ N * unitBallMass N := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      have hset := ball_intersection_section (N := N) hr hR d s
      have heq : (fun y => S.indicator (fun _ => (1 : ℝ)) (coordinateInsert N s y)) =
          (Metric.ball (0 : Space N) (ballSectionRadius r R d s)).indicator (fun _ => 1) := by
        funext y
        have hm : coordinateInsert N s y ∈ S ↔
            y ∈ Metric.ball (0 : Space N) (ballSectionRadius r R d s) := by
          change y ∈ {y | coordinateInsert N s y ∈ S} ↔ _
          rw [hset]
        by_cases hy : coordinateInsert N s y ∈ S
        · simp only [indicator_of_mem hy, indicator_of_mem (hm.mp hy)]
        · have hyout : y ∉ Metric.ball (0 : Space N) (ballSectionRadius r R d s) :=
            fun hh => hy (hm.mpr hh)
          simp only [indicator_of_notMem hy, indicator_of_notMem hyout]
      dsimp only
      rw [heq]
      change (∫ y : Space N, (Metric.ball (0 : Space N)
        (ballSectionRadius r R d s)).indicator (1 : Space N → ℝ) y ∂lebesgue N) = _
      rw [integral_indicator_one measurableSet_ball,
        ball_real_mass_nonnegative hN (ballSectionRadius_nonnegative r R d s)]

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

def capPlane (r d : ℝ) : ℝ := (d ^ 2 + r ^ 2 - 1) / (2 * d)

def capPrimitive (N : ℕ) (a : ℝ) : ℝ :=
  ∫ y in a..1, (1 - y ^ 2) ^ ((N : ℝ) / 2)

theorem capPlane_bounds {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hlow : |r - 1| < d) (hupp : d < r + 1) :
    capPlane r d ∈ Ioo (-r) r ∧ capPlane r d - d ∈ Ioo (-1) 1 := by
  have htwod : 0 < 2 * d := mul_pos (by norm_num) hd
  have habs := abs_lt.mp hlow
  have hplus : 1 < d + r := by linarith
  have hrlt : r < d + 1 := by linarith
  have hpr : 0 < (1 - (d - r)) * (1 + (d - r)) :=
    mul_pos (by linarith) (by linarith)
  have hps : 0 < (d + r - 1) * (d + r + 1) :=
    mul_pos (by linarith) (by linarith)
  have hpd : 0 < (r - (d - 1)) * (r + (d - 1)) :=
    mul_pos (by linarith) (by linarith)
  have hpu : 0 < ((d + 1) - r) * ((d + 1) + r) :=
    mul_pos (by linarith) (by linarith)
  have hp0 : -r < capPlane r d := by
    unfold capPlane
    apply (lt_div_iff₀ htwod).mpr
    nlinarith
  have hp1 : capPlane r d < r := by
    unfold capPlane
    apply (div_lt_iff₀ htwod).mpr
    nlinarith
  have hp2 : d - 1 < capPlane r d := by
    unfold capPlane
    apply (lt_div_iff₀ htwod).mpr
    nlinarith
  have hp3 : capPlane r d < d + 1 := by
    unfold capPlane
    apply (div_lt_iff₀ htwod).mpr
    nlinarith
  exact ⟨⟨hp0, hp1⟩, ⟨by linarith, by linarith⟩⟩

theorem capPlane_difference {r d : ℝ} (hd : d ≠ 0) (s : ℝ) :
    (r ^ 2 - s ^ 2) - (1 - (s - d) ^ 2) = 2 * d * (capPlane r d - s) := by
  unfold capPlane
  field_simp
  ring

private theorem sqrt_pow_eq_rpow (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a ^ N = a ^ ((N : ℝ) / 2) := by
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
  congr 1
  ring

private theorem slice_support {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) :
    Function.support (fun s => ballSectionRadius r 1 d s ^ N * unitBallMass N) ⊆
      Ioc (d - 1) r := by
  intro s hs
  have hne : ballSectionRadius r 1 d s ≠ 0 := by
    intro hz
    apply hs
    simp only [hz, zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)),
      zero_mul]
  have hp : 0 < ballSectionRadius r 1 d s :=
    lt_of_le_of_ne (ballSectionRadius_nonnegative r 1 d s) hne.symm
  have hmin := lt_min_iff.mp hp
  have hrpos := Real.sqrt_pos.mp hmin.1
  have hdpos := Real.sqrt_pos.mp hmin.2
  have hsr : s < r := by
    by_contra hnot
    have hsnonneg := hr.le.trans (le_of_not_gt hnot)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hnot))
      (add_nonneg hsnonneg hr.le)]
  have hsd : d - 1 < s := by
    by_contra hnot
    have hsle : s - d ≤ -1 := by linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ -(s - d) - 1)
      (by linarith : 0 ≤ -(s - d) + 1)]
  exact ⟨hsd, hsr.le⟩

theorem ballCapVolume_eq_capPrimitive {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    ballCapVolume N r 1 d = unitBallMass N *
      (capPrimitive N (d - capPlane r d) +
        r ^ (N + 1) * capPrimitive N (capPlane r d / r)) := by
  let p := capPlane r d
  let e : ℝ := (N : ℝ) / 2
  let phi : ℝ → ℝ := fun s => ballSectionRadius r 1 d s ^ N * unitBallMass N
  let F : ℝ → ℝ := fun y => (1 - y ^ 2) ^ e
  obtain ⟨hp, hpd⟩ := capPlane_bounds hr hd hlow hupp
  have hleft : d - 1 ≤ p := by dsimp [p]; linarith [hpd.1]
  have hright : p ≤ r := hp.2.le
  have hphicont : Continuous phi := by unfold phi ballSectionRadius; fun_prop
  have hfirstpoint : ∀ s ∈ Icc (d - 1) p, phi s = (1 - (s - d) ^ 2) ^ e * unitBallMass N := by
    intro s hs
    have hdiff := capPlane_difference (r := r) hd.ne' s
    have hcompare : 1 - (s - d) ^ 2 ≤ r ^ 2 - s ^ 2 := by
      have hm : 0 ≤ 2 * d * (p - s) :=
        mul_nonneg (mul_nonneg (by norm_num) hd.le) (sub_nonneg.mpr hs.2)
      change _ = 2 * d * (p - s) at hdiff
      linarith
    have hbase : 0 ≤ 1 - (s - d) ^ 2 := by
      have hlo : -1 ≤ s - d := by linarith [hs.1]
      have hhi : s - d ≤ 1 := by linarith [hs.2, hpd.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ 1 + (s - d))]
    dsimp [phi, ballSectionRadius]
    simp only [one_pow]
    rw [min_eq_right (Real.sqrt_le_sqrt hcompare), sqrt_pow_eq_rpow N hbase]
  have hsecondpoint : ∀ s ∈ Icc p r, phi s = (r ^ 2 - s ^ 2) ^ e * unitBallMass N := by
    intro s hs
    have hdiff := capPlane_difference (r := r) hd.ne' s
    have hcompare : r ^ 2 - s ^ 2 ≤ 1 - (s - d) ^ 2 := by
      have hm : 2 * d * (p - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hd.le)
          (sub_nonpos.mpr hs.1)
      change _ = 2 * d * (p - s) at hdiff
      linarith
    have hbase : 0 ≤ r ^ 2 - s ^ 2 := by
      have hlo : -r ≤ s := hp.1.le.trans hs.1
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith : 0 ≤ r + s)]
    dsimp [phi, ballSectionRadius]
    simp only [one_pow]
    rw [min_eq_left (Real.sqrt_le_sqrt hcompare), sqrt_pow_eq_rpow N hbase]
  have hfirst : (∫ s in (d - 1)..p, phi s) = unitBallMass N * capPrimitive N (d - p) := by
    calc
      _ = ∫ s in (d - 1)..p, F (d - s) * unitBallMass N := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hleft] at hs
        rw [hfirstpoint s hs]
        dsimp [F, e]
        congr 2
        ring
      _ = (∫ s in (d - 1)..p, F (d - s)) * unitBallMass N :=
        intervalIntegral.integral_mul_const _ _
      _ = unitBallMass N * capPrimitive N (d - p) := by
        rw [intervalIntegral.integral_comp_sub_left]
        have he : d - (d - 1) = 1 := by ring
        rw [he]
        exact mul_comm _ _
  have hpow : (r ^ 2) ^ e = r ^ N := by
    dsimp [e]
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
    have he : (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by ring
    rw [he, Real.rpow_natCast]
  have hsecond : (∫ s in p..r, phi s) =
      unitBallMass N * (r ^ (N + 1) * capPrimitive N (p / r)) := by
    have hpoint : ∀ s ∈ Icc p r, (r ^ 2 - s ^ 2) ^ e = r ^ N * F (s / r) := by
      intro s hs
      have hfactor : r ^ 2 - s ^ 2 = r ^ 2 * (1 - (s / r) ^ 2) := by
        field_simp
      have hbase : 0 ≤ 1 - (s / r) ^ 2 := by
        have hlo : -1 ≤ s / r := (le_div_iff₀ hr).mpr (by nlinarith [hp.1.le, hs.1])
        have hhi : s / r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hs.2)
        nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ 1 + s / r)]
      rw [hfactor, Real.mul_rpow (sq_nonneg r) hbase, hpow]
    calc
      _ = ∫ s in p..r, (r ^ N * F (s / r)) * unitBallMass N := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hright] at hs
        rw [hsecondpoint s hs, hpoint s hs]
      _ = (r ^ N * (∫ s in p..r, F (s / r))) * unitBallMass N := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      _ = unitBallMass N * (r ^ (N + 1) * capPrimitive N (p / r)) := by
        rw [intervalIntegral.integral_comp_div _ hr.ne', smul_eq_mul,
          div_self hr.ne', pow_succ]
        dsimp only [capPrimitive, F, e]
        ring
  calc
    ballCapVolume N r 1 d = ∫ s : ℝ, phi s :=
      ballCapVolume_eq_slice_integral hN hr zero_lt_one d
    _ = ∫ s in (d - 1)..r, phi s :=
      (intervalIntegral.integral_eq_integral_of_support_subset (slice_support hN hr hd)).symm
    _ = (∫ s in (d - 1)..p, phi s) + ∫ s in p..r, phi s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hphicont.intervalIntegrable (d - 1) p)
        (hphicont.intervalIntegrable p r)).symm
    _ = unitBallMass N * (capPrimitive N (d - p) +
        r ^ (N + 1) * capPrimitive N (p / r)) := by rw [hfirst, hsecond]; ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace TfcTf000.P2Mass

open HalfspacePolarization

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballPairDomain (N : ℕ) (R r : ℝ) : Set (Space N × Space N) :=
  Metric.ball (0 : Space N) R ×ˢ Metric.ball (0 : Space N) r

def ballPairNearSet (N : ℕ) (R r : ℝ) : Set (Space N × Space N) :=
  ballPairDomain N R r ∩ {z | ‖z.1 - z.2‖ < 1}

def ballPairClosedTailSet (N : ℕ) (R r : ℝ) : Set (Space N × Space N) :=
  ballPairDomain N R r \ {z | ‖z.1 - z.2‖ < 1}

def ballPairInteraction (N : ℕ) (R r : ℝ) : ℝ :=
  ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) /
    ((lebesgue N).real (Metric.ball (0 : Space N) R) *
      (lebesgue N).real (Metric.ball (0 : Space N) r))

theorem ballPairDomain_finite (N : ℕ) (R r : ℝ) :
    (lebesgue N).prod (lebesgue N) (ballPairDomain N R r) ≠ ∞ := by
  rw [ballPairDomain, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne

theorem ballPairNearSet_measurable (N : ℕ) (R r : ℝ) :
    MeasurableSet (ballPairNearSet N R r) :=
  (measurableSet_ball.prod measurableSet_ball).inter
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet

theorem ballPairNear_indicator_integrable (N : ℕ) (R r : ℝ) :
    Integrable ((ballPairNearSet N R r).indicator (fun _ => (1 : ℝ)))
      ((lebesgue N).prod (lebesgue N)) := by
  apply (integrable_indicator_iff (ballPairNearSet_measurable N R r)).mpr
  exact integrableOn_const
    (measure_ne_top_of_subset inter_subset_left (ballPairDomain_finite N R r))

theorem ballPairInteraction_eq_one_sub_near {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    ballPairInteraction N R r = 1 -
      ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N R r) /
        ((lebesgue N).real (Metric.ball (0 : Space N) R) *
          (lebesgue N).real (Metric.ball (0 : Space N) r)) := by
  have hsum := measureReal_inter_add_sdiff
    (μ := (lebesgue N).prod (lebesgue N))
    (s := ballPairDomain N R r)
    (t := {z : Space N × Space N | ‖z.1 - z.2‖ < 1})
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
    (ballPairDomain_finite N R r)
  rw [ballPairDomain, measureReal_prod_prod] at hsum
  have hVR : 0 < (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 hR).ne'
      measure_ball_lt_top.ne
  have hVr : 0 < (lebesgue N).real (Metric.ball (0 : Space N) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 hr).ne'
      measure_ball_lt_top.ne
  change ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N R r) +
    ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
    (lebesgue N).real (Metric.ball (0 : Space N) R) *
      (lebesgue N).real (Metric.ball (0 : Space N) r) at hsum
  have htail : ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
      (lebesgue N).real (Metric.ball (0 : Space N) R) *
        (lebesgue N).real (Metric.ball (0 : Space N) r) -
      ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N R r) := by
    linarith only [hsum]
  rw [ballPairInteraction, htail, sub_div, div_self (mul_pos hVR hVr).ne']

theorem ballPair_closed_strict_threshold {N : ℕ} (R r : ℝ) :
    ((lebesgue N).prod (lebesgue N)).real (ballPairClosedTailSet N R r) =
      ((lebesgue N).prod (lebesgue N)).real
        (ballPairDomain N R r ∩ {z | 1 < ‖z.1 - z.2‖}) := by
  have hne : ∀ᵐ z ∂(lebesgue N).prod (lebesgue N), ‖z.1 - z.2‖ ≠ 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet.compl).mpr
    exact Eventually.of_forall fun x => by
      have hset : {y : Space N | ‖x - y‖ = 1} = Metric.sphere x 1 := by
        ext y
        simp only [mem_setOf_eq, Metric.mem_sphere, dist_eq_norm, norm_sub_rev x y]
      change ∀ᵐ y ∂lebesgue N, ‖x - y‖ ≠ 1
      rw [ae_iff]
      simpa only [not_not, hset] using
        Measure.addHaar_sphere_of_ne_zero (lebesgue N) x (one_ne_zero : (1 : ℝ) ≠ 0)
  have hsets : ballPairClosedTailSet N R r =ᵐ[(lebesgue N).prod (lebesgue N)]
      (ballPairDomain N R r ∩ {z | 1 < ‖z.1 - z.2‖} : Set (Space N × Space N)) := by
    filter_upwards [hne] with z hz
    change (z ∈ ballPairDomain N R r ∧ ¬(‖z.1 - z.2‖ < 1)) ↔
      (z ∈ ballPairDomain N R r ∧ 1 < ‖z.1 - z.2‖)
    rw [not_lt]
    exact and_congr_right (fun _ => ⟨fun h => lt_of_le_of_ne h hz.symm, fun h => h.le⟩)
  exact congrArg ENNReal.toReal (measure_congr hsets)

theorem centered_ball_intersection_same_norm {N : ℕ} (r a : ℝ)
    {x y : Space N} (hxy : ‖x‖ = ‖y‖) :
    (lebesgue N).real (Metric.ball (0 : Space N) r ∩ Metric.ball x a) =
      (lebesgue N).real (Metric.ball (0 : Space N) r ∩ Metric.ball y a) := by
  by_cases heq : x = y
  · rw [heq]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm
    (a := (0 : Space N)) heq (by simpa only [sub_zero] using hxy)
  simp only [inner_zero_right] at hswap
  have hz : reflection n 0 (0 : Space N) = 0 := by
    simp [reflection_apply hn]
  have hnorm (z : Space N) : ‖reflection n 0 z‖ = ‖z‖ := by
    simpa only [hz, sub_zero] using reflection_sub_norm n 0 z (0 : Space N)
  have hpre : reflection n 0 ⁻¹'
      (Metric.ball (0 : Space N) r ∩ Metric.ball y a) =
        Metric.ball (0 : Space N) r ∩ Metric.ball x a := by
    ext z
    have hd : ‖reflection n 0 z - y‖ = ‖z - x‖ := by
      rw [← hswap, reflection_sub_norm]
    simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_eq_norm,
      sub_zero, hnorm, hd]
  have hm := (reflection_measurePreserving n 0).measure_preimage
    (s := Metric.ball (0 : Space N) r ∩ Metric.ball y a)
    ((measurableSet_ball.inter measurableSet_ball).nullMeasurableSet)
  rw [hpre] at hm
  exact congrArg ENNReal.toReal hm

theorem centered_ball_intersection_eq_cap (N : ℕ) (r : ℝ) (x : Space (N + 1)) :
    (lebesgue (N + 1)).real (Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball x 1) =
      ballCapVolume N r 1 ‖x‖ := by
  have hn : ‖coordinateInsert N ‖x‖ (0 : Space N)‖ = ‖x‖ := by
    have h := coordinateInsert_norm_sq N ‖x‖ (0 : Space N)
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
    nlinarith [norm_nonneg (coordinateInsert N ‖x‖ (0 : Space N)), norm_nonneg x]
  exact centered_ball_intersection_same_norm r 1 hn.symm

theorem ballPairNear_row (N : ℕ) (R r : ℝ) (x : Space N) :
    (∫ y, (ballPairNearSet N R r).indicator (fun _ => (1 : ℝ)) (x, y) ∂lebesgue N) =
      (Metric.ball (0 : Space N) R).indicator
        (fun x => (lebesgue N).real (Metric.ball (0 : Space N) r ∩ Metric.ball x 1)) x := by
  classical
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · rw [indicator_of_mem hx]
    have heq : (fun y => (ballPairNearSet N R r).indicator (fun _ => (1 : ℝ)) (x, y)) =
        (Metric.ball (0 : Space N) r ∩ Metric.ball x 1).indicator (fun _ => (1 : ℝ)) := by
      funext y
      have hmem : (x, y) ∈ ballPairNearSet N R r ↔
          y ∈ Metric.ball (0 : Space N) r ∩ Metric.ball x 1 := by
        have hxnorm : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        simp only [ballPairNearSet, ballPairDomain, mem_inter_iff, mem_prod,
          mem_setOf_eq, Metric.mem_ball, dist_eq_norm, sub_zero,
          norm_sub_rev x y, hxnorm, true_and]
      by_cases hy : (x, y) ∈ ballPairNearSet N R r
      · simp only [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
      · have hyout : y ∉ Metric.ball (0 : Space N) r ∩ Metric.ball x 1 :=
          fun h => hy (hmem.mpr h)
        simp only [indicator_of_notMem hy, indicator_of_notMem hyout]
    rw [heq]
    exact integral_indicator_one (measurableSet_ball.inter measurableSet_ball)
  · rw [indicator_of_notMem hx]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro y
    have hmem : (x, y) ∉ ballPairNearSet N R r := by
      intro h
      have h3 : x ∈ Metric.ball (0 : Space N) R := by
        have h4 : x ∈ Metric.ball (0 : Space N) R ∧ y ∈ Metric.ball (0 : Space N) r := by
          simpa only [ballPairNearSet, ballPairDomain, mem_inter_iff, Set.mem_prod,
            mem_setOf_eq] using h.1
        exact h4.1
      exact hx h3
    simpa only [Pi.zero_apply] using
      (indicator_of_notMem (s := ballPairNearSet N R r) (f := fun _ => (1 : ℝ)) hmem)

theorem ballPairNear_eq_cap_integral (N : ℕ) (R r : ℝ) :
    ((lebesgue (N + 1)).prod (lebesgue (N + 1))).real
      (ballPairNearSet (N + 1) R r) =
        ∫ x in Metric.ball (0 : Space (N + 1)) R,
          ballCapVolume N r 1 ‖x‖ ∂lebesgue (N + 1) := by
  have hi := ballPairNear_indicator_integrable (N + 1) R r
  calc
    _ = ∫ z, (ballPairNearSet (N + 1) R r).indicator (fun _ => (1 : ℝ)) z
        ∂((lebesgue (N + 1)).prod (lebesgue (N + 1))) :=
      (integral_indicator_one (ballPairNearSet_measurable (N + 1) R r)).symm
    _ = ∫ x, ∫ y, (ballPairNearSet (N + 1) R r).indicator (fun _ => (1 : ℝ)) (x, y)
        ∂lebesgue (N + 1) ∂lebesgue (N + 1) := integral_prod _ hi
    _ = ∫ x in Metric.ball (0 : Space (N + 1)) R,
        (lebesgue (N + 1)).real (Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball x 1)
        ∂lebesgue (N + 1) := by
      simp_rw [ballPairNear_row]
      exact integral_indicator measurableSet_ball
    _ = _ := setIntegral_congr_fun measurableSet_ball
      (fun x _ => centered_ball_intersection_eq_cap N r x)

theorem ballPair_cap_radial_integrable (N : ℕ) (R r : ℝ) :
    IntegrableOn (fun x : Space (N + 1) => ballCapVolume N r 1 ‖x‖)
      (Metric.ball (0 : Space (N + 1)) R) (lebesgue (N + 1)) := by
  have hi := (ballPairNear_indicator_integrable (N + 1) R r).integral_prod_left
  have heq : (fun x : Space (N + 1) => ∫ y,
      (ballPairNearSet (N + 1) R r).indicator (fun _ => (1 : ℝ)) (x, y) ∂lebesgue (N + 1)) =
      (Metric.ball (0 : Space (N + 1)) R).indicator
        (fun x => ballCapVolume N r 1 ‖x‖) := by
    funext x
    rw [ballPairNear_row]
    by_cases hx : x ∈ Metric.ball (0 : Space (N + 1)) R
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact centered_ball_intersection_eq_cap N r x
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [heq] at hi
  exact (integrable_indicator_iff measurableSet_ball).mp hi

theorem ballPairNear_eq_radial_cap (N : ℕ) (R r : ℝ) :
    ((lebesgue (N + 1)).prod (lebesgue (N + 1))).real
      (ballPairNearSet (N + 1) R r) =
      ((N + 1 : ℕ) : ℝ) * unitBallMass (N + 1) *
        ∫ s in Ioo (0 : ℝ) R, s ^ N * ballCapVolume N r 1 s := by
  let f : ℝ → ℝ := (Iio R).indicator (fun s => ballCapVolume N r 1 s)
  have hrepr : (Metric.ball (0 : Space (N + 1)) R).indicator
      (fun x => ballCapVolume N r 1 ‖x‖) = fun x => f ‖x‖ := by
    funext x
    simp only [f, indicator, Metric.mem_ball, dist_zero_right, mem_Iio]
  have hscalar : (∫ s in Ioi (0 : ℝ), s ^ N * f s) =
      ∫ s in Ioo (0 : ℝ) R, s ^ N * ballCapVolume N r 1 s := by
    have heq : (fun s => s ^ N * f s) =
        (Iio R).indicator (fun s => s ^ N * ballCapVolume N r 1 s) := by
      funext s
      by_cases hs : s ∈ Iio R
      · simp only [f, indicator_of_mem hs]
      · simp only [f, indicator_of_notMem hs, mul_zero]
    rw [heq, setIntegral_indicator measurableSet_Iio]
    have hset : Ioi (0 : ℝ) ∩ Iio R = Ioo (0 : ℝ) R := by ext s; simp
    rw [hset]
  rw [ballPairNear_eq_cap_integral, ← integral_indicator measurableSet_ball,
    hrepr, integral_fun_norm_addHaar (lebesgue (N + 1)) f]
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, nsmul_eq_mul,
    smul_eq_mul, hscalar]
  change ((N + 1 : ℕ) : ℝ) * (unitBallMass (N + 1) *
    ∫ s in Ioo (0 : ℝ) R, s ^ N * ballCapVolume N r 1 s) = _
  ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capFormula (N : ℕ) (r d : ℝ) : ℝ :=
  unitBallMass N * (capPrimitive N (d - capPlane r d) +
    r ^ (N + 1) * capPrimitive N (capPlane r d / r))

def capCrossSection (N : ℕ) (r d : ℝ) : ℝ :=
  (r ^ 2 - capPlane r d ^ 2) ^ ((N : ℝ) / 2)

theorem capPrimitive_hasDerivAt (N : ℕ) (a : ℝ) :
    HasDerivAt (capPrimitive N) (-((1 - a ^ 2) ^ ((N : ℝ) / 2))) a := by
  have hc : Continuous (fun y : ℝ => (1 - y ^ 2) ^ ((N : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_const.sub (continuous_id.pow 2))
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem capPlane_hasDerivAt_distance {r d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (capPlane r) (1 - capPlane r d / d) d := by
  have hn := (((hasDerivAt_id d).pow 2).add_const (r ^ 2)).sub_const 1
  have hden := (hasDerivAt_id d).const_mul 2
  have h := hn.div hden (mul_ne_zero two_ne_zero hd)
  apply h.congr_deriv
  dsimp [capPlane]
  field_simp [hd] <;> ring

theorem capPlane_hasDerivAt_radius {r d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun t => capPlane t d) (r / d) r := by
  have hn := (((hasDerivAt_id r).pow 2).const_add (d ^ 2)).sub_const 1
  have h := hn.div_const (2 * d)
  apply h.congr_deriv
  simp only [id_eq]
  field_simp [hd] <;> ring

theorem capCrossSection_eq_first {N : ℕ} {r d : ℝ} (hd : d ≠ 0) :
    capCrossSection N r d = (1 - (d - capPlane r d) ^ 2) ^ ((N : ℝ) / 2) := by
  have h := capPlane_difference (r := r) hd (capPlane r d)
  unfold capCrossSection
  congr 1
  nlinarith

theorem capCrossSection_eq_scaled {N : ℕ} {r d : ℝ} (hr : 0 < r)
    (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    capCrossSection N r d =
      r ^ N * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) := by
  have hp := (capPlane_bounds hr hd hlow hupp).1
  have hfactor : r ^ 2 - capPlane r d ^ 2 =
      r ^ 2 * (1 - (capPlane r d / r) ^ 2) := by field_simp
  have hbase : 0 ≤ 1 - (capPlane r d / r) ^ 2 := by
    have hlo : -1 ≤ capPlane r d / r := (le_div_iff₀ hr).mpr (by linarith [hp.1])
    have hhi : capPlane r d / r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hp.2.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi)
      (by linarith : 0 ≤ 1 + capPlane r d / r)]
  unfold capCrossSection
  rw [hfactor, Real.mul_rpow (sq_nonneg r) hbase, ← Real.rpow_two,
    ← Real.rpow_mul hr.le]
  have he : (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by ring
  rw [he, Real.rpow_natCast]

private theorem physical_cap_eq_distance {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    (fun t => ballCapVolume N r 1 t) =ᶠ[𝓝 d] capFormula N r := by
  filter_upwards [eventually_gt_nhds hd, eventually_gt_nhds hlow,
    eventually_lt_nhds hupp] with t ht0 htl htu
  exact ballCapVolume_eq_capPrimitive hN hr ht0 htl htu

private theorem physical_cap_eq_radius {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    (fun t => ballCapVolume N t 1 d) =ᶠ[𝓝 r] (fun t => capFormula N t d) := by
  have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
  have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
  filter_upwards [eventually_gt_nhds hr,
    hlcont.tendsto.eventually (eventually_lt_nhds hlow),
    hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht0 htl htu
  exact ballCapVolume_eq_capPrimitive hN ht0 hd htl htu

set_option maxHeartbeats 2000000 in

theorem ballCapVolume_hasDerivAt_distance {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    HasDerivAt (fun t => ballCapVolume N r 1 t)
      (-unitBallMass N * capCrossSection N r d) d := by
  have hp := capPlane_hasDerivAt_distance (r := r) hd.ne'
  have hJ0 := (capPrimitive_hasDerivAt N (d - capPlane r d)).comp d
    ((hasDerivAt_id d).sub hp)
  have hJ1 := (capPrimitive_hasDerivAt N (capPlane r d / r)).comp d (hp.div_const r)
  have hmodel := ((hJ0.add (hJ1.const_mul (r ^ (N + 1)))).const_mul (unitBallMass N))
  have hphysical := hmodel.congr_of_eventuallyEq
    (physical_cap_eq_distance hN hr hd hlow hupp)
  have hscale := capCrossSection_eq_scaled (N := N) hr hd hlow hupp
  have hfirst := capCrossSection_eq_first (N := N) (r := r) hd.ne'
  have hscale' : r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) =
      r * capCrossSection N r d := by rw [pow_succ, hscale]; ring
  have hfactor : r ^ (N + 1) *
      (-((1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((1 - capPlane r d / d) / r)) =
      -(r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((1 - capPlane r d / d) / r) := by ring
  apply hphysical.congr_deriv
  rw [← hfirst, hfactor, hscale']
  field_simp [hr.ne', hd.ne'] <;> ring

theorem ballCapVolume_hasDerivAt_radius {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    HasDerivAt (fun t => ballCapVolume N t 1 d)
      (unitBallMass N * (capCrossSection N r d * capPlane r d / r +
        ((N + 1 : ℕ) : ℝ) * r ^ N * capPrimitive N (capPlane r d / r))) r := by
  have hp := capPlane_hasDerivAt_radius (r := r) hd.ne'
  have hJ0 := (capPrimitive_hasDerivAt N (d - capPlane r d)).comp r (hp.const_sub d)
  have hratio := hp.div (hasDerivAt_id r) hr.ne'
  have hJ1 := (capPrimitive_hasDerivAt N (capPlane r d / r)).comp
    (h := fun t : ℝ => capPlane t d / t) r hratio
  have hpow := (hasDerivAt_id r).pow (N + 1)
  have hmodel := (hJ0.add (hpow.mul hJ1)).const_mul (unitBallMass N)
  have hphysical := hmodel.congr_of_eventuallyEq
    (physical_cap_eq_radius hN hr hd hlow hupp)
  have hscale := capCrossSection_eq_scaled (N := N) hr hd hlow hupp
  have hfirst := capCrossSection_eq_first (N := N) (r := r) hd.ne'
  have hscale' : r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) =
      r * capCrossSection N r d := by rw [pow_succ, hscale]; ring
  have hfactor : r ^ (N + 1) *
      (-((1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((r / d * r - capPlane r d) / r ^ 2)) =
      -(r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((r / d * r - capPlane r d) / r ^ 2) := by ring
  apply hphysical.congr_deriv
  rw [← hfirst]
  simp only [Nat.add_sub_cancel, mul_one, id_eq, Pi.pow_apply, Function.comp_apply]
  rw [hfactor, hscale']
  field_simp [hr.ne', hd.ne'] <;> ring

end TfcTf000.P2Mass
end
