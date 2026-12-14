import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic
import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack07
import Conjectures.Tfc.Tf008.Pack18
import Conjectures.Tfc.Tf008.Pack27

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual equal-moment power convergence, including exponents below one

F042 / TF029, original Section 6. This is the elementary nonnegative
Scheffe/Fatou argument at EVERY r > 0. The finite-power domain, actual AE
pointwise limit and equal unit moments are explicit supporting inputs.
The original every-ground consumer pays those inputs separately on its
actual subsequence. No uniform-integrability, tightness, Banach structure
at r < 1, ground existence or target strong convergence is assumed.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- An actual finite power is integrable for every positive exponent. -/
theorem finite_power_integrable {N : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Profile N} (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r f) (lebesgue N) := by
  change Integrable (fun x : Space N => |f x| ^ r) (lebesgue N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

/-- Positivity makes the elementary difference bound valid even below one. -/
theorem nonnegative_power_difference_le {r a b : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ^ r ≤ a ^ r + b ^ r := by
  by_cases hab : b ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have hpow : (a - b) ^ r ≤ a ^ r :=
      Real.rpow_le_rpow (sub_nonneg.mpr hab) (by linarith) hr
    have hbn : 0 ≤ b ^ r := Real.rpow_nonneg hb r
    linarith
  · have hba : a ≤ b := le_of_not_ge hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    have hpow : (b - a) ^ r ≤ b ^ r :=
      Real.rpow_le_rpow (sub_nonneg.mpr hba) (by linarith) hr
    have han : 0 ≤ a ^ r := Real.rpow_nonneg ha r
    linarith

/-- Genuine AE convergence plus equal finite unit moments implies the actual
power error tends to zero. No r >= 1 or target convergence premise. -/
theorem unit_power_error_tendsto {N : ℕ} {r : ℝ} (hr : 0 < r)
    {f : ℕ → Profile N} {rho : Profile N}
    (hfn : ∀ n, NonnegativeAE (f n)) (hrhon : NonnegativeAE rho)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hMf : ∀ n, localLq r (f n) = 1) (hMrho : localLq r rho = 1)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (rho x))) :
    Tendsto (fun n => localLq r (f n - rho)) atTop (𝓝 (0 : ℝ)) := by
  let G : ℕ → Profile N := fun n x =>
    absPow r (f n) x + absPow r rho x - absPow r (f n - rho) x
  let F : ℕ → Space N → ℝ≥0∞ := fun n x => ENNReal.ofReal (G n x)
  have hFi (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    finite_power_integrable hr (hf n)
  have hRi : Integrable (absPow r rho) (lebesgue N) := finite_power_integrable hr hrho
  have hEi (n : ℕ) : Integrable (absPow r (f n - rho)) (lebesgue N) :=
    finite_power_integrable hr ((hf n).sub hrho)
  have hsum (n : ℕ) : Integrable
      (fun x => absPow r (f n) x + absPow r rho x) (lebesgue N) := by
    exact ((hFi n).add hRi).congr (Eventually.of_forall fun x => rfl)
  have hGi (n : ℕ) : Integrable (G n) (lebesgue N) := by
    exact ((hsum n).sub (hEi n)).congr (Eventually.of_forall fun x => rfl)
  have hGn (n : ℕ) : ∀ᵐ x ∂lebesgue N, 0 ≤ G n x := by
    filter_upwards [hfn n, hrhon] with x hnx hrx
    have hbound := nonnegative_power_difference_le hr.le hnx hrx
    simpa only [G, absPow, Pi.sub_apply, abs_of_nonneg hnx,
      abs_of_nonneg hrx, sub_nonneg] using hbound
  have hGint (n : ℕ) : (∫ x, G n x ∂lebesgue N) =
      2 - localLq r (f n - rho) := by
    change (∫ x, (absPow r (f n) x + absPow r rho x) -
      absPow r (f n - rho) x ∂lebesgue N) = _
    rw [integral_sub (hsum n) (hEi n), integral_add (hFi n) hRi]
    change localLq r (f n) + localLq r rho - localLq r (f n - rho) = _
    rw [hMf n, hMrho]
    norm_num
  have hv (n : ℕ) : 0 ≤ 2 - localLq r (f n - rho) := by
    rw [← hGint n]
    exact integral_nonneg_of_ae (hGn n)
  have hFmeas (n : ℕ) : AEMeasurable (F n) (lebesgue N) :=
    (hGi n).aemeasurable.ennreal_ofReal
  have hFint (n : ℕ) : (∫⁻ x, F n x ∂lebesgue N) =
      ENNReal.ofReal (2 - localLq r (f n - rho)) := by
    change (∫⁻ x, ENNReal.ofReal (G n x) ∂lebesgue N) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi n) (hGn n), hGint n]
  have hFpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => F n x) atTop
      (𝓝 (ENNReal.ofReal (2 * absPow r rho x))) := by
    filter_upwards [hpoint] with x hx
    have hpx : Tendsto (fun n => absPow r (f n) x) atTop
        (𝓝 (absPow r rho x)) := hx.abs.rpow_const (Or.inr hr.le)
    have hdx : Tendsto (fun n => f n x - rho x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hx.sub_const (rho x)
    have hdxAbs : Tendsto (fun n => |f n x - rho x|) atTop (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using hdx.abs
    have hex : Tendsto (fun n => absPow r (f n - rho) x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [absPow, Pi.sub_apply] using hdxAbs.rpow_const_nhds_zero hr
    have hconst : Tendsto (fun _ : ℕ => absPow r rho x) atTop (𝓝 (absPow r rho x)) :=
      tendsto_const_nhds
    have hgx : Tendsto (fun n => G n x) atTop (𝓝 (2 * absPow r rho x)) := by
      simpa only [G, sub_zero, two_mul] using (hpx.add hconst).sub hex
    exact ENNReal.tendsto_ofReal hgx
  have hleftInt : (∫ x, (2 : ℝ) * absPow r rho x ∂lebesgue N) = 2 := by
    rw [integral_const_mul]
    change 2 * localLq r rho = 2
    rw [hMrho]
    norm_num
  have hleft : (∫⁻ x, ENNReal.ofReal (2 * absPow r rho x) ∂lebesgue N) =
      ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hRi.const_mul 2)
      (Eventually.of_forall fun x => mul_nonneg (by norm_num)
        (Real.rpow_nonneg (abs_nonneg (rho x)) r)), hleftInt]
  have hpointInt : (∫⁻ x, ENNReal.ofReal (2 * absPow r rho x) ∂lebesgue N) =
      ∫⁻ x, liminf (fun n => F n x) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hFpoint] with x hx
    exact hx.liminf_eq.symm
  have hfatou : ENNReal.ofReal 2 ≤
      liminf (fun n => ENNReal.ofReal (2 - localLq r (f n - rho))) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun n => F n x) atTop ∂lebesgue N := hleft.symm.trans hpointInt
      _ ≤ liminf (fun n => ∫⁻ x, F n x ∂lebesgue N) atTop :=
        lintegral_liminf_le' (u := (atTop : Filter ℕ)) hFmeas
      _ = _ := liminf_congr (Eventually.of_forall hFint)
  have hnegative := AlphaZero.negative_near_eventual_upper
    (c := fun _ : ℕ => (1 : ℝ)) (v := fun n => 2 - localLq r (f n - rho))
    (c0 := 1) (A := 2) (fun _ => by norm_num) hv (by norm_num) (by norm_num)
    tendsto_const_nhds hfatou
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [hnegative epsilon hepsilon] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localLq_nonneg r (f n - rho))]
  simp only [one_mul] at hn
  linarith

/-- The literal library transport from finite positive-power errors to eLpNorm.
It uses neither r >= 1 nor any target strong-convergence input. -/
theorem eLpNorm_tendsto_zero_of_power_error {ι : Type*} {l : Filter ι}
    {N : ℕ} {r : ℝ} (hr : 0 < r) {w : ι → Profile N}
    (hw : ∀ᶠ i in l, MemLp (w i) (ENNReal.ofReal r) (lebesgue N))
    (hI : Tendsto (fun i => localLq r (w i)) l (𝓝 (0 : ℝ))) :
    Tendsto (fun i => eLpNorm (w i) (ENNReal.ofReal r) (lebesgue N)) l
      (𝓝 (0 : ℝ≥0∞)) := by
  have hroot := hI.rpow_const_nhds_zero (inv_pos.mpr hr)
  have hnorm : Tendsto (fun i => ENNReal.ofReal ((localLq r (w i)) ^ r⁻¹))
      l (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hroot
  apply hnorm.congr'
  filter_upwards [hw] with i hi
  have hidentity := MemLp.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top hi
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs, localLq, absPow] using hidentity.symm

end TfcTf000.CriticalProfile
end S01

section S02
/-!
# Actual two-moment radial envelopes and null exceptional radii

F042 / TF029, original (1.3) and Section 3. The pointwise positive-radius
bounds are obtained from the literal ball volume and the actual power
integrals. No pointwise bound at the origin is imposed. A countable set
of radii pulls back to a null set of Euclidean spheres for EVERY N >= 1.
These are the missing inputs to the already staged real-radius Helly
selection; extraction and strong convergence are separate consumers.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The actual Euclidean ball volume, with the original unit-ball constant. -/
theorem ball_real_eq {N : ℕ} {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) =
      R ^ N * AlphaZero.unitVolume N := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), AlphaZero.unitVolume]
    using congrArg ENNReal.toReal h

/-- Formula (1.3), written using the literal positive finite ball volume. -/
def radialEnvelope (N : ℕ) (r R : ℝ) : ℝ :=
  (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (1 / r)

theorem ball_real_pos {N : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  rw [ball_real_eq hR]
  exact mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)

/-- Monotonicity pays a lower bound on the ACTUAL power integral on B_R.
Null representatives and the exceptional origin are handled explicitly. -/
theorem radial_power_integral_bound {N : ℕ} {r R : ℝ} {rho : Profile N}
    {U : ℝ → ℝ} (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) ≤ localLq r rho := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hp : Integrable (absPow r rho) (lebesgue N) := by
    change Integrable (fun x : Space N => |rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : Space N => U R ^ r)
      (Metric.ball (0 : Space N) R) (lebesgue N) :=
    integrableOn_const measure_ball_lt_top.ne
  have hi := hc.integrable_indicator measurableSet_ball
  have hpoint : (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) ≤ᵐ[lebesgue N]
      absPow r rho := by
    filter_upwards [hne, hrepr] with x hxne hxrep
    by_cases hx : x ∈ Metric.ball (0 : Space N) R
    · rw [indicator_of_mem hx]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [absPow, hxrep, OriginalRearrangement.radialRepresentative, if_neg hxne,
        abs_of_nonneg (hnonneg _ hxpos)]
      exact Real.rpow_le_rpow (hnonneg _ hR) (hanti hxpos hR hxR.le) hr.le
    · rw [indicator_of_notMem hx]
      exact Real.rpow_nonneg (abs_nonneg _) _
  calc
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) =
        ∫ x, (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) x ∂lebesgue N := by
      rw [integral_indicator_const (U R ^ r) measurableSet_ball, smul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∫ x, absPow r rho x ∂lebesgue N := integral_mono_ae hi hp hpoint
    _ = localLq r rho := rfl

/-- Finite power integral at most one gives the literal original envelope. -/
theorem radial_le_envelope {N : ℕ} {r R : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N)) (hmoment : localLq r rho ≤ 1)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ≤ radialEnvelope N r R := by
  have hvol := ball_real_pos (N := N) hR
  have hpower : U R ^ r ≤ 1 / (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    (le_div_iff₀ hvol).2 ((radial_power_integral_bound hN hr hR hmem hanti hnonneg hrepr).trans hmoment)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hnonneg R hR) r) hpower
    (inv_nonneg.mpr hr.le)
  simpa only [one_div, Real.rpow_rpow_inv (hnonneg R hR) hr.ne',
    ball_real_eq hR, radialEnvelope] using hroot

/-- BOTH bounds in (1.3), retaining the whole 0 < m < 2 range. -/
theorem DensityClass.radial_envelopes {N : ℕ} {m : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hrho : DensityClass N m rho) (hN : 1 ≤ N) (hm : 0 < m)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N m R ∧ U R ≤ radialEnvelope N 2 R := by
  intro R hR
  constructor
  · exact radial_le_envelope hN hm hR hrho.memLp_m hrho.moment_m.le hanti hnonneg hrepr
  · apply radial_le_envelope hN (by norm_num) hR
      (show MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) by simpa using hrho.memLp_two)
      _ hanti hnonneg hrepr
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.moment_two.le

/-- Every original state supplies the same source envelope, without selecting
one favorable state or assuming finite-alpha existence. -/
theorem every_original_ground_radial_envelopes {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hp : 1 < p) (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ R : ℝ, 0 < R → 0 ≤ U R) ∧
      centeredNormalizedDensity N p alpha u =ᵐ[lebesgue N]
        OriginalRearrangement.radialRepresentative (N := N) U ∧
      ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N (2 / p) R ∧ U R ≤ radialEnvelope N 2 R := by
  obtain ⟨U, hanti, hnonneg, hrepr⟩ := every_original_centered_density_radial hu
  have hclass := every_original_centered_density_class hu
  refine ⟨U, hanti, hnonneg, hrepr, ?_⟩
  exact hclass.radial_envelopes hu.isAdmissible.1 (div_pos two_pos (lt_trans zero_lt_one hp))
    hanti hnonneg hrepr

/-- A countable exceptional set of radial discontinuities is genuinely null
in the original spatial Lebesgue measure, including N = 1. -/
theorem countable_radii_null {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    lebesgue N ((fun x : Space N => ‖x‖) ⁻¹' E) = 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hset : ((fun x : Space N => ‖x‖) ⁻¹' E) =
      ⋃ r ∈ E, Metric.sphere (0 : Space N) r := by
    ext x
    simp only [mem_preimage, mem_iUnion, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      exact ⟨‖x‖, hx, rfl⟩
    · rintro ⟨r, hr, hx⟩
      rw [hx]
      exact hr
  rw [hset]
  exact (measure_biUnion_null_iff hE).2 (fun r _ => Measure.addHaar_sphere (lebesgue N) 0 r)

theorem ae_norm_not_mem_countable {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    ∀ᵐ x ∂lebesgue N, ‖x‖ ∉ E :=
  measure_eq_zero_iff_ae_notMem.mp (countable_radii_null hN hE)

end TfcTf000.CriticalProfile
end S02

section S03
/-!
# The actual signed weighted Nemytskii map

F043 / TF008, weighted-map Section 3. The scalar reaction is the paid
positive-part extension. Weighted coordinates turn its derivative into a
continuous function on a compact rectangle. The resulting uniform modulus
and the scalar mean-value theorem prove the genuine Banach-space remainder,
not an assumed C1 Nemytskii theorem. All physical output and derivative
identities retain the original reaction and weights. No Riesz estimate,
compact derivative, inverse or ground-state capture is inferred here.
-/


open Set Filter
open scoped Topology Classical BoundedContinuousFunction

namespace TfcTf000.NearNewtonNemytskii

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonScalar TfcTf000.NewtonReaction
open TfcTf000.NewtonSourceAsymptotics

/-- Normalized scalar derivative in weighted coordinates. The endpoint
factor is continuous even at s=0, although physical weights have s>0. -/
def coefficient (params : Parameters) (s t : ℝ) : ℝ :=
  (max t 0) ^ (sourceDensityExponent params - 1) *
    derivativeFactor params (s * max t 0)

/-- The exact coordinate reaction for a positive inverse weight. -/
def normalizedScalar (params : Parameters) (s t : ℝ) : ℝ :=
  s ^ (-sourceDensityExponent params) * signedReaction params (s * t)

theorem coefficient_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (fun z : ℝ × ℝ => coefficient params z.1 z.2) := by
  have hm : Continuous (fun z : ℝ × ℝ => max z.2 0) := continuous_snd.max continuous_const
  exact (hm.rpow_const (fun _ => Or.inr (sub_pos.mpr (densityExponent_gt_one hp hp2)).le)).mul
    ((derivativeFactor_continuous hp hp2).comp (continuous_fst.mul hm))

theorem coefficient_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    coefficient params s t = s ^ (-sourceDensityExponent params) *
      signedReactionDerivative params (s * t) * s := by
  have hmax : max (s * t) 0 = s * max t 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg t (0 : ℝ) hs.le).symm
  have hpow : s ^ (-sourceDensityExponent params) *
      s ^ (sourceDensityExponent params - 1) * s = 1 := by
    calc
      _ = s ^ ((-sourceDensityExponent params) +
          (sourceDensityExponent params - 1) + 1) := by
        rw [Real.rpow_add hs, Real.rpow_add hs, Real.rpow_one]
      _ = 1 := by convert Real.rpow_zero s using 1 <;> congr 1 <;> ring
  symm
  rw [signedReactionDerivative_eq_factor hp hp2, hmax,
    Real.mul_rpow hs.le (le_max_right t 0)]
  unfold coefficient
  calc
    _ = (s ^ (-sourceDensityExponent params) * s ^ (sourceDensityExponent params - 1) * s) *
        ((max t 0) ^ (sourceDensityExponent params - 1) *
          derivativeFactor params (s * max t 0)) := by ring
    _ = _ := by rw [hpow, one_mul]

theorem normalizedScalar_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (normalizedScalar params s) (coefficient params s t) t := by
  rw [coefficient_eq hp hp2 hs]
  have h := ((signedReaction_hasDerivAt hp hp2 (s * t)).comp t
    ((hasDerivAt_id t).const_mul s)).const_mul (s ^ (-sourceDensityExponent params))
  have h' := h.congr_of_eventuallyEq (f₁ := normalizedScalar params s)
    (Eventually.of_forall (fun y => rfl))
  simpa only [mul_assoc, mul_one] using h'

theorem normalizedScalar_zero (params : Parameters) (s : ℝ) :
    normalizedScalar params s 0 = 0 := by
  simp only [normalizedScalar, mul_zero, signedReaction_of_nonpos params le_rfl]

private theorem coefficient_bound {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-M) M,
      |coefficient params s t| ≤ C := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (coefficient_continuous hp hp2).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs t ht => ?_⟩
  have hb : |coefficient params s t| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (s, t) ⟨hs, ht⟩
  exact hb.trans (le_max_left _ _)

/-- A genuine uniform modulus, including the zero inverse-weight endpoint.
This is what prevents a pointwise derivative from masking the weighted gap. -/
theorem coefficient_uniform {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (M : ℝ) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-M) M, ∀ w ∈ Icc (-M) M,
        |w - v| < delta → |coefficient params s w - coefficient params s v| < epsilon := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous
    (coefficient_continuous hp hp2).continuousOn
  obtain ⟨delta, hd, hdelta⟩ := Metric.uniformContinuousOn_iff.mp hu epsilon he
  refine ⟨delta, hd, fun s hs v hv w hw hvw => ?_⟩
  have hdist : dist (s, w) (s, v) < delta := by
    simpa only [dist_prod_same_left, Real.dist_eq] using hvw
  have hbound := hdelta (s, w) ⟨hs, hw⟩ (s, v) ⟨hs, hv⟩ hdist
  simpa only [Real.dist_eq] using hbound

private theorem normalizedScalar_bound {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {M C s t : ℝ} (hM : 0 ≤ M)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs0 : 0 < s) (ht : t ∈ Icc (-M) M)
    (hC : ∀ v ∈ Icc (-M) M, |coefficient params s v| ≤ C) :
    |normalizedScalar params s t| ≤ C * |t| := by
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (normalizedScalar_hasDerivAt hp hp2 hs0 v).hasDerivWithinAt)
    (fun v hv => by simpa only [Real.norm_eq_abs] using hC v hv) h0 ht
  simpa only [normalizedScalar_zero, sub_zero, Real.norm_eq_abs] using h

/-- Inverse physical weight. For sigma>=0 it stays in the compact interval
[0,1], and remains strictly positive at every finite spatial point. -/
def inverseWeight {N : ℕ} (sigma : ℝ) (x : Space N) : ℝ := (weight sigma x)⁻¹

theorem inverseWeight_pos {N : ℕ} (sigma : ℝ) (x : Space N) :
    0 < inverseWeight sigma x := inv_pos.mpr (weight_pos sigma x)

theorem inverseWeight_mem {N : ℕ} {sigma : ℝ} (hs : 0 ≤ sigma) (x : Space N) :
    inverseWeight sigma x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(inverseWeight_pos sigma x).le, ?_⟩
  have hw : 1 ≤ weight sigma x := Real.one_le_rpow (by simp) hs
  exact inv_le_one_of_one_le₀ hw

theorem inverseWeight_continuous {N : ℕ} (sigma : ℝ) :
    Continuous (inverseWeight (N := N) sigma) :=
  (weight_continuous sigma).inv₀ (fun x => (weight_pos sigma x).ne')

private theorem coordinate_mem {N : ℕ} {sigma M : ℝ} (V : WeightedRadial N sigma)
    (hV : ‖V‖ ≤ M) (x : Space N) : (V : Space N →ᵇ ℝ) x ∈ Icc (-M) M := by
  have hb : |(V : Space N →ᵇ ℝ) x| ≤ ‖V‖ := by
    change |(V : Space N →ᵇ ℝ) x| ≤ ‖(V : Space N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs] using (V : Space N →ᵇ ℝ).norm_coe_le_norm x
  exact abs_le.mp (hb.trans hV)

private def normalizedProfile {N : ℕ} (params : Parameters) (sigma : ℝ)
    (V : WeightedRadial N sigma) (x : Space N) : ℝ :=
  normalizedScalar params (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x)

private theorem normalizedProfile_continuous {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) (sigma : ℝ)
    (V : WeightedRadial params.N sigma) : Continuous (normalizedProfile params sigma V) := by
  exact ((inverseWeight_continuous sigma).rpow_const
    (fun x => Or.inl (inverseWeight_pos sigma x).ne')).mul
    ((signedReaction_contDiff_one hp hp2).continuous.comp
      ((inverseWeight_continuous sigma).mul (V : Space params.N →ᵇ ℝ).continuous))

private theorem normalizedProfile_bounded {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {sigma : ℝ} (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) : ∃ C : ℝ, ∀ x, ‖normalizedProfile params sigma V x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := coefficient_bound hp hp2 ‖V‖
  refine ⟨C * ‖V‖, fun x => ?_⟩
  have h := normalizedScalar_bound hp hp2 (norm_nonneg V) (inverseWeight_mem hs x)
    (inverseWeight_pos sigma x) (coordinate_mem V le_rfl x) (hC _ (inverseWeight_mem hs x))
  have hb : ‖normalizedProfile params sigma V x‖ ≤ C * |(V : Space params.N →ᵇ ℝ) x| := by
    simpa only [normalizedProfile, Real.norm_eq_abs] using h
  have hc : |(V : Space params.N →ᵇ ℝ) x| ≤ ‖V‖ := by
    change |(V : Space params.N →ᵇ ℝ) x| ≤ ‖(V : Space params.N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs] using (V : Space params.N →ᵇ ℝ).norm_coe_le_norm x
  exact hb.trans (mul_le_mul_of_nonneg_left hc hC0)

/-- The actual Nemytskii map X_sigma -> X_(k*sigma), with every output
boundedness/continuity/radiality obligation proved in its constructor. -/
def nemytskii (params : Parameters) (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N (sourceDensityExponent params * sigma) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (normalizedProfile params sigma V)
    (normalizedProfile_continuous hp hp2 sigma V)
    (normalizedProfile_bounded hp hp2 hs V).choose
    (normalizedProfile_bounded hp hp2 hs V).choose_spec, by
      intro x y hxy
      change normalizedScalar params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) =
        normalizedScalar params (inverseWeight sigma y) ((V : Space params.N →ᵇ ℝ) y)
      simp only [inverseWeight, weight, hxy, V.property x y hxy]⟩

private theorem inverseWeight_power {N : ℕ} (sigma k : ℝ) (x : Space N) :
    inverseWeight sigma x ^ (-k) = weight (k * sigma) x := by
  unfold inverseWeight weight
  rw [Real.inv_rpow (Real.rpow_nonneg (by positivity) sigma) (-k),
    Real.rpow_neg (Real.rpow_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖x‖) sigma),
    inv_inv, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The coordinate realization decodes to the literal signed source density. -/
theorem physical_nemytskii {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) (x : Space params.N) :
    physical (sourceDensityExponent params * sigma) (nemytskii params hp hp2 sigma hs V) x =
      signedReaction params (physical sigma V x) := by
  change normalizedScalar params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) /
    weight (sourceDensityExponent params * sigma) x = _
  rw [normalizedScalar, inverseWeight_power, mul_div_cancel_left₀ _
    (weight_pos (sourceDensityExponent params * sigma) x).ne']
  congr 1
  simp only [physical, inverseWeight, div_eq_mul_inv, mul_comm]

/-- Pointwise multiplication in the closed radial coordinate subspace. -/
private def radialMulLinear {N : ℕ} (b : WeightedRadial N 0) :
    WeightedRadial N 0 →ₗ[ℝ] WeightedRadial N 0 where
  toFun Z := ⟨(b : Space N →ᵇ ℝ) * (Z : Space N →ᵇ ℝ), by
    intro x y hxy
    change (b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x =
      (b : Space N →ᵇ ℝ) y * (Z : Space N →ᵇ ℝ) y
    rw [b.property x y hxy, Z.property x y hxy]⟩
  map_add' Z W := by apply Subtype.ext; ext x; simp [mul_add]
  map_smul' c Z := by apply Subtype.ext; ext x; simp [mul_assoc, mul_comm, mul_left_comm]

private theorem radialMulLinear_bound {N : ℕ} (b Z : WeightedRadial N 0) :
    ‖radialMulLinear b Z‖ ≤ ‖b‖ * ‖Z‖ := by
  exact norm_mul_le (b : Space N →ᵇ ℝ) (Z : Space N →ᵇ ℝ)

/-- The derivative multiplier is genuinely a bounded real linear operator. -/
def radialMul {N : ℕ} (b : WeightedRadial N 0) :
    WeightedRadial N 0 →L[ℝ] WeightedRadial N 0 :=
  (radialMulLinear b).mkContinuous ‖b‖ (radialMulLinear_bound b)

theorem radialMul_norm_le {N : ℕ} (b : WeightedRadial N 0) : ‖radialMul b‖ ≤ ‖b‖ :=
  (radialMulLinear b).mkContinuous_norm_le (norm_nonneg b) (radialMulLinear_bound b)

theorem radialMul_apply {N : ℕ} (b Z : WeightedRadial N 0) (x : Space N) :
    (radialMul b Z : Space N →ᵇ ℝ) x = (b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x := rfl

theorem radialMul_sub {N : ℕ} (b c : WeightedRadial N 0) :
    radialMul b - radialMul c = radialMul (b - c) := by
  apply ContinuousLinearMap.ext
  intro Z
  apply Subtype.ext
  ext x
  change (b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x -
    (c : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x =
    ((b : Space N →ᵇ ℝ) x - (c : Space N →ᵇ ℝ) x) * (Z : Space N →ᵇ ℝ) x
  ring

private def coefficientProfile {N : ℕ} (params : Parameters) (sigma : ℝ)
    (V : WeightedRadial N sigma) (x : Space N) : ℝ :=
  coefficient params (inverseWeight sigma x) ((V : Space N →ᵇ ℝ) x)

private theorem coefficientProfile_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (V : WeightedRadial params.N sigma) :
    Continuous (coefficientProfile params sigma V) :=
  (coefficient_continuous hp hp2).comp
    ((inverseWeight_continuous sigma).prodMk (V : Space params.N →ᵇ ℝ).continuous)

private theorem coefficientProfile_bounded {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {sigma : ℝ} (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) : ∃ C : ℝ, ∀ x, ‖coefficientProfile params sigma V x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := coefficient_bound hp hp2 ‖V‖
  refine ⟨C, fun x => ?_⟩
  have hb := hC _ (inverseWeight_mem hs x) _ (coordinate_mem V le_rfl x)
  simpa only [coefficientProfile, Real.norm_eq_abs] using hb

/-- The exact normalized derivative coefficient, with its finite norm proved. -/
def derivativeMultiplier (params : Parameters) (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) (V : WeightedRadial params.N sigma) : WeightedRadial params.N 0 :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (coefficientProfile params sigma V)
    (coefficientProfile_continuous hp hp2 sigma V)
    (coefficientProfile_bounded hp hp2 hs V).choose
    (coefficientProfile_bounded hp hp2 hs V).choose_spec, by
      intro x y hxy
      change coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) =
        coefficient params (inverseWeight sigma y) ((V : Space params.N →ᵇ ℝ) y)
      simp only [inverseWeight, weight, hxy, V.property x y hxy]⟩

/-- The literal source derivative Z -> F'(V)Z, stored in weighted coordinates. -/
def derivativeMap (params : Parameters) (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ]
      WeightedRadial params.N (sourceDensityExponent params * sigma) :=
  radialMul (derivativeMultiplier params hp hp2 sigma hs V)

theorem physical_derivativeMap {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma)
    (V Z : WeightedRadial params.N sigma) (x : Space params.N) :
    physical (sourceDensityExponent params * sigma) (derivativeMap params hp hp2 sigma hs V Z) x =
      signedReactionDerivative params (physical sigma V x) * physical sigma Z x := by
  change (coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) *
    (Z : Space params.N →ᵇ ℝ) x) / weight (sourceDensityExponent params * sigma) x = _
  rw [coefficient_eq hp hp2 (inverseWeight_pos sigma x), inverseWeight_power]
  dsimp only [physical, inverseWeight]
  rw [show (weight sigma x)⁻¹ * (V : Space params.N →ᵇ ℝ) x =
    (V : Space params.N →ᵇ ℝ) x / weight sigma x by rw [div_eq_mul_inv, mul_comm]]
  field_simp [(weight_pos (sourceDensityExponent params * sigma) x).ne',
    (weight_pos sigma x).ne'] <;> ring

private theorem between_bounds {v w t M : ℝ} (hv : v ∈ Icc (-M) M)
    (hw : w ∈ Icc (-M) M) (ht : t ∈ uIcc v w) :
    t ∈ Icc (-M) M ∧ |t - v| ≤ |w - v| := by
  refine ⟨uIcc_subset_Icc hv hw ht, ?_⟩
  rcases mem_uIcc.mp ht with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonneg (sub_nonneg.mpr (ht.1.trans ht.2))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr ht.2),
      abs_of_nonpos (sub_nonpos.mpr (ht.1.trans ht.2))]
    linarith

private theorem normalizedScalar_remainder {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s v w epsilon : ℝ} (hs : 0 < s)
    (hmod : ∀ t ∈ uIcc v w, |coefficient params s t - coefficient params s v| ≤ epsilon) :
    |normalizedScalar params s w - normalizedScalar params s v -
      coefficient params s v * (w - v)| ≤ epsilon * |w - v| := by
  let f : ℝ → ℝ := fun t => normalizedScalar params s t - normalizedScalar params s v -
    coefficient params s v * (t - v)
  have hd : ∀ t ∈ uIcc v w, HasDerivWithinAt f
      (coefficient params s t - coefficient params s v) (uIcc v w) t := by
    intro t ht
    have h := ((normalizedScalar_hasDerivAt hp hp2 hs t).sub_const
      (normalizedScalar params s v)).sub
      (((hasDerivAt_id t).sub_const v).const_mul (coefficient params s v))
    have h' := h.congr_of_eventuallyEq (f₁ := f)
      (Eventually.of_forall (fun y => rfl))
    simpa only [mul_one] using h'.hasDerivWithinAt
  have h := (convex_uIcc v w).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hmod t ht) left_mem_uIcc right_mem_uIcc
  simpa only [f, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] using h

/-- Uniform Banach-space first-order remainder on each norm-bounded set. -/
theorem nemytskii_uniform_remainder {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma) (M : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ V W : WeightedRadial params.N sigma,
      ‖V‖ ≤ M → ‖W‖ ≤ M → ‖W - V‖ < delta →
      ‖nemytskii params hp hp2 sigma hs W - nemytskii params hp hp2 sigma hs V -
        derivativeMap params hp hp2 sigma hs V (W - V)‖ ≤ epsilon * ‖W - V‖ := by
  obtain ⟨delta, hd, hdelta⟩ := coefficient_uniform hp hp2 M he
  refine ⟨delta, hd, fun V W hV hW hWV => ?_⟩
  change ‖((nemytskii params hp hp2 sigma hs W : Space params.N →ᵇ ℝ) -
    (nemytskii params hp hp2 sigma hs V : Space params.N →ᵇ ℝ) -
    (derivativeMap params hp hp2 sigma hs V (W - V) : Space params.N →ᵇ ℝ))‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (mul_nonneg he.le (norm_nonneg _))).mpr
  intro x
  have hcoord : |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤ ‖W - V‖ := by
    change |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤
      ‖(W : Space params.N →ᵇ ℝ) - (V : Space params.N →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] using
      (W - V : Space params.N →ᵇ ℝ).norm_coe_le_norm x
  have hrem := normalizedScalar_remainder hp hp2 (inverseWeight_pos sigma x) (v := (V : Space params.N →ᵇ ℝ) x)
    (w := (W : Space params.N →ᵇ ℝ) x) (epsilon := epsilon) (fun t ht => by
      have hbetween := between_bounds (coordinate_mem V hV x) (coordinate_mem W hW x) ht
      exact (hdelta _ (inverseWeight_mem hs x) _ (coordinate_mem V hV x) t hbetween.1
        (hbetween.2.trans_lt (hcoord.trans_lt hWV))).le)
  change |normalizedScalar params (inverseWeight sigma x) ((W : Space params.N →ᵇ ℝ) x) -
    normalizedScalar params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) -
    coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x) *
      ((W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x)| ≤ _
  exact hrem.trans (mul_le_mul_of_nonneg_left hcoord he.le)

/-- Actual Frechet differentiability, obtained from the uniform remainder. -/
theorem nemytskii_hasFDerivAt {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma)
    (V : WeightedRadial params.N sigma) :
    HasFDerivAt (nemytskii params hp hp2 sigma hs)
      (derivativeMap params hp hp2 sigma hs V) V := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro epsilon he
  obtain ⟨delta, hd, hdelta⟩ := nemytskii_uniform_remainder hp hp2 sigma hs (‖V‖ + 1) he
  filter_upwards [Metric.ball_mem_nhds V (lt_min hd zero_lt_one)] with W hW
  have hWV : ‖W - V‖ < min delta 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hW
  have hWM : ‖W‖ ≤ ‖V‖ + 1 := by
    have h : ‖W‖ ≤ ‖W - V‖ + ‖V‖ := by
      calc
        ‖W‖ = ‖(W - V) + V‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hWV.trans_le (min_le_right delta 1)]
  exact hdelta V W (by linarith) hWM (hWV.trans_le (min_le_left delta 1))

/-- Operator-norm continuity of the literal weighted derivative. -/
theorem derivativeMap_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma) :
    Continuous (derivativeMap params hp hp2 sigma hs) := by
  apply continuous_iff_continuousAt.mpr
  intro V
  apply Metric.tendsto_nhds.mpr
  intro epsilon he
  obtain ⟨delta, hd, hdelta⟩ := coefficient_uniform hp hp2 (‖V‖ + 1) (half_pos he)
  filter_upwards [Metric.ball_mem_nhds V (lt_min hd zero_lt_one)] with W hW
  have hWV : ‖W - V‖ < min delta 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hW
  have hWM : ‖W‖ ≤ ‖V‖ + 1 := by
    have h : ‖W‖ ≤ ‖W - V‖ + ‖V‖ := by
      calc
        ‖W‖ = ‖(W - V) + V‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hWV.trans_le (min_le_right delta 1)]
  have hcoeff : ‖derivativeMultiplier params hp hp2 sigma hs W -
      derivativeMultiplier params hp hp2 sigma hs V‖ ≤ epsilon / 2 := by
    change ‖((derivativeMultiplier params hp hp2 sigma hs W : Space params.N →ᵇ ℝ) -
      (derivativeMultiplier params hp hp2 sigma hs V : Space params.N →ᵇ ℝ))‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (half_pos he).le).mpr
    intro x
    have hcoord : |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤ ‖W - V‖ := by
      change |(W : Space params.N →ᵇ ℝ) x - (V : Space params.N →ᵇ ℝ) x| ≤
        ‖(W : Space params.N →ᵇ ℝ) - (V : Space params.N →ᵇ ℝ)‖
      simpa only [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply] using
        (W - V : Space params.N →ᵇ ℝ).norm_coe_le_norm x
    change |coefficient params (inverseWeight sigma x) ((W : Space params.N →ᵇ ℝ) x) -
      coefficient params (inverseWeight sigma x) ((V : Space params.N →ᵇ ℝ) x)| ≤ epsilon / 2
    exact (hdelta _ (inverseWeight_mem hs x) _ (coordinate_mem V (by linarith) x)
      _ (coordinate_mem W hWM x) (hcoord.trans_lt (hWV.trans_le (min_le_left delta 1)))).le
  rw [dist_eq_norm]
  change ‖radialMul (derivativeMultiplier params hp hp2 sigma hs W) -
    radialMul (derivativeMultiplier params hp hp2 sigma hs V)‖ < epsilon
  rw [radialMul_sub]
  exact (radialMul_norm_le _).trans_lt (hcoeff.trans_lt (by linarith))

/-- The exact signed Nemytskii map is C1 in the real weighted Banach space. -/
theorem nemytskii_contDiff_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (sigma : ℝ) (hs : 0 ≤ sigma) :
    ContDiff ℝ 1 (nemytskii params hp hp2 sigma hs) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨derivativeMap params hp hp2 sigma hs,
    derivativeMap_continuous hp hp2 sigma hs, nemytskii_hasFDerivAt hp hp2 sigma hs⟩

end TfcTf000.NearNewtonNemytskii
end S03

section S04
/-!
# The literal sharp original quotient constant and every-ground attainment

F043 / TF008, all-ground-state compactness Sections 2 and 3.
The supremum is over the full signed original L2/Lq class with two unit
moments. Its boundedness and positivity precede every ground-state choice.
The actual arbitrary-p normalization identifies it with the source quotient
supremum. Original full-own-P minimization supplies every-ground attainment.
No original ground, maximizing profile, existence, compactness or continuity
of the sharp constant is assumed in its construction.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.NearNewtonSharpConstant

open TfcTf000.AlphaZero TfcTf000.NearNewtonParameters TfcTf000.NearNewtonInteraction

def normalizedClass (N : ℕ) (q : ℝ) : Set (Profile N) :=
  {u | MemLp u 2 (lebesgue N) ∧
    MemLp u (ENNReal.ofReal q) (lebesgue N) ∧
    massL2 u = 1 ∧ localLq q u = 1}

def normalizedInteractionValues (N : ℕ) (p q alpha : ℝ) : Set ℝ :=
  (fun u : Profile N => interaction (nearParameters N p q alpha) u) '' normalizedClass N q

def sharpConstant (N : ℕ) (p q alpha : ℝ) : ℝ :=
  sSup (normalizedInteractionValues N p q alpha)

/-- The already constructed legal volume-one ball has both unit moments. -/
theorem normalizedClass_nonempty {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    (normalizedClass N q).Nonempty :=
  ⟨ballTrial N, ballTrial_memLp N 2, ballTrial_memLp N (ENNReal.ofReal q),
    ballTrial_massL2 hN, ballTrial_localLq hN hq⟩

/-- Fixed-parameter boundedness on the entire real normalized class is paid
by genuine near/far mixed Young estimates, before any supremum is used. -/
theorem normalized_interactions_bounded {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ normalizedClass N q,
      |interaction (nearParameters N p q alpha) u| ≤ B := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hp.exists_split_exponents
  rcases hn with ⟨hrn1, hrn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hrf1, hrf2, htf, hbf, hflo, hfhi, hfker⟩
  have hnear := rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N
    (zero_lt_one.trans htn) hnker
  have hfar := rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N
    (zero_lt_one.trans htf) hfker
  let Cn : ℝ := momentNorm tn (rieszNearKernel N alpha)
  let Cf : ℝ := momentNorm tf (rieszFarKernel N alpha)
  have hCn : 0 ≤ Cn := momentNorm_nonneg _ _
  have hCf : 0 ≤ Cf := momentNorm_nonneg _ _
  refine ⟨Cn + Cf, add_nonneg hCn hCf, ?_⟩
  intro u hU
  have hu : AdmissibleFunction (nearParameters N p q alpha) u := ⟨hU.1, hU.2.1⟩
  have hrhon : MemLp (absPow p u) (ENNReal.ofReal rn) (lebesgue N) :=
    hu.density_memLp hp (zero_lt_one.trans hrn1) hnlo hnhi
  have hrhof : MemLp (absPow p u) (ENNReal.ofReal rf) (lebesgue N) :=
    hu.density_memLp hp (zero_lt_one.trans hrf1) hflo hfhi
  have hmn : momentNorm rn (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hp hu (zero_lt_one.trans hrn1)
      hnlo hnhi hU.2.2.1 hU.2.2.2
  have hmf : momentNorm rf (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hp hu (zero_lt_one.trans hrf1)
      hflo hfhi hU.2.2.1 hU.2.2.2
  have hmn2 : momentNorm rn (absPow p u) * momentNorm rn (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmn hmn (momentNorm_nonneg _ _) zero_le_one
  have hmf2 : momentNorm rf (absPow p u) * momentNorm rf (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmf hmf (momentNorm_nonneg _ _) zero_le_one
  have hBoundN : |pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u)| ≤ Cn := by
    have hY := NearNewtonYoung.mixed_pairEnergy_abs_bound
      (zero_lt_one.trans hrn1) htn hbn hrhon hrhon hnear
    change |pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u)| ≤
      momentNorm rn (absPow p u) * momentNorm rn (absPow p u) *
        momentNorm tn (rieszNearKernel N alpha) at hY
    exact hY.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmn2 hCn)
  have hBoundF : |pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u)| ≤ Cf := by
    have hY := NearNewtonYoung.mixed_pairEnergy_abs_bound
      (zero_lt_one.trans hrf1) htf hbf hrhof hrhof hfar
    change |pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u)| ≤
      momentNorm rf (absPow p u) * momentNorm rf (absPow p u) *
        momentNorm tf (rieszFarKernel N alpha) at hY
    exact hY.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmf2 hCf)
  have hiN := YoungEnergy.trilinear_integrable_of_one_lt_t
    (zero_lt_one.trans hrn1) htn hbn hrhon hrhon hnear
  have hiF := YoungEnergy.trilinear_integrable_of_one_lt_t
    (zero_lt_one.trans hrf1) htf hbf hrhof hrhof hfar
  have hsplit : interaction (nearParameters N p q alpha) u =
      pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u) +
        pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u) := by
    rw [interaction_eq_pairEnergy hp hu]
    change pairEnergy (rieszKernel N alpha) (absPow p u) (absPow p u) =
      pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u) +
        pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u)
    change Integrable (pairIntegrand (rieszNearKernel N alpha) (absPow p u) (absPow p u))
      ((lebesgue N).prod (lebesgue N)) at hiN
    change Integrable (pairIntegrand (rieszFarKernel N alpha) (absPow p u) (absPow p u))
      ((lebesgue N).prod (lebesgue N)) at hiF
    unfold pairEnergy
    rw [← integral_add hiN hiF]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far N alpha) (z.1 - z.2)]
      ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hBoundN hBoundF)

/-- The legal original ball has strictly positive interaction, so the actual
bounded supremum is positive without an existence/maximizer premise. -/
theorem sharpConstant_pos {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    0 < sharpConstant N p q alpha := by
  obtain ⟨B, hB, hbound⟩ := normalized_interactions_bounded hp
  have hb : BddAbove (normalizedInteractionValues N p q alpha) := by
    refine ⟨B, ?_⟩
    rintro d ⟨u, hU, rfl⟩
    exact (le_abs_self _).trans (hbound u hU)
  have htrial : ballTrial N ∈ normalizedClass N q :=
    ⟨ballTrial_memLp N 2, ballTrial_memLp N (ENNReal.ofReal q),
      ballTrial_massL2 hp.1, ballTrial_localLq hp.1 hp.q_pos⟩
  have hpos : 0 < interaction (nearParameters N p q alpha) (ballTrial N) :=
    (ballTrial_admissible (nearParameters N p q alpha)).interaction_pos hp (ballTrial_nonzero hp.1)
  exact hpos.trans_le (le_csSup hb ⟨ballTrial N, htrial, rfl⟩)

/-- Existing arbitrary-p two-moment normalization identifies the literal
normalized supremum with the source's full nonzero quotient supremum. -/
theorem sharpConstant_eq_quotient_sup {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    sharpConstant N p q alpha = sSup {d : ℝ | ∃ u : Profile N,
      AdmissibleFunction (nearParameters N p q alpha) u ∧ NonzeroAE u ∧
        d = quotient (nearParameters N p q alpha) u} := by
  unfold sharpConstant
  apply congrArg (fun s : Set ℝ => sSup s)
  ext d
  constructor
  · rintro ⟨u, hU, rfl⟩
    have hu : AdmissibleFunction (nearParameters N p q alpha) u := ⟨hU.1, hU.2.1⟩
    have hnz : NonzeroAE u := by
      intro hz
      have hm : massL2 u = 0 := hu.massL2_eq_zero_iff.mpr hz
      exact one_ne_zero (hU.2.2.1.symm.trans hm)
    refine ⟨u, hu, hnz, ?_⟩
    change interaction (nearParameters N p q alpha) u =
      interaction (nearParameters N p q alpha) u /
        (massL2 u ^ massExponent (nearParameters N p q alpha) *
          localLq q u ^ localExponent (nearParameters N p q alpha))
    rw [hU.2.2.1, hU.2.2.2]
    simp only [Real.one_rpow, one_mul, div_one]
  · rintro ⟨u, hu, hnz, hd⟩
    have hnorm := normalizedProfile_admissible hp hu hnz
    have hclass : normalizedProfile (nearParameters N p q alpha) u ∈ normalizedClass N q :=
      ⟨hnorm.1, hnorm.2, normalizedProfile_massL2 hp hu hnz,
        normalizedProfile_localLq hp hu hnz⟩
    exact ⟨normalizedProfile (nearParameters N p q alpha) u, hclass,
      (normalizedProfile_interaction_eq_quotient hp hu hnz).trans hd.symm⟩

/-- The sharp inequality holds for every original real admissible competitor,
including the zero AE class, before a ground state is known to exist. -/
theorem admissible_interaction_le_sharpConstant {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) {u : Profile N}
    (hu : AdmissibleFunction (nearParameters N p q alpha) u) :
    interaction (nearParameters N p q alpha) u ≤
      sharpConstant N p q alpha * momentProduct (nearParameters N p q alpha) u := by
  by_cases hnz : NonzeroAE u
  · obtain ⟨B, hB, hbound⟩ := normalized_interactions_bounded hp
    have hb : BddAbove (normalizedInteractionValues N p q alpha) := by
      refine ⟨B, ?_⟩
      rintro d ⟨v, hV, rfl⟩
      exact (le_abs_self _).trans (hbound v hV)
    have hnorm := normalizedProfile_admissible hp hu hnz
    have hclass : normalizedProfile (nearParameters N p q alpha) u ∈ normalizedClass N q :=
      ⟨hnorm.1, hnorm.2, normalizedProfile_massL2 hp hu hnz,
        normalizedProfile_localLq hp hu hnz⟩
    have hQ : quotient (nearParameters N p q alpha) u ≤ sharpConstant N p q alpha := by
      rw [← normalizedProfile_interaction_eq_quotient hp hu hnz]
      exact le_csSup hb ⟨normalizedProfile (nearParameters N p q alpha) u, hclass, rfl⟩
    exact (div_le_iff₀ (momentProduct_pos hu hp.q_pos hnz)).mp hQ
  · have hz : u =ᵐ[lebesgue N] 0 := not_not.mp hnz
    rw [P2Mass.interaction_eq_zero_of_ae_zero hp.p_pos hz]
    apply mul_nonneg (sharpConstant_pos hp).le
    exact mul_nonneg (Real.rpow_nonneg (massL2_nonneg u) _)
      (Real.rpow_nonneg (localLq_nonneg q u) _)

/-- EVERY original full-real own-P ground attains the same literal supremum;
only the accepted unrestricted ground comparison is used. -/
theorem ground_quotient_eq_sharpConstant {N : ℕ} {p q alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (nearParameters N p q alpha) u) :
    quotient (nearParameters N p q alpha) u = sharpConstant N p q alpha := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  obtain ⟨B, hB, hbound⟩ := normalized_interactions_bounded hp
  have hb : BddAbove (normalizedInteractionValues N p q alpha) := by
    refine ⟨B, ?_⟩
    rintro d ⟨v, hV, rfl⟩
    exact (le_abs_self _).trans (hbound v hV)
  have hnorm := normalizedProfile_admissible hp had hnz
  have hclass : normalizedProfile (nearParameters N p q alpha) u ∈ normalizedClass N q :=
    ⟨hnorm.1, hnorm.2, normalizedProfile_massL2 hp had hnz,
      normalizedProfile_localLq hp had hnz⟩
  have hle : interaction (nearParameters N p q alpha)
      (normalizedProfile (nearParameters N p q alpha) u) ≤ sharpConstant N p q alpha :=
    le_csSup hb ⟨normalizedProfile (nearParameters N p q alpha) u, hclass, rfl⟩
  have hge : sharpConstant N p q alpha ≤ interaction (nearParameters N p q alpha)
      (normalizedProfile (nearParameters N p q alpha) u) := by
    apply csSup_le ((normalizedClass_nonempty hp.1 hp.q_pos).image _)
    rintro d ⟨v, hV, rfl⟩
    exact ground_normalized_interaction_ge hu (show AdmissibleFunction
      (nearParameters N p q alpha) v from ⟨hV.1, hV.2.1⟩) hV.2.2.1 hV.2.2.2
  exact (normalizedProfile_interaction_eq_quotient hp had hnz).symm.trans (le_antisymm hle hge)

/-- Uniform original interaction continuity transfers to the actual bounded
suprema, with the same parameter-only window and no selected maximizer. -/
theorem exists_sharpConstant_lipschitz_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
        |sharpConstant N p q alpha - sharpConstant N p q beta| ≤ L * |alpha - beta| := by
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    exists_normalized_interaction_lipschitz_window hN hpLower hpUpper hq
  have hp2 := newton_admissible hN hpLower hq
  have hclassNonempty := normalizedClass_nonempty hp2.1 hp2.q_pos
  refine ⟨epsilon, L, hepsilon, hL, hadm, ?_⟩
  have hSup : ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
      sharpConstant N p q alpha ≤ sharpConstant N p q beta + L * |alpha - beta| := by
    intro alpha beta halpha hbeta
    obtain ⟨B, hB, hBbound⟩ := normalized_interactions_bounded (hadm beta hbeta)
    have hb : BddAbove (normalizedInteractionValues N p q beta) := by
      refine ⟨B, ?_⟩
      rintro d ⟨u, hU, rfl⟩
      exact (le_abs_self _).trans (hBbound u hU)
    apply csSup_le (hclassNonempty.image _)
    rintro d ⟨u, hU, rfl⟩
    have hD := hbound alpha beta halpha hbeta u
      (show AdmissibleFunction (nearParameters N p q 2) u from ⟨hU.1, hU.2.1⟩)
      hU.2.2.1 hU.2.2.2
    have hUbeta : interaction (nearParameters N p q beta) u ≤ sharpConstant N p q beta :=
      le_csSup hb ⟨u, hU, rfl⟩
    have hdiff := (abs_le.mp hD).2
    linarith
  intro alpha beta halpha hbeta
  have hAB := hSup alpha beta halpha hbeta
  have hBA := hSup beta alpha hbeta halpha
  rw [abs_sub_comm beta alpha] at hBA
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sharpConstant_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ContinuousAt (fun alpha : ℝ => sharpConstant N p q alpha) 2 := by
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    exists_sharpConstant_lipschitz_window hN hpLower hpUpper hq
  apply Metric.continuousAt_iff.mpr
  intro eta heta
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨min epsilon (eta / (L + 1)), lt_min hepsilon (div_pos heta hL1), ?_⟩
  intro alpha halpha
  have halphaAbs : |alpha - 2| < min epsilon (eta / (L + 1)) := by
    simpa only [Real.dist_eq] using halpha
  have hnear : |alpha - 2| < epsilon := halphaAbs.trans_le (min_le_left _ _)
  have hsmall : |alpha - 2| < eta / (L + 1) := halphaAbs.trans_le (min_le_right _ _)
  have htwo : |(2 : ℝ) - 2| < epsilon := by simpa only [sub_self, abs_zero] using hepsilon
  have hC := hbound alpha 2 hnear htwo
  have hLeta : L * |alpha - 2| < eta := by
    calc
      _ ≤ (L + 1) * |alpha - 2| :=
        mul_le_mul_of_nonneg_right (by linarith : L ≤ L + 1) (abs_nonneg _)
      _ < eta := by simpa only [mul_comm] using (lt_div_iff₀ hL1).mp hsmall
  simpa only [Real.dist_eq] using hC.trans_lt hLeta

/-- Common positive finite bounds are selected before every nearby alpha.
The true constant at two is positive and its continuity is already proved. -/
theorem exists_sharpConstant_bounded_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon lower upper : ℝ, 0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        lower ≤ sharpConstant N p q alpha ∧ sharpConstant N p q alpha ≤ upper := by
  have hp2 := newton_admissible hN hpLower hq
  have hC2 : 0 < sharpConstant N p q 2 := sharpConstant_pos hp2
  have hcont := sharpConstant_continuousAt_two hN hpLower hpUpper hq
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousAt_iff.mp hcont
    (sharpConstant N p q 2 / 2) (half_pos hC2)
  obtain ⟨eta, heta, hadm⟩ := exists_admissible_window hN hpLower hq
  refine ⟨min delta eta, sharpConstant N p q 2 / 2,
    3 * sharpConstant N p q 2 / 2, lt_min hdelta heta, half_pos hC2,
    by positivity, ?_⟩
  intro alpha halpha
  have hd : |alpha - 2| < delta := halpha.trans_le (min_le_left _ _)
  have he : |alpha - 2| < eta := halpha.trans_le (min_le_right _ _)
  have hC := hclose (x := alpha) (by simpa only [Real.dist_eq] using hd)
  have hCabs : |sharpConstant N p q alpha - sharpConstant N p q 2| <
      sharpConstant N p q 2 / 2 := by simpa only [Real.dist_eq] using hC
  have hineq := abs_lt.mp hCabs
  exact ⟨hadm alpha he, by linarith [hineq.1], by linarith [hineq.2]⟩

end TfcTf000.NearNewtonSharpConstant
end S04
