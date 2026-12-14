import Conjectures.Tfc.Tf004.SolutionRegularityYoung
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack28
import Conjectures.Tfc.Tf008.Pack29
import Conjectures.Tfc.Tf008.Pack30
import Conjectures.Tfc.Tf008.Pack31
import Conjectures.Tfc.Tf008.Pack35
import Conjectures.Tfc.Tf008.Pack36
import Conjectures.Tfc.Tf008.Pack37

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Whole-space intermediate-power radial compactness in the original direct method

F042 / TF029, original Section 1, (1.3). The actual L2 radial envelope at
zero and Lm radial envelope at infinity give integrable domination at EVERY
m < r < 2, including all m < 1. Genuine spatial AE Helly convergence then
pays the whole-space power error. The same strict subsequence works for
every such exponent. Unit limiting moments, optimality, generic Schwarz
existence and original ground existence are NOT supplied or concluded.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Actual finite-power interpolation, without assuming a Banach exponent. -/
theorem memLp_between_finite_powers {N : ℕ} {a b r : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b) {f : Profile N}
    (hfa : MemLp f (ENNReal.ofReal a) (lebesgue N))
    (hfb : MemLp f (ENNReal.ofReal b) (lebesgue N)) :
    MemLp f (ENNReal.ofReal r) (lebesgue N) := by
  have hr : 0 < r := ha.trans_le har
  have hi := SolutionRegularity.absPow_integrable_between hfa.aestronglyMeasurable ha har hrb
    (finite_power_integrable ha hfa)
    (finite_power_integrable (hr.trans_le hrb) hfb)
  apply (integrable_norm_rpow_iff hfa.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp
  change Integrable (fun x : Space N => |f x| ^ r) (lebesgue N) at hi
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using hi

/-- Literal r-th power of the original radial moment envelope. -/
theorem radialEnvelope_rpow {N : ℕ} {a r R : ℝ} (hR : 0 < R) :
    radialEnvelope N a R ^ r =
      AlphaZero.unitVolume N ^ (-(r / a)) * R ^ (-(N : ℝ) * (r / a)) := by
  have hb : 0 < R ^ N * AlphaZero.unitVolume N :=
    mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)
  calc
    _ = (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (r / a) := by
      unfold radialEnvelope
      rw [← Real.rpow_mul (one_div_pos.mpr hb).le]
      congr 1
      ring
    _ = (R ^ N * AlphaZero.unitVolume N) ^ (-(r / a)) := by
      rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    _ = (R ^ N) ^ (-(r / a)) * AlphaZero.unitVolume N ^ (-(r / a)) :=
      Real.mul_rpow (pow_nonneg hR.le _) (AlphaZero.unitVolume_pos N).le
    _ = _ := by
      rw [← Real.rpow_natCast R N, ← Real.rpow_mul hR.le]
      have he : (N : ℝ) * (-(r / a)) = -(N : ℝ) * (r / a) := by ring
      rw [he]
      exact mul_comm _ _

/-- Near radial powers are integrable at their actual strict exponent. -/
theorem corePower_integrable {N : ℕ} (hN : 1 ≤ N) {e : ℝ}
    (he : -(N : ℝ) < e) :
    Integrable ((Metric.ball (0 : Space N) 2).indicator
      (fun x => ‖x‖ ^ e)) (lebesgue N) := by
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by
    simpa only [finrank_euclideanSpace_fin] using hN
  have hsing : -e < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa only [finrank_euclideanSpace_fin] using (neg_lt.mpr he)
  have hdecay : ∀ᵐ x ∂(lebesgue N).restrict (Metric.ball (0 : Space N) 2),
      ‖‖x‖ ^ e‖ ≤ 1 * ‖x‖ ^ (-(-e)) := by
    exact Eventually.of_forall fun x => by
      rw [neg_neg, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) e)]
  have hi : IntegrableOn (fun x : Space N => ‖x‖ ^ e)
      (Metric.ball (0 : Space N) 2) (lebesgue N) :=
    integrableOn_ball_of_norm_le_rpow hdim hsing hdecay
      (measurable_norm.pow_const e).aestronglyMeasurable
  exact hi.integrable_indicator measurableSet_ball

/-- The inner envelope is genuinely integrable for every r < 2. -/
theorem coreEnvelopePower_integrable {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr2 : r < 2) :
    Integrable ((Metric.ball (0 : Space N) 2).indicator
      (fun x => radialEnvelope N 2 ‖x‖ ^ r)) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have he : -(N : ℝ) < -(N : ℝ) * (r / 2) := by nlinarith
  have hi := (corePower_integrable hN he).const_mul
    (AlphaZero.unitVolume N ^ (-(r / 2)))
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  apply hi.congr
  filter_upwards [hne] with x hxne
  by_cases hx : x ∈ Metric.ball (0 : Space N) 2
  · simp only [indicator_of_mem hx]
    exact (radialEnvelope_rpow (norm_pos_iff.mpr hxne)).symm
  · simp only [indicator_of_notMem hx, mul_zero]

/-- The outer envelope is genuinely integrable for every m < r, with m>0. -/
theorem exteriorEnvelopePower_integrable {N : ℕ} (hN : 1 ≤ N)
    {m r : ℝ} (hm : 0 < m) (hmr : m < r) :
    Integrable ((exteriorSet N 1).indicator
      (fun x => radialEnvelope N m ‖x‖ ^ r)) (lebesgue N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hfrac : (1 : ℝ) < r / m := (lt_div_iff₀ hm).2 (by simpa only [one_mul] using hmr)
  have he : -(N : ℝ) * (r / m) < -(N : ℝ) := by nlinarith
  have hi := (exteriorPower_integrable hN (by norm_num : (0 : ℝ) < 1) he).const_mul
    (AlphaZero.unitVolume N ^ (-(r / m)))
  apply hi.congr
  filter_upwards with x
  by_cases hx : x ∈ exteriorSet N 1
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    simpa only [exteriorPower, indicator_of_mem hx] using (radialEnvelope_rpow hxpos).symm
  · simp only [exteriorPower, indicator_of_notMem hx, mul_zero]

/-- Actual spatial AE convergence and paid original moment envelopes give
whole-space strong power convergence, without recovering either endpoint. -/
theorem radial_intermediate_power_tendsto {N : ℕ} {m r : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hmr : m < r) (hr2 : r < 2)
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N m (f n)) (hradial : ∀ n, CenteredRadial (f n))
    (hrho_nonnegative : NonnegativeAE rho)
    (hrho_m : MemLp rho (ENNReal.ofReal m) (lebesgue N)) (hAm : localLq m rho ≤ 1)
    (hrho_two : MemLp rho 2 (lebesgue N)) (hAtwo : massL2 rho ≤ 1)
    (hrho_radial : CenteredRadial rho)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (rho x))) :
    Tendsto (fun n => localLq r (f n - rho)) atTop (𝓝 (0 : ℝ)) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hr : 0 < r := hm.trans hmr
  let A : Profile N := (Metric.ball (0 : Space N) 2).indicator
    (fun x => radialEnvelope N 2 ‖x‖ ^ r)
  let B : Profile N := (exteriorSet N 1).indicator
    (fun x => radialEnvelope N m ‖x‖ ^ r)
  let bound : Profile N := fun x => 2 * (A x + B x)
  let F : ℕ → Profile N := fun n => absPow r (f n - rho)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |f n x - rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hclass n).memLp_two.sub hrho_two).aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hI : Integrable bound (lebesgue N) := by
    exact (((coreEnvelopePower_integrable hN hr2).add
      (exteriorEnvelopePower_integrable hN hm hmr)).const_mul 2).congr
        (Eventually.of_forall fun x => rfl)
  have henn (a : ℝ) (x : Space N) : 0 ≤ radialEnvelope N a ‖x‖ :=
    Real.rpow_nonneg (div_nonneg zero_le_one
      (mul_nonneg (pow_nonneg (norm_nonneg x) _) (AlphaZero.unitVolume_pos N).le)) _
  have hAnn (x : Space N) : 0 ≤ A x := by
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · simp only [A, indicator_of_mem hx]
      exact Real.rpow_nonneg (henn 2 x) r
    · simp only [A, indicator_of_notMem hx, le_refl]
  have hBnn (x : Space N) : 0 ≤ B x := by
    by_cases hx : x ∈ exteriorSet N 1
    · simp only [B, indicator_of_mem hx]
      exact Real.rpow_nonneg (henn m x) r
    · simp only [B, indicator_of_notMem hx, le_refl]
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have henvm (n : ℕ) := centered_radial_ae_envelope hN hm (hclass n).memLp_m
    (hclass n).moment_m.le (hradial n)
  have henv2 (n : ℕ) : ∀ᵐ x ∂lebesgue N, x ≠ 0 →
      ‖f n x‖ ≤ radialEnvelope N 2 ‖x‖ := by
    have hmem : MemLp (f n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
      simpa only [ENNReal.ofReal_ofNat] using (hclass n).memLp_two
    have hmoment : localLq 2 (f n) ≤ 1 := by
      simpa only [localLq, absPow, Real.rpow_two, massL2] using (hclass n).moment_two.le
    exact centered_radial_ae_envelope hN (by norm_num) hmem hmoment (hradial n)
  have hrho_envm := centered_radial_ae_envelope hN hm hrho_m hAm hrho_radial
  have hrho_env2 : ∀ᵐ x ∂lebesgue N, x ≠ 0 → ‖rho x‖ ≤ radialEnvelope N 2 ‖x‖ := by
    have hmem : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
      simpa only [ENNReal.ofReal_ofNat] using hrho_two
    have hmoment : localLq 2 rho ≤ 1 := by
      simpa only [localLq, absPow, Real.rpow_two, massL2] using hAtwo
    exact centered_radial_ae_envelope hN (by norm_num) hmem hmoment hrho_radial
  have hbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖F n x‖ ≤ bound x := by
    filter_upwards [hne, (hclass n).nonnegative, hrho_nonnegative,
      henvm n, henv2 n, hrho_envm, hrho_env2] with x hxne hfnn hrhonn hfm hf2 hgm hg2
    have hFnorm : ‖F n x‖ = |f n x - rho x| ^ r := by
      change ‖(|f n x - rho x| ^ r : ℝ)‖ = |f n x - rho x| ^ r
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hFnorm]
    have hdiff := nonnegative_power_difference_le hr.le hfnn hrhonn
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · have hfp : f n x ^ r ≤ radialEnvelope N 2 ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hfnn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hfnn] using hf2 hxne
      have hgp : rho x ^ r ≤ radialEnvelope N 2 ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hrhonn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hrhonn] using hg2 hxne
      have hAval : A x = radialEnvelope N 2 ‖x‖ ^ r := indicator_of_mem hx _
      change |f n x - rho x| ^ r ≤ 2 * (A x + B x)
      rw [hAval]
      linarith [hBnn x]
    · have hnorm : 2 ≤ ‖x‖ := by
        exact le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
      have hxe : x ∈ exteriorSet N 1 := by change 1 < ‖x‖; linarith
      have hfp : f n x ^ r ≤ radialEnvelope N m ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hfnn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hfnn] using hfm hxne
      have hgp : rho x ^ r ≤ radialEnvelope N m ‖x‖ ^ r := by
        apply Real.rpow_le_rpow hrhonn _ hr.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hrhonn] using hgm hxne
      have hBval : B x = radialEnvelope N m ‖x‖ ^ r := indicator_of_mem hxe _
      change |f n x - rho x| ^ r ≤ 2 * (A x + B x)
      rw [hBval]
      linarith [hAnn x]
  have hpowcont : Continuous (fun v : ℝ => |v| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpoint] with x hx
    have hz : Tendsto (fun n => f n x - rho x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hx.sub_const (rho x)
    simpa only [F, absPow, Pi.sub_apply, Function.comp_def, abs_zero, Real.zero_rpow hr.ne'] using
      (hpowcont.tendsto (0 : ℝ)).comp hz
  have hi := tendsto_integral_of_dominated_convergence bound hF hI hbound hlim
  simpa only [localLq, F, integral_zero] using hi

/-- One actual Helly subsequence converges strongly at EVERY m<r<2.
No unit limiting moments, maximizing-limit premise or existence oracle. -/
theorem centered_density_sequence_intermediate_subsequence {N : ℕ} {m : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hm2 : m < 2)
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N m (f n))
    (hradial : ∀ n, CenteredRadial (f n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal m) (lebesgue N) ∧ localLq m rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ r : ℝ, m < r → r < 2 →
        MemLp rho (ENNReal.ofReal r) (lebesgue N) ∧
        Tendsto (fun n => localLq r (f (sigma n) - rho)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (f (sigma n) - rho) (ENNReal.ofReal r) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo⟩ :=
    centered_density_sequence_ae_subsequence hN hm hclass hradial
  refine ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo, ?_⟩
  intro r hmr hr2
  have hr : 0 < r := hm.trans hmr
  have hrho2 : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho_two
  have hmem := memLp_between_finite_powers hm hmr.le hr2.le hrho_m hrho2
  have hmemf (n : ℕ) : MemLp (f (sigma n)) (ENNReal.ofReal r) (lebesgue N) := by
    have hf2 : MemLp (f (sigma n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
      simpa only [ENNReal.ofReal_ofNat] using (hclass (sigma n)).memLp_two
    exact memLp_between_finite_powers hm hmr.le hr2.le (hclass (sigma n)).memLp_m hf2
  have hlimit := radial_intermediate_power_tendsto hN hm hmr hr2
    (fun n => hclass (sigma n)) (fun n => hradial (sigma n))
    hrho_nonnegative hrho_m hAm hrho_two hAtwo hrho_radial hpoint
  refine ⟨hmem, hlimit, ?_⟩
  exact eLpNorm_tendsto_zero_of_power_error hr
    (Eventually.of_forall fun n => (hmemf n).sub hmem) hlimit

end TfcTf000.CriticalProfile
end S01

section S02
/-!
# Original TF-002 uniqueness in both compact Newton regimes

The actual singular-center IVP and last-critical-point comparison return
the original ground functions a.e. This consumer keeps the full original
own-P real competitor domain and exact weak radial hypotheses. It claims
neither existence nor symmetry of arbitrary original grounds.
-/


open MeasureTheory

namespace TfcTf000.NewtonCompactUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCenterUniqueness TfcTf000.NewtonComparisonLastCritical

/-- Original centered nonnegative nonincreasing radial ground states are
unique a.e. for N>=3, alpha=2 and all original p>=2 strict admissible regimes,
including every original p=2 q>2 endpoint sector. -/
theorem ground_eq_ae_compact {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_compact_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_compact_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1 hgt hnes

end TfcTf000.NewtonCompactUniqueness
end S02

section S03
/-!
# Original inverse-Jacobi sign comparison

F041 / D5. The final statements retain the actual original ground, weighted
C2 Jacobi class and normalized regular center. Last zeros are selected on
compact intervals; no finiteness of the zero set is assumed. The compact
integrating-factor and last-zero helper bodies reuse the already checked
original Newton comparison. All endpoint inputs are actual derived limits.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelSign

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonTail
open TfcTf000.NewtonSubcriticalPohozaev TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelInverse TfcTf000.NewtonKernelPohozaev TfcTf000.NewtonKernelRepresentation
open TfcTf000.NewtonKernelZeroTail TfcTf000.NewtonKernelCenterEndpoint TfcTf000.NewtonKernelCenterSigns
open TfcTf000.NewtonKernelTailEndpoint

/- Literal reuse of the private compact integrating-factor proof from
NewtonComparisonPropagation; the new actual consumer has opposite forcing. -/
private theorem positive_of_linear_forcing {f A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (A x * f x + B x) x)
    (hB : ∀ x ∈ Ioo a b, 0 < B x) (ha : 0 ≤ f a) : 0 < f b := by
  let P : ℝ → ℝ := fun x => ∫ s in a..x, A s
  let weight : ℝ → ℝ := fun x => Real.exp (-P x)
  have hi : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab.le
  have hP : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hweight : ContinuousOn weight (Icc a b) := by
    simpa only [weight, Function.comp_def, Pi.neg_apply] using Real.continuous_exp.comp_continuousOn hP.neg
  have hweighted : ∀ x ∈ Ioo a b,
      HasDerivAt (fun s : ℝ => weight s * f s) (weight x * B x) x := by
    intro x hx
    have hix : IntervalIntegrable A volume a x :=
      (hA.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hdx : HasDerivAt P (A x) x := intervalIntegral.integral_hasDerivAt_right hix
      ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hA.integrableOn_Icc.aestronglyMeasurable⟩
      ((hA x ⟨hx.1.le, hx.2.le⟩).continuousAt (Icc_mem_nhds hx.1 hx.2))
    apply (hdx.neg.exp.mul (hd x hx)).congr_deriv
    dsimp only [weight, Pi.neg_apply]
    ring
  have hm : StrictMonoOn (fun x : ℝ => weight x * f x) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hweight.mul hf)
    intro x hx
    have hxi : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
    change 0 < deriv (fun s : ℝ => weight s * f s) x
    rw [(hweighted x hxi).deriv]
    exact mul_pos (Real.exp_pos _) (hB x hxi)
  have hg : 0 < weight b * f b :=
    (mul_nonneg (Real.exp_pos (-P a)).le ha).trans_lt
      (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-P b))).mp hg

/- Literal reuse of the private last-zero proof from
NewtonComparisonLastCritical; it uses closedness and compactness, not a
finite-zero assumption. -/
private theorem last_zero_before_negative_endpoint {g : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hcont : ContinuousOn g (Ioo a b))
    (hneg : ∀ᶠ t in 𝓝[<] b, g t < 0) (hzero : g c = 0) :
    ∃ z ∈ Ioo a b, g z = 0 ∧ ∀ t ∈ Ioo z b, g t < 0 := by
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hc.2).mp hneg
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have hcs : c < s := hl.1.trans_lt hls
  have hgs : g s < 0 := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn g (Icc c s) := hcont.mono
    (fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  let Z : Set ℝ := Icc c s ∩ g ⁻¹' {0}
  have hZclosed : IsClosed Z := hseg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hcZ : c ∈ Z := ⟨⟨le_rfl, hcs.le⟩, mem_singleton_iff.mpr hzero⟩
  obtain ⟨z, hz, hmax⟩ := hZcompact.exists_isMaxOn ⟨c, hcZ⟩ continuous_id.continuousOn
  have hzc : c ≤ z := hz.1.1
  have hzs : z ≤ s := hz.1.2
  have hgzero : g z = 0 := mem_singleton_iff.mp hz.2
  refine ⟨z, ⟨hc.1.trans_le hzc, hzs.trans_lt hsb⟩, hgzero, ?_⟩
  intro t ht
  by_cases hts : t ≤ s
  · by_contra hnt
    have hgt : 0 ≤ g t := le_of_not_gt hnt
    have htseg : ContinuousOn g (Icc t s) := hcont.mono
      (fun _ hu => ⟨(hc.1.trans_le hzc).trans_le (ht.1.le.trans hu.1), hu.2.trans_lt hsb⟩)
    obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc' hts htseg ⟨hgs.le, hgt⟩
    have hkZ : k ∈ Z := ⟨⟨hzc.trans (ht.1.le.trans hk.1), hk.2⟩, mem_singleton_iff.mpr hgk⟩
    have hkz : k ≤ z := hmax hkZ
    exact (ht.1.trans_le hk.1).not_ge hkz
  · exact hln ⟨hls.trans (lt_of_not_ge hts), ht.2⟩

private theorem derivative_nonpos_of_negative_on_right {g : ℝ → ℝ} {c b k : ℝ}
    (hcb : c < b) (hd : HasDerivAt g k c) (hzero : g c = 0)
    (hneg : ∀ t ∈ Ioo c b, g t < 0) : k ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htc htb
  have hct : c < t := mem_Ioi.mp htc
  rw [slope_def_field, hzero, sub_zero]
  exact (div_neg_of_neg_of_pos (hneg t ⟨hct, htb⟩) (sub_pos.mpr hct)).le

private theorem pohozaev_pos_before_positive_center {S T E C : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Ioo 0 b) (hE : ContinuousOn E (Ioo 0 b)) (hT : ContinuousOn T (Ioo 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hC : ∀ x ∈ Ioo 0 b, 0 < C x)
    (hS : ∀ x ∈ Ioo a b, 0 < S x) (hcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) :
    0 < T a := by
  by_contra hnot
  have hnonpos : T a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hcenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hpos : 0 < T s := hln ⟨hls, hsb⟩
  have hEseg : ContinuousOn E (Icc a s) := hE.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hTseg : ContinuousOn (fun t : ℝ => -T t) (Icc a s) := hT.neg.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  have hneg : 0 < -T s := positive_of_linear_forcing (f := fun t : ℝ => -T t)
    (A := E) (B := fun t : ℝ => C t * S t) has hEseg hTseg
    (by
      intro x hx
      have hxi : x ∈ Ioo 0 b := ⟨ha.1.trans hx.1, hx.2.trans hsb⟩
      apply (hd x hxi).neg.congr_deriv
      ring)
    (by
      intro x hx
      exact mul_pos (hC x ⟨ha.1.trans hx.1, hx.2.trans hsb⟩)
        (hS x ⟨hx.1, hx.2.trans hsb⟩))
    (neg_nonneg.mpr hnonpos)
  linarith

private theorem slope_pos_of_source_comparison {h S T E B C : ℝ → ℝ} {b : ℝ}
    (hSc : ContinuousOn S (Ioo 0 b)) (hEc : ContinuousOn E (Ioo 0 b))
    (hTc : ContinuousOn T (Ioo 0 b))
    (hTd : ∀ x ∈ Ioo 0 b, HasDerivAt T (E x * T x - C x * S x) x)
    (hCp : ∀ x ∈ Ioo 0 b, 0 < C x) (hBp : ∀ x ∈ Ioo 0 b, 0 < B x)
    (hSd : ∀ x ∈ Ioo 0 b, S x = 0 → HasDerivAt S (-(B x * h x)) x)
    (hTcritical : ∀ x ∈ Ioo 0 b, S x = 0 → ∃ d : ℝ, 0 < d ∧ T x = h x * d)
    (hScenter : ∀ᶠ t in 𝓝[<] b, 0 < S t)
    (hTcenter : ∀ᶠ t in 𝓝[<] b, 0 < T t) : ∀ x ∈ Ioo 0 b, 0 < S x := by
  intro a ha
  by_contra hnot
  have hsa : S a ≤ 0 := le_of_not_gt hnot
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha.2).mp hScenter
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have has : a < s := hl.1.trans_lt hls
  have hss : 0 < S s := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn S (Icc a s) := hSc.mono
    (fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hsb⟩)
  obtain ⟨d, hd, hdzero⟩ := intermediate_value_Icc has.le hseg ⟨hsa, hss.le⟩
  have hdI : d ∈ Ioo 0 b := ⟨ha.1.trans_le hd.1, hd.2.trans_lt hsb⟩
  have hgcenter : ∀ᶠ t in 𝓝[<] b, -S t < 0 := hScenter.mono (fun _ ht => by linarith)
  have hgzero : -S d = 0 := by rw [hdzero]; ring
  obtain ⟨c, hc, hczero, hcneg⟩ := last_zero_before_negative_endpoint hdI hSc.neg hgcenter hgzero
  have hSzero : S c = 0 := neg_eq_zero.mp hczero
  have hSafter : ∀ t ∈ Ioo c b, 0 < S t := by
    intro t ht
    have hneg := hcneg t ht
    change -S t < 0 at hneg
    linarith
  have hgderiv : HasDerivAt (fun t : ℝ => -S t) (B c * h c) c := by
    apply (hSd c hc hSzero).neg.congr_deriv
    ring
  have hprod : B c * h c ≤ 0 := derivative_nonpos_of_negative_on_right hc.2 hgderiv hczero hcneg
  have hhnonpos : h c ≤ 0 := nonpos_of_mul_nonpos_right hprod (hBp c hc)
  obtain ⟨d0, hd0, hTvalue⟩ := hTcritical c hc hSzero
  have hTnonpos : T c ≤ 0 := by
    rw [hTvalue]
    exact mul_nonpos_of_nonpos_of_nonneg hhnonpos hd0.le
  have hTpos : 0 < T c :=
    pohozaev_pos_before_positive_center hc hEc hTc hTd hCp hSafter hTcenter
  linarith

private theorem actual_pohozaev_coefficient_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    ContinuousOn (fun t : ℝ => sourceReaction params t / (inverseSpeed params u theta t) ^ 2)
      (Ioo 0 (potential params u 0)) := by
  intro t ht
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht.1
  exact (((sourceReaction_hasDerivAt hu.isAdmissible hsl).continuousAt).div
    ((ground_inverseSpeed_hasDerivAt hu hN ha w theta hsl ht.2).continuousAt.pow 2)
    (pow_ne_zero 2 (ground_inverseSpeed_pos hu hN ha w theta ht.1 ht.2).ne')).continuousWithinAt

private theorem actual_pohozaev_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    ContinuousOn (inverseVariationPohozaev params u theta z) (Ioo 0 (potential params u 0)) := by
  intro t ht
  exact (ground_inverseVariationPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE ht.1 ht.2).continuousAt.continuousWithinAt

private theorem actual_pohozaev_forcing_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < 2 * sourceReaction params t * actualInverseY params u theta t / inverseSpeed params u theta t := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  exact div_pos (mul_pos (mul_pos (by norm_num) (sourceReaction_pos hu.isAdmissible hsl))
    (ground_inverseY_pos hu hN ha w theta hsl htA)) (ground_inverseSpeed_pos hu hN ha w theta ht htA)

private theorem actual_pohozaev_hasDerivAt_slope {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseVariationPohozaev params u theta z)
      (sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
          inverseVariationPohozaev params u theta z t -
        (2 * sourceReaction params t * actualInverseY params u theta t / inverseSpeed params u theta t) *
          inverseVariationSlope params u theta z t) t := by
  have hd := ground_inverseVariationPohozaev_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv] at hd
  exact hd

/-- A normalized actual Jacobi solution has h'>0 at every original
interior level. A last zero of h' would give nonpositive T and contradict
its paid positive center limit through the exact negative forcing. -/
theorem ground_inverseVariationSlope_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariationSlope params u theta z t := by
  let h := inverseVariation params u theta z
  let S := inverseVariationSlope params u theta z
  let T := inverseVariationPohozaev params u theta z
  let E : ℝ → ℝ := fun s => sourceReaction params s / (inverseSpeed params u theta s) ^ 2
  let B : ℝ → ℝ := fun s => ((params.N : ℝ) - 1) /
    ((inverseRadius params u theta s) ^ 2 * (inverseSpeed params u theta s) ^ 2)
  let C : ℝ → ℝ := fun s => 2 * sourceReaction params s * actualInverseY params u theta s /
    inverseSpeed params u theta s
  have hSc : ContinuousOn S (Ioo 0 (potential params u 0)) := by
    intro s hs
    exact (ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).continuousAt.continuousWithinAt
  have hBp : ∀ s ∈ Ioo 0 (potential params u 0), 0 < B s := by
    intro s hs
    have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
    exact div_pos (sub_pos.mpr hn)
      (mul_pos (pow_pos (ground_inverseRadius_pos hu w theta hs.1 hs.2) 2)
        (pow_pos (ground_inverseSpeed_pos hu hN ha w theta hs.1 hs.2) 2))
  have hSd : ∀ s ∈ Ioo 0 (potential params u 0), S s = 0 → HasDerivAt S (-(B s * h s)) s := by
    intro s hs hszero
    have hd := ground_inverseVariationSlope_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2
    change HasDerivAt S (_ * S s - ((params.N : ℝ) - 1) * h s /
      ((inverseRadius params u theta s) ^ 2 * (inverseSpeed params u theta s) ^ 2)) s at hd
    rw [hszero, mul_zero, zero_sub] at hd
    apply hd.congr_deriv
    dsimp only [B]
    ring
  have hTcritical : ∀ s ∈ Ioo 0 (potential params u 0), S s = 0 →
      ∃ d : ℝ, 0 < d ∧ T s = h s * d := by
    intro s hs hszero
    have hderiv : deriv (inverseVariation params u theta z) s = 0 := by
      rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).deriv]
      exact hszero
    have hcritical := ground_inverseVariationPohozaev_at_critical hu hN ha w hp2 theta hz hODE hs.1 hs.2 hderiv
    exact ⟨inverseSpeed params u theta s / 2 + sourcePrimitive params s / inverseSpeed params u theta s,
      hcritical.2, hcritical.1⟩
  have hScenter : ∀ᶠ s in 𝓝[<] potential params u 0, 0 < S s := by
    have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [ground_inverseVariation_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter,
      self_mem_nhdsWithin, (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with s hs hsA hs0
    change 0 < inverseVariationSlope params u theta z s
    rw [← (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs0 hsA).deriv]
    exact hs.2
  exact slope_pos_of_source_comparison hSc
    (actual_pohozaev_coefficient_continuousOn hu hN ha w hp2 theta)
    (actual_pohozaev_continuousOn hu hN ha w hp2 theta hz hODE)
    (fun s hs => actual_pohozaev_hasDerivAt_slope hu hN ha w hp2 theta hz hODE hs.1 hs.2)
    (fun s hs => actual_pohozaev_forcing_pos hu hN ha w hp2 theta hs.1 hs.2) hBp hSd hTcritical hScenter
    (ground_inverseVariationPohozaev_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter) t ⟨ht, htA⟩

/-- Literal normalized h' positivity, with no prescribed derivative sign. -/
theorem ground_inverseVariation_deriv_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < deriv (inverseVariation params u theta z) t := by
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht htA).deriv]
  exact ground_inverseVariationSlope_pos hu hN ha w hp2 theta hz hODE hcenter ht htA

/-- With the actual strictly positive slope, the negative forcing and the
positive center endpoint imply T>0 on every original interior level. -/
theorem ground_inverseVariationPohozaev_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariationPohozaev params u theta z t := by
  exact pohozaev_pos_before_positive_center ⟨ht, htA⟩
    (actual_pohozaev_coefficient_continuousOn hu hN ha w hp2 theta)
    (actual_pohozaev_continuousOn hu hN ha w hp2 theta hz hODE)
    (fun s hs => actual_pohozaev_hasDerivAt_slope hu hN ha w hp2 theta hz hODE hs.1 hs.2)
    (fun s hs => actual_pohozaev_forcing_pos hu hN ha w hp2 theta hs.1 hs.2)
    (fun s hs => ground_inverseVariationSlope_pos hu hN ha w hp2 theta hz hODE hcenter (ht.trans hs.1) hs.2)
    (ground_inverseVariationPohozaev_eventually_pos_center hu hN ha w hp2 theta hz hODE hcenter)

/-- Actual D5: the normalized inverse variation is positive at every
original level. Its negative possibility would force dell<0 and the
already paid negative T tail, contradicting the previous literal T sign. -/
theorem ground_inverseVariation_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseVariation params u theta z t := by
  have hcont : ContinuousOn (inverseVariation params u theta z) (Ioo 0 (potential params u 0)) := by
    intro s hs
    exact (ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE hs.1 hs.2).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (inverseVariation params u theta z) (Ioo 0 (potential params u 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont
    intro s hs
    have hsi : s ∈ Ioo 0 (potential params u 0) := interior_subset hs
    exact ground_inverseVariation_deriv_pos hu hN ha w hp2 theta hz hODE hcenter hsi.1 hsi.2
  by_contra hnot
  have hnonpos : inverseVariation params u theta z t ≤ 0 := le_of_not_gt hnot
  have hlead := ground_inverseVariation_div_radius_tendsto hu hN ha w hp2 theta hz hODE
  have htailnonpos : variationTailCoefficient params u theta z /
      (((params.N : ℝ) - 2) * tailCoefficient params u) ≤ 0 := by
    apply le_of_tendsto hlead
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs0 hst
    have hsp := mem_Ioi.mp hs0
    have hneg : inverseVariation params u theta z s < 0 :=
      (hmono ⟨hsp, hst.trans htA⟩ ⟨ht, htA⟩ hst).trans_le hnonpos
    exact div_nonpos_of_nonpos_of_nonneg hneg.le (ground_inverseRadius_pos hu w theta hsp (hst.trans htA)).le
  have hm : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hell := solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN
  have hdle : variationTailCoefficient params u theta z ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ (mul_pos hm hell)).mp htailnonpos
  have hnonzero : ∃ r ≥ 0, z r ≠ 0 := ⟨0, le_rfl, by rw [hcenter]; norm_num⟩
  have hdne := ground_jacobi_tailCoefficient_ne_zero hu hN ha w hp2 theta hz hODE hnonzero
  have hdneg : variationTailCoefficient params u theta z < 0 := by
    rcases lt_or_eq_of_le hdle with hlt | heq
    · exact hlt
    · exact False.elim (hdne heq)
  have hTneg := ground_inverseVariationPohozaev_eventually_neg_tail hu hN ha w hp2 theta hz hODE hdneg
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  have hint : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo 0 (potential params u 0) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds] with s hs0 hsA
    exact ⟨mem_Ioi.mp hs0, hsA⟩
  obtain ⟨s, hsneg, hs⟩ := (hTneg.and hint).exists
  have hspos := ground_inverseVariationPohozaev_pos hu hN ha w hp2 theta hz hODE hcenter hs.1 hs.2
  linarith

/-- The actual normalized Jacobi radial profile is positive at every
nonnegative physical radius, not merely on an abstract level interval. -/
theorem ground_normalized_jacobi_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) {r : ℝ} (hr : 0 ≤ r) : 0 < z r := by
  rcases hr.eq_or_lt with hrzero | hrpos
  · rw [← hrzero, hcenter]
    norm_num
  · have ht : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
    have htA : rayPotential params u theta r < potential params u 0 :=
      ground_potential_center_gt hu hN ha w theta hrpos
    have hp := ground_inverseVariation_pos hu hN ha w hp2 theta hz hODE hcenter ht htA
    have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
    change 0 < z (inverseRadius params u theta (rayPotential params u theta r)) /
      inverseSpeed params u theta (rayPotential params u theta r) at hp
    have hzr : 0 < z (inverseRadius params u theta (rayPotential params u theta r)) := by
      simpa only [zero_mul] using (lt_div_iff₀ hw).mp hp
    simpa only [ground_inverseRadius_left hu hN ha w theta hr] using hzr

end TfcTf000.NewtonKernelSign
end S03

section S04
/-!
# Original subcritical TF-002 comparison closure

F027 / G5a. The actual all-interior derivative sign gives the weak order of
actual tail coefficients. Equal coefficients are excluded by the proved
G4a contraction. G4.4 with its whole shared K retained then pays positive
Delta at an actual small interior level; propagation on finite intervals
contradicts its actual negative smaller-center limit. Every profile input
is an unchanged original ground state and its exact weak radial witness.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSubcriticalUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonTail
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing TfcTf000.NewtonComparisonPropagation
open TfcTf000.NewtonComparisonLastCritical TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonTailUniqueness TfcTf000.NewtonInverseSecondTail TfcTf000.NewtonCenterUniqueness

private theorem ground_radiusDifference_strictAnti_subcritical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    StrictAntiOn (radiusDifference params u1 u2 theta1 theta2) (Ioo (0 : ℝ) (potential params u1 0)) := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
    simpa only [sourceLevel, if_pos hp2] using
      (ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne)
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht).ne).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ioo] at ht
  exact hd t ht

/-- Actual ordered centers force the weak order of actual Newton masses
needed in G5a. No tail ordering is presumed. -/
theorem ground_tailCoefficient_ge_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    tailCoefficient params u2 ≤ tailCoefficient params u1 := by
  let m : ℝ := (params.N : ℝ) - 2
  let b : ℝ := potential params u1 0 / 2
  have hm : 0 < m := by dsimp only [m]; exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hb0 : 0 < b := half_pos hA0
  have hbA : b < potential params u1 0 := by dsimp only [b]; linarith
  have hmono := ground_radiusDifference_strictAnti_subcritical hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA hne
  have hdiff : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t)
      (𝓝[>] 0) (𝓝 ((tailCoefficient params u1) ^ (1 / m) - (tailCoefficient params u2) ^ (1 / m))) := by
    have h := (ground_inverse_radius_power_scaled_tendsto hu1 hN ha w1 theta1 (1 : ℝ)).sub
      (ground_inverse_radius_power_scaled_tendsto hu2 hN ha w2 theta2 (1 : ℝ))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Real.rpow_one, radiusDifference]
    ring
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun t : ℝ => t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (ht.rpow_const_nhds_zero (one_div_pos.mpr hm)).mul_const
      (radiusDifference params u1 u2 theta1 theta2 b)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 b ≤
        t ^ (1 / m) * radiusDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb0).filter_mono nhdsWithin_le_nhds] with t ht htb
    have ht0 := mem_Ioi.mp ht
    exact mul_le_mul_of_nonneg_left (hmono ⟨ht0, htb.trans hbA⟩ ⟨hb0, hbA⟩ htb).le
      (Real.rpow_nonneg ht0.le _)
  have hc := le_of_tendsto_of_tendsto hlow hdiff he
  exact (Real.rpow_le_rpow_iff
    (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
    (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le
    (one_div_pos.mpr hm)).mp (sub_nonneg.mp hc)

/-- Exact original G5a contradiction. Tail coefficient inequality, the
second-tail Delta coefficient and the propagation inputs are all derived. -/
theorem ground_subcritical_not_distinct_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : False := by
  have hge := ground_tailCoefficient_ge_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA hne
  have hellne : tailCoefficient params u1 ≠ tailCoefficient params u2 := fun heq =>
    hne (ground_eq_ae_subcritical_of_tailCoefficient_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 heq)
  have hell : tailCoefficient params u2 < tailCoefficient params u1 := lt_of_le_of_ne hge hellne.symm
  have hm : 0 < (params.N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))
  have hpw : (tailCoefficient params u2) ^ (2 / ((params.N : ℝ) - 2)) <
      (tailCoefficient params u1) ^ (2 / ((params.N : ℝ) - 2)) :=
    (Real.rpow_lt_rpow_iff (solution_tailCoefficient_pos hu2.isSolution hu2.isAdmissible hN).le
      (solution_tailCoefficient_pos hu1.isSolution hu1.isAdmissible hN).le (div_pos zero_lt_two hm)).mpr hell
  have hcpos := mul_pos (source_second_pohozaev_coefficient_pos hu1.isAdmissible hN ha hp2) (sub_pos.mpr hpw)
  have hpos := (ground_pohozaevDifference_second_tail_tendsto hu1 hu2 hN ha w1 w2 hp2 theta1 theta2).eventually
    (eventually_gt_nhds hcpos)
  have hA0 : 0 < potential params u1 0 := hu1.isSolution.potential_pos hu1.isAdmissible _
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < potential params u1 0 ∧
      0 < pohozaevDifference params u1 u2 theta1 theta2 t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hA0).filter_mono nhdsWithin_le_nhds, hpos] with t ht htA htDelta
    have ht0 := mem_Ioi.mp ht
    exact ⟨ht0, htA, (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht0 _)).mp htDelta⟩
  obtain ⟨a, ha0, haA, hDelta⟩ := hsmall.exists
  have hneg := ground_pohozaevDifference_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hnear : ∀ᶠ t in 𝓝[<] potential params u1 0,
      a < t ∧ t < potential params u1 0 ∧ pohozaevDifference params u1 u2 theta1 theta2 t < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds haA).filter_mono nhdsWithin_le_nhds, hneg] with t ht htA htDelta
    exact ⟨htA, mem_Iio.mp ht, htDelta⟩
  obtain ⟨b, hab, hbA, hbDelta⟩ := hnear.exists
  have hd := ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne
  have haLevel : sourceLevel params < a := by simpa only [sourceLevel, if_pos hp2] using ha0
  have hfinal := ground_pohozaevDifference_pos_after_interior hu1 hu2 hN ha w1 w2 theta1 theta2
    haLevel hab hbA (hbA.trans hA)
    (fun t ht => hd t ⟨haLevel.trans ht.1, ht.2.trans hbA⟩) hDelta.le
  exact hfinal.not_ge hbDelta.le

/-- Original centered nonnegative nonincreasing radial grounds are unique
a.e. throughout the strict subcritical Newton source parameter range. -/
theorem ground_eq_ae_subcritical {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_subcritical_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_subcritical_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1 hgt hnes

end TfcTf000.NewtonSubcriticalUniqueness
end S04
