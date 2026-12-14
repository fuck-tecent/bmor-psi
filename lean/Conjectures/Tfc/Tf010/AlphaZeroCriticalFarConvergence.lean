import Conjectures.Tfc.Tf010.AlphaZeroBallDifference
import Conjectures.Tfc.Tf010.AlphaZeroBallLimit
import Conjectures.Tfc.Tf010.AlphaZeroCriticalCorrelation
import Conjectures.Tfc.Tf010.AlphaZeroCriticalIdentity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual common far-tail modulus in both critical density ranges

F040, original shape-proof Section 4. The bare powers are genuine also at
alpha=0. For 1<p<2 ordinary quantitative Young supplies a common modulus
from ONE fixed Lt kernel; dominated convergence proves its tail norm tends
to zero. The unused sharper explicit power rate is not claimed. For p>=2,
including m=2/p<1, the actual derived L1 bound supplies 4*R^(a-N).
The final original-state statement selects R before alpha and EVERY state.
No tail limit, correlation norm, compactness or desired separation is an input.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def criticalTailKernel (N : ℕ) (alpha R : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) R)ᶜ.indicator (criticalFarKernel N alpha)

def criticalTailCost (N : ℕ) (p a R : ℝ) : ℝ :=
  if p < 2 then
    (∫ z, |criticalTailKernel N a R z| ^ farExponent p ∂lebesgue N) ^ (1 / farExponent p)
  else 4 * R ^ (a - (N : ℝ))

theorem criticalFarKernel_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (criticalFarKernel N alpha) := by
  exact (measurable_norm.pow_const (alpha - (N : ℝ))).indicator measurableSet_ball.compl

theorem criticalTailKernel_measurable (N : ℕ) (alpha R : ℝ) :
    Measurable (criticalTailKernel N alpha R) :=
  (criticalFarKernel_measurable N alpha).indicator measurableSet_ball.compl

theorem criticalFarKernel_nonneg (N : ℕ) (alpha : ℝ) (z : Space N) :
    0 ≤ criticalFarKernel N alpha z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · simpa only [criticalFarKernel, indicator_of_mem hz] using Real.rpow_nonneg (norm_nonneg z) _
  · simp only [criticalFarKernel, indicator_of_notMem hz, le_refl]

theorem criticalTailKernel_nonneg (N : ℕ) (alpha R : ℝ) (z : Space N) :
    0 ≤ criticalTailKernel N alpha R z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
  · simpa only [criticalTailKernel, indicator_of_mem hz] using criticalFarKernel_nonneg N alpha z
  · simp only [criticalTailKernel, indicator_of_notMem hz, le_refl]

theorem criticalFarKernel_memLp {N : ℕ} (hN : 1 ≤ N) {a t : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (ht : 0 < t)
    (hfar : (N : ℝ) < ((N : ℝ) - a) * t) :
    MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N) := by
  rw [criticalFarKernel_eq_rawFarKernel ha haN]
  exact rawFarKernel_memLp hN ha haN ht hfar

theorem criticalTailKernel_le_fixed {N : ℕ} {alpha a R : ℝ}
    (halpha : alpha ≤ a) (z : Space N) :
    |criticalTailKernel N alpha R z| ≤ criticalTailKernel N a R z := by
  rw [abs_of_nonneg (criticalTailKernel_nonneg N alpha R z)]
  by_cases hzR : z ∈ (Metric.ball (0 : Space N) R)ᶜ
  · simp only [criticalTailKernel, indicator_of_mem hzR]
    by_cases hz1 : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hz : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz1
      simp only [criticalFarKernel, indicator_of_mem hz1]
      exact Real.rpow_le_rpow_of_exponent_le hz (sub_le_sub_right halpha _)
    · simp only [criticalFarKernel, indicator_of_notMem hz1, le_refl]
  · simp only [criticalTailKernel, indicator_of_notMem hzR, le_refl]

theorem criticalTailKernel_memLp {N : ℕ} {a alpha R t : ℝ}
    (hK : MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N))
    (halpha : alpha ≤ a) :
    MemLp (criticalTailKernel N alpha R) (ENNReal.ofReal t) (lebesgue N) := by
  apply (hK.indicator (measurableSet_ball.compl.nullMeasurableSet)).mono'
    (criticalTailKernel_measurable N alpha R).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change |criticalTailKernel N alpha R z| ≤ criticalTailKernel N a R z
    exact criticalTailKernel_le_fixed halpha z

private theorem small_p_tail_exponents {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    0 < 2 / p ∧ 1 < farExponent p ∧ 2 / (2 / p) + 1 / farExponent p = 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 2 - p := sub_pos.mpr hp2
  refine ⟨div_pos two_pos hp0, ?_, ?_⟩
  · unfold farExponent
    rw [lt_div_iff₀ hd]
    linarith
  · unfold farExponent
    field_simp [hp0.ne', hd.ne'] <;> ring

private theorem small_p_tail_condition {N : ℕ} {p a : ℝ} (hp2 : p < 2)
    (ha : a < (N : ℝ) * (p - 1)) :
    (N : ℝ) < ((N : ℝ) - a) * farExponent p := by
  unfold farExponent
  rw [mul_one_div, lt_div_iff₀ (sub_pos.mpr hp2)]
  nlinarith

/-- The ordinary Young tail bound is an actual signed-density implication.
Its fixed majorant is independent of alpha and rho, including alpha=0. -/
theorem critical_far_tail_small_p {N : ℕ} {rho : Profile N} {r t alpha a R : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N))
    (hnorm : (∫ x, |rho x| ^ r ∂lebesgue N) = 1) (halpha : alpha ≤ a) :
    Integrable (fun z => criticalTailKernel N alpha R z * correlation rho z) (lebesgue N) ∧
    |∫ z, criticalTailKernel N alpha R z * correlation rho z ∂lebesgue N| ≤
      (∫ z, |criticalTailKernel N a R z| ^ t ∂lebesgue N) ^ (1 / t) := by
  have hKa : MemLp (criticalTailKernel N a R) (ENNReal.ofReal t) (lebesgue N) :=
    criticalTailKernel_memLp hK le_rfl
  have hKalpha := criticalTailKernel_memLp (R := R) hK halpha
  have hi := YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hKalpha
  have hj := YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hrho hrho hKa
  refine ⟨weighted_correlation_integrable hi, ?_⟩
  rw [← pairEnergy_eq_correlation hi]
  calc
    _ ≤ ∫ z, ‖pairIntegrand (criticalTailKernel N alpha R) rho rho z‖
        ∂((lebesgue N).prod (lebesgue N)) := by
      simpa only [pairEnergy, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (pairIntegrand (criticalTailKernel N alpha R) rho rho)
    _ ≤ ∫ z, ‖pairIntegrand (criticalTailKernel N a R) rho rho z‖
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_mono_ae hi.norm hj.norm
      exact Eventually.of_forall fun z => by
        simp only [pairIntegrand, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (criticalTailKernel_nonneg N a R (z.1 - z.2))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (criticalTailKernel_le_fixed halpha _) (abs_nonneg _))
          (abs_nonneg _)
    _ ≤ _ := pair_norm_integral_bound_unit_moment hr ht hbalance hrho hKa hnorm

theorem criticalTailKernel_le_radius_power {N : ℕ} {alpha a R : ℝ}
    (haN : a < (N : ℝ)) (halpha : alpha ≤ a) (hR : 1 ≤ R) (z : Space N) :
    |criticalTailKernel N alpha R z| ≤ R ^ (a - (N : ℝ)) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hmajor := criticalTailKernel_le_fixed (R := R) halpha z
  by_cases hzR : z ∈ (Metric.ball (0 : Space N) R)ᶜ
  · have hz : R ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hzR
    have hz1 : z ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hR.trans hz
    simp only [criticalTailKernel, indicator_of_mem hzR, criticalFarKernel,
      indicator_of_mem hz1] at hmajor
    simp only [criticalTailKernel, indicator_of_mem hzR, criticalFarKernel, indicator_of_mem hz1]
    exact hmajor.trans (Real.rpow_le_rpow_of_nonpos hR0 hz (sub_nonpos.mpr haN.le))
  · simpa only [criticalTailKernel, indicator_of_notMem hzR, abs_zero] using
      Real.rpow_nonneg hR0.le (a - (N : ℝ))

/-- No Young inequality is used at m<=1. Actual L1 finiteness pays all rows. -/
theorem critical_far_tail_large_p {N : ℕ} {rho : Profile N} {alpha a R : ℝ}
    (hrho : Integrable rho (lebesgue N)) (hmass : (∫ x, |rho x| ∂lebesgue N) ≤ 2)
    (haN : a < (N : ℝ)) (halpha : alpha ≤ a) (hR : 1 ≤ R) :
    Integrable (fun z => criticalTailKernel N alpha R z * correlation rho z) (lebesgue N) ∧
    |∫ z, criticalTailKernel N alpha R z * correlation rho z ∂lebesgue N| ≤
      4 * R ^ (a - (N : ℝ)) := by
  have hB := Real.rpow_nonneg (zero_lt_one.trans_le hR).le (a - (N : ℝ))
  have hbound := criticalTailKernel_le_radius_power haN halpha hR
  have hi := pairIntegrable_L1_bounded hrho (criticalTailKernel_measurable N alpha R) hB hbound
  have hpair := pairEnergy_abs_bound_L1_bounded hrho
    (criticalTailKernel_measurable N alpha R) hB hbound
  have hm0 : 0 ≤ ∫ x, |rho x| ∂lebesgue N := integral_nonneg (fun _ => abs_nonneg _)
  have hsq : (∫ x, |rho x| ∂lebesgue N) ^ 2 ≤ (4 : ℝ) := by nlinarith
  refine ⟨weighted_correlation_integrable hi, ?_⟩
  rw [← pairEnergy_eq_correlation hi]
  calc
    _ ≤ R ^ (a - (N : ℝ)) * (∫ x, |rho x| ∂lebesgue N) ^ 2 := hpair
    _ ≤ R ^ (a - (N : ℝ)) * 4 := mul_le_mul_of_nonneg_left hsq hB
    _ = _ := by ring

/-- The common kernel norm is an ACTUAL vanishing tail integral. -/
theorem critical_tail_moment_tendsto {N : ℕ} {a t : ℝ} (ht : 0 < t)
    (hK : MemLp (criticalFarKernel N a) (ENNReal.ofReal t) (lebesgue N)) :
    Tendsto (fun R : ℝ => ∫ z, |criticalTailKernel N a R z| ^ t ∂lebesgue N)
      atTop (𝓝 (0 : ℝ)) := by
  have hI : Integrable (fun z => |criticalFarKernel N a z| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hF : ∀ R : ℝ, AEStronglyMeasurable
      (fun z => |criticalTailKernel N a R z| ^ t) (lebesgue N) := fun R =>
    (((hK.indicator (measurableSet_ball.compl.nullMeasurableSet)).aemeasurable.abs).pow_const t).aestronglyMeasurable
  have hbound : ∀ R : ℝ, ∀ᵐ z ∂lebesgue N,
      ‖|criticalTailKernel N a R z| ^ t‖ ≤ |criticalFarKernel N a z| ^ t := by
    intro R
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
      · simp only [criticalTailKernel, indicator_of_mem hz, le_refl]
      · simp only [criticalTailKernel, indicator_of_notMem hz, abs_zero, Real.zero_rpow ht.ne']
        exact Real.rpow_nonneg (abs_nonneg _) _
  have hlim : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun R : ℝ => |criticalTailKernel N a R z| ^ t) atTop (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro z
    have hz : ∀ᶠ R : ℝ in atTop, |criticalTailKernel N a R z| ^ t = 0 := by
      filter_upwards [eventually_gt_atTop ‖z‖] with R hR
      have hmem : z ∉ (Metric.ball (0 : Space N) R)ᶜ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_not] using hR
      simp only [criticalTailKernel, indicator_of_notMem hmem, abs_zero, Real.zero_rpow ht.ne']
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with R hR
    exact hR.symm
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun z => |criticalFarKernel N a z| ^ t)
      (Eventually.of_forall hF) (Eventually.of_forall hbound) hI hlim

theorem criticalTailCost_tendsto {N : ℕ} (hN : 1 ≤ N) {p a : ℝ} (hp : 1 < p)
    (ha : 0 < a) (haN : a < (N : ℝ)) (hac : a < (N : ℝ) * (p - 1)) :
    Tendsto (criticalTailCost N p a) atTop (𝓝 (0 : ℝ)) := by
  by_cases hp2 : p < 2
  · have ht : 0 < farExponent p := zero_lt_one.trans (small_p_tail_exponents hp hp2).2.1
    have hK := criticalFarKernel_memLp hN ha haN ht (small_p_tail_condition hp2 hac)
    have hM := critical_tail_moment_tendsto ht hK
    change Tendsto (fun R : ℝ => criticalTailCost N p a R) atTop (𝓝 (0 : ℝ))
    simpa only [criticalTailCost, if_pos hp2] using
      hM.rpow_const_nhds_zero (div_pos zero_lt_one ht)
  · have hpow := tendsto_rpow_neg_atTop (sub_pos.mpr haN)
    change Tendsto (fun R : ℝ => criticalTailCost N p a R) atTop (𝓝 (0 : ℝ))
    simpa only [criticalTailCost, if_neg hp2, neg_sub, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 (4 : ℝ))).mul hpow

/-- Every actual normalized original profile supplies the density inputs.
The evaluation alpha may be zero; its bare kernel remains meaningful there. -/
theorem normalized_critical_far_tail_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 w = 1) (hB : localLq params.q w = 1) {a alpha R : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : alpha ≤ a) (hR : 1 ≤ R) :
    Integrable (fun z => criticalTailKernel params.N alpha R z * correlation (absPow params.p w) z)
      (lebesgue params.N) ∧
    |∫ z, criticalTailKernel params.N alpha R z * correlation (absPow params.p w) z ∂lebesgue params.N| ≤
      criticalTailCost params.N params.p a R := by
  by_cases hp2 : params.p < 2
  · obtain ⟨hr, ht, hbalance⟩ := small_p_tail_exponents hp.p_gt_one hp2
    have heq : params.p * (2 / params.p) = 2 := by field_simp [hp.p_pos.ne']
    have hhi : params.p * (2 / params.p) ≤ params.q := by
      rw [heq]
      exact hp.q_gt_two.le
    have hrho := hw.density_memLp hp hr heq.ge hhi
    have hnorm : (∫ x, |absPow params.p w x| ^ (2 / params.p) ∂lebesgue params.N) = 1 := by
      change localLq (2 / params.p) (absPow params.p w) = 1
      rw [density_m_moment hp.p_pos, hA]
    have hK := criticalFarKernel_memLp hp.1 ha haN (zero_lt_one.trans ht)
      (small_p_tail_condition hp2 hac)
    simpa only [criticalTailCost, if_pos hp2] using
      critical_far_tail_small_p hr ht hbalance hrho hK hnorm halpha (R := R)
  · obtain ⟨hrho, hmass⟩ := normalized_density_L1_of_two_le_p hp hw (le_of_not_gt hp2) hq hA hB
    simpa only [criticalTailCost, if_neg hp2] using
      critical_far_tail_large_p hrho hmass haN halpha hR

theorem ground_critical_far_tail_bound {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : params.q = 2 * params.p) {a R : ℝ}
    (ha : 0 < a) (haN : a < (params.N : ℝ))
    (hac : a < (params.N : ℝ) * (params.p - 1)) (halpha : params.alpha ≤ a) (hR : 1 ≤ R) :
    |∫ z, criticalTailKernel params.N params.alpha R z *
        correlation (absPow params.p (normalizedProfile params u)) z ∂lebesgue params.N| ≤
      criticalTailCost params.N params.p a R := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  exact (normalized_critical_far_tail_bound hp (normalizedProfile_admissible hp had hnz) hq.ge
    (normalizedProfile_massL2 hp had hnz) (normalizedProfile_localLq hp had hnz)
    ha haN hac halpha hR).2

/-- The exact uniform quantifiers: R is selected BEFORE alpha and every
original ground state. This includes p>2, where m=2/p<1. -/
theorem every_original_ground_critical_uniform_far_tails {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ R ≥ 1, ∀ alpha : ℝ, 0 < alpha → alpha ≤ alphaZeroWindow N p →
      ∀ u : Profile N, IsGroundState (zeroParameters N p (2 * p) alpha) u →
        |∫ z, criticalTailKernel N alpha R z *
          correlation (absPow p (normalizedProfile (zeroParameters N p (2 * p) alpha) u)) z
          ∂lebesgue N| < epsilon := by
  let a := alphaZeroWindow N p
  have ha := alphaZeroWindow_pos hN hp
  have haN := alphaZeroWindow_lt_N hN hp
  have hac := alphaZeroWindow_lt_critical hN hp
  have hlimit := criticalTailCost_tendsto hN hp ha haN hac
  have hsmall : ∀ᶠ R : ℝ in atTop, criticalTailCost N p a R < epsilon :=
    hlimit.eventually (gt_mem_nhds hepsilon)
  obtain ⟨R, hR, hRepsilon⟩ := ((eventually_ge_atTop (1 : ℝ)).and hsmall).exists
  refine ⟨R, hR, ?_⟩
  intro alpha halpha halphaa u hu
  have hbound := ground_critical_far_tail_bound hu rfl ha haN hac halphaa hR
  exact hbound.trans_lt hRepsilon

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual ball boundary layer and finite zero-alpha critical integrals

F040, original shape-proof (5.2) and (6.1). The literal ball translation
error is bounded by the volume of the annulus of thickness norm z. Haar
ball scaling and the elementary difference-of-powers bound give an actual
linear modulus in every N>=1, including intervals. The singular zero-alpha
near integrand is then dominated by an integrable power on B1. The far
integral is paid by the actual ball L1 moment and bounded bare far kernel.
No logarithmic regularity, correlation rate, finiteness or profile limit
is a premise. This file does not construct the improving critical trial.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem ball_real_of_pos (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) = R ^ N * unitVolume N := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), unitVolume] using congrArg ENNReal.toReal h

private theorem ballIndicator_integral (N : ℕ) (R : ℝ) :
    (∫ x, TfcTf000.ballIndicator N R x ∂lebesgue N) =
      (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  unfold TfcTf000.ballIndicator
  rw [integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one]

/-- The literal squared difference vanishes inside the smaller ball and
outside the larger ball; on the annulus it is at most one. -/
theorem ballIndicator_translation_layer {N : ℕ} {R : ℝ} (hR : 0 < R)
    (z x : Space N) :
    |TfcTf000.ballIndicator N R x - TfcTf000.ballIndicator N R (x - z)| ^ 2 ≤
      TfcTf000.ballIndicator N (R + ‖z‖) x - TfcTf000.ballIndicator N (R - ‖z‖) x := by
  have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - z) z
  by_cases hin : ‖x‖ < R - ‖z‖
  · have hx : x ∈ Metric.ball (0 : Space N) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [norm_nonneg z]
    have hshift : x - z ∈ Metric.ball (0 : Space N) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      exact (norm_sub_le x z).trans_lt (by linarith)
    have hinner : x ∈ Metric.ball (0 : Space N) (R - ‖z‖) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hin
    have houter : x ∈ Metric.ball (0 : Space N) (R + ‖z‖) := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [norm_nonneg z]
    simp only [TfcTf000.ballIndicator, indicator_of_mem hx, indicator_of_mem hshift,
      indicator_of_mem hinner, indicator_of_mem houter]
    norm_num
  · have hinner : x ∉ Metric.ball (0 : Space N) (R - ‖z‖) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hin
    by_cases hout : ‖x‖ < R + ‖z‖
    · have houter : x ∈ Metric.ball (0 : Space N) (R + ‖z‖) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hout
      by_cases hx : x ∈ Metric.ball (0 : Space N) R <;>
        by_cases hshift : x - z ∈ Metric.ball (0 : Space N) R <;>
        simp [TfcTf000.ballIndicator, indicator_of_mem, indicator_of_notMem, hx, hshift,
          houter, hinner]
    · have hx : x ∉ Metric.ball (0 : Space N) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith [norm_nonneg z]
      have hshift : x - z ∉ Metric.ball (0 : Space N) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have houter : x ∉ Metric.ball (0 : Space N) (R + ‖z‖) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hout
      simp only [TfcTf000.ballIndicator, indicator_of_notMem hx, indicator_of_notMem hshift,
        indicator_of_notMem hinner, indicator_of_notMem houter]
      norm_num

theorem ballIndicator_translation_volume_bound {N : ℕ} {R : ℝ} (hR : 0 < R)
    (z : Space N) :
    translationError (TfcTf000.ballIndicator N R) z ≤
      (lebesgue N).real (Metric.ball (0 : Space N) (R + ‖z‖)) -
        (lebesgue N).real (Metric.ball (0 : Space N) (R - ‖z‖)) := by
  have hf := TfcTf000.ballIndicator_memLp N 2 R
  have hI : Integrable
      (fun x => |TfcTf000.ballIndicator N R x - TfcTf000.ballIndicator N R (x - z)| ^ 2)
      (lebesgue N) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, translate] using
      (hf.sub (memLp_translate hf z)).integrable_norm_pow (p := 2) (by decide)
  have houter : Integrable (TfcTf000.ballIndicator N (R + ‖z‖)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 _)
  have hinner : Integrable (TfcTf000.ballIndicator N (R - ‖z‖)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 _)
  have hmajor : Integrable (fun x =>
      TfcTf000.ballIndicator N (R + ‖z‖) x - TfcTf000.ballIndicator N (R - ‖z‖) x) (lebesgue N) :=
    (houter.sub hinner).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hI hmajor
    (Eventually.of_forall fun x => ballIndicator_translation_layer hR z x)
  rw [integral_sub houter hinner, ballIndicator_integral, ballIndicator_integral] at hle
  exact hle

private theorem symmetric_radius_power_bound (N : ℕ) {R s : ℝ}
    (hR : 0 < R) (hs : 0 ≤ s) (hsmall : s ≤ R / 2) :
    (R + s) ^ N - (R - s) ^ N ≤ 2 * (N : ℝ) * (2 * R) ^ (N - 1) * s := by
  have ha : 0 ≤ R + s := by linarith
  have hb : 0 ≤ R - s := by linarith
  have hmax : max |R + s| |R - s| ≤ 2 * R := by
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact max_le (by linarith) (by linarith)
  have hpow : max |R + s| |R - s| ^ (N - 1) ≤ (2 * R) ^ (N - 1) :=
    pow_le_pow_left₀ ((abs_nonneg (R + s)).trans (le_max_left _ _)) hmax _
  have habs : |(R + s) - (R - s)| = 2 * s := by
    rw [show (R + s) - (R - s) = 2 * s by ring, abs_of_nonneg (by linarith)]
  calc
    _ ≤ |(R + s) ^ N - (R - s) ^ N| := le_abs_self _
    _ ≤ |(R + s) - (R - s)| * (N : ℝ) * max |R + s| |R - s| ^ (N - 1) :=
      abs_pow_sub_pow_le (R + s) (R - s) N
    _ ≤ (2 * s) * (N : ℝ) * (2 * R) ^ (N - 1) := by
      rw [habs]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

def ballLayerConstant (N : ℕ) : ℝ :=
  2 * (N : ℝ) * (2 * unitRadius N) ^ (N - 1) * unitVolume N + 8 / unitRadius N

theorem ballLayerConstant_pos (N : ℕ) : 0 < ballLayerConstant N := by
  unfold ballLayerConstant
  have hR := unitRadius_pos N
  have hV := unitVolume_pos N
  positivity

/-- This global linear bound is derived for the actual volume-one ball,
including N=1. The large-displacement part uses its proved unit moment. -/
theorem ballTrial_translationError_linear {N : ℕ} (hN : 1 ≤ N) (z : Space N) :
    translationError (ballTrial N) z ≤ ballLayerConstant N * ‖z‖ := by
  let R := unitRadius N
  have hR : 0 < R := unitRadius_pos N
  have hV := unitVolume_pos N
  have hcoefficient : 0 ≤ 2 * (N : ℝ) * (2 * R) ^ (N - 1) * unitVolume N := by positivity
  by_cases hs : ‖z‖ ≤ R / 2
  · have hinner : 0 < R - ‖z‖ := by linarith
    have houter : 0 < R + ‖z‖ := by positivity
    have hv := ballIndicator_translation_volume_bound hR z
    rw [ball_real_of_pos N houter, ball_real_of_pos N hinner] at hv
    have hp := mul_le_mul_of_nonneg_right
      (symmetric_radius_power_bound N hR (norm_nonneg z) hs) hV.le
    have hsmall : translationError (ballTrial N) z ≤
        (2 * (N : ℝ) * (2 * R) ^ (N - 1) * unitVolume N) * ‖z‖ := by
      change translationError (TfcTf000.ballIndicator N R) z ≤ _
      calc
        _ ≤ (R + ‖z‖) ^ N * unitVolume N - (R - ‖z‖) ^ N * unitVolume N := hv
        _ = ((R + ‖z‖) ^ N - (R - ‖z‖) ^ N) * unitVolume N := by ring
        _ ≤ (2 * (N : ℝ) * (2 * R) ^ (N - 1) * ‖z‖) * unitVolume N := hp
        _ = _ := by ring
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by
      change _ ≤ _ + 8 / R
      exact le_add_of_nonneg_right (div_nonneg (by norm_num) hR.le)) (norm_nonneg z))
  · have hcorr := correlation_abs_le (ballTrial_memLp N 2) z
    rw [ballTrial_massL2 hN] at hcorr
    have hfour : translationError (ballTrial N) z ≤ 4 := by
      rw [translationError_eq (ballTrial_memLp N 2), ballTrial_massL2 hN]
      linarith [neg_le_of_abs_le hcorr]
    have hlarge : 4 ≤ (8 / R) * ‖z‖ := by
      have hs' : R / 2 < ‖z‖ := lt_of_not_ge hs
      have hquot : 4 ≤ (8 * ‖z‖) / R := (le_div_iff₀ hR).2 (by linarith)
      convert hquot using 1 <;> ring
    exact hfour.trans (hlarge.trans (mul_le_mul_of_nonneg_right (by
      change 8 / R ≤ _ + 8 / R
      exact le_add_of_nonneg_left hcoefficient) (norm_nonneg z)))

theorem ballTrial_correlation_measurable (N : ℕ) : Measurable (correlation (ballTrial N)) := by
  have hF : Measurable (fun zx : Space N × Space N =>
      ballTrial N zx.2 * ballTrial N (zx.2 - zx.1)) :=
    ((ballTrial_measurable N).comp measurable_snd).mul
      ((ballTrial_measurable N).comp (measurable_snd.sub measurable_fst))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem ballTrial_translationError_measurable (N : ℕ) :
    Measurable (translationError (ballTrial N)) := by
  have heq : translationError (ballTrial N) =
      fun z => 2 * massL2 (ballTrial N) - 2 * correlation (ballTrial N) z := by
    funext z
    exact translationError_eq (ballTrial_memLp N 2) z
  rw [heq]
  exact measurable_const.sub (measurable_const.mul (ballTrial_correlation_measurable N))

/-- The genuine zero-alpha singular near integral is finite because its
actual ball translation error cancels one power of the radial singularity. -/
theorem ballTrial_zero_near_integrable {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun z => criticalNearKernel N 0 z * translationError (ballTrial N) z)
      (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : Profile N := fun z => criticalNearKernel N 0 z * translationError (ballTrial N) z
  have hmeas : Measurable f :=
    ((measurable_norm.pow_const (0 - (N : ℝ))).indicator measurableSet_ball).mul
      (ballTrial_translationError_measurable N)
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hdecay : ∀ᵐ z ∂(lebesgue N).restrict (Metric.ball (0 : Space N) 1),
      ‖f z‖ ≤ ballLayerConstant N * ‖z‖ ^ (-((N : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with z hz hz0
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hK : 0 ≤ ‖z‖ ^ (0 - (N : ℝ)) := Real.rpow_nonneg (norm_nonneg z) _
    have hDelta : 0 ≤ translationError (ballTrial N) z := massL2_nonneg _
    have hp : ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ = ‖z‖ ^ (-((N : ℝ) - 1)) := by
      calc
        _ = ‖z‖ ^ (0 - (N : ℝ)) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖z‖ ^ ((0 - (N : ℝ)) + 1) := (Real.rpow_add hn _ _).symm
        _ = _ := by congr 1; ring
    change ‖criticalNearKernel N 0 z * translationError (ballTrial N) z‖ ≤ _
    rw [criticalNearKernel, indicator_of_mem hz, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hK hDelta)]
    calc
      _ ≤ ‖z‖ ^ (0 - (N : ℝ)) * (ballLayerConstant N * ‖z‖) :=
        mul_le_mul_of_nonneg_left (ballTrial_translationError_linear hN z) hK
      _ = ballLayerConstant N * (‖z‖ ^ (0 - (N : ℝ)) * ‖z‖) := by ring
      _ = _ := by rw [hp]
  have hI : IntegrableOn f (Metric.ball (0 : Space N) 1) (lebesgue N) :=
    integrableOn_ball_of_norm_le_rpow (by simpa only [finrank_euclideanSpace_fin] using hN)
      (by simp only [finrank_euclideanSpace_fin]; linarith) hdecay hmeas.aestronglyMeasurable
  have hsupport : (Metric.ball (0 : Space N) 1).indicator f = f := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, f, criticalNearKernel, indicator_of_notMem hz, zero_mul]
  have hglobal := hI.integrable_indicator measurableSet_ball
  rw [hsupport] at hglobal
  exact hglobal

/-- The bare zero-alpha far kernel is bounded on its actual support. -/
theorem criticalFarKernel_zero_abs_le_one (N : ℕ) (z : Space N) :
    |criticalFarKernel N 0 z| ≤ 1 := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hp := Real.rpow_le_rpow_of_nonpos zero_lt_one hn
      (show 0 - (N : ℝ) ≤ 0 from sub_nonpos.mpr (Nat.cast_nonneg N))
    simpa only [criticalFarKernel, indicator_of_mem hz,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), Real.one_rpow] using hp
  · simp only [criticalFarKernel, indicator_of_notMem hz, abs_zero, zero_le_one]

theorem ballTrial_zero_far_integrable (N : ℕ) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation (ballTrial N) z) (lebesgue N) :=
  weighted_correlation_integrable (pairIntegrable_L1_bounded (ballTrial_integrable N)
    (criticalFarKernel_measurable N 0) zero_le_one (criticalFarKernel_zero_abs_le_one N))

/-- Both actual integrals defining the source J(b) are finite, with no
regularity or finiteness premise on the ball indicator. -/
theorem ballTrial_criticalForm_integrals_finite {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun z => criticalNearKernel N 0 z * translationError (ballTrial N) z) (lebesgue N) ∧
      Integrable (fun z => criticalFarKernel N 0 z * correlation (ballTrial N) z) (lebesgue N) :=
  ⟨ballTrial_zero_near_integrable hN, ballTrial_zero_far_integrable N⟩

end TfcTf000.AlphaZero
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Whole far integral convergence for actual critical ground sequences

F040, original shape-proof (5.1) and the far term of (5.3). Actual unit L2
density moments and the paid correlation estimate yield pointwise moving
correlation convergence. On each finite ball the bare far kernel is at
most one, so genuine dominated convergence pays the annulus limit. The
already-proved common far-tail modulus removes the tail with its radius
chosen before alpha and every actual ground. The limiting ball's compact
correlation support pays its zero tail. Only the alleged density-ball L2
limit is a conditional antecedent, exactly as in the source contradiction.
No far-integral limit, compactness, rate or uniform seminorm is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def cappedFarIntegrand {N : ℕ} (alpha R : ℝ) (rho : Profile N) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator
    (fun z => criticalFarKernel N alpha z * correlation rho z)

theorem criticalFarKernel_abs_le_one {N : ℕ} {alpha : ℝ}
    (haN : alpha ≤ (N : ℝ)) (z : Space N) :
    |criticalFarKernel N alpha z| ≤ 1 := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hp := Real.rpow_le_rpow_of_nonpos zero_lt_one hn (sub_nonpos.mpr haN)
    simpa only [criticalFarKernel, indicator_of_mem hz,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), Real.one_rpow] using hp
  · simp only [criticalFarKernel, indicator_of_notMem hz, abs_zero, zero_le_one]

theorem criticalFarKernel_tendsto {N : ℕ} {alpha : ℕ → ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun n => criticalFarKernel N (alpha n) z) atTop (𝓝 (criticalFarKernel N 0 z)) := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hpow := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
      (ha.sub_const (N : ℝ))
    simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using hpow
  · simp only [criticalFarKernel, indicator_of_notMem hz]
    exact tendsto_const_nhds

private theorem correlation_tendsto_of_unit_density_limit {N : ℕ}
    {rho : ℕ → Profile N} {g : Profile N}
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun n => massL2 (rho n - g)) atTop (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun n => correlation (rho n) z) atTop (𝓝 (correlation g z)) := by
  have huniform := uniform_correlation_of_unit_density_limit (Eventually.of_forall hrho) hg hMg hlimit
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [huniform epsilon hepsilon] with n hn
  simpa only [Real.dist_eq] using hn z

/-- Actual finite-annulus DCT from the literal density error. Its generic
integrability premise is paid by the original-ground consumer below. -/
theorem critical_far_cap_tendsto_of_unit_density_limit {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {rho : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (haN : ∀ n, alpha n ≤ (N : ℝ))
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hfar : ∀ n, Integrable
      (fun z => criticalFarKernel N (alpha n) z * correlation (rho n) z) (lebesgue N))
    (hlimit : Tendsto (fun n => massL2 (rho n - ballTrial N)) atTop (𝓝 (0 : ℝ))) (R : ℝ) :
    Tendsto (fun n => ∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) atTop
      (𝓝 (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)) := by
  have hF : ∀ n, AEStronglyMeasurable (cappedFarIntegrand (alpha n) R (rho n)) (lebesgue N) :=
    fun n => (hfar n).aestronglyMeasurable.indicator measurableSet_ball
  have hbound : ∀ n, ∀ z : Space N,
      ‖cappedFarIntegrand (alpha n) R (rho n) z‖ ≤ TfcTf000.ballIndicator N R z := by
    intro n z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := criticalFarKernel_abs_le_one (haN n) z
      have hC := correlation_abs_le (hrho n).1 z
      rw [(hrho n).2] at hC
      simp only [cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul hK hC (abs_nonneg _) zero_le_one
    · simp only [cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => cappedFarIntegrand (alpha n) R (rho n) z) atTop
      (𝓝 (cappedFarIntegrand 0 R (ballTrial N) z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := criticalFarKernel_tendsto ha z
      have hC := correlation_tendsto_of_unit_density_limit hrho (ballTrial_memLp N 2)
        (ballTrial_massL2 hN) hlimit z
      simpa only [cappedFarIntegrand, indicator_of_mem hz] using hK.mul hC
    · simp only [cappedFarIntegrand, indicator_of_notMem hz]
      exact tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence (TfcTf000.ballIndicator N R) hF
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R))
    (fun n => Eventually.of_forall (hbound n)) hpoint

theorem farCorrelationIntegral_eq_cap_add_tail {N : ℕ} {alpha R : ℝ} {rho : Profile N}
    (hi : Integrable (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N)) :
    farCorrelationIntegral alpha rho =
      (∫ z, cappedFarIntegrand alpha R rho z ∂lebesgue N) +
        (∫ z, criticalTailKernel N alpha R z * correlation rho z ∂lebesgue N) := by
  have hcap : Integrable (cappedFarIntegrand alpha R rho) (lebesgue N) :=
    hi.indicator measurableSet_ball
  have htail : Integrable (fun z => criticalTailKernel N alpha R z * correlation rho z) (lebesgue N) := by
    apply (hi.indicator (show MeasurableSet (Metric.ball (0 : Space N) R)ᶜ from
      measurableSet_ball.compl)).congr
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
      · simp only [criticalTailKernel, indicator_of_mem hz]
      · simp only [criticalTailKernel, indicator_of_notMem hz, zero_mul]
  rw [← integral_add hcap htail]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change criticalFarKernel N alpha z * correlation rho z =
      cappedFarIntegrand alpha R rho z + criticalTailKernel N alpha R z * correlation rho z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hzc : z ∉ (Metric.ball (0 : Space N) R)ᶜ := not_not.mpr hz
      simp only [cappedFarIntegrand, indicator_of_mem hz, criticalTailKernel,
        indicator_of_notMem hzc, zero_mul, add_zero]
    · have hzc : z ∈ (Metric.ball (0 : Space N) R)ᶜ := hz
      simp only [cappedFarIntegrand, indicator_of_notMem hz, criticalTailKernel,
        indicator_of_mem hzc, zero_add]

theorem ballTrial_far_cap_eq_full {N : ℕ} {R : ℝ} (hR : 2 * unitRadius N ≤ R) :
    (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N) =
      farCorrelationIntegral 0 (ballTrial N) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change cappedFarIntegrand 0 R (ballTrial N) z = criticalFarKernel N 0 z * correlation (ballTrial N) z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · simp only [cappedFarIntegrand, indicator_of_mem hz]
    · have hn : R ≤ ‖z‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hC := ballTrial_correlation_eq_zero_of_norm_ge (hR.trans hn)
      simp only [cappedFarIntegrand, indicator_of_notMem hz, hC, mul_zero]

/-- Every original critical sequence pays the domain, unit-density and
common-tail inputs. The only conditional limit is the alleged density-ball
L2 convergence used in the source's contradiction argument. -/
theorem original_ground_critical_far_tendsto_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => farCorrelationIntegral (alpha n)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))))
      atTop (𝓝 (farCorrelationIntegral 0 (ballTrial N))) := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  let a := alphaZeroWindow N p
  have ha0 : 0 < a := alphaZeroWindow_pos hN hp
  have haN : a < (N : ℝ) := alphaZeroWindow_lt_N hN hp
  have hac : a < (N : ℝ) * (p - 1) := alphaZeroWindow_lt_critical hN hp
  have hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1 := by
    intro n
    exact ⟨(ground_normalized_density_data (hu n) (by rfl)).1,
      (ground_critical_density_moments (hu n) rfl).2⟩
  have hfar : ∀ n, Integrable
      (fun z => criticalFarKernel N (alpha n) z * correlation (rho n) z) (lebesgue N) := by
    intro n
    have hraw := (ground_critical_first_order_identity (hu n) rfl).2.1
    exact Eq.mp (by rfl) hraw
  have hwindow : ∀ᶠ n in atTop, alpha n ≤ a :=
    (ha.eventually (gt_mem_nhds ha0)).mono fun n hn => hn.le
  have hcost := criticalTailCost_tendsto hN hp ha0 haN hac
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have heps2 : 0 < epsilon / 2 := half_pos hepsilon
  have hsmall : ∀ᶠ R : ℝ in atTop, criticalTailCost N p a R < epsilon / 2 :=
    hcost.eventually (gt_mem_nhds heps2)
  obtain ⟨R, hR, hRC⟩ :=
    ((eventually_ge_atTop (max (1 : ℝ) (2 * unitRadius N))).and hsmall).exists
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRball : 2 * unitRadius N ≤ R := (le_max_right _ _).trans hR
  have hcap := critical_far_cap_tendsto_of_unit_density_limit hN ha
    (fun n => (hu n).isAdmissible.alpha_lt_N.le) hrho hfar hlimit R
  have hcap_small : ∀ᶠ n in atTop,
      |(∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) -
        (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)| < epsilon / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcap) (epsilon / 2) heps2
  filter_upwards [hwindow, hcap_small] with n hn hcn
  have htail : |∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N| < epsilon / 2 := by
    have hraw := ground_critical_far_tail_bound (hu n) rfl ha0 haN hac hn hR1
    have hbound : |∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N| ≤
        criticalTailCost N p a R := by
      exact Eq.mp (by rfl) hraw
    exact hbound.trans_lt hRC
  change dist (farCorrelationIntegral (alpha n) (rho n)) (farCorrelationIntegral 0 (ballTrial N)) < epsilon
  rw [Real.dist_eq, farCorrelationIntegral_eq_cap_add_tail (R := R) (hfar n),
    ← ballTrial_far_cap_eq_full hRball]
  calc
    _ = |((∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) -
        (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)) +
          (∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N)| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ < epsilon := by linarith

end TfcTf000.AlphaZero
end
end
