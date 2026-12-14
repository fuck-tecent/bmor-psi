import Conjectures.Tfc.Tf027.AlphaZeroCriticalIdentity
import Conjectures.Tfc.Tf027.AlphaZeroBallLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
  have hs : MeasurableSet (Metric.ball (0 : Space N) R)ᶜ := measurableSet_ball.compl
  apply (hK.indicator hs.nullMeasurableSet).mono'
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
      (fun z => |criticalTailKernel N a R z| ^ t) (lebesgue N) := fun R => by
    have hs : MeasurableSet (Metric.ball (0 : Space N) R)ᶜ := measurableSet_ball.compl
    exact (((hK.indicator hs.nullMeasurableSet).aemeasurable.abs).pow_const t).aestronglyMeasurable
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
