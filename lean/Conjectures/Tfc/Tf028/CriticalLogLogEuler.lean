import Conjectures.Tfc.Tf028.CriticalLogLogAE
import Conjectures.Tfc.Tf028.CriticalLogLogZeroVariation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.LinearCombination

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual limiting logarithmic Euler equality and complementarity

F045 / TF028, original (4.2)-(4.3). The actual positive and zero-set
variations pay finite-test integral identities/signs. Frozen concrete
positive levels and actual bounded spatial exhaustion then yield the AE
equations. A genuine measurable nonnegative representative is produced
internally and transported by the literal logarithmic AE laws. The final
source consumers have only N>=1,beta>1 and original global maximality;
no density height/support/L2, stationarity or zero-set law is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Genuine integrability and the source integral identity precede the
finite-level AE detection. -/
theorem IsGlobalMaximizer.positive_log_residual_integral_zero {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    {delta M : ℝ} (hd : 0 < delta) (hdM : delta ≤ M)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) {R : ℝ}
    (hbounded : ∀ x ∈ S, ‖x‖ ≤ R)
    (hlevels : ∀ᵐ x ∂lebesgue N, x ∈ S → delta ≤ rho x ∧ rho x ≤ M) :
    IntegrableOn (logEulerResidual N beta rho) S (lebesgue N) ∧
      (∫ x in S, logEulerResidual N beta rho x ∂lebesgue N) = 0 := by
  have hV : IntegrableOn (logPotential rho) S (lebesgue N) :=
    (logMixedPairEnergy_indicator_eq_setPotential hN hb hmax.1.memLp_one hmax.1.memLp_beta
      (hmax.1.finite_log_moment hmax.2.1) hS hSf hbounded).1
  have hpower : IntegrableOn (fun x => rho x ^ (beta - 1)) S (lebesgue N) :=
    CriticalProfile.positive_level_power_integrableOn (zero_lt_one.trans hb)
      hmax.1.memLp_one.aestronglyMeasurable hd hdM hS hSf hlevels
  have hconst : IntegrableOn (fun _x : Space N => logEulerLambda N beta rho) S (lebesgue N) :=
    integrableOn_const hSf
  have hfirst : IntegrableOn
      (fun x => 2 * logPotential rho x - logMu N beta * beta * rho x ^ (beta - 1))
      S (lebesgue N) := (hV.const_mul 2).sub (hpower.const_mul (logMu N beta * beta))
  have hI : IntegrableOn (logEulerResidual N beta rho) S (lebesgue N) := hfirst.sub hconst
  have hIntegral : (∫ x in S, logEulerResidual N beta rho x ∂lebesgue N) =
      2 * (∫ x in S, logPotential rho x ∂lebesgue N) -
        logMu N beta * beta * (∫ x in S, rho x ^ (beta - 1) ∂lebesgue N) -
        logEulerLambda N beta rho * (lebesgue N).real S := by
    change (∫ x in S, (2 * logPotential rho x -
      logMu N beta * beta * rho x ^ (beta - 1)) - logEulerLambda N beta rho ∂lebesgue N) = _
    rw [integral_sub hfirst hconst,
      integral_sub (hV.const_mul 2) (hpower.const_mul (logMu N beta * beta)),
      integral_const_mul, integral_const_mul, setIntegral_const]
    simp only [smul_eq_mul]
    ring
  have hslope := hmax.positive_log_variation hN hb hd hdM hS hSf hbounded hlevels
  change logMu N beta * beta * (∫ x in S, rho x ^ (beta - 1) ∂lebesgue N) -
    2 * (∫ x in S, logPotential rho x ∂lebesgue N) +
    logEulerLambda N beta rho * (lebesgue N).real S = 0 at hslope
  refine ⟨hI, ?_⟩
  rw [hIntegral]
  linear_combination -hslope

/-- Only the changed log residual is new; the actual finite positive
levels and their geometric/Archimedean proof are reused unchanged. -/
theorem IsGlobalMaximizer.logResidual_ae_zero_on_level {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    (hmeas : Measurable rho) (n : ℕ) :
    ∀ᵐ x ∂lebesgue N, x ∈ CriticalProfile.positiveLevelSet rho n →
      logEulerResidual N beta rho x = 0 := by
  let E : Set (Space N) := CriticalProfile.positiveLevelSet rho n
  have hE : MeasurableSet E := CriticalProfile.positiveLevelSet_measurable hmeas n
  have hEf : lebesgue N E ≠ ∞ := (CriticalProfile.positiveLevelSet_measure_lt_top rho n).ne
  have hd := (CriticalProfile.positiveLevelSet_level_data n).1
  have hdM := (CriticalProfile.positiveLevelSet_level_data n).2
  have hbounded : ∀ x ∈ E, ‖x‖ ≤ (n : ℝ) + 1 := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hlevels : ∀ᵐ x ∂lebesgue N, x ∈ E →
      1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
    Eventually.of_forall fun _x hx => hx.2
  have hI : IntegrableOn (logEulerResidual N beta rho) E (lebesgue N) :=
    (hmax.positive_log_residual_integral_zero hN hb hd hdM hE hEf hbounded hlevels).1
  have hzero : logEulerResidual N beta rho =ᵐ[(lebesgue N).restrict E] 0 := by
    apply hI.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hS _hSf
    have hSE : MeasurableSet (S ∩ E) := hS.inter hE
    have hSEf : lebesgue N (S ∩ E) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hEf)).ne
    have hSEbounded : ∀ x ∈ S ∩ E, ‖x‖ ≤ (n : ℝ) + 1 :=
      fun x hx => hbounded x hx.2
    have hSElevels : ∀ᵐ x ∂lebesgue N, x ∈ S ∩ E →
        1 / ((n : ℝ) + 1) ≤ rho x ∧ rho x ≤ (n : ℝ) + 1 :=
      Eventually.of_forall fun _x hx => hx.2.2
    have hz := (hmax.positive_log_residual_integral_zero hN hb hd hdM
      hSE hSEf hSEbounded hSElevels).2
    change (∫ x, logEulerResidual N beta rho x ∂((lebesgue N).restrict E).restrict S) = 0
    rw [Measure.restrict_restrict hS]
    exact hz
  exact (ae_restrict_iff' hE).mp hzero

theorem IsGlobalMaximizer.logEuler_on_positive_set_of_measurable {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    (hmeas : Measurable rho) :
    ∀ᵐ x ∂lebesgue N, 0 < rho x → logEulerResidual N beta rho x = 0 := by
  have hlevels : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      x ∈ CriticalProfile.positiveLevelSet rho n → logEulerResidual N beta rho x = 0 :=
    ae_all_iff.mpr fun n => hmax.logResidual_ae_zero_on_level hN hb hmeas n
  filter_upwards [hlevels] with x hx
  intro hxpos
  obtain ⟨n, hn⟩ := CriticalProfile.exists_mem_positiveLevelSet hxpos
  exact hx n hn

/-- Bounded zero-set tests are exhausted spatially; no unbounded
indicator log moment or extra global integrability is postulated. -/
theorem IsGlobalMaximizer.logEuler_on_zero_set_of_measurable {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    (hmeas : Measurable rho) :
    ∀ᵐ x ∂lebesgue N, rho x = 0 →
      2 * logPotential rho x - logEulerLambda N beta rho ≤ 0 := by
  let Z : ℕ → Set (Space N) := fun n =>
    Metric.closedBall 0 ((n : ℝ) + 1) ∩ {x | rho x = 0}
  let F : Profile N := fun x => logEulerLambda N beta rho - 2 * logPotential rho x
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  have hZ (n : ℕ) : MeasurableSet (Z n) :=
    measurableSet_closedBall.inter (measurableSet_eq_fun hmeas measurable_const)
  have hZf (n : ℕ) : lebesgue N (Z n) ≠ ∞ :=
    ((measure_mono (show Z n ⊆ Metric.closedBall 0 ((n : ℝ) + 1) from inter_subset_left)).trans_lt
      (isCompact_closedBall (0 : Space N) ((n : ℝ) + 1)).measure_lt_top).ne
  have hbound (n : ℕ) : ∀ x ∈ Z n, ‖x‖ ≤ (n : ℝ) + 1 := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hzero (n : ℕ) : ∀ᵐ x ∂lebesgue N, x ∈ Z n → rho x = 0 :=
    Eventually.of_forall fun _x hx => hx.2
  have hI (n : ℕ) : IntegrableOn F (Z n) (lebesgue N) :=
    (hmax.zero_log_residual_integral_nonneg hN hb (hZ n) (hZf n) (hbound n) (hzero n)).1
  have hnonneg (n : ℕ) : (0 : Profile N) ≤ᵐ[(lebesgue N).restrict (Z n)] F := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (hI n)
    intro S hS _hSf
    have hSZ : MeasurableSet (S ∩ Z n) := hS.inter (hZ n)
    have hSZf : lebesgue N (S ∩ Z n) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr (hZf n))).ne
    have hSZbound : ∀ x ∈ S ∩ Z n, ‖x‖ ≤ (n : ℝ) + 1 :=
      fun x hx => hbound n x hx.2
    have hSZzero : ∀ᵐ x ∂lebesgue N, x ∈ S ∩ Z n → rho x = 0 :=
      Eventually.of_forall fun _x hx => hx.2.2
    change 0 ≤ ∫ x, F x ∂((lebesgue N).restrict (Z n)).restrict S
    rw [Measure.restrict_restrict hS]
    exact (hmax.zero_log_residual_integral_nonneg hN hb hSZ hSZf hSZbound hSZzero).2
  have hAE : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ, x ∈ Z n → 0 ≤ F x := by
    apply ae_all_iff.mpr
    intro n
    exact (ae_restrict_iff' (hZ n)).mp (hnonneg n)
  filter_upwards [hAE] with x hx
  intro hxzero
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hxn : x ∈ Z n := by
    refine ⟨?_, hxzero⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (show ‖x‖ ≤ (n : ℝ) + 1 by linarith only [hn])
  have hxnonneg : 0 ≤ logEulerLambda N beta rho - 2 * logPotential rho x := hx n hxn
  linarith only [hxnonneg]

/-- The final positive-set source consumer has NO measurable-density
premise: actual L1 constructs the representative internally. -/
theorem IsGlobalMaximizer.logEuler_on_positive_set {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho) :
    ∀ᵐ x ∂lebesgue N, 0 < rho x → logEulerResidual N beta rho x = 0 := by
  obtain ⟨eta, hmeas, _hnn, _heta, hAE, _hraw⟩ :=
    hmax.1.exists_measurable_nonnegative_representative
  have hmeta : IsGlobalMaximizer N beta eta := hmax.congr_ae hAE
  have hpos := hmeta.logEuler_on_positive_set_of_measurable hN hb hmeas
  have hJ : logPairEnergy rho = logPairEnergy eta := logPairEnergy_congr_ae hAE
  filter_upwards [hAE, hpos] with x hx hxpos
  intro hxrho
  have hxeta : 0 < eta x := by rw [← hx]; exact hxrho
  have hres : logEulerResidual N beta rho x = logEulerResidual N beta eta x := by
    simp only [logEulerResidual, logEulerLambda, hx, hJ, logPotential_congr_ae hAE x]
  rw [hres]
  exact hxpos hxeta

/-- The full zero-set source inequality likewise uses only original
global maximality; its actual representation transport is paid. -/
theorem IsGlobalMaximizer.logEuler_on_zero_set {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho) :
    ∀ᵐ x ∂lebesgue N, rho x = 0 →
      2 * logPotential rho x - logEulerLambda N beta rho ≤ 0 := by
  obtain ⟨eta, hmeas, _hnn, _heta, hAE, _hraw⟩ :=
    hmax.1.exists_measurable_nonnegative_representative
  have hmeta : IsGlobalMaximizer N beta eta := hmax.congr_ae hAE
  have hzero := hmeta.logEuler_on_zero_set_of_measurable hN hb hmeas
  have hJ : logPairEnergy rho = logPairEnergy eta := logPairEnergy_congr_ae hAE
  filter_upwards [hAE, hzero] with x hx hxzero
  intro hxrho
  have hxeta : eta x = 0 := hx.symm.trans hxrho
  simpa only [logEulerLambda, hJ, logPotential_congr_ae hAE x] using hxzero hxeta

/-- The literal positive-part law follows from BOTH actual AE Euler
pieces and the original positive coefficient, before any height/support. -/
theorem IsGlobalMaximizer.log_positive_part_formula {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho) :
    rho =ᵐ[lebesgue N] (fun x =>
      (max 0 ((2 * logPotential rho x - logEulerLambda N beta rho) /
        (logMu N beta * beta))) ^ (1 / (beta - 1))) := by
  have hcoef : 0 < logMu N beta * beta := mul_pos (logMu_pos hN hb) (zero_lt_one.trans hb)
  have he : 0 < beta - 1 := sub_pos.mpr hb
  have hpos := hmax.logEuler_on_positive_set hN hb
  have hzero := hmax.logEuler_on_zero_set hN hb
  filter_upwards [hmax.1.nonnegative, hpos, hzero] with x hxnn hxpos hxzero
  change 0 ≤ rho x at hxnn
  by_cases hx : rho x = 0
  · have hq : (2 * logPotential rho x - logEulerLambda N beta rho) /
        (logMu N beta * beta) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hxzero hx) hcoef.le
    rw [max_eq_left hq, Real.zero_rpow (one_div_pos.mpr he).ne', hx]
  · have hxr : 0 < rho x := lt_of_le_of_ne hxnn (Ne.symm hx)
    have hres := hxpos hxr
    change 2 * logPotential rho x - logMu N beta * beta * rho x ^ (beta - 1) -
      logEulerLambda N beta rho = 0 at hres
    have hq : (2 * logPotential rho x - logEulerLambda N beta rho) /
        (logMu N beta * beta) = rho x ^ (beta - 1) := by
      apply (div_eq_iff hcoef.ne').mpr
      nlinarith only [hres]
    rw [hq, max_eq_right (Real.rpow_nonneg hxnn (beta - 1)),
      ← Real.rpow_mul hxnn, one_div, mul_inv_cancel₀ he.ne', Real.rpow_one]

end TfcTf000.CriticalLog
