import Conjectures.Tfc.Tf028.CriticalLogContinuousProfile
import Conjectures.Tfc.Tf028.CriticalLogCoreMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual far-core decay and bounded support of the log representative

F045 / TF028, original Section 4 following (4.3). The actual row
comparison first pays the logarithmic cost of a core ball. The already
proved original two moments, centered radial witness and derived height
pay positive core mass. A real exponential threshold then gives uniform
potential decay and bounded support of the same continuous representative.
No height, support, L2, positive core or decay premise is assumed.
The finite outer radius here is not yet the true positive-ball boundary.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Both actual row integrabilities precede the whole-space comparison.
The ball contribution is bounded below by the literal far logarithm. -/
theorem farLogPotential_ge_ball_mass {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) (hlog : FiniteLogMoment rho)
    (hnn : NonnegativeAE rho) {R : ℝ} (hR : 0 < R) {x : Space N}
    (hxR : 2 * R ≤ ‖x‖) (hx2 : 2 ≤ ‖x‖) :
    Real.log (‖x‖ / 2) * (∫ y in Metric.ball (0 : Space N) R, rho y ∂lebesgue N) ≤
      farLogPotential rho x := by
  let B : Set (Space N) := Metric.ball (0 : Space N) R
  let L : ℝ := Real.log (‖x‖ / 2)
  have hB : MeasurableSet B := measurableSet_ball
  have hI : Integrable (fun y : Space N => L * B.indicator rho y) (lebesgue N) :=
    (h1.indicator hB).const_mul L
  have hfar : Integrable (fun y : Space N => farLogKernel N (x - y) * rho y)
      (lebesgue N) := farLogPotential_rows h1 hlog x
  have hpoint : (fun y : Space N => L * B.indicator rho y) ≤ᵐ[lebesgue N]
      (fun y : Space N => farLogKernel N (x - y) * rho y) := by
    filter_upwards [hnn] with y hy
    have hyrho : 0 ≤ rho y := hy
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]
      have hyR : ‖y‖ < R := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hyB
      have hnorm : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have htriangle := norm_sub_norm_le x y
        linarith only [htriangle, hxR, hyR]
      have hxpos : 0 < ‖x‖ / 2 := by linarith only [hx2]
      have hkernel : L ≤ farLogKernel N (x - y) := by
        rw [farLogKernel_eq_log_max]
        exact Real.log_le_log hxpos (hnorm.trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right hkernel hyrho
    · rw [indicator_of_notMem hyB, mul_zero]
      exact mul_nonneg (farLogKernel_nonneg N (x - y)) hyrho
  have hcomparison := integral_mono_ae hI hfar hpoint
  calc
    Real.log (‖x‖ / 2) * (∫ y in Metric.ball (0 : Space N) R, rho y ∂lebesgue N) =
        ∫ y, L * B.indicator rho y ∂lebesgue N := by
      rw [integral_const_mul, integral_indicator hB]
    _ ≤ farLogPotential rho x := hcomparison

/-- The core constant is derived from the actual original class and
height of this representative, keeping every beta>1 and N>=1. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_potential_upper {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    (hrad : CenteredRadial rho) (x : Space N)
    (hxR : 2 * coreRadius N ≤ ‖x‖) (hx2 : 2 ≤ ‖x‖) :
    let eta := logContinuousRepresentative N beta rho
    let M := max 1 (logHeightBound N beta rho)
    logPotential eta x ≤ kernelRowConstant beta (nearLogKernel N) -
      coreMassConstant beta M * Real.log (‖x‖ / 2) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  let M : ℝ := max 1 (logHeightBound N beta rho)
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hdata.2.1
  have hlog : FiniteLogMoment eta := hdata.2.2.2.2.1
  have hheight : ∀ᵐ y ∂lebesgue N, eta y ≤ M :=
    Eventually.of_forall fun y => (hdata.2.2.2.1 y).2.trans (le_max_right _ _)
  have hradeta : CenteredRadial eta :=
    CenteredRadial.logContinuousRepresentative hN hb hrad hmax
  have hM : 1 ≤ M := le_max_left _ _
  have hcore : coreMassConstant beta M ≤
      ∫ y in Metric.ball (0 : Space N) (coreRadius N), eta y ∂lebesgue N :=
    DensityClass.core_mass_lower_bound hN hb hM hmeta.1 hradeta hheight
  have hL : 0 ≤ Real.log (‖x‖ / 2) := Real.log_nonneg (by linarith only [hx2])
  have h1 : Integrable eta (lebesgue N) := memLp_one_iff_integrable.mp hmeta.1.memLp_one
  have hfarCore := farLogPotential_ge_ball_mass h1 hlog hmeta.1.nonnegative
    (coreRadius_pos N) hxR hx2
  have hfar : coreMassConstant beta M * Real.log (‖x‖ / 2) ≤ farLogPotential eta x := by
    calc
      coreMassConstant beta M * Real.log (‖x‖ / 2) =
          Real.log (‖x‖ / 2) * coreMassConstant beta M := mul_comm _ _
      _ ≤ Real.log (‖x‖ / 2) *
          (∫ y in Metric.ball (0 : Space N) (coreRadius N), eta y ∂lebesgue N) :=
        mul_le_mul_of_nonneg_left hcore hL
      _ ≤ farLogPotential eta x := hfarCore
  have hnearRows := hmeta.1.near_rows_data hN hb x
  have hnear : nearLogPotential eta x ≤ kernelRowConstant beta (nearLogKernel N) :=
    (le_abs_self (nearLogPotential eta x)).trans hnearRows.2
  have hsplit : logPotential eta x = nearLogPotential eta x - farLogPotential eta x :=
    (logPotential_row_data x hnearRows.1 (farLogPotential_rows h1 hlog x)).2
  calc
    logPotential eta x = nearLogPotential eta x - farLogPotential eta x := hsplit
    _ ≤ kernelRowConstant beta (nearLogKernel N) -
        coreMassConstant beta M * Real.log (‖x‖ / 2) := sub_le_sub hnear hfar

/-- A positive exponential threshold covers every sufficiently large
point. Uniform spatial decay is a conclusion, not a captured sequence. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_potential_uniform_decay
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho) :
    ∀ L : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x : Space N, R ≤ ‖x‖ →
      logPotential (logContinuousRepresentative N beta rho) x ≤ L := by
  intro L
  let eta : Profile N := logContinuousRepresentative N beta rho
  let M : ℝ := max 1 (logHeightBound N beta rho)
  let delta : ℝ := coreMassConstant beta M
  let C : ℝ := kernelRowConstant beta (nearLogKernel N)
  have hdelta : 0 < delta := coreMassConstant_pos hb (le_max_left _ _)
  let R : ℝ := max (2 * coreRadius N) (max 2 (2 * Real.exp ((C - L) / delta)))
  have hRcore : 2 * coreRadius N ≤ R := le_max_left _ _
  have hR2 : 2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRexp : 2 * Real.exp ((C - L) / delta) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R, two_pos.trans_le hR2, ?_⟩
  intro x hx
  have hxcore : 2 * coreRadius N ≤ ‖x‖ := hRcore.trans hx
  have hx2 : 2 ≤ ‖x‖ := hR2.trans hx
  have hxexp : Real.exp ((C - L) / delta) ≤ ‖x‖ / 2 := by
    have h := hRexp.trans hx
    linarith only [h]
  have hlog : (C - L) / delta ≤ Real.log (‖x‖ / 2) := by
    have h := Real.log_le_log (Real.exp_pos ((C - L) / delta)) hxexp
    simpa only [Real.log_exp] using h
  have hscaled : C - L ≤ delta * Real.log (‖x‖ / 2) := by
    have h := (div_le_iff₀ hdelta).mp hlog
    simpa only [mul_comm] using h
  have hupper : logPotential eta x ≤ C - delta * Real.log (‖x‖ / 2) :=
    hmax.logContinuousRepresentative_potential_upper hN hb hrad x hxcore hx2
  linarith only [hupper, hscaled]

/-- The literal pointwise positive-part representative vanishes outside
a proved finite ball. The exact positive support boundary remains later. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_bounded_support
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space N, R ≤ ‖x‖ →
      logContinuousRepresentative N beta rho x = 0 := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  obtain ⟨R, hR, hpot⟩ := hmax.logContinuousRepresentative_potential_uniform_decay hN hb hrad
    (logEulerLambda N beta eta / 2)
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hformula : ∀ x : Space N, eta x =
      (max 0 ((2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta))) ^ (1 / (beta - 1)) := hdata.2.2.2.2.2
  have ha : 0 < logMu N beta * beta :=
    mul_pos (logMu_pos hN hb) (zero_lt_one.trans hb)
  have hk : 0 < 1 / (beta - 1) := one_div_pos.mpr (sub_pos.mpr hb)
  refine ⟨R, hR, ?_⟩
  intro x hx
  have hnum : 2 * logPotential eta x - logEulerLambda N beta eta ≤ 0 := by
    have h := hpot x hx
    linarith only [h]
  have hq : (2 * logPotential eta x - logEulerLambda N beta eta) /
      (logMu N beta * beta) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum ha.le
  change eta x = 0
  rw [hformula x, max_eq_left hq, Real.zero_rpow hk.ne']

end TfcTf000.CriticalLog
