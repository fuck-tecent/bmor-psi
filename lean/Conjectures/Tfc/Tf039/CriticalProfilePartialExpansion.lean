import Conjectures.Tfc.Tf039.CriticalProfileFarCompactness
import Conjectures.Tfc.Tf039.CriticalProfileFiniteForm
import Conjectures.Tfc.Tf039.CriticalProfilePartialRoots
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed pre-recovery limit expansion and the original logarithmic gain

F042 / TF029, Sections 4 and 6. The deficient Lm moment is NOT replaced
by one. Its fixed far majorant is derived by Fatou from the actual full-class
sequence and strong L2 capture. Finite-near DCT, the actual limit-root Riesz
pair, and the original Gamma identity then pay the genuine first-order pair
expansion. The frozen genuine restoring-denominator derivative gives the
literal source logarithmic gain for the legal two-moment trial. No expansion,
Lm recovery, compactness or maximizing-limit oracle is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The genuine fixed-profile far DCT for the actual limit before mass recovery. Its far
majorant is paid by the original sequence, without a unit Lm assertion. -/
theorem partial_limit_fixed_far_tendsto {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (h2 : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hnonnegative : NonnegativeAE rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) :
    Tendsto (fun alpha : ℝ => AlphaZero.farCorrelationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.farCorrelationIntegral 0 rho)) := by
  let a := AlphaZero.alphaZeroWindow N p
  have ha : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have hIraw := (actual_limit_far_tail_bound hN hp hclass h2 hM hnonnegative hstrong
    ha (AlphaZero.alphaZeroWindow_lt_N hN hp)
    (AlphaZero.alphaZeroWindow_lt_critical hN hp) le_rfl (le_rfl : (1 : ℝ) ≤ 1)).1
  have hI : Integrable (fun z => AlphaZero.criticalFarKernel N a z * AlphaZero.correlation rho z)
      (lebesgue N) := by simpa only [criticalTailKernel_one] using hIraw
  have hcorr : Measurable (AlphaZero.correlation rho) := (continuous_correlation h2).measurable
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z)
      (lebesgue N) := Eventually.of_forall fun alpha =>
    ((AlphaZero.criticalFarKernel_measurable N alpha).mul hcorr).aestronglyMeasurable
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z‖ ≤
        AlphaZero.criticalFarKernel N a z * AlphaZero.correlation rho z := by
    filter_upwards [hsmall] with alpha halpha
    exact Eventually.of_forall fun z => by
      have hnonneg := AlphaZero.correlation_nonneg hnonnegative z
      have hK := AlphaZero.criticalTailKernel_le_fixed (R := 1) halpha.le z
      rw [criticalTailKernel_one, criticalTailKernel_one] at hK
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_right hK hnonneg
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalFarKernel N 0 z * AlphaZero.correlation rho z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hn : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hpow := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [AlphaZero.criticalFarKernel, indicator_of_mem hz, Function.comp_def] using
        hpow.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => AlphaZero.correlation rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.correlation rho z)))
    · simp only [AlphaZero.criticalFarKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence
    (fun z => AlphaZero.criticalFarKernel N a z * AlphaZero.correlation rho z)
    hmeas hbound hI hpoint

/-- The literal Gamma first-order expansion is paid for the limiting
limit. Its Lm membership is used for original root legality, never equality. -/
theorem partial_limit_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hnonnegative : NonnegativeAE rho) (hfinite : FiniteNearForm rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) :
    Tendsto (fun alpha : ℝ =>
      (AlphaZero.pairEnergy (rieszKernel N alpha) rho rho - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho)) := by
  have hn := finite_near_tendsto hN h2 hfinite
  have hf := partial_limit_fixed_far_tendsto hN hp hclass h2 hM hnonnegative hstrong
  have hc := AlphaZero.rieszConstant_div_alpha_tendsto hN
  have hmcoef := AlphaZero.kernelMassFactor_first_order hN
  have hlim := (hmcoef.sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hresult : Tendsto (fun alpha : ℝ =>
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha -
        (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho)) := by
    convert hlim using 1
    · funext alpha
      ring
    · dsimp only [AlphaZero.criticalForm]
      rw [hM]
      ring
  have ha := AlphaZero.alphaZeroWindow_pos hN hp
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha ≤ AlphaZero.alphaZeroWindow N p :=
    ((gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  apply hresult.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with alpha halpha hwindow
  have hparams := AlphaZero.zeroParameters_isAdmissible hN hp le_rfl halpha hwindow
  have hidentity := (AlphaZero.pairEnergy_first_order_identity hN halpha
    (hwindow.trans_lt (AlphaZero.alphaZeroWindow_lt_N hN hp)) h2
    (partial_density_riesz_pair_integrable hparams hnonnegative hm h2)).2
  simpa only [hM, mul_one] using hidentity.symm

/-- The source logarithmic scale gain is the genuine first-order value of
the actual legal original two-moment quotient, not a supplied scale law. -/
theorem partial_limit_restored_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hnonnegative : NonnegativeAE rho) (hfinite : FiniteNearForm rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) :
    Tendsto (fun alpha : ℝ => (densityRestoringQuotient p rho alpha - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho -
        p * Real.log (localLq (2 / p) rho) / ((N : ℝ) * (p - 1)))) := by
  have hA : 0 < localLq (2 / p) rho :=
    partial_moment_pos (zero_lt_one.trans hp) hnonnegative hm h2 hM
  have hpair := partial_limit_pairEnergy_first_order_tendsto hN hp hclass hm h2 hM
    hnonnegative hfinite hstrong
  have hraw := AlphaZero.critical_quotient_first_order_tendsto hN hp hA
    (show (0 : ℝ) < 1 from zero_lt_one) hpair
  have hvalue : AlphaZero.criticalForm rho / 1 +
      (Real.log 1 - p * Real.log (localLq (2 / p) rho)) / ((N : ℝ) * (p - 1)) =
      AlphaZero.criticalForm rho - p * Real.log (localLq (2 / p) rho) / ((N : ℝ) * (p - 1)) := by
    rw [div_one, Real.log_one]
    ring
  rw [hvalue] at hraw
  simpa only [densityRestoringQuotient, hM] using hraw

end TfcTf000.CriticalProfile
