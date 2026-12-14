import Conjectures.Tfc.Tf006.P2FractionalTraceGradientHeight
import Conjectures.Tfc.Tf006.P2FractionalRieszTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The genuine finite near-field derivative row and error converge

F044 / TF006. Only the unit ball is used for the constant-gradient
cancellation. A density exponent above 1-alpha makes the actual trace
row L1 there, and true scalar domination pays the near error limit.
No alpha<1 whole-space tail estimate is invoked.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def traceGradientNearError (N : ℕ) (alpha beta H y : ℝ) (z : Space N) : ℝ :=
  (Metric.ball (0 : Space N) 1).indicator
    (fun z : Space N => ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
      H * ‖z‖ ^ beta) z

/-- True finite-ball power integrability pays the exact threshold beta>1-alpha. -/
theorem traceGradient_near_power_integrable {N : ℕ} (hN : 1 ≤ N) {alpha beta : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) :
    IntegrableOn (fun z : Space N => ‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta)
      (Metric.ball 0 1) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hm : AEStronglyMeasurable (fun z : Space N =>
      ‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta) (lebesgue N) :=
    ((rieszTraceGradient_measurable N alpha).norm.mul (measurable_norm.pow measurable_const)).aestronglyMeasurable
  apply integrableOn_ball_of_norm_le_rpow
    (by simpa only [finrank_euclideanSpace_fin] using hN)
    (α := -(alpha - (N : ℝ) - 1 + beta))
    (C := rieszConstant N alpha * ((N : ℝ) - alpha))
    (by rw [finrank_euclideanSpace_fin]; linarith) _ hm
  exact Eventually.of_forall fun z => by
    have hn : 0 ≤ ‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
    rw [Real.norm_of_nonneg hn, rieszTraceGradient_norm ha haN]
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, Real.zero_rpow (show beta ≠ 0 from hb0.ne'), mul_zero,
        neg_neg, Real.zero_rpow (show alpha - (N : ℝ) - 1 + beta ≠ 0 by linarith), le_refl]
    · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [neg_neg, mul_assoc, ← Real.rpow_add hr]

/-- The actual cancelled trace gradient row is truly L1 only on the finite near ball. -/
theorem traceGradient_near_cancelled_integrable {N : ℕ} (hN : 1 ≤ N) {alpha beta H : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hH : 0 ≤ H)
    (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta) (x : Space N) :
    IntegrableOn (fun z : Space N => (rho (x - z) - rho x) • rieszTraceGradient N alpha z)
      (Metric.ball 0 1) (lebesgue N) := by
  have hm : AEStronglyMeasurable (fun z : Space N =>
      (rho (x - z) - rho x) • rieszTraceGradient N alpha z) (lebesgue N) :=
    ((hc.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable.smul
      (rieszTraceGradient_measurable N alpha).aestronglyMeasurable
  apply ((traceGradient_near_power_integrable hN ha haN hb0 hb hb1).const_mul H).mono' hm.restrict
  exact Eventually.of_forall fun z => by
    have hd := hmod (x - z) x
    rw [show (x - z) - x = -z by abel, norm_neg] at hd
    rw [norm_smul]
    calc
      _ ≤ (H * ‖z‖ ^ beta) * ‖rieszTraceGradient N alpha z‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = _ := by ring

/-- Actual positive-height near error is finite before it is integrated. -/
theorem traceGradientNearError_integrable {N : ℕ} (hN : 1 ≤ N) {alpha beta H y : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) (hH : 0 ≤ H) (hy : 0 < y) :
    Integrable (traceGradientNearError N alpha beta H y) (lebesgue N) := by
  let B : Space N → ℝ := (Metric.ball (0 : Space N) 1).indicator
    (fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
  have hB : Integrable B (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff
      (f := fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
      (μ := lebesgue N) measurableSet_ball).mpr
        ((traceGradient_near_power_integrable hN ha haN hb0 hb hb1).const_mul (2 * H))
  have hm : AEStronglyMeasurable (traceGradientNearError N alpha beta H y) (lebesgue N) := by
    unfold traceGradientNearError
    exact (((extendedRieszSpatialGradient_continuous N alpha hy).aestronglyMeasurable.sub
      (rieszTraceGradient_measurable N alpha).aestronglyMeasurable).norm.mul_const H |>.mul
        (measurable_norm.pow measurable_const).aestronglyMeasurable).indicator measurableSet_ball
  apply hB.mono' hm
  filter_upwards [ae_sub_ne_zero N hN (0 : Space N)] with z hz
  have hz0 : z ≠ 0 := by simpa only [zero_sub, neg_ne_zero] using hz
  by_cases hzball : z ∈ Metric.ball (0 : Space N) 1
  · simp only [traceGradientNearError, B, indicator_of_mem hzball]
    have hn : 0 ≤ ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ * H * ‖z‖ ^ beta :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hH) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hn]
    have hd : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
        2 * ‖rieszTraceGradient N alpha z‖ :=
      (norm_sub_le _ _).trans (by linarith [extendedRieszSpatialGradient_norm_le_trace ha haN hz0 hy])
    calc
      _ ≤ (2 * ‖rieszTraceGradient N alpha z‖) * H * ‖z‖ ^ beta :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hH) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by ring
  · simp only [traceGradientNearError, B, indicator_of_notMem hzball, norm_zero, le_refl]

/-- True dominated convergence of the complete finite near error, with no original derivative premise. -/
theorem traceGradientNearError_integral_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {alpha beta H : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) (hH : 0 ≤ H) :
    Tendsto (fun y : ℝ => ∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N)
      (𝓝[>] 0) (𝓝 0) := by
  let B : Space N → ℝ := (Metric.ball (0 : Space N) 1).indicator
    (fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
  have hB : Integrable B (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff
      (f := fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
      (μ := lebesgue N) measurableSet_ball).mpr
        ((traceGradient_near_power_integrable hN ha haN hb0 hb hb1).const_mul (2 * H))
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hm : ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (traceGradientNearError N alpha beta H y) (lebesgue N) :=
    hpos.mono fun y hy => (traceGradientNearError_integrable hN ha haN hb0 hb hb1 hH hy).aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖traceGradientNearError N alpha beta H y z‖ ≤ B z := by
    refine hpos.mono fun y hy => ?_
    filter_upwards [ae_sub_ne_zero N hN (0 : Space N)] with z hz
    have hz0 : z ≠ 0 := by simpa only [zero_sub, neg_ne_zero] using hz
    by_cases hzball : z ∈ Metric.ball (0 : Space N) 1
    · simp only [traceGradientNearError, B, indicator_of_mem hzball]
      have hn : 0 ≤ ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ * H * ‖z‖ ^ beta :=
        mul_nonneg (mul_nonneg (norm_nonneg _) hH) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg hn]
      have hd : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
          2 * ‖rieszTraceGradient N alpha z‖ :=
        (norm_sub_le _ _).trans (by linarith [extendedRieszSpatialGradient_norm_le_trace ha haN hz0 hy])
      calc
        _ ≤ (2 * ‖rieszTraceGradient N alpha z‖) * H * ‖z‖ ^ beta :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hH) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by ring
    · simp only [traceGradientNearError, B, indicator_of_notMem hzball, norm_zero, le_refl]
  have hlim : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun y : ℝ => traceGradientNearError N alpha beta H y z) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_sub_ne_zero N hN (0 : Space N)] with z hz
    have hz0 : z ≠ 0 := by simpa only [zero_sub, neg_ne_zero] using hz
    by_cases hzball : z ∈ Metric.ball (0 : Space N) 1
    · have ht := extendedRieszSpatialGradient_tendsto_trace N alpha hz0
      have hc : Tendsto (fun _ : ℝ => rieszTraceGradient N alpha z) (𝓝[>] 0)
          (𝓝 (rieszTraceGradient N alpha z)) := tendsto_const_nhds
      have hn : Tendsto (fun y : ℝ => ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖)
          (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        simpa only [sub_self, norm_zero] using (ht.sub hc).norm
      simpa only [traceGradientNearError, indicator_of_mem hzball, zero_mul] using
        (hn.mul_const H).mul_const (‖z‖ ^ beta)
    · have he : (fun y : ℝ => traceGradientNearError N alpha beta H y z) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem hzball _
      rw [he]
      exact tendsto_const_nhds
  have ht := tendsto_integral_filter_of_dominated_convergence B hm hbound hB hlim
  simpa only [integral_zero] using ht

end TfcTf000.P2Fractional
