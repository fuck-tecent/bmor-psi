import Conjectures.Tfc.Tf010.P2FractionalDensity
import Conjectures.Tfc.Tf010.P2FractionalRieszTrace
import Conjectures.Tfc.Tf010.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf010.P2FractionalTraceC1Singular
import Conjectures.Tfc.Tf010.P2FractionalTraceGradientHeight
import Conjectures.Tfc.Tf010.P2FractionalTraceHolderBootstrap
import Conjectures.Tfc.Tf010.P2FractionalTraceWeightedIncrement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.UniformApproximation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

/-!
# The actual far raw-density gradient is finite and its trace error is uniform

F044 / TF006. This is the alpha>=1 branch's far consumer, with no subtraction
of a nonintegrable whole-space constant-density gradient. On norm(z)>=1
the true Gamma gradient is bounded and the actual height-trace error is
O(y^2). Genuine shifted density L1 pays both far rows and their integrals.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

def traceGradientFarErrorCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * (1 + ((N : ℝ) - alpha) / 2)

/-- The actual fixed Gamma far-error coefficient is positive. -/
theorem traceGradientFarErrorCoefficient_pos {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    0 < traceGradientFarErrorCoefficient N alpha := by
  unfold traceGradientFarErrorCoefficient
  exact mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN)) (by linarith)

/-- A true positive-radius mean-value estimate gives the actual operator trace error for all heights. -/
theorem extendedRieszSpatialGradient_far_trace_error {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {z : Space N} (hz : 1 ≤ ‖z‖) (y : ℝ) :
    ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
      traceGradientFarErrorCoefficient N alpha * y ^ 2 := by
  let p : ℝ := (alpha - (N : ℝ)) / 2 - 1
  have hp : p < 0 := by dsimp [p]; linarith
  have hr : 0 < ‖z‖ := by linarith
  have hb : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hr
  have hD : ∀ t ∈ Ici (‖z‖ ^ 2), HasDerivWithinAt (fun r : ℝ => r ^ p)
      (p * t ^ (p - 1)) (Ici (‖z‖ ^ 2)) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')).hasDerivWithinAt
  have hB : ∀ t ∈ Ici (‖z‖ ^ 2), ‖p * t ^ (p - 1)‖ ≤
      -p * (‖z‖ ^ 2) ^ (p - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_neg hp,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans ht) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb ht (by linarith)) (neg_nonneg.mpr hp.le)
  have hM : ‖(‖z‖ ^ 2 + y ^ 2) ^ p - (‖z‖ ^ 2) ^ p‖ ≤
      (-p * (‖z‖ ^ 2) ^ (p - 1)) * y ^ 2 := by
    have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
      (convex_Ici (‖z‖ ^ 2)) (Set.mem_Ici.mpr (le_refl (‖z‖ ^ 2 : ℝ)))
      (show ‖z‖ ^ 2 + y ^ 2 ∈ Ici (‖z‖ ^ 2) from le_add_of_nonneg_right (sq_nonneg y))
    simpa only [add_sub_cancel_left, Real.norm_of_nonneg (sq_nonneg y)] using ht
  have hEq : extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z =
      (rieszConstant N alpha * (alpha - (N : ℝ)) *
        ((‖z‖ ^ 2 + y ^ 2) ^ p - (‖z‖ ^ 2) ^ p)) • innerSL ℝ z := by
    rw [← extendedRieszSpatialGradient_trace N alpha z]
    ext v
    simp only [extendedRieszSpatialGradient, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
      zero_pow two_ne_zero, add_zero, p]
    ring
  have hn : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ =
      rieszConstant N alpha * ((N : ℝ) - alpha) *
        ‖(‖z‖ ^ 2 + y ^ 2) ^ p - (‖z‖ ^ 2) ^ p‖ * ‖z‖ := by
    rw [hEq, norm_smul, innerSL_apply_norm]
    simp only [norm_mul, Real.norm_of_nonneg (rieszConstant_pos ha haN).le,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr haN), neg_sub]
  have hpow : (‖z‖ ^ 2) ^ (p - 1) * ‖z‖ = ‖z‖ ^ (alpha - (N : ℝ) - 3) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg z)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (p - 1) = alpha - (N : ℝ) - 4 by dsimp [p]; ring]
    have he := Real.rpow_add_one hr.ne' (alpha - (N : ℝ) - 4)
    rw [show alpha - (N : ℝ) - 4 + 1 = alpha - (N : ℝ) - 3 by ring] at he
    exact he.symm
  have hsmall : ‖z‖ ^ (alpha - (N : ℝ) - 3) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      (by norm_num : (0 : ℝ) < 1) hz (by linarith : alpha - (N : ℝ) - 3 ≤ 0)
  rw [hn]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        ((-p * (‖z‖ ^ 2) ^ (p - 1)) * y ^ 2) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM
        (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)) hr.le
    _ = (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
        ((‖z‖ ^ 2) ^ (p - 1) * ‖z‖) := by
      dsimp [traceGradientFarErrorCoefficient, p]
      ring
    _ = (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
        ‖z‖ ^ (alpha - (N : ℝ) - 3) := by rw [hpow]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall
        (mul_nonneg (traceGradientFarErrorCoefficient_pos ha haN).le (sq_nonneg y))

private theorem farGradient_row_of_bound {N : ℕ} {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N)
    {G : Space N → (Space N →L[ℝ] ℝ)} (hG : AEStronglyMeasurable G (lebesgue N))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ z : Space N, 1 ≤ ‖z‖ → ‖G z‖ ≤ B) :
    IntegrableOn (fun z : Space N => rho (x - z) • G z) (Metric.ball 0 1)ᶜ (lebesgue N) ∧
      ‖∫ z in (Metric.ball (0 : Space N) 1)ᶜ, rho (x - z) • G z ∂lebesgue N‖ ≤
        B * (∫ z, ‖rho z‖ ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let F : Space N → (Space N →L[ℝ] ℝ) :=
    (Metric.ball (0 : Space N) 1)ᶜ |>.indicator (fun z : Space N => rho (x - z) • G z)
  have hscalar : Integrable (fun z : Space N => ‖rho (x - z)‖) (lebesgue N) :=
    (hrho.comp_sub_left x).norm
  have hm : AEStronglyMeasurable F (lebesgue N) :=
    ((hrho.comp_sub_left x).aestronglyMeasurable.smul hG).indicator measurableSet_ball.compl
  have hn : ∀ z : Space N, ‖F z‖ ≤ B * ‖rho (x - z)‖ := by
    intro z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hz1 : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      dsimp only [F]
      rw [indicator_of_mem hz, norm_smul]
      exact (mul_le_mul_of_nonneg_left (hbound z hz1) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [F, indicator_of_notMem hz, norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
  have hF : Integrable F (lebesgue N) :=
    (hscalar.const_mul B).mono' hm (Eventually.of_forall hn)
  refine ⟨(MeasureTheory.integrable_indicator_iff
    (f := fun z : Space N => rho (x - z) • G z) (μ := lebesgue N) measurableSet_ball.compl).mp hF, ?_⟩
  rw [← integral_indicator measurableSet_ball.compl]
  calc
    ‖∫ z, F z ∂lebesgue N‖ ≤ ∫ z, B * ‖rho (x - z)‖ ∂lebesgue N :=
      norm_integral_le_of_norm_le (hscalar.const_mul B) (Eventually.of_forall hn)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => B * t) (MeasureTheory.integral_sub_left_eq_self
        (fun z : Space N => ‖rho z‖) (lebesgue N) x)

/-- The true far trace row is L1 from shifted actual density L1, for every allowed alpha. -/
theorem traceGradient_far_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) :
    IntegrableOn (fun z : Space N => rho (x - z) • rieszTraceGradient N alpha z)
      (Metric.ball 0 1)ᶜ (lebesgue N) := by
  refine (farGradient_row_of_bound hrho x (rieszTraceGradient_measurable N alpha).aestronglyMeasurable
    (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le) ?_).1
  intro z hz
  rw [rieszTraceGradient_norm ha haN]
  have hp : ‖z‖ ^ (alpha - (N : ℝ) - 1) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      (by norm_num : (0 : ℝ) < 1) hz (by linarith : alpha - (N : ℝ) - 1 ≤ 0)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
    (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)

/-- Actual far error L1 and finite integral bound are uniform in the spatial point. -/
theorem farHeightGradient_trace_error_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : Space N => rho (x - z) •
      (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z))
        (Metric.ball 0 1)ᶜ (lebesgue N) ∧
      ‖∫ z in (Metric.ball (0 : Space N) 1)ᶜ, rho (x - z) •
        (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) ∂lebesgue N‖ ≤
          (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
            (∫ z, ‖rho z‖ ∂lebesgue N) := by
  have hm : AEStronglyMeasurable (fun z : Space N =>
      extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) (lebesgue N) :=
    (extendedRieszSpatialGradient_continuous N alpha hy).aestronglyMeasurable.sub
      (rieszTraceGradient_measurable N alpha).aestronglyMeasurable
  exact farGradient_row_of_bound hrho x hm
    (mul_nonneg (traceGradientFarErrorCoefficient_pos ha haN).le (sq_nonneg y))
    (fun z hz => extendedRieszSpatialGradient_far_trace_error ha haN hz y)

end TfcTf000.P2Fractional
end
end


section

/-!
# A genuine localized trace derivative and its uniform positive-height limit

F044 / TF006. Constant-gradient cancellation stays inside the finite unit
ball. The far row keeps the actual L1 density. Every near/far integral is
paid before subtraction, and the true positive-height derivative is then
identified with these two finite pieces. No alpha<1 global-tail lemma is
used and no original trace derivative is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def localizedTraceGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  (∫ z in Metric.ball (0 : Space N) 1,
    (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N) +
  ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
    rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N

def localizedHeightGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (y : ℝ) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  (∫ z in Metric.ball (0 : Space N) 1,
    (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) +
  ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
    rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N

/-- Finite ball cancellation and true raw-density L1 identify the actual derivative. -/
theorem rieszExtension_localized_hasFDerivAt {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y)
        (Metric.ball 0 1) (lebesgue N) ∧
    HasFDerivAt (fun v : Space N => rieszExtension alpha rho v y)
      (localizedHeightGradient N alpha rho y x) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hf : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (lebesgue N) := by
    apply (hraw.comp_sub_left x).congr
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [show x - (x - z) = z by abel]
  have hG := extendedRieszSpatialGradient_finite_ball_cancellation N alpha hy 1
  have hconst : IntegrableOn (fun z : Space N => rho x • extendedRieszSpatialGradient N alpha z y)
      (Metric.ball 0 1) (lebesgue N) := MeasureTheory.Integrable.fun_smul (rho x) hG.1
  have hcancel : IntegrableOn (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y)
        (Metric.ball 0 1) (lebesgue N) := by
    apply (hf.integrableOn.sub hconst).congr
    exact Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]
      exact (sub_smul (rho (x - z)) (rho x) (extendedRieszSpatialGradient N alpha z y)).symm
  have htransform : (∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N) =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha (x - (x - z)) y ∂lebesgue N :=
        (integral_sub_left_eq_self
          (fun z : Space N => rho z • extendedRieszSpatialGradient N alpha (x - z) y)
          (lebesgue N) x).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [show x - (x - z) = z by abel])
  have hnear : (∫ z in Metric.ball (0 : Space N) 1,
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) =
      ∫ z in Metric.ball (0 : Space N) 1,
        rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z in Metric.ball (0 : Space N) 1,
          (rho (x - z) • extendedRieszSpatialGradient N alpha z y -
            rho x • extendedRieszSpatialGradient N alpha z y) ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall fun z => sub_smul _ _ _)
      _ = (∫ z in Metric.ball (0 : Space N) 1,
          rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in Metric.ball (0 : Space N) 1,
            rho x • extendedRieszSpatialGradient N alpha z y ∂lebesgue N :=
        integral_sub hf.integrableOn hconst
      _ = _ := by rw [integral_smul, hG.2, smul_zero, sub_zero]
  have he : localizedHeightGradient N alpha rho y x =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    unfold localizedHeightGradient
    rw [hnear]
    exact integral_add_compl measurableSet_ball hf
  exact ⟨hcancel, (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).congr_fderiv
    (htransform.trans he.symm)⟩

/-- Every finite near/far row is paid before this actual spatially uniform error bound. -/
theorem localizedHeightGradient_error_bound {N : ℕ} (hN : 1 ≤ N) {alpha beta H : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hH : 0 ≤ H) (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖localizedHeightGradient N alpha rho y x - localizedTraceGradient N alpha rho x‖ ≤
      (∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N) +
        (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
          (∫ z, ‖rho z‖ ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have htnear := traceGradient_near_cancelled_integrable hN ha haN hb0 hb hb1 hc hH hmod x
  have hhnear := (rieszExtension_localized_hasFDerivAt ha haN hrho x hy).1
  have hnear : ‖(∫ z in Metric.ball (0 : Space N) 1,
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
      ∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N‖ ≤
      ∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N := by
    rw [← integral_sub hhnear htnear, ← integral_indicator measurableSet_ball]
    apply norm_integral_le_of_norm_le
      (traceGradientNearError_integrable hN ha haN hb0 hb hb1 hH hy)
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ Metric.ball (0 : Space N) 1
      · simp only [traceGradientNearError, indicator_of_mem hz, Pi.sub_apply]
        have hs : (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y -
            (rho (x - z) - rho x) • rieszTraceGradient N alpha z =
            (rho (x - z) - rho x) •
              (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) := by
          ext v
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
          ring
        rw [hs, norm_smul]
        have hm := hmod (x - z) x
        rw [show (x - z) - x = -z by abel, norm_neg] at hm
        calc
          _ ≤ (H * ‖z‖ ^ beta) *
              ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ :=
            mul_le_mul_of_nonneg_right hm (norm_nonneg _)
          _ = _ := by ring
      · simp only [traceGradientNearError, indicator_of_notMem hz, norm_zero, le_refl]
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hhfar : IntegrableOn (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (Metric.ball 0 1)ᶜ (lebesgue N) := by
    have hh : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
        (lebesgue N) := by
      apply (hraw.comp_sub_left x).congr
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [show x - (x - z) = z by abel]
    exact hh.integrableOn
  have htfar := traceGradient_far_row_integrable ha haN hrho x
  have hefar : ((∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
      rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
      ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N) =
      ∫ z in (Metric.ball (0 : Space N) 1)ᶜ, rho (x - z) •
        (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) ∂lebesgue N := by
    rw [← integral_sub hhfar htfar]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
  have hfar := (farHeightGradient_trace_error_bound ha haN hrho x hy).2
  unfold localizedHeightGradient localizedTraceGradient
  calc
    _ = ‖((∫ z in Metric.ball (0 : Space N) 1,
          (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in Metric.ball (0 : Space N) 1,
            (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N) +
        ((∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
          rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
            rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hnear (by rw [hefar]; exact hfar))

/-- The genuine localized derivative limit is uniform for every density with a paid modulus. -/
theorem localizedHeightGradient_tendstoUniformly {N : ℕ} (hN : 1 ≤ N) {alpha beta : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hmod : HasUniformPowerModulus rho beta) :
    TendstoUniformly (localizedHeightGradient N alpha rho) (localizedTraceGradient N alpha rho)
      (𝓝[>] 0) := by
  obtain ⟨H, hH, hm⟩ := hmod
  have hnear := traceGradientNearError_integral_tendsto_zero hN ha haN hb0 hb hb1 hH
  have hcont : Continuous (fun y : ℝ =>
      (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
        (∫ z, ‖rho z‖ ∂lebesgue N)) :=
    (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
  have hfar : Tendsto (fun y : ℝ => (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
      (∫ z, ‖rho z‖ ∂lebesgue N)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htotal : Tendsto (fun y : ℝ =>
      (∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N) +
        (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
          (∫ z, ‖rho z‖ ∂lebesgue N)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using hnear.add hfar
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  have hsmall := htotal.eventually (gt_mem_nhds hepsilon)
  filter_upwards [hpos, hsmall] with y hy hsmall
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (localizedHeightGradient_error_bound hN ha haN hb0 hb hb1 hc hrho hH hm x hy).trans_lt hsmall

end TfcTf000.P2Fractional
end
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# A genuine bounded-radius comparison of Riesz kernel increments

F044 / TF006. This local estimate is used for the alpha>=1 trace branch.
It compares the actual alpha increment to a lower-exponent increment only
when both positive radii are bounded. The true Gamma ratio is retained.
Neither a globally L1 alpha>=1 increment nor original regularity is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def traceBoundedIncrementCoefficient (N : ℕ) (alpha gamma R : ℝ) : ℝ :=
  rieszConstant N alpha / rieszConstant N gamma *
    ((alpha - (N : ℝ)) / (gamma - (N : ℝ))) *
      (R ^ (gamma - (N : ℝ))) ^
        ((alpha - (N : ℝ)) / (gamma - (N : ℝ)) - 1)

private theorem rpow_increment_le_lower_power {a p R r s : ℝ}
    (hp : p < 0) (ha : a < 0) (hpa : p < a) (hR : 0 < R)
    (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R) :
    ‖s ^ a - r ^ a‖ ≤
      ((a / p) * (R ^ p) ^ (a / p - 1)) * ‖s ^ p - r ^ p‖ := by
  let d : ℝ := a / p
  let b : ℝ := R ^ p
  have hd : 0 < d := div_pos_of_neg_of_neg ha hp
  have he : d * p = a := div_mul_cancel₀ _ hp.ne
  have hd1 : d < 1 := by nlinarith
  have hb : 0 < b := Real.rpow_pos_of_pos hR _
  have hrd : b ≤ r ^ p := Real.rpow_le_rpow_of_nonpos hr hrR hp.le
  have hsd : b ≤ s ^ p := Real.rpow_le_rpow_of_nonpos hs hsR hp.le
  have hD : ∀ t ∈ Ici b, HasDerivWithinAt (fun z : ℝ => z ^ d)
      (d * t ^ (d - 1)) (Ici b) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')).hasDerivWithinAt
  have hB : ∀ t ∈ Ici b, ‖d * t ^ (d - 1)‖ ≤ d * b ^ (d - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg hd.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans ht) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb ht (by linarith)) hd.le
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_Ici b) hrd hsd
  have hpd : p * d = a := (mul_comm p d).trans he
  have hrpow : (r ^ p) ^ d = r ^ a := by
    rw [← Real.rpow_mul hr.le, hpd]
  have hspow : (s ^ p) ^ d = s ^ a := by
    rw [← Real.rpow_mul hs.le, hpd]
  simpa only [hrpow, hspow, d, b] using hM

/-- The comparison coefficient uses the actual fixed Gamma normalization. -/
theorem traceBoundedIncrementCoefficient_pos {N : ℕ} {alpha gamma R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) (hR : 0 < R) :
    0 < traceBoundedIncrementCoefficient N alpha gamma R := by
  unfold traceBoundedIncrementCoefficient
  exact mul_pos
    (mul_pos (div_pos (rieszConstant_pos ha haN) (rieszConstant_pos hg hgN))
      (div_pos_of_neg_of_neg (by linarith) (by linarith)))
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hR _) _)

/-- This is a bounded-radius estimate, including the actual Gamma ratio, not a false global tail bound. -/
theorem rieszKernelIncrement_bounded_by_lower_exponent {N : ℕ} {alpha gamma R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hga : gamma < alpha) (hR : 0 < R)
    {h z : Space N} (hz : z ≠ 0) (hzh : z + h ≠ 0)
    (hzR : ‖z‖ ≤ R) (hzhR : ‖z + h‖ ≤ R) :
    ‖rieszKernelIncrement N alpha h z‖ ≤
      traceBoundedIncrementCoefficient N alpha gamma R *
        ‖rieszKernelIncrement N gamma h z‖ := by
  have hgN : gamma < (N : ℝ) := hga.trans haN
  have hcA := rieszConstant_pos ha haN
  have hcG := rieszConstant_pos hg hgN
  have hM := rpow_increment_le_lower_power
    (show gamma - (N : ℝ) < 0 by linarith)
    (show alpha - (N : ℝ) < 0 by linarith)
    (show gamma - (N : ℝ) < alpha - (N : ℝ) by linarith)
    hR (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hzh) hzR hzhR
  have hA : ‖rieszKernelIncrement N alpha h z‖ = rieszConstant N alpha *
      ‖‖z + h‖ ^ (alpha - (N : ℝ)) - ‖z‖ ^ (alpha - (N : ℝ))‖ := by
    unfold rieszKernelIncrement
    rw [rieszKernel_eq_of_ne_zero N alpha hzh, rieszKernel_eq_of_ne_zero N alpha hz,
      ← mul_sub, norm_mul, Real.norm_of_nonneg hcA.le]
  have hG : ‖rieszKernelIncrement N gamma h z‖ = rieszConstant N gamma *
      ‖‖z + h‖ ^ (gamma - (N : ℝ)) - ‖z‖ ^ (gamma - (N : ℝ))‖ := by
    unfold rieszKernelIncrement
    rw [rieszKernel_eq_of_ne_zero N gamma hzh, rieszKernel_eq_of_ne_zero N gamma hz,
      ← mul_sub, norm_mul, Real.norm_of_nonneg hcG.le]
  rw [hA, hG]
  calc
    _ ≤ rieszConstant N alpha *
        (((alpha - (N : ℝ)) / (gamma - (N : ℝ)) *
          (R ^ (gamma - (N : ℝ))) ^
            ((alpha - (N : ℝ)) / (gamma - (N : ℝ)) - 1)) *
          ‖‖z + h‖ ^ (gamma - (N : ℝ)) - ‖z‖ ^ (gamma - (N : ℝ))‖) :=
      mul_le_mul_of_nonneg_left hM hcA.le
    _ = _ := by
      unfold traceBoundedIncrementCoefficient
      field_simp [hcG.ne']
      <;> ring

end TfcTf000.P2Fractional
end
end


section

/-!
# The actual compact original density pays a positive Holder exponent at alpha>=1

F044 / TF006. True finite original potential rows are subtracted first.
Compact density restricts both distances in the bounded increment comparison.
A lower-exponent actual whole-space L1 estimate gives the local modulus.
The genuine original nonlinear relation and exterior zero density then give
a global density modulus. No Holder or C1 input is assumed of a ground.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalPositiveInverse

/-- Conditional compact-density producer; the original consumer below pays every row and support input. -/
theorem compactDensity_potential_power_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha gamma R L K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hg1 : gamma < 1) (hga : gamma < alpha)
    (hR : 0 < R) (hL : 0 ≤ L) (hK : 0 ≤ K) {rho : Profile N}
    (hbound : ∀ z, ‖rho z‖ ≤ K) (hzero : ∀ z, R ≤ ‖z‖ → rho z = 0)
    (hrow : ∀ x, Integrable (fun z => rieszKernel N alpha (x - z) * rho z) (lebesgue N))
    {x y : Space N} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖(∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N) -
      (∫ z, rieszKernel N alpha (y - z) * rho z ∂lebesgue N)‖ ≤
      (K * traceBoundedIncrementCoefficient N alpha gamma (L + R) *
        traceWeightedIncrementCoefficient N gamma 0) * ‖x - y‖ ^ gamma := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hgN : gamma < (N : ℝ) := hga.trans haN
  have hLR : 0 < L + R := add_pos_of_nonneg_of_pos hL hR
  let C : ℝ := traceBoundedIncrementCoefficient N alpha gamma (L + R)
  have hC : 0 ≤ C := (traceBoundedIncrementCoefficient_pos ha haN hg hgN hLR).le
  have hW := (weightedRieszKernelIncrement_finite_bound hN hg hgN
    (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa only [add_zero] using hg1)).2 (x - y)
  have hI : Integrable (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖)
      (lebesgue N) := by
    have hfun : weightedRieszKernelIncrement N gamma 0 (x - y) =
        (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖) := by
      funext v
      simp only [weightedRieszKernelIncrement, Real.rpow_zero, mul_one]
    have hI0 := hW.1
    rw [hfun] at hI0
    exact hI0
  have hB : Integrable (fun z : Space N =>
      (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) (lebesgue N) :=
    (hI.comp_sub_left y).const_mul (K * C)
  have hneqx := ae_sub_ne_zero N hN x
  have hneqy := ae_sub_ne_zero N hN y
  have hnorm : ∀ᵐ z ∂lebesgue N,
      ‖(rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)) * rho z‖ ≤
        (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ := by
    filter_upwards [hneqx, hneqy] with z hzx hzy
    by_cases hz : rho z = 0
    · rw [hz, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hK hC) (norm_nonneg _)
    · have hzR : ‖z‖ < R := lt_of_not_ge fun hn => hz (hzero z hn)
      have hxR : ‖x - z‖ ≤ L + R := (norm_sub_le x z).trans (by linarith)
      have hyR : ‖y - z‖ ≤ L + R := (norm_sub_le y z).trans (by linarith)
      have he : (y - z) + (x - y) = x - z := by abel
      have hd := rieszKernelIncrement_bounded_by_lower_exponent (h := x - y) (z := y - z) ha haN hg hga hLR hzy
        (by rwa [he]) hyR (by rwa [he])
      have hn : ‖rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)‖ ≤
          C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ := by
        simpa only [rieszKernelIncrement, he, C] using hd
      rw [norm_mul]
      calc
        _ ≤ (C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) * ‖rho z‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
        _ ≤ (C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) * K :=
          mul_le_mul_of_nonneg_left (hbound z) (mul_nonneg hC (norm_nonneg _))
        _ = _ := by ring
  have heq : (∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N) -
      (∫ z, rieszKernel N alpha (y - z) * rho z ∂lebesgue N) =
      ∫ z, (rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)) * rho z ∂lebesgue N := by
    rw [← integral_sub (hrow x) (hrow y)]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
  rw [heq]
  have hlow : (∫ v, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N) ≤
      traceWeightedIncrementCoefficient N gamma 0 * ‖x - y‖ ^ gamma := by
    simpa only [weightedRieszKernelIncrement, Real.rpow_zero, mul_one, add_zero] using hW.2
  calc
    _ ≤ ∫ z, (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ ∂lebesgue N :=
      norm_integral_le_of_norm_le hB hnorm
    _ = (K * C) * (∫ v, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N) := by
      have hr : (∫ z : Space N, ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ ∂lebesgue N) =
          ∫ v : Space N, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N :=
        MeasureTheory.integral_sub_left_eq_self
          (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖) (lebesgue N) y
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => (K * C) * t) hr
    _ ≤ (K * C) * (traceWeightedIncrementCoefficient N gamma 0 * ‖x - y‖ ^ gamma) :=
      mul_le_mul_of_nonneg_left hlow (mul_nonneg hK hC)
    _ = _ := by dsimp only [C]; ring

/-- Every original alpha>=1 ground has a true local half-power potential modulus. -/
theorem ground_potential_halfPower_on_ball {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space params.N, ‖x‖ ≤ L → ‖y‖ ≤ L →
      ‖potential params u x - potential params u y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hR : 0 < w.supportRadius := (ground_support_p_eq_two w hu hp.p_eq_two).1
  have hgN : (1 / 2 : ℝ) < (params.N : ℝ) := by linarith [hp.isAdmissible.alpha_lt_N]
  let C : ℝ := K * traceBoundedIncrementCoefficient params.N params.alpha (1 / 2) (L + w.supportRadius) *
    traceWeightedIncrementCoefficient params.N (1 / 2) 0
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hK
    (traceBoundedIncrementCoefficient_pos hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (by norm_num : (0 : ℝ) < 1 / 2) hgN (by linarith)).le)
    (weightedRieszKernelIncrement_finite_bound hp.1 (by norm_num : (0 : ℝ) < 1 / 2) hgN
      (show (0 : ℝ) ≤ 0 from le_rfl) (by norm_num : (1 / 2 : ℝ) + 0 < 1)).1.le
  refine ⟨C, hC, fun x y hx hy => ?_⟩
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two x,
    ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two y]
  exact compactDensity_potential_power_bound hp.1 hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by linarith)
    hR hL hK hbound (fun z hz => plasmaDensity_zero_exterior w hz)
    (ground_potential_row_plasmaDensity w hu hp.p_eq_two) hx hy

/-- Actual compact support and the nonlinear equation pay a global density Holder input at alpha=1 and alpha>1. -/
theorem ground_plasmaDensity_halfPower_modulus {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    HasUniformPowerModulus (plasmaDensity (params := params) w) (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  obtain ⟨L, hL, hnonlin⟩ := ground_plasmaDensity_modulus_bound hp w hu
  have hR : 0 < w.supportRadius := (ground_support_p_eq_two w hu hp.p_eq_two).1
  obtain ⟨C, hC, hpotential⟩ := ground_potential_halfPower_on_ball hp w hu ha1
    (L := w.supportRadius + 1) (by linarith)
  refine ⟨L * C + 2 * K, by positivity, fun x y => ?_⟩
  by_cases hlarge : 1 ≤ ‖x - y‖
  · calc
      _ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith [hbound x, hbound y])
      _ ≤ (2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow hlarge (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by linarith : 0 ≤ 2 * K)
      _ ≤ (L * C + 2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hsmall : ‖x - y‖ < 1 := lt_of_not_ge hlarge
    by_cases hboth : w.supportRadius ≤ ‖x‖ ∧ w.supportRadius ≤ ‖y‖
    · rw [plasmaDensity_zero_exterior w hboth.1, plasmaDensity_zero_exterior w hboth.2,
        sub_self, norm_zero]
      positivity
    · have hballs : ‖x‖ ≤ w.supportRadius + 1 ∧ ‖y‖ ≤ w.supportRadius + 1 := by
        by_cases hxR : w.supportRadius ≤ ‖x‖
        · have hyR : ‖y‖ < w.supportRadius := lt_of_not_ge fun hyR => hboth ⟨hxR, hyR⟩
          have hxnorm := norm_add_le (x - y) y
          rw [sub_add_cancel] at hxnorm
          constructor <;> linarith
        · have hxR' : ‖x‖ < w.supportRadius := lt_of_not_ge hxR
          have hynorm := norm_add_le (y - x) x
          rw [sub_add_cancel, norm_sub_rev] at hynorm
          constructor <;> linarith
      calc
        _ ≤ L * ‖potential params u x - potential params u y‖ := hnonlin x y
        _ ≤ L * (C * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpotential x y hballs.1 hballs.2) hL.le
        _ = (L * C) * ‖x - y‖ ^ (1 / 2 : ℝ) := by ring
        _ ≤ (L * C + 2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end TfcTf000.P2Fractional
end
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual original potential C1 at alpha=1 and alpha>1, then the full slice

F044 / TF006. The previously derived original density half-power modulus
pays the finite-ball cancellation threshold. Actual raw-density far L1
and pointwise Riesz trace then pay the genuine uniform derivative limit.
No original density Holder or trace derivative is a theorem premise.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem ground_localizedGradient_tendstoUniformly {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    TendstoUniformly (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w))
      (localizedTraceGradient params.N params.alpha (plasmaDensity (params := params) w)) (𝓝[>] 0) := by
  exact localizedHeightGradient_tendstoUniformly hp.1 hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith : 1 - params.alpha < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    (plasmaDensity_continuous w hu hp.p_eq_two) (plasmaDensity_integrable w hu hp.p_eq_two)
    (ground_plasmaDensity_halfPower_modulus hp w hu ha1)

/-- The actual original derivative for alpha>=1, including the free boundary and origin. -/
theorem ground_potential_hasFDerivAt_localized {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) (x : Space params.N) :
    HasFDerivAt (potential params u)
      (localizedTraceGradient params.N params.alpha (plasmaDensity (params := params) w) x) x := by
  have hU := ground_localizedGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hD : ∀ᶠ p : ℝ × Space params.N in (𝓝[>] 0) ×ˢ 𝓝 x,
      HasFDerivAt (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v p.1)
        (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) p.1 p.2) p.2 := by
    have htrue : ∀ᶠ v : Space params.N in 𝓝 x, True := Eventually.of_forall fun _ => True.intro
    exact (hpos.prod_mk htrue).mono fun p hp' =>
      (rieszExtension_localized_hasFDerivAt hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) p.2 hp'.1).2
  have htrace : ∀ᶠ v : Space params.N in 𝓝 x,
      Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) v y)
        (𝓝[>] 0) (𝓝 (potential params u v)) :=
    Eventually.of_forall fun v => ground_rieszExtension_tendsto_potential w hu hp.p_eq_two v
  exact hasFDerivAt_of_tendstoUniformlyOnFilter
    (hU.tendstoUniformlyOnFilter.mono_right le_top) hD htrace

/-- Original alpha>=1 global C1 follows from actual continuous positive-height derivatives. -/
theorem ground_potential_contDiff_one_localized {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    ContDiff ℝ 1 (potential params u) := by
  have hU := ground_localizedGradient_tendstoUniformly hp w hu ha1
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hc : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Continuous (localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y) := by
    refine hpos.mono fun y hy => ?_
    have he : (fderiv ℝ (fun v : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) v y)) =
        localizedHeightGradient params.N params.alpha (plasmaDensity (params := params) w) y := by
      funext v
      exact (rieszExtension_localized_hasFDerivAt hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).2.fderiv
    rw [← he]
    exact continuous_iff_continuousAt.mpr fun v =>
      (rieszExtension_fderiv_hasFDerivAt_spatial hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
        (plasmaDensity_integrable w hu hp.p_eq_two) v hy).continuousAt
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, hU.continuous hc.frequently, ?_⟩
  intro x
  exact ground_potential_hasFDerivAt_localized hp w hu ha1 x

/-- Every original TF006 ground has global C1 potential, across the entire original alpha range. -/
theorem ground_potential_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : ContDiff ℝ 1 (potential params u) := by
  by_cases ha1 : params.alpha < 1
  · exact ground_potential_contDiff_one_singular hp w hu ha1
  · exact ground_potential_contDiff_one_localized hp w hu (le_of_not_gt ha1)

end TfcTf000.P2Fractional
end
end


section

/-!
# The actual compact original plasma source is C1

F044 / TF006, original consumer Section 6. The strictly superlinear
positive-part power has a genuine derivative at its zero threshold.
Composition with the already paid original potential C1 result therefore
pays C1 and bounded derivative of the actual compact plasma density.
No regularity of the original source is a theorem premise.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaNonlinearity (kappa : ℝ) (t : ℝ) : ℝ :=
  max t 0 ^ kappa

private theorem plasmaNonlinearity_hasDerivAt_nonzero {kappa x : ℝ}
    (hk : 1 < kappa) (hx : x ≠ 0) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  by_cases hxp : 0 < x
  · have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun t : ℝ => t ^ kappa) := by
      filter_upwards [Ioi_mem_nhds hxp] with t ht
      have htpos : (0 : ℝ) < t := Set.mem_Ioi.mp ht
      simp only [plasmaNonlinearity, max_eq_left htpos.le]
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := kappa) (Or.inl hx)).congr_of_eventuallyEq he
    simpa only [max_eq_left hxp.le] using hd
  · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    have he : plasmaNonlinearity kappa =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hxn] with t ht
      have htneg : t < (0 : ℝ) := Set.mem_Iio.mp ht
      simp only [plasmaNonlinearity, max_eq_right htneg.le,
        Real.zero_rpow (by linarith : kappa ≠ 0)]
    have hd := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
    simpa only [max_eq_right hxn.le, Real.zero_rpow (by linarith : kappa - 1 ≠ 0),
      mul_zero] using hd

/-- The literal positive-part nonlinearity has a genuine derivative even at zero. -/
theorem plasmaNonlinearity_hasDerivAt {kappa : ℝ} (hk : 1 < kappa) (x : ℝ) :
    HasDerivAt (plasmaNonlinearity kappa) (kappa * max x 0 ^ (kappa - 1)) x := by
  have hc : Continuous (plasmaNonlinearity kappa) := by
    exact (continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa))
  have hD : Continuous (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))
  exact hasDerivAt_of_hasDerivAt_of_ne' (x := 0)
    (fun t ht => plasmaNonlinearity_hasDerivAt_nonzero hk ht)
    hc.continuousAt hD.continuousAt x

/-- Strictly superlinear positive-part power is globally C1, including its threshold. -/
theorem plasmaNonlinearity_contDiff_one {kappa : ℝ} (hk : 1 < kappa) :
    ContDiff ℝ 1 (plasmaNonlinearity kappa) := by
  have hderiv : deriv (plasmaNonlinearity kappa) =
      (fun t : ℝ => kappa * max t 0 ^ (kappa - 1)) := by
    funext t
    exact (plasmaNonlinearity_hasDerivAt hk t).deriv
  refine contDiff_one_iff_deriv.mpr ⟨fun t =>
    (plasmaNonlinearity_hasDerivAt hk t).differentiableAt, ?_⟩
  rw [hderiv]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))

/-- Every original ground has a genuine compact C1 source across its free boundary. -/
theorem ground_plasmaDensity_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : ContDiff ℝ 1 (plasmaDensity (params := params) w) := by
  have hV : ContDiff ℝ 1 (fun x : Space params.N => potential params u x - 1) :=
    (ground_potential_contDiff_one hp w hu).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  have hc := (plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hV
  have he : (plasmaNonlinearity (plasmaExponent params.q) ∘
      (fun x : Space params.N => potential params u x - 1)) =
      plasmaDensity (params := params) w := by
    funext x
    exact (plasmaDensity_eq_positivePart w hu hp.p_eq_two x).symm
  rw [he] at hc
  exact hc

/-- The actual compact source's continuous Frechet derivative has a global finite bound. -/
theorem ground_plasmaDensity_fderiv_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (plasmaDensity (params := params) w) x‖ ≤ C := by
  have hc := ground_plasmaDensity_contDiff_one hp w hu
  have hcompact : HasCompactSupport (fderiv ℝ (plasmaDensity (params := params) w)) :=
    (plasmaDensity_hasCompactSupport (params := params) w).fderiv ℝ
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  exact ⟨C, (norm_nonneg (fderiv ℝ (plasmaDensity (params := params) w) 0)).trans (hC 0), hC⟩

/-- The actual original compact source is globally Lipschitz; no input modulus is assumed. -/
theorem ground_plasmaDensity_lipschitz {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space params.N,
      ‖plasmaDensity (params := params) w x - plasmaDensity (params := params) w y‖ ≤
        C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (plasmaDensity_hasCompactSupport (params := params) w)
    (ground_plasmaDensity_contDiff_one hp w hu) one_ne_zero
  refine ⟨(C : ℝ), C.property, fun x y => ?_⟩
  simpa only [dist_eq_norm] using hC.dist_le_mul x y

end TfcTf000.P2Fractional
end
end


section

/-!
# The real threshold and actual compact signed Jacobi source

F046 / TF009, kernel-map Sections1-2. The already proved generic positive-part
C1 theorem is composed with the genuine shift by1. The actual original p=2
threshold/exterior theorem pays compactness of Fprime(V)*Z for EVERY continuous
signed variation. These are real signed-representation inputs, not a kernel,
Fredholm inverse, common-radius or original capture premise.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2NearNewtonScalar

open TfcTf000.P2Fractional TfcTf000.RadialBoundary

/-- Literal source threshold, including every real negative trial level. -/
def threshold (q t : ℝ) : ℝ :=
  plasmaNonlinearity (plasmaExponent q) (t-1)

/-- Literal real derivative, genuinely zero at and below the moving threshold. -/
def thresholdDerivative (q t : ℝ) : ℝ :=
  plasmaExponent q * max (t-1) 0 ^ (plasmaExponent q-1)

/-- The physical signed source, with no positivity hypothesis on Z. -/
def signedDensity {N : ℕ} (q : ℝ) (V Z : Profile N) : Profile N :=
  fun x => thresholdDerivative q (V x) * Z x

private theorem exponent_gt_one {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) :
    1 < plasmaExponent q := by
  unfold plasmaExponent
  apply (lt_div_iff₀ (sub_pos.mpr hq)).2
  linarith

theorem threshold_eq (q t : ℝ) :
    threshold q t = max (t-1) 0 ^ plasmaExponent q := rfl

/-- Generic foreign C1 is reused only at its actual k>1 input. -/
theorem threshold_hasDerivAt {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) (t : ℝ) :
    HasDerivAt (threshold q) (thresholdDerivative q t) t := by
  have hd := (plasmaNonlinearity_hasDerivAt (exponent_gt_one hq hqUpper) (t-1)).comp t
    ((hasDerivAt_id t).sub_const 1)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := hd.hasFDerivAt.isLittleOTVS
  exact hrem.congr_left fun a => by
    simp only [threshold, thresholdDerivative, Function.comp_def, id_eq, mul_one,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem threshold_contDiff_one {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) :
    ContDiff ℝ 1 (threshold q) := by
  have hc : ContDiff ℝ 1 (fun x : ℝ => plasmaNonlinearity (plasmaExponent q) (x-1)) := by
    simpa only [Function.comp_def, id_eq] using
      (plasmaNonlinearity_contDiff_one (exponent_gt_one hq hqUpper)).comp
        (contDiff_id.sub contDiff_const)
  have he : (fun x : ℝ => plasmaNonlinearity (plasmaExponent q) (x-1)) = threshold q := by
    funext x
    rfl
  rw [he] at hc
  exact hc

theorem thresholdDerivative_continuous {q : ℝ} (hq : 2 < q) (hqUpper : q < 4) :
    Continuous (thresholdDerivative q) := by
  have hk : 0 ≤ plasmaExponent q-1 := (sub_pos.mpr (exponent_gt_one hq hqUpper)).le
  have hmax : Continuous (fun t : ℝ => max (t-1) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact continuous_const.mul (hmax.rpow_const (fun _ => Or.inr hk))

theorem threshold_of_le_one {q t : ℝ} (hq : 2 < q) (ht : t ≤ 1) :
    threshold q t = 0 := by
  have hk : plasmaExponent q ≠ 0 :=
    (div_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hq)).ne'
  simp only [threshold, plasmaNonlinearity, max_eq_right (sub_nonpos.mpr ht),
    Real.zero_rpow hk]

theorem thresholdDerivative_of_le_one {q t : ℝ} (hq : 2 < q)
    (hqUpper : q < 4) (ht : t ≤ 1) : thresholdDerivative q t = 0 := by
  have hk : plasmaExponent q-1 ≠ 0 := (sub_pos.mpr (exponent_gt_one hq hqUpper)).ne'
  simp only [thresholdDerivative, max_eq_right (sub_nonpos.mpr ht), Real.zero_rpow hk, mul_zero]

/-- Original density relation, at every admissible alpha, not only alpha<2. -/
theorem ground_density_ae_threshold {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    absPow params.p u =ᵐ[lebesgue params.N] fun x => threshold params.q (potential params u x) :=
  ground_density_ae_positivePart w hu hp2

theorem signedDensity_continuous {N : ℕ} {q : ℝ} (hq : 2 < q) (hqUpper : q < 4)
    {V Z : Profile N} (hV : Continuous V) (hZ : Continuous Z) :
    Continuous (signedDensity q V Z) :=
  ((thresholdDerivative_continuous hq hqUpper).comp hV).mul hZ

/-- Strict exterior sublevel is already paid from the unchanged original
weak-radial ground. No compactness/support premise is added to the variation. -/
theorem ground_signedDensity_zero_exterior {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (Z : Profile params.N)
    {x : Space params.N} (hx : w.supportRadius ≤ ‖x‖) :
    signedDensity params.q (potential params u) Z x = 0 := by
  change thresholdDerivative params.q (potential params u x) * Z x = 0
  rw [thresholdDerivative_of_le_one hu.isAdmissible.q_gt_two hqUpper
    (ground_potential_le_one_exterior w hu hp2 hx), zero_mul]

/-- Actual compactness of the signed source follows from the literal coefficient. -/
theorem ground_signedDensity_hasCompactSupport {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) (Z : Profile params.N) :
    HasCompactSupport (signedDensity params.q (potential params u) Z) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space params.N) w.supportRadius)
  intro x hx
  have hr : w.supportRadius < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact ground_signedDensity_zero_exterior w hu hp2 hqUpper Z hr.le

/-- True signed L1 needed by the all-radius Newton representation. No H1,
second derivative, source-integrability or sign premise is imposed. -/
theorem ground_signedDensity_integrable {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hqUpper : params.q < 4) {Z : Profile params.N} (hZ : Continuous Z) :
    Integrable (signedDensity params.q (potential params u) Z) (lebesgue params.N) := by
  have hc : Continuous (signedDensity params.q (potential params u) Z) :=
    signedDensity_continuous hu.isAdmissible.q_gt_two hqUpper
      (hu.isSolution.potential_continuous hu.isAdmissible) hZ
  have hs := ground_signedDensity_hasCompactSupport w hu hp2 hqUpper Z
  change Integrable (signedDensity params.q (potential params u) Z) volume
  exact hc.integrable_of_hasCompactSupport hs

/-- The actual signed source is radial when the actual continuous variation is. -/
theorem ground_signedDensity_same_norm {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    {Z : Profile params.N} (hZ : ∀ x y : Space params.N, ‖x‖ = ‖y‖ → Z x = Z y)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    signedDensity params.q (potential params u) Z x =
      signedDensity params.q (potential params u) Z y := by
  simp only [signedDensity, ground_potential_same_norm w hu hxy, hZ x y hxy]

end TfcTf000.P2NearNewtonScalar
end
end
end
