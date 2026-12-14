import Conjectures.Tfc.Tf009.P2FractionalRieszTrace
import Conjectures.Tfc.Tf009.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf009.P2FractionalTraceGradientHeight
import Conjectures.Tfc.Tf009.P2FractionalTraceHolderBootstrap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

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
