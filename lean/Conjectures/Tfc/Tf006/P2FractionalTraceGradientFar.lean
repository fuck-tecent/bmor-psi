import Conjectures.Tfc.Tf006.P2FractionalTraceGradientHeight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
