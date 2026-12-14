import Conjectures.Tfc.Tf006.P2FractionalTraceDerivativeKernel
import Conjectures.Tfc.Tf006.P2FractionalKernelBounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual positive-height kernel gradients and their finite trace cancellation

F044 / TF006. The already paid genuine positive-height derivatives converge
to the actual off-pole trace gradient. The norm bound and true finite ball
cancellation are the inputs for uniform derivative convergence. No original
potential derivative, C1 trace or Hamiltonian conclusion is assumed here.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

/-- Exact coefficient and function equality at height zero, including the finite pole choice. -/
theorem extendedRieszSpatialGradient_trace (N : ℕ) (alpha : ℝ) (x : Space N) :
    extendedRieszSpatialGradient N alpha x 0 = rieszTraceGradient N alpha x := by
  ext v
  simp only [extendedRieszSpatialGradient, rieszTraceGradient,
    TfcTf000.NewtonHarmonic.normPowerGradient, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, zero_pow two_ne_zero, add_zero]
  rw [← Real.rpow_natCast_mul (norm_nonneg x)]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((alpha - (N : ℝ)) / 2 - 1) = alpha - (N : ℝ) - 2 by ring]
  ring

/-- Actual operator-valued height continuity at every nonzero spatial point. -/
theorem extendedRieszSpatialGradient_continuous_height_away (N : ℕ) (alpha : ℝ)
    {x : Space N} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => extendedRieszSpatialGradient N alpha x y) := by
  have hb : Continuous (fun y : ℝ => ‖x‖ ^ 2 + y ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hp := hb.rpow_const (p := (alpha - (N : ℝ)) / 2 - 1) (fun y =>
    Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have hpos : 0 < ‖x‖ ^ 2 + y ^ 2 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg y))
      exact hpos.ne'))
  have hc : Continuous (fun y : ℝ => rieszConstant N alpha * (alpha - (N : ℝ)) *
      (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    hp.const_mul (rieszConstant N alpha * (alpha - (N : ℝ)))
  exact hc.smul continuous_const

/-- Genuine off-pole operator convergence to the actual trace gradient. -/
theorem extendedRieszSpatialGradient_tendsto_trace (N : ℕ) (alpha : ℝ)
    {x : Space N} (hx : x ≠ 0) :
    Tendsto (fun y : ℝ => extendedRieszSpatialGradient N alpha x y)
      (𝓝[>] 0) (𝓝 (rieszTraceGradient N alpha x)) := by
  have ht : Tendsto (fun y : ℝ => extendedRieszSpatialGradient N alpha x y)
      (𝓝[>] 0) (𝓝 (extendedRieszSpatialGradient N alpha x 0)) :=
    (extendedRieszSpatialGradient_continuous_height_away N alpha hx).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  simpa only [extendedRieszSpatialGradient_trace] using ht

/-- The actual trace gradient dominates positive-height operator norms off the pole. -/
theorem extendedRieszSpatialGradient_norm_le_trace {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ ‖rieszTraceGradient N alpha x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hpow : (‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖ =
      ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((alpha - (N : ℝ)) / 2 - 1) = alpha - (N : ℝ) - 2 by ring]
    have he := Real.rpow_add_one hn.ne' (alpha - (N : ℝ) - 2)
    rw [show alpha - (N : ℝ) - 2 + 1 = alpha - (N : ℝ) - 1 by ring] at he
    exact he.symm
  rw [extendedRieszSpatialGradient_norm ha haN x hy, rieszTraceGradient_norm ha haN]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ hn.le
      apply mul_le_mul_of_nonneg_left _ hc
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn)
        (le_add_of_nonneg_right (sq_nonneg y)) (by linarith)
    _ = (rieszConstant N alpha * ((N : ℝ) - alpha)) *
        ((‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖) := by ring
    _ = _ := by rw [hpow]

/-- The actual positive-height gradient is odd, not just its scalar norm. -/
theorem extendedRieszSpatialGradient_neg (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) :
    extendedRieszSpatialGradient N alpha (-x) y = -extendedRieszSpatialGradient N alpha x y := by
  simp only [extendedRieszSpatialGradient, norm_neg, map_neg, smul_neg]

/-- True finite CLM ball mass precedes its Haar-reflection cancellation. -/
theorem extendedRieszSpatialGradient_finite_ball_cancellation (N : ℕ) (alpha : ℝ)
    {y : ℝ} (hy : 0 < y) (R : ℝ) :
    IntegrableOn (fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (Metric.ball 0 R) (lebesgue N) ∧
      (∫ x in Metric.ball 0 R, extendedRieszSpatialGradient N alpha x y ∂lebesgue N) = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hclosed : IntegrableOn (fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (Metric.closedBall 0 R) (lebesgue N) :=
    (extendedRieszSpatialGradient_continuous N alpha hy).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space N) R)
  have hball : IntegrableOn (fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (Metric.ball 0 R) (lebesgue N) := hclosed.mono_set Metric.ball_subset_closedBall
  refine ⟨hball, ?_⟩
  let F : Space N → (Space N →L[ℝ] ℝ) :=
    (Metric.ball (0 : Space N) R).indicator (fun x => extendedRieszSpatialGradient N alpha x y)
  have hfinite : Integrable F (lebesgue N) := by
    change Integrable ((Metric.ball (0 : Space N) R).indicator
      (fun x : Space N => extendedRieszSpatialGradient N alpha x y)) (lebesgue N)
    exact (MeasureTheory.integrable_indicator_iff
      (f := fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (μ := lebesgue N)
      (show MeasurableSet (Metric.ball (0 : Space N) R) from measurableSet_ball)).mpr hball
  have hodd : ∀ x : Space N, F (0 - x) = -F x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space N) R
    · have hn : -x ∈ Metric.ball (0 : Space N) R := by
        simpa only [mem_ball_zero_iff, norm_neg] using hx
      simp only [F, zero_sub, indicator_of_mem hx, indicator_of_mem hn,
        extendedRieszSpatialGradient_neg]
    · have hn : -x ∉ Metric.ball (0 : Space N) R := by
        simpa only [mem_ball_zero_iff, norm_neg] using hx
      simp only [F, zero_sub, indicator_of_notMem hx, indicator_of_notMem hn, neg_zero]
  have he : (∫ x, F x ∂lebesgue N) = -(∫ x, F x ∂lebesgue N) := by
    calc
      _ = ∫ x, F (0 - x) ∂lebesgue N := (integral_sub_left_eq_self F (lebesgue N) 0).symm
      _ = ∫ x, -F x ∂lebesgue N := integral_congr_ae (Eventually.of_forall hodd)
      _ = _ := integral_neg F
  have hz : (∫ x, F x ∂lebesgue N) = 0 := by
    ext v
    have hev := congrArg (fun L : Space N →L[ℝ] ℝ => L v) he
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply] at hev ⊢
    linarith
  simpa only [F, integral_indicator measurableSet_ball] using hz

end TfcTf000.P2Fractional
