import Conjectures.Tfc.Tf000.Definitions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual smooth-width logarithmic kernels and finite odd cancellation

F045 / TF028, Section 4 (4.5). The smooth width replaces only the source
deleted-distance approximation; the true limiting gradient and its finite
near-ball cancellation are literal. No whole-space force L1, convolution
derivative, N=1 principal-value limit or original profile C1 is asserted
by this supporting kernel module.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog

def regularizedLogKernel (N : ℕ) (a : ℝ) (z : Space N) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (‖z‖ ^ 2 + a ^ 2)

def regularizedLogSpatialGradient (N : ℕ) (a : ℝ) (z : Space N) : Space N →L[ℝ] ℝ :=
  (-(‖z‖ ^ 2 + a ^ 2)⁻¹) • innerSL ℝ z

def logSpatialGradient (N : ℕ) (z : Space N) : Space N →L[ℝ] ℝ :=
  (-(‖z‖ ^ 2)⁻¹) • innerSL ℝ z

private theorem logWidth_denominator_pos {N : ℕ} {a : ℝ} (ha : 0 < a) (z : Space N) :
    0 < ‖z‖ ^ 2 + a ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ha)

/-- An actual Frechet derivative of the smooth-width kernel, with no
singular-point exception at positive width. -/
theorem regularizedLogKernel_hasFDerivAt (N : ℕ) {a : ℝ} (ha : 0 < a) (z : Space N) :
    HasFDerivAt (regularizedLogKernel N a) (regularizedLogSpatialGradient N a z) z := by
  have hq : HasFDerivAt (fun w : Space N => ‖w‖ ^ 2 + a ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (a ^ 2)
  have hd := (hq.log (logWidth_denominator_pos ha z).ne').const_mul (-(1 / 2 : ℝ))
  change HasFDerivAt (regularizedLogKernel N a)
    ((-(1 / 2 : ℝ)) • ((‖z‖ ^ 2 + a ^ 2)⁻¹ • (2 • innerSL ℝ z))) z at hd
  apply hd.congr_fderiv
  ext v
  simp only [regularizedLogSpatialGradient, smul_apply, smul_eq_mul]
  ring

theorem regularizedLogKernel_continuous (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Continuous (regularizedLogKernel N a) :=
  continuous_iff_continuousAt.mpr fun z => (regularizedLogKernel_hasFDerivAt N ha z).continuousAt

theorem regularizedLogSpatialGradient_continuous (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Continuous (regularizedLogSpatialGradient N a) := by
  have hq : Continuous (fun z : Space N => ‖z‖ ^ 2 + a ^ 2) :=
    (continuous_norm.pow 2).add continuous_const
  exact (hq.inv₀ (fun z => (logWidth_denominator_pos ha z).ne')).neg.smul
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).continuous

private theorem regularizedLogSpatialGradient_norm_eq {N : ℕ} {a : ℝ} (ha : 0 < a)
    (z : Space N) : ‖regularizedLogSpatialGradient N a z‖ = ‖z‖ / (‖z‖ ^ 2 + a ^ 2) := by
  simp only [regularizedLogSpatialGradient, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (inv_nonneg.mpr (logWidth_denominator_pos ha z).le)]
  simp only [div_eq_mul_inv, mul_comm]

theorem regularizedLogSpatialGradient_norm_le (N : ℕ) {a : ℝ} (ha : 0 < a) (z : Space N) :
    ‖regularizedLogSpatialGradient N a z‖ ≤ a⁻¹ := by
  rw [regularizedLogSpatialGradient_norm_eq ha z]
  have h : ‖z‖ / (‖z‖ ^ 2 + a ^ 2) ≤ 1 / a := by
    apply (div_le_div_iff₀ (logWidth_denominator_pos ha z) ha).mpr
    nlinarith only [sq_nonneg (‖z‖ - a)]
  simpa only [one_div] using h

theorem logSpatialGradient_norm (N : ℕ) (z : Space N) :
    ‖logSpatialGradient N z‖ = ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · subst z
    simp [logSpatialGradient]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp only [logSpatialGradient, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖))]
    field_simp [hr.ne'] <;> ring

private theorem regularizedLogSpatialGradient_norm_le_trace {N : ℕ} {a : ℝ}
    (ha : 0 < a) (z : Space N) : ‖regularizedLogSpatialGradient N a z‖ ≤ ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · subst z
    simp [regularizedLogSpatialGradient]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [regularizedLogSpatialGradient_norm_eq ha z]
    have h : ‖z‖ / (‖z‖ ^ 2 + a ^ 2) ≤ 1 / ‖z‖ := by
      apply (div_le_div_iff₀ (logWidth_denominator_pos ha z) hr).mpr
      nlinarith only [sq_nonneg a]
    simpa only [one_div] using h

theorem regularizedLogSpatialGradient_error_bound (N : ℕ) {a : ℝ} (ha : 0 < a)
    (z : Space N) :
    ‖regularizedLogSpatialGradient N a z - logSpatialGradient N z‖ ≤ 2 * ‖z‖⁻¹ := by
  calc
    _ ≤ ‖regularizedLogSpatialGradient N a z‖ + ‖logSpatialGradient N z‖ := norm_sub_le _ _
    _ ≤ ‖z‖⁻¹ + ‖z‖⁻¹ := add_le_add (regularizedLogSpatialGradient_norm_le_trace ha z)
      (logSpatialGradient_norm N z).le
    _ = _ := by ring

private theorem regularizedLogSpatialGradient_error_norm_eq {N : ℕ} {a : ℝ}
    (ha : 0 < a) {z : Space N} (hz : z ≠ 0) :
    ‖regularizedLogSpatialGradient N a z - logSpatialGradient N z‖ =
      a ^ 2 / (‖z‖ * (‖z‖ ^ 2 + a ^ 2)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hq : 0 < ‖z‖ ^ 2 + a ^ 2 := logWidth_denominator_pos ha z
  have hc : -(‖z‖ ^ 2 + a ^ 2)⁻¹ - -(‖z‖ ^ 2)⁻¹ =
      a ^ 2 / (‖z‖ ^ 2 * (‖z‖ ^ 2 + a ^ 2)) := by
    field_simp [hr.ne', hq.ne'] <;> ring
  have he : regularizedLogSpatialGradient N a z - logSpatialGradient N z =
      (a ^ 2 / (‖z‖ ^ 2 * (‖z‖ ^ 2 + a ^ 2))) • innerSL ℝ z := by
    ext v
    change (-(‖z‖ ^ 2 + a ^ 2)⁻¹) * (innerSL ℝ z) v -
      (-(‖z‖ ^ 2)⁻¹) * (innerSL ℝ z) v =
      (a ^ 2 / (‖z‖ ^ 2 * (‖z‖ ^ 2 + a ^ 2))) * (innerSL ℝ z) v
    rw [← sub_mul, hc]
  rw [he, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg a) (mul_nonneg (sq_nonneg ‖z‖) hq.le))]
  field_simp [hr.ne', hq.ne'] <;> ring

theorem regularizedLogSpatialGradient_far_error_bound (N : ℕ) {a : ℝ} (ha : 0 < a)
    {z : Space N} (hz : 1 ≤ ‖z‖) :
    ‖regularizedLogSpatialGradient N a z - logSpatialGradient N z‖ ≤ a ^ 2 := by
  have hr : 0 < ‖z‖ := zero_lt_one.trans_le hz
  rw [regularizedLogSpatialGradient_error_norm_eq ha (norm_pos_iff.mp hr)]
  have hq : 1 ≤ ‖z‖ ^ 2 + a ^ 2 := by nlinarith only [hz, sq_nonneg a]
  have hp : 1 ≤ ‖z‖ * (‖z‖ ^ 2 + a ^ 2) := one_le_mul_of_one_le_of_one_le hz hq
  apply (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr
  exact le_mul_of_one_le_right (sq_nonneg a) hp

theorem regularizedLogSpatialGradient_tendsto (N : ℕ) {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun a : ℝ => regularizedLogSpatialGradient N a z) (𝓝[>] 0)
      (𝓝 (logSpatialGradient N z)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hq : ContinuousAt (fun a : ℝ => ‖z‖ ^ 2 + a ^ 2) 0 :=
    (continuous_const.add (continuous_id.pow 2)).continuousAt
  have h : ContinuousAt (fun a : ℝ =>
      (-(‖z‖ ^ 2 + a ^ 2)⁻¹) • innerSL ℝ z) 0 :=
    (hq.inv₀ (by simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
      (sq_pos_of_pos hr).ne')).neg.smul continuousAt_const
  simpa only [regularizedLogSpatialGradient, logSpatialGradient, zero_pow
    (by norm_num : (2 : ℕ) ≠ 0), add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds

theorem regularizedLogSpatialGradient_neg (N : ℕ) (a : ℝ) (z : Space N) :
    regularizedLogSpatialGradient N a (-z) = -regularizedLogSpatialGradient N a z := by
  simp only [regularizedLogSpatialGradient, norm_neg, map_neg, smul_neg]

/-- Cancellation is confined to a genuine finite ball. No divergent
whole-space odd force is assigned an integral value. -/
theorem regularizedLogSpatialGradient_finite_ball_cancellation (N : ℕ) {a : ℝ}
    (ha : 0 < a) (R : ℝ) :
    IntegrableOn (regularizedLogSpatialGradient N a) (Metric.ball (0 : Space N) R) (lebesgue N) ∧
      (∫ z in Metric.ball (0 : Space N) R, regularizedLogSpatialGradient N a z ∂lebesgue N) = 0 := by
  classical
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hI : IntegrableOn (regularizedLogSpatialGradient N a) (Metric.ball (0 : Space N) R)
      (lebesgue N) :=
    ((regularizedLogSpatialGradient_continuous N ha).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space N) R)).mono_set Metric.ball_subset_closedBall
  refine ⟨hI, ?_⟩
  let g : Space N → (Space N →L[ℝ] ℝ) :=
    (Metric.ball (0 : Space N) R).indicator (regularizedLogSpatialGradient N a)
  have hg (z : Space N) : g (-z) = -g z := by
    by_cases hz : ‖z‖ < R
    · have hz' : z ∈ Metric.ball (0 : Space N) R := mem_ball_zero_iff.mpr hz
      have hnz : -z ∈ Metric.ball (0 : Space N) R :=
        mem_ball_zero_iff.mpr (by simpa only [norm_neg] using hz)
      simp only [g, indicator_of_mem hz', indicator_of_mem hnz,
        regularizedLogSpatialGradient_neg]
    · have hz' : z ∉ Metric.ball (0 : Space N) R := by simpa only [mem_ball_zero_iff] using hz
      have hnz : -z ∉ Metric.ball (0 : Space N) R := by
        simpa only [mem_ball_zero_iff, norm_neg] using hz
      simp only [g, indicator_of_notMem hz', indicator_of_notMem hnz, neg_zero]
  have he : (∫ z, g z ∂lebesgue N) = -(∫ z, g z ∂lebesgue N) := by
    calc
      _ = ∫ z, g (0 - z) ∂lebesgue N := (integral_sub_left_eq_self g (lebesgue N) 0).symm
      _ = ∫ z, -g z ∂lebesgue N := integral_congr_ae (Eventually.of_forall fun z => by
        simpa only [zero_sub] using hg z)
      _ = _ := integral_neg g
  have hzero : (∫ z, g z ∂lebesgue N) = 0 := by
    ext v
    have hv := congrArg (fun L : Space N →L[ℝ] ℝ => L v) he
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply] at hv ⊢
    linarith only [hv]
  simpa only [g, integral_indicator measurableSet_ball] using hzero

end TfcTf000.CriticalLog
