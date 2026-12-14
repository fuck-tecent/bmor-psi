import Conjectures.Tfc.Tf006.NewtonHarmonic
import Conjectures.Tfc.Tf006.P2FractionalTraceKernelIncrement
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual off-pole trace Riesz derivatives consumed by the C1 remainder proof

F044 / TF006. The frozen public arbitrary-real norm-power derivatives are
reused at p=alpha-N; no Newton alpha=2 or dimension restriction is imported
into these consumers. Gamma is fixed before the genuine function derivative
and operator bounds. No original trace derivative is yet concluded here.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open TfcTf000.NewtonHarmonic

def rieszTraceGradient (N : ℕ) (alpha : ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  rieszConstant N alpha • normPowerGradient N (alpha - (N : ℝ)) x

def rieszTraceHessian (N : ℕ) (alpha : ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  rieszConstant N alpha • normPowerHessian N (alpha - (N : ℝ)) x

/-- Genuine derivative of the actual zero-origin kernel at every nonzero point. -/
theorem rieszKernel_hasFDerivAt_trace {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (rieszKernel N alpha) (rieszTraceGradient N alpha x) x := by
  rw [rieszKernel_eq_norm_rpow haN]
  change HasFDerivAt (fun z : Space N => rieszConstant N alpha * ‖z‖ ^ (alpha - (N : ℝ)))
    (rieszConstant N alpha • normPowerGradient N (alpha - (N : ℝ)) x) x
  exact (normPower_hasFDerivAt (p := alpha - (N : ℝ)) hx).const_mul (rieszConstant N alpha)

/-- The named actual kernel derivative has the genuine off-pole Hessian. -/
theorem rieszTraceGradient_hasFDerivAt {N : ℕ} {alpha : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (rieszTraceGradient N alpha) (rieszTraceHessian N alpha x) x := by
  exact (normPowerGradient_hasFDerivAt (p := alpha - (N : ℝ)) hx).const_smul
    (rieszConstant N alpha)

/-- This Hessian differentiates the literal fderiv of the actual Riesz function. -/
theorem rieszKernel_fderiv_hasFDerivAt_trace {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fderiv ℝ (rieszKernel N alpha)) (rieszTraceHessian N alpha x) x := by
  apply (rieszTraceGradient_hasFDerivAt (alpha := alpha) hx).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz
  exact (rieszKernel_hasFDerivAt_trace haN hz).fderiv

/-- Exact derivative norm, including the finite chosen zero at the pole. -/
theorem rieszTraceGradient_norm {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (x : Space N) :
    ‖rieszTraceGradient N alpha x‖ =
      rieszConstant N alpha * ((N : ℝ) - alpha) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  by_cases hx : x = 0
  · subst x
    simp [rieszTraceGradient, normPowerGradient,
      Real.zero_rpow (show alpha - (N : ℝ) - 1 ≠ 0 by linarith)]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpw : ‖x‖ ^ (alpha - (N : ℝ) - 2) * ‖x‖ =
        ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
      have he := Real.rpow_add_one hn.ne' (alpha - (N : ℝ) - 2)
      rw [show alpha - (N : ℝ) - 2 + 1 = alpha - (N : ℝ) - 1 by ring] at he
      exact he.symm
    simp only [rieszTraceGradient, normPowerGradient, norm_smul, innerSL_apply_norm,
      Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hn _), neg_sub]
    calc
      _ = rieszConstant N alpha * ((N : ℝ) - alpha) *
          (‖x‖ ^ (alpha - (N : ℝ) - 2) * ‖x‖) := by ring
      _ = _ := by rw [hpw]

/-- True Hessian operator bound used by the far Taylor remainder. -/
theorem rieszTraceHessian_norm_bound {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    ‖rieszTraceHessian N alpha x‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
        ‖x‖ ^ (alpha - (N : ℝ) - 2) := by
  let p : ℝ := alpha - (N : ℝ)
  have hp : p < 0 := by dsimp [p]; linarith
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let A : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := (p * ‖x‖ ^ (p - 2)) • innerSL ℝ
  let R : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x).smulRight (innerSL ℝ x)
  have hA : ‖A‖ ≤ (-p) * ‖x‖ ^ (p - 2) := by
    apply ContinuousLinearMap.opNorm_le_bound A
      (mul_nonneg (neg_nonneg.mpr hp.le) (Real.rpow_nonneg hn.le _))
    intro v
    change ‖(p * ‖x‖ ^ (p - 2)) • innerSL ℝ v‖ ≤
      ((-p) * ‖x‖ ^ (p - 2)) * ‖v‖
    rw [norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_neg hp,
      abs_of_pos (Real.rpow_pos_of_pos hn _)]
    exact le_rfl
  have hR : ‖R‖ = (-p) * (2 - p) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 := by
    dsimp only [R]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_neg hp,
      abs_of_neg (by linarith : p - 2 < 0), abs_of_pos (Real.rpow_pos_of_pos hn _), neg_sub]
    ring
  have hpw : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hn,
      show p - 4 + 2 = p - 2 by ring]
  have hH : ‖A + R‖ ≤ (-p) * (3 - p) * ‖x‖ ^ (p - 2) := by
    calc
      _ ≤ ‖A‖ + ‖R‖ := norm_add_le A R
      _ ≤ (-p) * ‖x‖ ^ (p - 2) + (-p) * (2 - p) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 :=
        (add_le_add hA hR.le)
      _ = (-p) * ‖x‖ ^ (p - 2) + (-p) * (2 - p) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) := by ring
      _ = _ := by rw [hpw]; ring
  have hB : 0 ≤ (-p) * (3 - p) * ‖x‖ ^ (p - 2) := by
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hp.le) (by linarith))
      (Real.rpow_nonneg hn.le _)
  have hscaled : ‖rieszConstant N alpha • (A + R)‖ ≤
      rieszConstant N alpha * ((-p) * (3 - p) * ‖x‖ ^ (p - 2)) := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (rieszConstant_pos ha haN).le hB)
    intro v
    change ‖rieszConstant N alpha • ((A + R) v)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (rieszConstant_pos ha haN).le]
    calc
      _ ≤ rieszConstant N alpha * (‖A + R‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((A + R).le_opNorm v) (rieszConstant_pos ha haN).le
      _ ≤ rieszConstant N alpha * (((-p) * (3 - p) * ‖x‖ ^ (p - 2)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH (norm_nonneg v))
          (rieszConstant_pos ha haN).le
      _ = _ := by ring
  change ‖rieszConstant N alpha • (A + R)‖ ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((-p) * (3 - p) * ‖x‖ ^ (p - 2)) := hscaled
    _ = _ := by dsimp [p]; ring

/-- True measurable kernel derivative with its original finite pole representative. -/
theorem rieszTraceGradient_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (rieszTraceGradient N alpha) := by
  have hi : Continuous (fun x : Space N => innerSL ℝ x) :=
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).continuous
  have hc : Measurable (fun x : Space N =>
      (alpha - (N : ℝ)) * ‖x‖ ^ (alpha - (N : ℝ) - 2)) :=
    measurable_const.mul (measurable_norm.pow_const (alpha - (N : ℝ) - 2))
  have hg : Measurable (fun x : Space N =>
      ((alpha - (N : ℝ)) * ‖x‖ ^ (alpha - (N : ℝ) - 2)) • innerSL ℝ x) :=
    hc.smul hi.measurable
  unfold rieszTraceGradient normPowerGradient
  exact (measurable_const : Measurable (fun _ : Space N => rieszConstant N alpha)).smul hg

end TfcTf000.P2Fractional
