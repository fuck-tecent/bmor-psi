import Conjectures.Tfc.Tf006.P2FractionalTraceWeightedIncrement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
