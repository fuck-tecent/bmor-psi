import Conjectures.Tfc.Tf006.P2FractionalKernelPDE
import Conjectures.Tfc.Tf006.P2FractionalHeightDerivative
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual derivative-row domination for the fundamental extension

F044 / TF006. These global-in-space bounds at positive height, and the
second-height bound on an actual positive-height neighborhood, pay the
genuine L1 convolution differentiation inputs. They are not the sharper
near-boundary estimates needed for the weighted gradient energy.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

def extendedRieszFirstBound (N : ℕ) (alpha y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    ((y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) +
      (y ^ 2) ^ ((alpha - (N : ℝ)) / 2))

def extendedRieszSecondBound (N : ℕ) (alpha y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
    (y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)

private theorem power_step {B p : ℝ} (hB : 0 < B) : B ^ (p - 1) * B = B ^ p := by
  calc
    B ^ (p - 1) * B = B ^ (p - 1) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = B ^ ((p - 1) + 1) := by rw [← Real.rpow_add hB]
    _ = B ^ p := by congr 1; ring

theorem extendedRieszSpatialGradient_continuous (N : ℕ) (alpha : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : Space N => extendedRieszSpatialGradient N alpha x y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (extendedRieszSpatialGradient_hasFDerivAt N alpha x hy).continuousAt

theorem extendedRieszSpatialHessian_continuous (N : ℕ) (alpha : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : Space N => extendedRieszSpatialHessian N alpha x y) := by
  haveI : ContinuousAdd (Space N →L[ℝ] (Space N →L[ℝ] ℝ)) :=
    (inferInstance : IsTopologicalAddGroup (Space N →L[ℝ] (Space N →L[ℝ] ℝ))).toContinuousAdd
  have hb : Continuous (fun x : Space N => ‖x‖ ^ 2 + y ^ 2) :=
    (continuous_norm.pow 2).add continuous_const
  have hp (p : ℝ) : Continuous (fun x : Space N => (‖x‖ ^ 2 + y ^ 2) ^ p) :=
    hb.rpow_const (fun x => Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
      exact this.ne'))
  have hi : Continuous (fun x : Space N => innerSL ℝ x) :=
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).continuous
  let L : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := innerSL ℝ
  have hA : Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • L) :=
    ((hp _).const_mul _).smul continuous_const
  have hD : Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x) :=
    ((hp _).const_mul _).smul hi
  have hR : Continuous (fun x : Space N =>
      ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x).smulRight
          (innerSL ℝ x)) :=
    isBoundedBilinearMap_smulRight.continuous.comp (hD.prodMk hi)
  change Continuous (fun x : Space N =>
      (rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) • L +
      ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 2)) • innerSL ℝ x).smulRight
          (innerSL ℝ x))
  exact hA.add hR

theorem extendedRieszHeightSecondDerivative_continuous_row (N : ℕ) (alpha : ℝ)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Continuous (fun z : Space N => extendedRieszHeightSecondDerivative N alpha (x - z) y) := by
  have hb : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hp (p : ℝ) : Continuous (fun z : Space N => (‖x - z‖ ^ 2 + y ^ 2) ^ p) :=
    hb.rpow_const (fun z => Or.inl (show ‖x - z‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact ((hp _).add ((hp _).const_mul ((alpha - (N : ℝ) - 2) * y ^ 2))).const_mul
    (rieszConstant N alpha * (alpha - (N : ℝ)))

theorem extendedRieszSpatialGradient_norm {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ =
      rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖ := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  simp only [extendedRieszSpatialGradient, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
    abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hb _), neg_sub]

/-- A finite bound at each positive height, uniform over all spatial points. -/
theorem extendedRieszSpatialGradient_uniform_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ extendedRieszFirstBound N alpha y := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  let p : ℝ := (alpha - (N : ℝ)) / 2
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hb : y ^ 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖]
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have hg : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hx : ‖x‖ ≤ 1 + B := by
    have hsq : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
    dsimp [B]
    nlinarith [sq_nonneg y, norm_nonneg x]
  rw [extendedRieszSpatialGradient_norm ha haN x hy]
  change rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ (p - 1) * ‖x‖ ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ (p - 1) * (1 + B) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hg (Real.rpow_nonneg hB.le _))
    _ = rieszConstant N alpha * ((N : ℝ) - alpha) * (B ^ (p - 1) + B ^ p) := by
      rw [mul_add, mul_one]
      rw [show rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ (p - 1) * B =
        (rieszConstant N alpha * ((N : ℝ) - alpha)) * (B ^ (p - 1) * B) by ring,
        power_step hB]
      ring
    _ ≤ extendedRieszFirstBound N alpha y := by
      apply mul_le_mul_of_nonneg_left _ hg
      exact add_le_add (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) hb (by linarith))
        (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) hb hp)

theorem extendedRieszSpatialHessian_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialHessian N alpha x y‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  let p : ℝ := (alpha - (N : ℝ)) / 2
  let g : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  let h : ℝ := (N : ℝ) + 2 - alpha
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hg : 0 ≤ g := by
    dsimp [g]
    exact mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hh : 0 ≤ h := by dsimp [h]; linarith
  let A : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    (rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)) • innerSL ℝ
  let R : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    ((rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
      B ^ (p - 2)) • innerSL ℝ x).smulRight (innerSL ℝ x)
  have hfirst : ‖A‖ ≤ g * B ^ (p - 1) := by
    have hc : ‖rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)‖ =
        g * B ^ (p - 1) := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
        abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub, g]
    apply ContinuousLinearMap.opNorm_le_bound A (mul_nonneg hg (Real.rpow_nonneg hB.le _))
    intro v
    change ‖(rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)) • innerSL ℝ v‖ ≤
      (g * B ^ (p - 1)) * ‖v‖
    rw [norm_smul, innerSL_apply_norm, hc]
  have hrank : ‖R‖ = g * h * B ^ (p - 2) * ‖x‖ ^ 2 := by
    dsimp only [R]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN),
      abs_of_neg (by linarith : alpha - (N : ℝ) - 2 < 0),
      abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub]
    dsimp [g, h]
    ring
  change ‖A + R‖ ≤ _
  calc
    ‖A + R‖ ≤ ‖A‖ + ‖R‖ := norm_add_le A R
    _ ≤ g * B ^ (p - 1) + g * h * B ^ (p - 2) * ‖x‖ ^ 2 := add_le_add hfirst hrank.le
    _ ≤ g * B ^ (p - 1) + g * h * B ^ (p - 2) * B := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (by dsimp [B]; nlinarith [sq_nonneg y])
        (mul_nonneg (mul_nonneg hg hh) (Real.rpow_nonneg hB.le _))
    _ = g * (1 + h) * B ^ (p - 1) := by
      have he : B ^ (p - 2) * B = B ^ (p - 1) := by
        have hpw := power_step (p := p - 1) hB
        have hexp : p - 1 - 1 = p - 2 := by ring
        rwa [hexp] at hpw
      calc
        g * B ^ (p - 1) + g * h * B ^ (p - 2) * B =
          g * B ^ (p - 1) + g * h * (B ^ (p - 2) * B) := by ring
        _ = g * B ^ (p - 1) + g * h * B ^ (p - 1) := by rw [he]
        _ = g * (1 + h) * B ^ (p - 1) := by ring
    _ = _ := by dsimp [g, h, B, p]; ring

theorem extendedRieszSpatialHessian_uniform_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialHessian N alpha x y‖ ≤ extendedRieszSecondBound N alpha y := by
  apply (extendedRieszSpatialHessian_norm_bound ha haN x hy).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy)
      (by nlinarith [sq_nonneg ‖x‖] : y ^ 2 ≤ ‖x‖ ^ 2 + y ^ 2) (by linarith))
    (mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (by linarith))

theorem extendedRieszHeightSecondDerivative_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszHeightSecondDerivative N alpha x y‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  let p : ℝ := (alpha - (N : ℝ)) / 2
  let g : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha)
  let h : ℝ := (N : ℝ) + 2 - alpha
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hg : 0 ≤ g := by
    dsimp [g]
    exact mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have he : extendedRieszHeightSecondDerivative N alpha x y =
      rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1) +
      rieszConstant N alpha * (alpha - (N : ℝ)) * (alpha - (N : ℝ) - 2) *
        y ^ 2 * B ^ (p - 2) := by
    dsimp [B, p, extendedRieszHeightSecondDerivative]
    ring
  have hfirst : ‖rieszConstant N alpha * (alpha - (N : ℝ)) * B ^ (p - 1)‖ =
      g * B ^ (p - 1) := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub, g]
  have hsecond : ‖rieszConstant N alpha * (alpha - (N : ℝ)) *
      (alpha - (N : ℝ) - 2) * y ^ 2 * B ^ (p - 2)‖ =
      g * h * y ^ 2 * B ^ (p - 2) := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN),
      abs_of_neg (by linarith : alpha - (N : ℝ) - 2 < 0),
      abs_of_nonneg (sq_nonneg y), abs_of_pos (Real.rpow_pos_of_pos hB _), neg_sub]
    dsimp [g, h]
    ring
  have hstep : B ^ (p - 2) * B = B ^ (p - 1) := by
    have hpow := power_step (p := p - 1) hB
    have hexp : p - 1 - 1 = p - 2 := by ring
    rwa [hexp] at hpow
  rw [he]
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ = g * B ^ (p - 1) + g * h * y ^ 2 * B ^ (p - 2) := by rw [hfirst, hsecond]
    _ ≤ g * B ^ (p - 1) + g * h * B * B ^ (p - 2) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB.le _)
      exact mul_le_mul_of_nonneg_left (by dsimp [B]; nlinarith [sq_nonneg ‖x‖])
        (mul_nonneg hg hh)
    _ = _ := by
      rw [show g * h * B * B ^ (p - 2) = g * h * (B ^ (p - 2) * B) by ring, hstep]
      dsimp [g, h, B, p]
      ring

/-- The actual second height kernel is uniformly dominated on y>=a>0. -/
theorem extendedRieszHeightSecondDerivative_uniform_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {a y : ℝ} (ha0 : 0 < a)
    (hy : a ≤ y) (x : Space N) :
    ‖extendedRieszHeightSecondDerivative N alpha x y‖ ≤ extendedRieszSecondBound N alpha a := by
  have hy0 : 0 < y := ha0.trans_le hy
  have hbase : a ^ 2 ≤ ‖x‖ ^ 2 + y ^ 2 := by
    have hprod : 0 ≤ (y - a) * (y + a) :=
      mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hy0.le ha0.le)
    nlinarith [sq_nonneg ‖x‖]
  apply (extendedRieszHeightSecondDerivative_norm_bound ha haN x hy0).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha0) hbase (by linarith))
    (mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (by linarith))

end TfcTf000.P2Fractional
