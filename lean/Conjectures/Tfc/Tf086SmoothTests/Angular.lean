import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Tf086Main
def sqd (r s u : ℝ) := r^2+s^2-2*r*u
def shell (r s : ℝ) : ℝ := 1 / (max r s * |r^2-s^2|)

theorem angular (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    (∫ u in Ioo (-s) s, (1 : ℝ) / (Real.sqrt (sqd r s u))^3) = 2*s*shell r s := by
  have h : ∀ u ∈ Icc (-s) s, 0 < sqd r s u := by
    intro u hu
    unfold sqd
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hu.2), sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  let F := fun u => (1:ℝ) / (r * Real.sqrt (sqd r s u))
  have hd : ∀ u ∈ Icc (-s) s, HasDerivAt F (1 / Real.sqrt (sqd r s u)^3) u := by
    intro u hu
    have d : HasDerivAt (sqd r s) (-(2*r)) u := by
      apply (((hasDerivAt_id' u).const_mul (2*r)).const_sub (r^2+s^2)).congr_deriv
      ring
    have hv := Real.sqrt_pos.mpr (h u hu)
    have dm := (d.sqrt (h u hu).ne').const_mul r
    apply ((hasDerivAt_const u (1:ℝ)).div dm (mul_pos hr hv).ne').congr_deriv
    field_simp
    <;> ring
  have hc : ContinuousOn (fun u => (1:ℝ) / Real.sqrt (sqd r s u)^3) (Icc (-s) s) := by
    refine continuousOn_const.div (ContinuousOn.pow (ContinuousOn.sqrt ?_) 3) ?_
    · unfold sqd
      fun_prop
    · exact fun u hu => pow_ne_zero 3 (Real.sqrt_pos.mpr (h u hu)).ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -s ≤ s),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hd u (by rwa [uIcc_of_le (by linarith : -s ≤ s)] at hu))
      (hc.intervalIntegrable_of_Icc (by linarith))]
  simp only [F,sqd,shell]
  rw [show r^2+s^2 - 2*r*s = (r-s)^2 by ring,
    show r^2+s^2 - 2*r*(-s) = (r+s)^2 by ring, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (by linarith : 0 ≤ r+s)]
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [max_eq_right hl.le, abs_of_neg (by linarith : r-s<0),
      abs_of_neg (by nlinarith : r^2-s^2<0)]
    have h1 : r-s ≠ 0 := by linarith
    have h2 : r^2-s^2 ≠ 0 := by nlinarith
    field_simp
    <;> ring
  · rw [max_eq_left hl.le, abs_of_pos (by linarith : 0 < r-s),
      abs_of_pos (by nlinarith : 0 < r^2-s^2)]
    have h1 : r-s ≠ 0 := by linarith
    have h2 : r^2-s^2 ≠ 0 := by nlinarith
    field_simp
    <;> ring
end Tf086Main


