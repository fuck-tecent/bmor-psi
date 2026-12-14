import Conjectures.Tfc.Tf086SmoothTests.Upstream.Newton
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

open MeasureTheory Filter Set Metric Function Real
open Tf086LocalProof TF082
open TF086transfer (Espace μ near near_nn)
open scoped ENNReal

namespace Tf086Main
noncomputable section

def ballCharge (h : X → ℝ) (z : X × X) : ℝ :=
  if ‖z.1‖ < ‖z.2‖ then (h z.2)^2 / ‖z.2‖^3 else 0

lemma ballCharge_nn (h : X → ℝ) (z : X × X) : 0 ≤ ballCharge h z := by
  unfold ballCharge
  split <;> positivity

lemma ballCharge_int {h : X → ℝ} (hh : Espace h) :
    Integrable (ballCharge h) μ := by
  have hm : AEStronglyMeasurable (ballCharge h) μ := by
    have hd : Measurable (fun z : X × X => (‖z.2‖ ^ 3)⁻¹) := by fun_prop
    unfold ballCharge
    simp only [div_eq_mul_inv]
    exact ((hh.1.aestronglyMeasurable.comp_snd.pow 2).mul hd.aestronglyMeasurable).indicator
      (s := {z : X × X | ‖z.1‖ < ‖z.2‖}) (by measurability)
  have he (y : X) : (fun x : X => ballCharge h (x,y)) =
      (ball (0:X) ‖y‖).indicator (fun _ => h y ^2 / ‖y‖^3) := by
    ext x
    simp [ballCharge, Set.indicator]
  apply (integrable_prod_iff' hm).mpr
  constructor
  · exact .of_forall fun y => by
      rw [he]
      exact (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  · refine (hh.1.integrable_sq.const_mul (π * 4 / 3)).congr ?_
    filter_upwards [sphere_ae 0] with y hy
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (ballCharge_nn h _)]
    rw [he, integral_indicator_const _ measurableSet_ball, smul_eq_mul, measureReal_def,
      EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
    field_simp

lemma shell_bound (h : X → ℝ) (x y : X) (hx : 0 < ‖x‖) :
    h x ^ 2 * layer (3*‖x‖) (1/2) (x-y) ≤
      2 * near h h (x,y) + 16 * ballCharge h (x,y) := by
  unfold layer
  by_cases ht : ‖x-y‖ ∈ Icc (3*‖x‖) (1/2 : ℝ)
  · rw [Set.indicator_of_mem ht]
    have hz : 0 < ‖x-y‖ := by linarith only [hx,ht.1]
    have hxy : ‖x‖ < ‖y‖ := by linarith only [norm_sub_le x y, ht.1, hx]
    have hy := hx.trans hxy
    have hyz : ‖y‖ ≤ 2*‖x-y‖ := by
      have hp := norm_sub_norm_le y x
      rw [norm_sub_rev] at hp
      linarith only [hp,ht.1,hx]
    have hlt : ‖x-y‖ < 1 := by linarith only [ht.2]
    simp only [near,ballCharge,ite_eq_left hlt,ite_eq_left hxy, ← div_eq_mul_inv]
    have hc : h y ^2 / ‖x-y‖^3 ≤ 8 * (h y ^2 / ‖y‖^3) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ h y ^2 * (2*‖x-y‖)^3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz 3) (sq_nonneg _)
        _ = _ := by ring
    have hf := div_le_div_of_nonneg_right (show h x ^2 ≤ 2*((h x - h y)*(h x - h y)) + 2*(h y)^2 by
        nlinarith only [sq_nonneg (h x - 2*h y)]) (show 0 ≤ ‖x-y‖^3 by positivity)
    simp only [add_div, mul_div_assoc (2:ℝ)] at hf
    linarith only [hc,hf]
  · rw [Set.indicator_of_notMem ht,mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (near_nn h _))
      (mul_nonneg (by norm_num) (ballCharge_nn h _))

lemma log_dominant (h : X → ℝ) (x : X) (hx : 0 < ‖x‖)
    (hi : Integrable (fun y => 2 * near h h (x,y) + 16 * ballCharge h (x,y)) volume) :
    |Real.log ‖x‖| * h x ^ 2 ≤
      Real.log 6 * h x ^ 2 + h x ^ 2 * (1 + Real.log (2+‖x‖)) +
      (∫ y, 2 * near h h (x,y) + 16 * ballCharge h (x,y))/σ := by
  have hσ : 0 < σ := by unfold σ; positivity
  have hlog : 0 ≤ Real.log (2+‖x‖) := Real.log_nonneg (by linarith)
  have hz : 0 ≤ h x ^ 2 * (1 + Real.log (2+‖x‖)) := by positivity
  have hp : 0 ≤ (∫ y, 2 * near h h (x,y) + 16 * ballCharge h (x,y))/σ := by
    exact div_nonneg (integral_nonneg fun y => add_nonneg
      (mul_nonneg (by norm_num) (near_nn h _)) (mul_nonneg (by norm_num) (ballCharge_nn h _))) hσ.le
  by_cases hl : 3 * ‖x‖ ≤ 1/2
  · obtain ⟨hL, he⟩ := layer_int (by positivity : 0 < 3*‖x‖) hl
    have hi' := (hL.comp_sub_left x).const_mul (h x^2)
    have hbound := integral_mono hi' hi (shell_bound h x · hx)
    rw [integral_const_mul, integral_sub_left_eq_self _ volume x,he] at hbound
    have hl' : Real.log (1/2) - Real.log (3*‖x‖) = -Real.log 6 - Real.log ‖x‖ := by
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,
        Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hx.ne',
        show (6:ℝ) = 2 * 3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [hl'] at hbound
    have hm := (le_div_iff₀ hσ).mpr (show h x^2 * (-Real.log 6 - Real.log ‖x‖) * σ ≤ _ from
      le_trans (le_of_eq (by ring)) hbound)
    rw [abs_of_nonpos (Real.log_nonpos hx.le (by linarith))]
    linarith only [hm,hz]
  · have hl' : 1/6 ≤ ‖x‖ := by linarith
    have h1 := Real.log_le_log (by norm_num : (0:ℝ)<1/6) hl'
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h1
    have h2 := Real.log_le_log hx (show ‖x‖ ≤ 2 + ‖x‖ by linarith)
    have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hb : |Real.log ‖x‖| ≤ Real.log 6 + (1 + Real.log (2+‖x‖)) := abs_le.mpr
      ⟨by linarith,by linarith⟩
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (h x)),hp]

theorem logWeight {h : X → ℝ} (hh : Espace h) :
    Integrable (fun x => |Real.log ‖x‖| * h x ^2) volume := by
  have hi : Integrable (fun z => 2 * near h h z + 16 * ballCharge h z) μ :=
    (hh.2.1.const_mul 2).add ((ballCharge_int hh).const_mul 16)
  have hm : Measurable (fun x : X => |Real.log ‖x‖|) := by fun_prop
  refine (((hh.1.integrable_sq.const_mul (Real.log 6)).add hh.2.2).add
    (hi.integral_prod_left.div_const σ)).mono' (hm.aestronglyMeasurable.mul
      hh.1.integrable_sq.aestronglyMeasurable) ?_
  filter_upwards [sphere_ae 0,hi.prod_right_ae] with x hx hr
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |Real.log ‖x‖| * h x ^2)]
  exact log_dominant h x ((norm_nonneg x).lt_of_ne hx.symm) hr

end
end Tf086Main
