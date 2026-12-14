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
open TF086transfer (rw_inv rwgt rw_inv_int)
open DotSpherical (kelvinMinor kelvinMinor_int kelvinMinor_nonneg)
open scoped ENNReal

namespace Tf086Main
noncomputable section

def rowOne (e y : X) : ℝ :=
  ((1 / ‖y‖) ^ (3 / 2 : ℝ) - if ‖e-y‖ < 1 then 1 else 0) / ‖e-y‖ ^ 3

lemma pow_abs_one_le {a : ℝ} (ha : 0 < a) :
    |a ^ (3 / 2 : ℝ) - 1| ≤ |a^2 - 1| := by
  rcases le_total a 1 with h|h
  · have h₁ := Real.rpow_le_one ha.le h (by norm_num : (0:ℝ)≤3/2)
    have h₂ : a ^ 2 ≤ a ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ha h (by norm_num)
    exact abs_le.mpr ⟨by linarith [neg_le_abs (a^2-1)],
      by linarith [abs_nonneg (a^2-1)]⟩
  · have h₁ := Real.one_le_rpow h (by norm_num : (0:ℝ)≤3/2)
    have h₂ : a ^ (3 / 2 : ℝ) ≤ a ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    exact abs_le.mpr ⟨by linarith [abs_nonneg (a^2-1)],by linarith [le_abs_self (a^2-1)]⟩

lemma row_one_close {e y : X} (he : ‖e‖ = 1) (hy : 0 < ‖y‖) (hd : ‖e-y‖ < 1/2) :
    |rowOne e y| ≤ 6 * kelvinMinor (e-y) := by
  have hlt : ‖e-y‖ < 1 := by linarith
  have h₁ := norm_sub_norm_le e y
  have h₂ := norm_sub_norm_le y e
  rw [norm_sub_rev] at h₂
  have ha : 0 < 1 / ‖y‖ := by positivity
  have hb : 1 / ‖y‖ + 1 ≤ 3 := by
    rw [← le_sub_iff_add_le, div_le_iff₀ hy]
    linarith
  have hc : |1 / ‖y‖ - 1| ≤ 2 * ‖e-y‖ := by
    rw [div_sub_one hy.ne',abs_div,abs_of_pos hy,div_le_iff₀ hy]
    exact (show |1-‖y‖| ≤ ‖e-y‖ by rw [← he]; exact abs_norm_sub_norm_le _ _).trans
      (by nlinarith [norm_nonneg (e-y)])
  have h : |(1 / ‖y‖) ^ (3/2:ℝ) - 1| ≤ 6 * ‖e-y‖ := by
    refine (pow_abs_one_le ha).trans ?_
    rw [show (1/‖y‖)^2-1=(1/‖y‖-1)*(1/‖y‖+1) by ring, abs_mul, abs_of_pos (by positivity : 0 < 1 / ‖y‖ + 1)]
    exact (mul_le_mul hc hb (by positivity) (by positivity)).trans_eq (by ring)
  rw [rowOne,ite_eq_left hlt,abs_div,abs_of_nonneg (by positivity : 0 ≤ ‖e-y‖^3),
    kelvinMinor,indicator_of_mem (mem_ball_zero_iff.mpr hlt)]
  by_cases hh : ‖e-y‖ = 0
  · simp [hh]
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ ‖e-y‖^3)).trans_eq (by field_simp)

lemma row_one_origin {e y : X} (hy : 0 < ‖y‖) (h : ‖y‖ < 1)
    (hd : 1/2 ≤ ‖e-y‖) : |rowOne e y| ≤ 8 * kelvinMinor y := by
  have hd0 : 0 < ‖e-y‖ := by linarith
  have ha : 1 ≤ 1 / ‖y‖ := (one_le_div hy).mpr h.le
  have hp : (1 / ‖y‖) ^ (3 / 2 : ℝ) ≤ (1 / ‖y‖)^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have ha' := Real.one_le_rpow ha (by norm_num : (0:ℝ)≤3/2)
  have hsub : |(1 / ‖y‖) ^ (3 / 2 : ℝ) - if ‖e-y‖ < 1 then 1 else 0| ≤ (1 / ‖y‖)^2 := by
    split <;> exact abs_le.mpr ⟨by linarith [sq_nonneg (1/‖y‖)],by linarith⟩
  rw [rowOne,abs_div,abs_of_nonneg (by positivity : 0 ≤ ‖e-y‖^3),
    kelvinMinor,indicator_of_mem (mem_ball_zero_iff.mpr h)]
  exact (div_le_div₀ (by positivity) hsub (by norm_num : 0 < (1/2:ℝ)^3) (pow_le_pow_left₀ (by norm_num) hd 3)).trans_eq (by field_simp; ring)

lemma row_one_outer {e y : X} (he : ‖e‖ = 1) (h : 1 ≤ ‖y‖)
    (hd : 1/2 ≤ ‖e-y‖) : |rowOne e y| ≤ 4374 * rw_inv y := by
  have hy : 0 < ‖y‖ := by linarith
  have ha : 1 / ‖y‖ ≤ 1 := (div_le_iff₀ hy).mpr (by linarith)
  have hp : (1 / ‖y‖) ^ (3 / 2 : ℝ) ≤ 1 / ‖y‖ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1/‖y‖) ha
      (by norm_num : (1:ℝ) ≤ 3/2)
  have ht := norm_sub_norm_le y e
  rw [norm_sub_rev] at ht
  have ha' : 0 ≤ (1 / ‖y‖) ^ (3 / 2 : ℝ) := by positivity
  have hsub : |(1 / ‖y‖) ^ (3 / 2 : ℝ) - if ‖e-y‖ < 1 then 1 else 0| ≤ 2 / ‖y‖ := by
    split
    · rename_i hl
      have h2 : 1 ≤ 2 / ‖y‖ := (le_div_iff₀ hy).mpr (by linarith)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [sub_zero,abs_of_nonneg ha']
      exact hp.trans (div_le_div_of_nonneg_right (by norm_num) hy.le)
  rw [rowOne,abs_div,abs_of_nonneg (by positivity : 0 ≤ ‖e-y‖^3), rw_inv,rwgt, ← div_eq_mul_inv]
  have hd' : ‖y‖/3 ≤ ‖e-y‖ := by linarith
  calc
    _ ≤ 2 / ‖y‖ / (‖y‖/3)^3 :=
      div_le_div₀ (by positivity) hsub (by positivity) (pow_le_pow_left₀ (by positivity) hd' 3)
    _ = 4374 / (3*‖y‖)^4 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)

lemma rowOne_int (e : X) (he : ‖e‖ = 1) : Integrable (rowOne e) volume := by
  have hm : Measurable (rowOne e) := by
    unfold rowOne
    have ha : Measurable (fun y : X => (1/‖y‖)^(3/2:ℝ)) := by fun_prop
    have hb : Measurable (fun y : X => if ‖e-y‖ < 1 then (1:ℝ) else 0) :=
      Measurable.ite (by measurability) measurable_const measurable_const
    have hc : Measurable (fun y : X => ‖e-y‖^3) := by fun_prop
    exact (ha.sub hb).div hc
  refine ((((kelvinMinor_int.comp_sub_left e).const_mul 6).add
    (kelvinMinor_int.const_mul 8)).add (rw_inv_int.const_mul 4374)).mono'
      hm.aestronglyMeasurable ?_
  filter_upwards [sphere_ae 0] with y hy
  have hy' := (norm_nonneg y).lt_of_ne hy.symm
  have he1 := kelvinMinor_nonneg (e-y)
  have he2 := kelvinMinor_nonneg y
  have he3 : 0 ≤ rw_inv y := by unfold rw_inv; positivity
  rw [Real.norm_eq_abs]
  change _ ≤ 6 * kelvinMinor (e-y) + 8 * kelvinMinor y + 4374 * rw_inv y
  by_cases hd : ‖e-y‖ < 1/2
  · linarith only [row_one_close he hy' hd,he2,he3]
  by_cases h : ‖y‖ < 1
  · linarith only [row_one_origin hy' h (le_of_not_gt hd),he1,he3]
  · linarith only [row_one_outer he (le_of_not_gt h) (le_of_not_gt hd),he1,he2]

end
end Tf086Main
