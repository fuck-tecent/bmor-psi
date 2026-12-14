import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.AnalyticTools.IntegratedPoleTransform
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.AnalyticTools.QuadraticPowerApproximation

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.AnalyticTools.LogarithmicPoleSlope (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Complex

namespace LixiangAnalyticNumberTheory.AnalyticTools

def logarithmicPoleSlope (ω : ℂ) (u h : ℝ) : ℂ :=
  Complex.exp (ω*u)*(Complex.exp (ω*h)-1)/((h:ℂ)*ω^2)

theorem logarithmicPoleSlope_eq_difference (ω : ℂ) {u h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ u+h) :
    logarithmicPoleSlope ω u h = (integratedPole ω (u+h)-integratedPole ω u)/(h:ℂ) := by
  simp only [logarithmicPoleSlope,integratedPole,max_eq_left hu,max_eq_left hv,Complex.ofReal_add,
    mul_add,Complex.exp_add,div_eq_mul_inv,mul_inv_rev]
  ring

theorem hasSum_logarithmicPoleSlope {a : ℕ → ℂ} {b : ℝ} (hb : ∀ n, (a n).re ≤ b)
    (hS : Summable fun n => (‖a n‖^2)⁻¹) {u h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ u+h) :
    HasSum (fun n => logarithmicPoleSlope (a n) u h)
      (((∑' n, integratedPole (a n) (u+h))-(∑' n, integratedPole (a n) u))/(h:ℂ)) := by
  have H (v : ℝ) := (summable_integratedPole hb hS v).hasSum
  apply (((H (u+h)).sub (H u)).div_const (h:ℂ)).congr_fun
  intro n
  exact logarithmicPoleSlope_eq_difference _ hu hv

theorem norm_logarithmicPoleSlope_sub_residue_le {ω : ℂ} (hω : ω ≠ 0) (u : ℝ) {h : ℝ}
    (hh : h ≠ 0) (hsmall : ‖ω*(h:ℂ)‖ ≤ 1) :
    ‖logarithmicPoleSlope ω u h - Complex.exp (ω*u)/ω‖ ≤ Real.exp (ω.re*u)*|h| := by
  have hc := Complex.ofReal_ne_zero.mpr hh
  have he : logarithmicPoleSlope ω u h - Complex.exp (ω*u)/ω =
      Complex.exp (ω*u)*(Complex.exp (ω*h)-1-ω*h)/((h:ℂ)*ω^2) := by
    dsimp only [logarithmicPoleSlope]
    field_simp
  rw [he,norm_div,norm_mul,Complex.norm_exp,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have H := Complex.norm_exp_sub_one_sub_id_le hsmall
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow] at H
  rw [div_le_iff₀ (mul_pos (abs_pos.mpr hh) (sq_pos_of_pos (norm_pos_iff.mpr hω)))]
  exact (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq (by ring)

theorem norm_logarithmicPoleSlope_le_height {ω : ℂ} (him : ω.im ≠ 0) (u : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ‖logarithmicPoleSlope ω u h‖ ≤ Real.exp (ω.re*u)*(Real.exp (ω.re*h)+1)/(|h| * ω.im^2) := by
  have he : ‖Complex.exp (ω*h)-1‖ ≤ Real.exp (ω.re*h)+1 := by
    simpa only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,norm_one] using norm_sub_le (Complex.exp (ω*h)) 1
  simp only [logarithmicPoleSlope,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    (mul_pos (abs_pos.mpr hh) (sq_pos_of_ne_zero him))
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ω.im) (Complex.abs_im_le_norm ω) 2

theorem norm_logarithmicPoleSlope_le_endpoints {ω : ℂ} (hω : ω ≠ 0) (u : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ‖logarithmicPoleSlope ω u h‖ ≤ (Real.exp (ω.re*(u+h))+Real.exp (ω.re*u))/‖ω‖ := by
  have he := norm_cexp_sub_cexp_le (ω*(h:ℂ)) 0
  simp only [Complex.exp_zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,norm_one] at he
  simp only [logarithmicPoleSlope,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [div_le_div_iff₀ (mul_pos (abs_pos.mpr hh) (sq_pos_of_pos (norm_pos_iff.mpr hω))) (norm_pos_iff.mpr hω),
    mul_add ω.re u h,Real.exp_add]
  calc
    _ ≤ (Real.exp (ω.re*u)*(‖ω‖*|h| * (Real.exp (ω.re*h)+1)))*‖ω‖ := by gcongr
    _ = _ := by ring

end LixiangAnalyticNumberTheory.AnalyticTools
