import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Convex
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsIntegratedPoleTransform
-- Ported from AnalyticNumberTheory.AnalyticTools.SelbergKernel in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section
open Real Complex Set
namespace AnalyticNumberTheory.AnalyticTools

theorem norm_cexp_sub_cexp_le (z w : ℂ) :
    ‖Complex.exp z-Complex.exp w‖≤‖z-w‖*(‖Complex.exp z‖+‖Complex.exp w‖) := by
  let M := max z.re w.re
  have h := (convex_halfSpace_re_le M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu => by rw [Complex.norm_exp];exact Real.exp_le_exp.mpr hu)
    (show w.re≤M from le_max_right _ _) (show z.re≤M from le_max_left _ _)
  rw [mul_comm] at h
  apply h.trans
  gcongr
  simp only [Complex.norm_exp]
  rcases le_total z.re w.re with h|h
  · dsimp only [M];rw [max_eq_right h];linarith [Real.exp_pos z.re]
  · dsimp only [M];rw [max_eq_left h];linarith [Real.exp_pos w.re]

private theorem norm_log_quadratic {u : ℂ} (hu : ‖u‖≤1/2) :
    ‖Complex.log (1+u)-(u-u^2/2)‖≤‖u‖^3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (by linarith : ‖u‖<1)
  have he : Complex.logTaylor (2+1) u=u-u^2/2 := by norm_num [Complex.logTaylor_succ,Complex.logTaylor_zero];ring
  rw [he] at h
  apply h.trans
  norm_num
  have hinv : (1-‖u‖)⁻¹≤2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)
  nlinarith [mul_le_mul_of_nonneg_left hinv (show 0≤‖u‖^3 by positivity),show 0≤‖u‖^3 by positivity]

theorem norm_cpow_sub_quadratic_le {x : ℝ} (hx : 0<x) {s : ℂ} (hσ : 0≤s.re)
    {u : ℂ} (hu : ‖u‖≤1/2) :
    let z := (x:ℂ)*(1+u)
    let G := (x:ℂ)^(-s)*Complex.exp (-(s.im:ℂ)*I*(u-u^2/2))
    ‖z^(-s)-G‖≤(2*s.re*‖u‖+|s.im| *‖u‖^3)*(‖z^(-s)‖+‖G‖) := by
  intro z G
  let L := Complex.log (1+u)
  let V := u-u^2/2
  have hone : 1+u≠0 := by
    intro he
    have h : u= -1 := by linear_combination he
    rw [h,norm_neg,norm_one] at hu;norm_num at hu
  have hz : z≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hone
  let A := Complex.log z*(-s)
  let B := Complex.log x*(-s) - (s.im:ℂ)*I*V
  have he : Complex.exp A=z^(-s) := (Complex.cpow_def_of_ne_zero hz _).symm
  have he' : Complex.exp B=G := by
    dsimp only [B,G,V];rw [sub_eq_add_neg,Complex.exp_add,←Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
    congr 2;ring
  have HD : A-B= -(s.re:ℂ)*L-(s.im:ℂ)*I*(L-V) := by
    dsimp only [A,B,z,L];rw [Complex.log_ofReal_mul hx hone,Complex.ofReal_log hx.le]
    linear_combination Complex.log (1+u)*(Complex.re_add_im s)
  have hL : ‖L‖≤2*‖u‖ := (Complex.norm_log_one_add_half_le_self hu).trans (by linarith [norm_nonneg u])
  have hV := norm_log_quadratic hu
  have hD : ‖A-B‖≤2*s.re*‖u‖+|s.im| *‖u‖^3 := by
    rw [HD];apply (norm_sub_le _ _).trans
    simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ]
    nlinarith [mul_le_mul_of_nonneg_left hL hσ,mul_le_mul_of_nonneg_left hV (abs_nonneg s.im)]
  rw [←he,←he']
  exact (norm_cexp_sub_cexp_le A B).trans (mul_le_mul_of_nonneg_right hD (by positivity))

end AnalyticNumberTheory.AnalyticTools

end

end

section


noncomputable section

open Complex

namespace AnalyticNumberTheory.AnalyticTools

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

end AnalyticNumberTheory.AnalyticTools

end

end

section


noncomputable section

open Complex

namespace AnalyticNumberTheory.AnalyticTools

theorem norm_logarithmicPoleSlope_le_inv_sq (ω : ℂ) (u h : ℝ) :
    ‖logarithmicPoleSlope ω u h‖ ≤
      (Real.exp (ω.re*u) * (Real.exp (ω.re*h)+1) / |h|) * (‖ω‖^2)⁻¹ := by
  have he := norm_sub_le (Complex.exp (ω*(h : ℂ))) 1
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, norm_one] at he
  rw [logarithmicPoleSlope, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (ω.re*u) * (Real.exp (ω.re*h)+1) / (|h| * ‖ω‖^2) := by gcongr
    _ = _ := by ring

theorem norm_selbergKernel_le_poisson {ω : ℂ} {δ u : ℝ}
    (hω : ω.re = -δ) (hu : 0 < u) (hδu : 2 ≤ δ*u) :
    ‖logarithmicPoleSlope ω u u‖ ≤ Real.exp (-(δ*u)) * δ * (‖ω‖^2)⁻¹ := by
  refine (norm_logarithmicPoleSlope_le_inv_sq ω u u).trans ?_
  rw [hω, neg_mul, abs_of_pos hu]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sq_nonneg _))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (div_le_iff₀ hu).mpr
  linarith [Real.exp_le_one_iff.mpr (show -(δ*u) ≤ 0 by linarith)]

end AnalyticNumberTheory.AnalyticTools

end

end
