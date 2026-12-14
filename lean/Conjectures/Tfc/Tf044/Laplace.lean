import Mathlib

noncomputable section
open MeasureTheory Filter Set Real
namespace TF44

private theorem cosHalf {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    IntegrableOn (fun x => exp (-a*x)*cos (ξ*x)) (Ioi (0:ℝ)) volume ∧
    (∫ x in Ioi (0:ℝ), exp (-a*x)*cos (ξ*x)) = a/(ξ^2+a^2) := by
  let w : ℂ := -(a:ℂ) + (ξ:ℂ)*Complex.I
  have hw : w.re < 0 := by simpa [w]
  have hi := integrableOn_exp_mul_complex_Ioi hw 0
  have h (x : ℝ) : exp (-a*x)*cos (ξ*x) = (Complex.exp (w*x)).re := by
    simp [Complex.exp_re,w]
  simp_rw [h]
  refine ⟨hi.re,?_⟩
  rw [← RCLike.re_eq_complex_re, integral_re hi, integral_exp_mul_complex_Ioi hw]
  simp [w,Complex.div_re,Complex.normSq_apply,sq,add_comm]

private theorem laplaceHalf {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (∫ x in Ioi (0:ℝ), exp (-a*x)*(2*(1-cos (ξ*x)))) =
      2/a*ξ^2/(ξ^2+a^2) := by
  have he (x : ℝ) : exp (-a*x)*(2*(1-cos (ξ*x))) =
      2*(exp (-a*x)-exp (-a*x)*cos (ξ*x)) := by ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
    (cosHalf ha ξ).1, (cosHalf ha ξ).2,integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  rw [mul_zero,exp_zero,neg_div_neg_eq]
  field_simp
  ring

theorem laplaceTerm {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (exp (-a*|x|)*(2*(1-cos (ξ*x))))) =
      ENNReal.ofReal (4/a*ξ^2/(ξ^2+a^2)) := by
  have he : (∫ x : ℝ, exp (-a*|x|)) = 2/a := by
    rw [integral_comp_abs (f:=fun x => exp (-a*x)), integral_exp_mul_Ioi (neg_lt_zero.mpr ha),
      mul_zero,exp_zero,neg_div_neg_eq]
    ring
  have hi : Integrable (fun x : ℝ => exp (-a*|x|)) volume := by
    by_contra h
    exact (by positivity : 0 < 2/a).ne (by rw [←he,integral_undef h])
  have hp (x : ℝ) : 0 ≤ exp (-a*|x|)*(2*(1-cos (ξ*x))) :=
    mul_nonneg (exp_pos _).le (by linarith [cos_le_one (ξ*x)])
  have hj : Integrable (fun x : ℝ => exp (-a*|x|)*(2*(1-cos (ξ*x)))) volume := by
    refine (hi.mul_const 4).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos (ξ*x)]) (exp_pos _).le
  have heq (x : ℝ) : cos (ξ*x) = cos (ξ*|x|) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx,mul_neg,cos_neg]
  rw [←ofReal_integral_eq_lintegral_ofReal hj (.of_forall hp)]
  conv_lhs => enter [1,2,x]; rw [heq x]
  rw [integral_comp_abs (f:=fun x => exp (-a*x)*(2*(1-cos (ξ*x)))),laplaceHalf ha]
  congr 1
  ring
end TF44
