import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
open MeasureTheory Set Real
namespace CriticalScale
theorem beta_unit {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x in Ioo (0:ℝ) 1, x^(a-1)*(1-x)^(b-1)) = ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num),← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex,← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx,hx'⟩ => ?_
    norm_cast
    rw [←Complex.ofReal_cpow,←Complex.ofReal_cpow,RCLike.re_to_complex,Complex.re_mul_ofReal,Complex.ofReal_re]
    all_goals linarith
  · convert Complex.betaIntegral_convergent (u:=a) (v:=b) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),IntegrableOn]

theorem beta_prime {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x in Ioi (0:ℝ), x^(a-1)*(1+x)^(-(a+b))) = ProbabilityTheory.beta a b := by
  let F := fun x : ℝ => x/(1+x)
  let D := fun x : ℝ => 1/(1+x)^2
  have hder (x : ℝ) (hx : 0<x) : HasDerivAt F (D x) x := by
    have h := (hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)) (by simp; linarith)
    change HasDerivAt F ((1*(1+x)-x*(0+1))/(1+x)^2) x at h
    convert h using 1 <;> dsimp [D] <;> ring
  have him : F '' Ioi (0:ℝ)=Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : 0<x := hx
      exact ⟨div_pos hx' (by linarith), (div_lt_one (by linarith : 0<1+x)).2 (by linarith)⟩
    · rintro ⟨hy,hy'⟩
      have h : 0<1-y := by linarith
      refine ⟨y/(1-y),div_pos hy h,?_⟩
      dsimp [F]; field_simp; ring
  have hinj : InjOn F (Ioi 0) := by
    intro x hx y hy he
    have hx' : 0<x := hx
    have hy' : 0<y := hy
    change x/(1+x)=y/(1+y) at he
    have H := (div_eq_div_iff (by linarith : 1+x≠0) (by linarith : 1+y≠0)).mp he
    linarith
  have H := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a:=(0:ℝ)))
    (fun x hx => (hder x hx).hasDerivWithinAt) hinj (fun u : ℝ => u^(a-1)*(1-u)^(b-1))
  rw [him,beta_unit ha hb] at H
  rw [H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0<x := hx
  have hp : 0<1+x := by linarith
  have h1 : 1-F x=1/(1+x) := by dsimp [F]; field_simp; ring
  change x^(a-1)*(1+x)^(-(a+b))=|D x| • ((F x)^(a-1)*(1-F x)^(b-1))
  rw [smul_eq_mul,abs_of_pos (show 0<D x from div_pos one_pos (sq_pos_of_pos hp)),h1]
  dsimp only [F,D]
  rw [Real.div_rpow hx'.le hp.le,Real.div_rpow zero_le_one hp.le,Real.one_rpow]
  have he : (1+x)^(a-1)*(1+x)^(b-1)*(1+x)^2=(1+x)^(a+b) := by
    rw [←Real.rpow_two,←Real.rpow_add hp,←Real.rpow_add hp]
    congr 1; ring
  rw [Real.rpow_neg hp.le,←he]
  field_simp
  <;> ring
end CriticalScale
