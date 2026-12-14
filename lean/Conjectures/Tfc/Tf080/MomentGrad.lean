import Conjectures.Tfc.Tf080.MomentSlope
import Conjectures.Tfc.Tf080.MomentYoung

namespace TF080
open Real
noncomputable section
def fee (e t x : ℝ) := x^(2-e)+x^(2+t*e) +
    (t*x^(2-e)+x^(2+t*e)-(1+t)*x^2)/(t*e^2)

private lemma factor {x : ℝ} (hx : 0<x) (e t : ℝ) :
    x^(2-e)=x^2*x^(-e) ∧ x^(2+t*e)=x^2*x^(t*e) := by
  rw [sub_eq_add_neg, rpow_add hx, rpow_add hx 2 (t*e), rpow_two]
  exact ⟨rfl,rfl⟩

lemma feeControl {e t x : ℝ} (he : 0<e) (ht : 0<t) (ht' : t≤1) (hx : 0<x) :
    x^2*(x^(-e)+x^(t*e)) ≤ fee e t x ∧
    (x*|x^(t*e)-x^(-e)|/e)^2 ≤ 4*fee e t x*(x^(-e)+x^(t*e)) := by
  let a := x^(-e/2)
  let b := x^(t*e/2)
  have ha : a^2 = x^(-e) := by
    rw [show a=x^(-e/2) from rfl,← Real.rpow_mul_natCast hx.le]
    norm_num
  have hb : b^2 = x^(t*e) := by
    rw [show b=x^(t*e/2) from rfl,← Real.rpow_mul_natCast hx.le]
    norm_num
  have h := momentYoung (e:=e) ht ht' hx
  change t*(a-b)^2 ≤ 2*(t*a^2+b^2-(1+t)) at h
  have h' : x^2*(a-b)^2/e^2 ≤ 2*(fee e t x - x^2*(x^(-e)+x^(t*e))) := by
    rw [fee,(factor hx e t).1,(factor hx e t).2,←ha,←hb]
    field_simp
    linarith only [h]
  have h0 := show 0≤x^2*(a-b)^2/e^2 by positivity
  refine ⟨by linarith,?_⟩
  have h'' : x^2*(a-b)^2/e^2 ≤ 2*fee e t x := by
    linarith [(show 0 ≤ x^2*(x^(-e)+x^(t*e)) by positivity)]
  have hsum : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  rw [←ha,←hb,div_pow,mul_pow,sq_abs]
  calc
    _ = x^2*(a-b)^2/e^2*(a+b)^2 := by ring
    _ ≤ 2*fee e t x*(2*(a^2+b^2)) :=
        mul_le_mul h'' hsum (sq_nonneg _) (h0.trans h'')
    _ = _ := by ring

private lemma ratio {e t r : ℝ} (he : 0<e) (he' : e≤1/2) (ht : 0<t) (ht' : t≤1)
    (hr : 0<r) (hr' : r≤1) :
    |r^(1+t*e)-r^(1-e)| ≤ 4*e := by
  have hl := Real.log_nonpos hr.le hr'
  have aux : r^(1-e)*(-log r) ≤ 2 := by
    rw [rpow_def_of_pos hr,←le_div_iff₀' (exp_pos _),div_eq_mul_inv,←exp_neg]
    linarith only [add_one_le_exp (-(log r*(1-e))),
      mul_le_mul_of_nonpos_right he' hl]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge hr hr'
      (by nlinarith : 1-e≤1+t*e))), neg_sub,
      show 1+t*e=(1-e)+(1+t)*e by ring, rpow_add hr, rpow_def_of_pos hr ((1+t)*e)]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log r*((1+t)*e)))
      (by positivity : 0≤r^(1-e)),mul_le_mul_of_nonneg_right aux (show 0≤(1+t)*e by positivity),
      mul_le_mul_of_nonneg_right ht' he.le]

private lemma approxGrad (b : Bool) {e t x z : ℝ} (he : 0<e) (he' : e≤1/2) (ht : 0<t)
    (ht' : t≤1) (hz : 0<z) (hz' : z≤x) :
    |grad b e t z| ≤ 12*(x*(x^(-e)+x^(t*e)))+2*(x*|x^(t*e)-x^(-e)|/e) := by
  have hx := hz.trans_le hz'
  have h1 := rpow_le_rpow hz.le hz' (show 0≤1-e by linarith)
  have h2 := rpow_le_rpow hz.le hz' (show 0≤1+t*e by positivity)
  have hx1 : x^(1-e)=x*x^(-e) := by rw [sub_eq_add_neg,rpow_add hx,rpow_one]
  have hx2 : x^(1+t*e)=x*x^(t*e) := by rw [rpow_add hx,rpow_one]
  rw [hx1] at h1
  rw [hx2] at h2
  have hv : |z^(1+t*e)-z^(1-e)| ≤ 4*e*(x*x^(t*e))+x*|x^(t*e)-x^(-e)| := by
    let r := z/x
    have hr : 0<r := by unfold r; positivity
    have hr' : r≤1 := (div_le_one hx).mpr hz'
    have hz0 : z=r*x := (div_mul_cancel₀ _ hx.ne').symm
    rw [hz0,mul_rpow hr.le hx.le,mul_rpow hr.le hx.le,hx1,hx2]
    rw [show r^(1+t*e)*(x*x^(t*e))-r^(1-e)*(x*x^(-e)) =
        (r^(1+t*e)-r^(1-e))*(x*x^(t*e))+r^(1-e)*x*(x^(t*e)-x^(-e)) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (by positivity : 0<x*x^(t*e)),abs_mul,
      abs_of_pos (by positivity : 0<r^(1-e)*x)]
    exact add_le_add (mul_le_mul_of_nonneg_right (ratio he he' ht ht' hr hr') (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hx.le
        (rpow_le_one hr.le hr' (by linarith))) (abs_nonneg _))
  cases b
  · simp only [grad,Bool.false_eq_true,ite_false]
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    linarith only [h1,show 0≤x*x^(-e) by positivity,show 0≤x*x^(t*e) by positivity,
      show 0≤e*z^(1-e) by positivity,show 0≤x*|x^(t*e)-x^(-e)|/e by positivity]
  · simp only [grad,ite_true]
    rw [abs_div,abs_of_pos he]
    field_simp
    have ht2 := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity : 0≤z^(1+t*e)) ht').trans h2) he.le
    apply abs_le.mpr
    constructor <;> linarith only [ht2,(abs_le.mp hv).1,(abs_le.mp hv).2,
      mul_le_mul_of_nonneg_left h1 he.le,
      show 0≤e*z^(1-e) by positivity, show 0≤e*t*z^(1+t*e) by positivity,
      show 0≤e*x*x^(-e) by positivity, show 0≤e*x*x^(t*e) by positivity]

lemma gradBound (b : Bool) {e t x z : ℝ} (he : 0<e) (he' : e≤1/2) (ht : 0<t)
    (ht' : t≤1) (hz : 0<z) (hz' : z≤x) :
    (grad b e t z)^2 ≤ 400*fee e t x*(x^(-e)+x^(t*e)) := by
  have hx := hz.trans_le hz'
  obtain ⟨ha,hb⟩ := feeControl he ht ht' hx
  have h1 := mul_le_mul_of_nonneg_right ha (by positivity : 0≤x^(-e)+x^(t*e))
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (approxGrad b he he' ht ht' hz hz') 2
  rw [sq_abs] at h2
  linarith only [h2,h1,hb, show 0 ≤ fee e t x*(x^(-e)+x^(t*e)) from
    mul_nonneg ((by positivity : 0≤x^2*(x^(-e)+x^(t*e))).trans ha) (by positivity),
    sq_nonneg (12*(x*(x^(-e)+x^(t*e)))-2*(x*|x^(t*e)-x^(-e)|/e))]
end
end TF080
