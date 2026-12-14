import Conjectures.Tfc.Tf080.PotBound

namespace TF080
open Real TF082Q
noncomputable section

private lemma coeff {t e : ℝ} (ht : 0<t) (ht' : t≤1) (he : 0<e) (he' : e ≤ t/64) :
    t/4 ≤ c1 e t*(1-e) ∧ 1-2*t ≤ c2 e t ∧ 1/4 ≤ c2 e t := by
  have h : t/2 ≤ ea e t := by
    unfold ea
    have := (le_div_iff₀ (by positivity : 0<1+t)).mpr
      (show t/2*(1+t) ≤ t by nlinarith)
    exact this.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have h' : (1-e)/(1+t) ≤ c2 e t := by
    have hv : (1-e)/(1+t) ≤ eb e t := by
      unfold eb
      field_simp
      nlinarith [sq_nonneg e]
    rw [c2]
    nlinarith only [hv, mul_nonneg (show 0≤eb e t from
      (div_nonneg (by linarith : 0 ≤ 1-e) (by positivity)).trans hv)
      (show 0≤t*e by positivity)]
  refine ⟨?_,le_trans ?_ h',le_trans ?_ h'⟩
  · have hx : 1/2 ≤ (2-e)/2*(1-e) := by nlinarith [sq_nonneg e]
    unfold c1
    rw [mul_div_assoc, mul_assoc]
    nlinarith only [mul_le_mul h hx (by norm_num) (by linarith)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

private lemma secPos {t e x y : ℝ} (ht : 0<t) (ht' : t≤1) (he : 0<e) (he' : e ≤ t/64)
    (hx : 0<x) (hy : 0<y) (hyx : y ≤ x) :
    (1/4)*x^(t*e) ≤ sec e t x y := by
  obtain ⟨h,_,hc⟩ := coeff ht ht' he he'
  have hc1 : 0 ≤ c1 e t := by
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos hn (show 0<1-e by linarith)]
  rcases hyx.eq_or_lt with heq|hlt
  · subst y
    rw [sec,ite_eq_left rfl,charge]
    have : 1/4 ≤ c2 e t*(1+t*e) := by nlinarith [mul_nonneg (by linarith : 0≤c2 e t) (show 0≤t*e by positivity)]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg (by linarith) (by positivity)))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  rw [sec_mul,Phi,Phi,rpow_add hx 1 (t*e),rpow_add hy 1 (t*e),rpow_one,rpow_one]
  have h1 := mul_le_mul_of_nonneg_left (rpow_le_rpow hy.le hyx
    (show 0≤1-e by linarith)) hc1
  have h2 := mul_le_mul_of_nonneg_left (rpow_le_rpow hy.le hyx
    (show 0≤t*e by positivity)) (show 0≤c2 e t*y by nlinarith)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hc
    (show 0≤x^(t*e)*(x-y) from mul_nonneg (by positivity) (sub_nonneg.mpr hyx))]

private lemma lower {t e x : ℝ} (ht : 0<t) (ht' : t≤1) (he : 0<e) (he' : e ≤ t/64)
    (hx : 0<x) :
    1 - 19*t + t/8*x^(-e) ≤ charge e t x := by
  obtain ⟨ha,hb,hc⟩ := coeff ht ht' he he'
  have hd : c2 e t ≤ 1 := by
    have : 0 ≤ c1 e t := by
      by_contra! hn
      linarith [mul_neg_of_neg_of_pos hn (show 0<1-e by linarith)]
    linarith [csum e ht]
  have hv : 1-16*t - t/16*x^(-e) ≤ x^(t*e) := by
    have hl := log_le_sub_one_of_pos (show 0<x^(-e)/16 by positivity)
    rw [log_div (by positivity) (by norm_num), log_rpow hx] at hl
    rw [rpow_def_of_pos hx (t*e)]
    apply le_trans _ (add_one_le_exp _)
    nlinarith only [mul_le_mul_of_nonneg_left hl ht.le,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)) ht.le,ht]
  have hj : c2 e t ≤ c2 e t * (1+t*e) := by
    nlinarith [mul_nonneg (show 0≤c2 e t by linarith) (show 0≤t*e by positivity)]
  rw [charge]
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0≤x^(-e)),
    mul_le_mul_of_nonneg_right hj (by positivity : 0≤x^(t*e)),
    mul_le_mul_of_nonneg_left hv (show 0≤c2 e t by linarith),hb,
    mul_le_mul_of_nonneg_right hd ht.le,
    mul_le_mul_of_nonneg_right hd (show 0≤t*x^(-e) by positivity),ht,
    (show 0≤t*x^(-e) by positivity)]


private lemma scale {t e s z : ℝ} (ht : 0<t) (ht' : t≤1/100) (he : 0<e) (he' : e ≤ t/64)
    (hz : 0<z) (hs : s ≤ -2/3*log z + 1) :
    exp (e^2*s) ≤ 1+t + (t/16)*z^(-e) := by
  have h : exp (e^2) ≤ 1 + t := by
    have hh := Real.abs_exp_sub_one_sub_id_le (x:=e^2)
      (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
    have h1 : e^2 ≤ e := by nlinarith
    nlinarith [le_trans (le_abs_self _) hh]
  have hmix : exp (2/3*e*(log z*(-e))) ≤ 1 + (2/3*e)*z^(-e) := by
    have h0 : 0 ≤ (2/3:ℝ)*e := by positivity
    have h1 : 1-(2/3:ℝ)*e ≥ 0 := by linarith
    have hv := convexOn_exp.2 (Set.mem_univ (log z*(-e))) (Set.mem_univ (0:ℝ))
      h0 h1 (by ring)
    rw [Real.rpow_def_of_pos hz]
    simp only [smul_eq_mul, mul_zero, add_zero,exp_zero,mul_one] at hv
    linarith
  have h2 : (1+t)*(2/3*e) ≤ t/16 := by nlinarith
  calc
    _ ≤ exp (e^2+2/3*e*(log z*(-e))) := exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg e)])
    _ ≤ (1+t)*(1+(2/3*e)*z^(-e)) := by
      rw [exp_add]
      exact mul_le_mul h hmix (exp_pos _).le (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0≤z^(-e))]

lemma momentPot {t e s x y : ℝ} (ht : 0<t) (ht' : t≤1/100) (he : 0<e) (he' : e ≤ t/64)
    (hx : 0<x) (hy : 0<y) (hs : s ≤ -2/3*log (max x y) + 1) :
    exp (-(e^2)*s)*((max x y)^(-e)+(max x y)^(t*e)) ≤
      16*((1+50*t)*(exp (-(e^2)*s)*sec e t x y)-1)/t := by
  have h1 : 1-19*t+t/8*(max x y)^(-e) ≤ sec e t x y := by
    obtain ⟨z,hz,h⟩ := sec_mid e t hx hy
    have hz' := (lt_min hx hy).trans_le hz.1
    rw [h]
    apply le_trans _ (lower ht (by linarith) he he' hz')
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hz' hz.2 (by linarith)) (by positivity))
  have h2 : (1/4)*(max x y)^(t*e) ≤ sec e t x y := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,sec_comm]
      exact secPos ht (by linarith) he he' hy hx h
    rw [max_eq_left h]
    exact secPos ht (by linarith) he he' hx hy h
  have h3 := scale ht ht' he he' (lt_max_of_lt_left hx) hs
  have h4 : 1/2 ≤ sec e t x y := by linarith [(show 0≤t/8*(max x y)^(-e) by positivity)]
  apply (le_div_iff₀ ht).mpr
  have h5 := mul_le_mul_of_nonneg_left (show
      exp (e^2*s)+(t/16)*((max x y)^(-e)+(max x y)^(t*e)) ≤ (1+50*t)*sec e t x y by
        linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 ht.le,
          mul_le_mul_of_nonneg_left h4 ht.le,ht])
      (exp_pos (-(e^2)*s)).le
  rw [mul_add,←exp_add, show -(e^2)*s+e^2*s=0 by ring,exp_zero] at h5
  linarith only [h5]
end
end TF080
