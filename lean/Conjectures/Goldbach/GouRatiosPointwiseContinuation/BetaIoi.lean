import Mathlib
open scoped Topology
open Complex Set MeasureTheory
namespace GouBetaIoi
noncomputable section

def changeVar (x:ℝ) : ℝ := x/(1-x)

theorem change_deriv {x:ℝ} (hx:x∈Ioo (0:ℝ) 1) :
    HasDerivAt changeVar (1/(1-x)^2) x := by
  have hd:=(hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) (by change 1-x≠0; exact (sub_pos.mpr hx.2).ne' )
  convert hd using 1
  · rfl
  · dsimp
    ring

theorem change_image : changeVar '' Ioo (0:ℝ) 1=Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change 0<x/(1-x)
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hy
    have hy':0<y:=hy
    refine ⟨y/(1+y),⟨by positivity,?_⟩,?_⟩
    · apply (div_lt_one (by positivity)).mpr
      linarith
    · unfold changeVar
      field_simp
      ring

theorem change_inj : InjOn changeVar (Ioo (0:ℝ) 1) := by
  intro x hx y hy he
  have he':x/(1-x)=y/(1-y):=he
  have hcross: x*(1-y)=y*(1-x):=(div_eq_div_iff (by linarith [hx.2]) (by linarith [hy.2])).mp he'
  nlinarith

def integrand (s a:ℂ) (x:ℝ) : ℂ := (x:ℂ)^(s-1)*(1+(x:ℂ))^(-a)

theorem change_integrand (s a:ℂ) {x:ℝ} (hx:x∈Ioo (0:ℝ) 1) :
    |1/(1-x)^2| • integrand s a (changeVar x)=
      (x:ℂ)^(s-1)*(1-(x:ℂ))^(a-s-1) := by
  have hx0:0<x:=hx.1
  have hy:0<1-x:=by linarith [hx.2]
  have hyC:(1-(x:ℂ))≠0:=by exact_mod_cast hy.ne'
  rw [abs_of_nonneg (by positivity),Complex.real_smul]
  unfold integrand changeVar
  push_cast
  have hsum:1+(x:ℂ)/(1-(x:ℂ))=(1-(x:ℂ))⁻¹:=by field_simp; ring
  rw [hsum]
  have hdiv:((x:ℂ)/(1-(x:ℂ)))^(s-1)=(x:ℂ)^(s-1)/(1-(x:ℂ))^(s-1):=by
    simpa using Complex.div_cpow_ofReal_nonneg hx0.le hy.le (s-1)
  rw [hdiv,Complex.inv_cpow _ _ (by rw [show (1:ℂ)-(x:ℂ)=((1-x:ℝ):ℂ) by simp,Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne)]
  rw [← Complex.cpow_neg,neg_neg]
  have hpow:(1-(x:ℂ))^(-2:ℂ)*(1-(x:ℂ))^(-(s-1))*(1-(x:ℂ))^a=
      (1-(x:ℂ))^(a-s-1):=by
    rw [← Complex.cpow_add _ _ hyC,← Complex.cpow_add _ _ hyC]
    congr 1
    ring
  rw [Complex.cpow_neg,Complex.cpow_ofNat,Complex.cpow_neg] at hpow
  rw [← hpow]
  ring

theorem beta_integral (s a:ℂ) :
    (∫ x:ℝ in Ioi 0,integrand s a x)=Complex.betaIntegral s (a-s) := by
  rw [← change_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx=>(change_deriv hx).hasDerivWithinAt) change_inj]
  have he:(∫ x:ℝ in Ioo 0 1,|1/(1-x)^2| • integrand s a (changeVar x))=
      ∫ x:ℝ in Ioo 0 1,(x:ℂ)^(s-1)*(1-(x:ℂ))^(a-s-1):=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx=>change_integrand s a hx)
  rw [he,Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]

theorem beta_integrable {s a:ℂ} (hs:0<s.re) (ha:s.re<a.re) :
    IntegrableOn (integrand s a) (Ioi 0) := by
  rw [← change_image,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x hx=>(change_deriv hx).hasDerivWithinAt) change_inj]
  have hb:=Complex.betaIntegral_convergent hs (show 0<(a-s).re by rw [Complex.sub_re]; linarith)
  have hi:IntegrableOn (fun x:ℝ=>(x:ℂ)^(s-1)*(1-(x:ℂ))^(a-s-1)) (Ioo 0 1) := by
    exact hb.1.mono_set Ioo_subset_Ioc_self
  exact hi.congr_fun (fun x hx=>(change_integrand s a hx).symm) measurableSet_Ioo

theorem beta_eq_gamma {s a:ℂ} (hs:0<s.re) (ha:s.re<a.re) :
    (∫ x:ℝ in Ioi 0,integrand s a x)=Complex.Gamma s*Complex.Gamma (a-s)/Complex.Gamma a := by
  rw [beta_integral]
  have hh:=Complex.Gamma_mul_Gamma_eq_betaIntegral hs (show 0<(a-s).re by rw [Complex.sub_re]; linarith)
  rw [add_sub_cancel] at hh
  exact (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos (by linarith))).mpr (by rw [hh]; ring)

end
end GouBetaIoi
