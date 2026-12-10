import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Laplace
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Selector

/- The Laplace transform and Fourier identity use the already verified
Goldbach GouRatiosPointwiseContinuation result (Verify a606aaa77).
Here a cancellation identity shifts the Mellin domain by two, and a rotation
of the complex Laplace rate proves the explicit bound. -/
open Set Filter MeasureTheory
namespace SelectorMellinProof
noncomputable section

private theorem re_rate (d v : ℝ) :
    ((d:ℂ)-(v:ℂ)*Complex.I).re = d := by
  simp [Complex.mul_re]

private theorem im_rate (d v : ℝ) :
    ((d:ℂ)-(v:ℂ)*Complex.I).im = -v := by
  simp [Complex.mul_im]

private theorem transform_bound {s r : ℂ} {k : ℝ}
    (hs : 0 < s.re) (hk : 0<k) (hr : k ≤ r.re) :
    ‖GouLaplace.transform s r‖ ≤ Real.Gamma s.re / k ^ s.re := by
  have hr' := hk.trans_le hr
  have hneg : ∀ x : ℝ, 0 < x → -r.re*x ≤ -k*x :=
    fun x hx => mul_le_mul_of_nonneg_right (neg_le_neg hr) hx.le
  have hb : IntegrableOn (fun x:ℝ=>x^(s.re-1)*Real.exp (-k*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1)
      (by linarith : -1<s.re-1) (by norm_num : (0:ℝ)<1) hk
  unfold GouLaplace.transform
  calc
    _ ≤ ∫ x:ℝ in Ioi 0, ‖GouLaplace.kernel s r x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x:ℝ in Ioi 0, x^(s.re-1)*Real.exp (-k*x) := by
      apply integral_mono_ae (GouLaplace.kernel_integrable hs hr').norm hb
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [GouLaplace.norm_kernel s r hx]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hneg x hx))
        (Real.rpow_nonneg hx.le _)
    _ = _ := by
      rw [show (fun x:ℝ => x^(s.re-1)*Real.exp (-k*x)) =
          (fun x:ℝ => x^(s.re-1)*Real.exp (-(k*x))) by
            funext x
            rw [neg_mul]]
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hk,
        Real.div_rpow (by norm_num) hk.le, Real.one_rpow, div_eq_mul_inv,
        one_mul, div_eq_mul_inv, mul_comm]

private theorem rotation_of_rate {d v φ θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hφ : |φ| = θ) (hv : |v| ≤ 2*Real.pi) :
    d*Real.cos θ - 2*Real.pi*Real.sin θ ≤
      (((d:ℂ)-(v:ℂ)*Complex.I)*Complex.exp ((φ:ℂ)*Complex.I)).re := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ
    (hθ'.trans_lt (by linarith [Real.pi_gt_three]))
  have hcases : φ = θ ∨ φ = -θ := by
    rcases le_total 0 φ with h | h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hφ)
    · exact Or.inr (by rw [abs_of_nonpos h] at hφ; linarith)
  rw [Complex.mul_re, re_rate, im_rate, Complex.exp_re, Complex.exp_im]
  have hpre : ((φ:ℂ)*Complex.I).re = 0 := by simp [Complex.mul_re]
  have hpim : ((φ:ℂ)*Complex.I).im = φ := by simp [Complex.mul_im]
  rw [hpre, hpim, Real.exp_zero, one_mul, one_mul]
  rcases abs_le.mp hv with ⟨hv₁,hv₂⟩
  rcases hcases with h|h
  · rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hv₁ hs.le]
  · rw [h, Real.cos_neg, Real.sin_neg]
    nlinarith [mul_le_mul_of_nonneg_right hv₂ hs.le]

theorem rotatedLaplace {d θ σ y v : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hd : 0 < d) (hσ : -2 < σ) (hv : |v| ≤ 2*Real.pi)
    (hk : 0 < d*Real.cos θ - 2*Real.pi*Real.sin θ) :
    ‖GouLaplace.transform (((σ+2:ℝ):ℂ)+(y:ℂ)*Complex.I) ((d:ℂ)-(v:ℂ)*Complex.I)‖ ≤
      Real.Gamma (σ+2) / (d*Real.cos θ - 2*Real.pi*Real.sin θ)^(σ+2) *
        Real.exp (-θ*|y|) := by
  let s : ℂ := ((σ+2:ℝ):ℂ)+(y:ℂ)*Complex.I
  let r : ℂ := (d:ℂ)-(v:ℂ)*Complex.I
  let φ : ℝ := if 0 ≤ y then θ else -θ
  let p : ℂ := (φ:ℂ)*Complex.I
  let r' : ℂ := r*Complex.exp p
  have hs_eq : s.re = σ+2 := by simp [s, Complex.mul_re]
  have hs : 0 < s.re := by rw [hs_eq]; linarith
  have hr : 0 < r.re := by simpa [r,re_rate] using hd
  have hφ : |φ| = θ := by by_cases hy : 0 ≤ y <;> simp [φ,hy, hθ.le]
  have hφlim : |φ| < Real.pi / 2 := by rw [hφ]; linarith [Real.pi_gt_three]
  have hφbounds := abs_lt.mp hφlim
  have hr_re : d*Real.cos θ - 2*Real.pi*Real.sin θ ≤ r'.re :=
    rotation_of_rate hθ hθ' hφ hv
  have hr' := hk.trans_le hr_re
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  have hr'0 : r' ≠ 0 := by intro h; simp [h] at hr'
  have hpim : p.im = φ := by simp [p, Complex.mul_im]
  have hlogp : Complex.log (Complex.exp p) = p := by
    apply Complex.log_exp <;> rw [hpim] <;> linarith [hφbounds.1,hφbounds.2,Real.pi_pos]
  have hargp : (Complex.exp p).arg = φ := by rw [← Complex.log_im, hlogp, hpim]
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  have hlogr : Complex.log r' = Complex.log r + p := by
    change Complex.log (r*Complex.exp p) = _
    rw [Complex.log_mul hr0 (Complex.exp_ne_zero _) ?_, hlogp]
    rw [hargp]
    exact ⟨by linarith [harg.1,hφbounds.1], by linarith [harg.2,hφbounds.2]⟩
  have hrotate : GouLaplace.transform s r = Complex.exp (p*s) * GouLaplace.transform s r' := by
    rw [GouLaplace.transform_eq hs hr, GouLaplace.transform_eq hs hr',
      Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr'0, hlogr,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hfac : ‖Complex.exp (p*s)‖ = Real.exp (-θ*|y|) := by
    have hre : (p*s).re = -φ*y := by simp [p,s,Complex.mul_re,Complex.mul_im]
    rw [Complex.norm_exp, hre]
    by_cases hy : 0 ≤ y
    · simp [φ, hy, abs_of_nonneg hy]
    · have hy' : y ≤ 0 := le_of_lt (lt_of_not_ge hy)
      rw [show φ = -θ by simp [φ,hy], abs_of_nonpos hy']
      congr 1
      ring
  change ‖GouLaplace.transform s r‖ ≤ _
  rw [hrotate, norm_mul, hfac, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa only [hs_eq] using transform_bound hs hk hr_re)
    (Real.exp_pos _).le

private theorem sinc_factor (x : ℝ) :
    Real.sinc (Real.pi*(x-1)) =
      x*(Real.sinc (Real.pi*x)+Real.sinc (Real.pi*(x-1))) := by
  by_cases hx0 : x = 0
  · subst x
    norm_num [Real.sinc_of_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero)]
  by_cases hx1 : x = 1
  · subst x
    norm_num [Real.sinc_of_ne_zero Real.pi_ne_zero]
  have hp0 := mul_ne_zero Real.pi_ne_zero hx0
  have hp1 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx1)
  have hsin : Real.sin (Real.pi*(x-1)) = -Real.sin (Real.pi*x) := by
    rw [show Real.pi*(x-1)=Real.pi*x-Real.pi by ring, Real.sin_sub]
    simp
  rw [Real.sinc_of_ne_zero hp0, Real.sinc_of_ne_zero hp1, hsin]
  field_simp [Real.pi_ne_zero,hx0,sub_ne_zero.mpr hx1]
  ring

private def μ : Measure ℝ := volume.restrict (Ioc (-1:ℝ) 1)
private def box : Measure (ℝ×ℝ) := μ.prod μ
private instance : IsFiniteMeasure μ := by
  unfold μ
  constructor
  simp [Real.volume_Ioc]
private instance : IsFiniteMeasure box := by
  unfold box
  infer_instance

private def freq (p : ℝ×ℝ) : ℝ := Real.pi*(p.1+p.2)
private def a (t : ℝ) : ℂ := (1+Complex.exp (((-Real.pi*t:ℝ):ℂ)*Complex.I))/2
private def A (p : ℝ×ℝ) : ℂ := a p.1*a p.2
private def osc (v x : ℝ) : ℂ := Complex.exp ((((v*x:ℝ):ℂ))*Complex.I)

private theorem norm_osc (v x : ℝ) : ‖osc v x‖ = 1 := by
  simp [osc,Complex.norm_exp,Complex.mul_re]

private theorem norm_a (t : ℝ) : ‖a t‖ ≤ 1 := by
  rw [a,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have h := norm_add_le (1:ℂ) (Complex.exp (((-Real.pi*t:ℝ):ℂ)*Complex.I))
  norm_num [Complex.norm_exp,Complex.mul_re] at h ⊢
  exact h

private theorem norm_A (p : ℝ×ℝ) : ‖A p‖ ≤ 1 := by
  rw [A,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_a p.1)).trans (norm_a p.2)

private theorem a_osc_expand (x t : ℝ) : a t*osc (Real.pi*t) x =
    (1/2:ℂ) *
      (Complex.exp (((Real.pi*x*t:ℝ):ℂ)*Complex.I) +
        Complex.exp (((Real.pi*(x-1)*t:ℝ):ℂ)*Complex.I)) := by
  unfold a osc
  have h1 : Complex.exp ((((Real.pi*t*x:ℝ):ℂ))*Complex.I) =
      Complex.exp (((Real.pi*x*t:ℝ):ℂ)*Complex.I) := by
    congr 3
    ring
  have h2 : Complex.exp (((-Real.pi*t:ℝ):ℂ)*Complex.I) *
      Complex.exp ((((Real.pi*t*x:ℝ):ℂ))*Complex.I) =
        Complex.exp (((Real.pi*(x-1)*t:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (1/2:ℂ)*h1 + (1/2:ℂ)*h2

private theorem integral_a_osc (x : ℝ) :
    ∫ t, a t*osc (Real.pi*t) x ∂μ =
      ((Real.sinc (Real.pi*x)+Real.sinc (Real.pi*(x-1)):ℝ):ℂ) := by
  simp_rw [a_osc_expand,integral_const_mul]
  unfold μ
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have hcont (r : ℝ) : Continuous (fun t:ℝ => Complex.exp ((((r*t:ℝ):ℂ))*Complex.I)) := by fun_prop
  rw [intervalIntegral.integral_add ((hcont _).intervalIntegrable _ _)
    ((hcont _).intervalIntegrable _ _), GouExactSelector.sinc_integral,
    GouExactSelector.sinc_integral, Complex.ofReal_add]
  ring

private theorem osc_mul (x : ℝ) (p : ℝ×ℝ) :
    osc (Real.pi*p.1) x * osc (Real.pi*p.2) x = osc (freq p) x := by
  unfold osc freq
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem selector_factor_box (x : ℝ) :
    ((Real.sinc (Real.pi*(x-1)):ℝ):ℂ)^2 =
      (x:ℂ)^2*(∫ p, A p*osc (freq p) x ∂box) := by
  have hpt (p : ℝ×ℝ) : A p*osc (freq p) x =
      (a p.1*osc (Real.pi*p.1) x)*(a p.2*osc (Real.pi*p.2) x) := by
    rw [← osc_mul x p]
    unfold A
    ring
  simp_rw [hpt]
  unfold box
  rw [show (∫ p:ℝ×ℝ, (a p.1*osc (Real.pi*p.1) x)*(a p.2*osc (Real.pi*p.2) x) ∂μ.prod μ) =
      (∫ t, a t*osc (Real.pi*t) x ∂μ) * (∫ t, a t*osc (Real.pi*t) x ∂μ) from
        integral_prod_mul (μ:=μ) (ν:=μ) (fun t=>a t*osc (Real.pi*t) x) (fun t=>a t*osc (Real.pi*t) x),
    integral_a_osc]
  nth_rw 1 [sinc_factor x]
  push_cast
  ring

private theorem box_mass : box.real Set.univ=4 := by
  unfold box μ
  simp [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
  norm_num

private theorem freq_bound : ∀ᵐ p ∂box, |freq p| ≤ 2*Real.pi := by
  have hp : ∀ᵐ p ∂box, p∈Ioc (-1:ℝ) 1 ×ˢ Ioc (-1:ℝ) 1 := by
    unfold box μ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hp] with p hp
  unfold freq
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have h : |p.1+p.2|≤2 := abs_le.mpr
    ⟨by linarith [hp.1.1,hp.2.1],by linarith [hp.1.2,hp.2.2]⟩
  nlinarith [Real.pi_pos]

private theorem exp_damping (d x : ℝ) :
    ((Real.exp (d*(1-x)):ℝ):ℂ) = Complex.exp (d:ℂ)*Complex.exp (-(d:ℂ)*(x:ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem shift_kernel (d : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x:ℂ)^(s-1) * ((Real.exp (d*(1-x))*Real.sinc (Real.pi*(x-1))^2 : ℝ):ℂ) =
      Complex.exp (d:ℂ) *
        (GouLaplace.kernel (s+2) (d:ℂ) x * (∫ p, A p*osc (freq p) x ∂box)) := by
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hh : (x:ℂ)^(s+2-1) = (x:ℂ)^(s-1)*(x:ℂ)^2 := by
    rw [show s+2-1 = s-1+(2:ℂ) by ring, Complex.cpow_add _ _ hx0,
      show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, Complex.cpow_natCast]
  rw [Complex.ofReal_mul, exp_damping, Complex.ofReal_pow, selector_factor_box, GouLaplace.kernel, hh]
  ring

private theorem kernel_osc (d v : ℝ) (s : ℂ) (x : ℝ) :
    GouLaplace.kernel s (d:ℂ) x * osc v x =
      GouLaplace.kernel s ((d:ℂ)-(v:ℂ)*Complex.I) x := by
  unfold GouLaplace.kernel osc
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem fubini_box (d : ℝ) (s : ℂ) (hd : 0<d) (hs : 0<s.re) :
    (∫ x:ℝ in Ioi 0, GouLaplace.kernel s (d:ℂ) x *
        (∫ p, A p*osc (freq p) x ∂box)) =
      ∫ p, A p * GouLaplace.transform s ((d:ℂ)-(freq p:ℂ)*Complex.I) ∂box := by
  have hk : IntegrableOn (GouLaplace.kernel s (d:ℂ)) (Ioi 0) :=
    GouLaplace.kernel_integrable hs (by simpa using hd)
  have hbase := hk.comp_snd box
  have hm : Measurable (fun p:(ℝ×ℝ)×ℝ => A p.1*osc (freq p.1) p.2) := by
    unfold A a osc freq
    fun_prop
  have hint : Integrable (fun p:(ℝ×ℝ)×ℝ =>
        GouLaplace.kernel s (d:ℂ) p.2 * (A p.1*osc (freq p.1) p.2))
      (box.prod (volume.restrict (Ioi 0))) := by
    apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact Eventually.of_forall fun p=>by
      change ‖GouLaplace.kernel s (d:ℂ) p.2 * (A p.1*osc (freq p.1) p.2)‖ ≤ _
      rw [norm_mul,norm_mul,norm_osc,mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_A _)
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun p=>by
    change (∫ x:ℝ in Ioi 0, GouLaplace.kernel s (d:ℂ) x * (A p*osc (freq p) x)) =
      A p * GouLaplace.transform s ((d:ℂ)-(freq p:ℂ)*Complex.I)
    unfold GouLaplace.transform
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      change GouLaplace.kernel s (d:ℂ) x * (A p*osc (freq p) x) =
        A p * GouLaplace.kernel s ((d:ℂ)-(freq p:ℂ)*Complex.I) x
      rw [← kernel_osc d (freq p)]
      ring

theorem bound (d θ σ y : ℝ) (hθ : 0<θ) (hθ' : θ≤1) (hσ : -2<σ)
    (hk : 0<d*Real.cos θ-2*Real.pi*Real.sin θ) :
    ‖mellin (fun x:ℝ=>((Real.exp (d*(1-x))*Real.sinc (Real.pi*(x-1))^2 : ℝ):ℂ))
       ((σ:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      4*Real.exp d*Real.Gamma (σ+2)/(d*Real.cos θ-2*Real.pi*Real.sin θ)^(σ+2)*
        Real.exp (-θ*|y|) := by
  let s : ℂ := (σ:ℂ)+(y:ℂ)*Complex.I
  let k : ℝ := d*Real.cos θ-2*Real.pi*Real.sin θ
  have hθπ : θ < Real.pi/2 := by linarith [Real.pi_gt_three]
  have hcos : 0<Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθπ⟩
  have hsin : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hd : 0<d := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hcos.le
    have h' := mul_pos (by positivity : 0<2*Real.pi) hsin
    linarith
  have hs : 0<(s+2).re := by simp [s,Complex.mul_re]; linarith
  have hshift : s+2 = (((σ+2:ℝ):ℂ)+(y:ℂ)*Complex.I) := by
    push_cast
    unfold s
    ring
  have hb : (∫ x:ℝ in Ioi 0, (x:ℂ)^(s-1) *
      ((Real.exp (d*(1-x))*Real.sinc (Real.pi*(x-1))^2 : ℝ):ℂ)) =
      Complex.exp (d:ℂ) * (∫ p, A p *
        GouLaplace.transform (s+2) ((d:ℂ)-(freq p:ℂ)*Complex.I) ∂box) := by
    rw [← fubini_box d (s+2) hd hs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact shift_kernel d s hx
  change ‖mellin _ s‖ ≤ _
  unfold mellin
  simp only [smul_eq_mul]
  rw [hb,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  have hint := norm_integral_le_of_norm_le_const (μ:=box)
    (C:=Real.Gamma (σ+2)/k^(σ+2)*Real.exp (-θ*|y|))
    (f:=fun p=>A p * GouLaplace.transform (s+2) ((d:ℂ)-(freq p:ℂ)*Complex.I)) (by
      filter_upwards [freq_bound] with p hp
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_A p)).trans ?_
      rw [hshift]
      exact rotatedLaplace hθ hθ' hd hσ hp hk)
  rw [box_mass] at hint
  calc
    _ ≤ Real.exp d * ((Real.Gamma (σ+2)/k^(σ+2)*Real.exp (-θ*|y|))*4) :=
      mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = _ := by unfold k; ring

end
end SelectorMellinProof

theorem Conjectures.Goldbach.AlpogeRouteSelectorMellinConstant :
  ∀ (d θ σ y : ℝ), 0 < θ → θ ≤ 1 → -2 < σ →
  let k : ℝ := d * Real.cos θ - 2 * Real.pi * Real.sin θ
  0 < k →
  let sinc : ℝ → ℝ := fun x =>
    if x=1 then 1 else Real.sin (Real.pi*(x-1)) / (Real.pi*(x-1))
  let w : ℝ → ℂ := fun x => ((Real.exp (d * (1-x)) * (sinc x)^2 : ℝ) : ℂ)
  ‖mellin w ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
    4 * Real.exp d * Real.Gamma (σ+2) / k ^ (σ+2) * Real.exp (-θ * |y|) := by
  intro d θ σ y hθ hθ' hσ
  dsimp only
  intro hk
  have hfun (x : ℝ) :
      (if x=1 then 1 else Real.sin (Real.pi*(x-1)) / (Real.pi*(x-1))) =
        Real.sinc (Real.pi*(x-1)) := by
    by_cases hx : x = 1
    · simp [hx]
    · rw [ite_eq_right hx,Real.sinc_of_ne_zero
        (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp_rw [hfun]
  exact SelectorMellinProof.bound d θ σ y hθ hθ' hσ hk
