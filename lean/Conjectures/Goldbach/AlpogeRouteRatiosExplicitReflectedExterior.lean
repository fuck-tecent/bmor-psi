import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Laplace
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Selector
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

open Set Filter MeasureTheory Complex

/- The Fourier box and its integral identity are adapted from the verified
GouRatiosPointwiseContinuation contribution, a606aaa77, Apache License 2.0. -/

namespace ExteriorFourierMix
noncomputable section

def box : Measure (ℝ×ℝ) := (volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc (-1) 1))
instance : IsFiniteMeasure box := by unfold box; infer_instance

def freq (p:ℝ×ℝ) : ℝ := Real.pi*(p.1+p.2)

theorem freq_measurable : Measurable freq := by unfold freq; fun_prop

theorem oscillation_integrable (x:ℝ) : Integrable (fun p=>GouLaplace.oscillation (freq p) x) box := by
  apply (integrable_const (1:ℝ)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold GouLaplace.oscillation freq
    fun_prop
  · exact Eventually.of_forall fun p=>by rw [GouLaplace.oscillation_norm]

theorem selector_box (x:ℝ) :
    (GouExactSelector.select x:ℂ) = Complex.exp 20/4*Complex.exp (-20*(x:ℂ))*
      (∫ p, GouLaplace.oscillation (freq p) x ∂box) := by
  rw [GouExactSelector.selector_double_integral]
  have he (t u:ℝ) : Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I) =
      GouLaplace.oscillation (freq (t,u)) x := by
    unfold GouLaplace.oscillation freq
    congr 1
    push_cast
    ring
  simp_rw [he, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  rw [← integral_prod _ (oscillation_integrable x)]
  have he' : Complex.exp (20*(1-(x:ℂ))) = Complex.exp 20*Complex.exp (-20*(x:ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he']
  unfold box
  ring

theorem mellin_selector {s:ℂ} (hs:0<s.re) :
    mellin (fun x:ℝ=>(GouExactSelector.select x:ℂ)) s = Complex.exp 20/4 *
      ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*((20-(freq p:ℂ)*Complex.I))^(-s)*Complex.Gamma s ∂box := by
  have hf := GouLaplace.oscillatory_fubini box freq_measurable hs
  unfold mellin
  simp only [smul_eq_mul]
  have he (x:ℝ) : (x:ℂ)^(s-1)*(GouExactSelector.select x:ℂ) =
      (Complex.exp 20/4)*(GouLaplace.kernel s 20 x *
        (∫ p, GouLaplace.oscillation (freq p) x ∂box)) := by
    rw [selector_box]
    unfold GouLaplace.kernel
    ring
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul, hf]

theorem freq_bound_ae : ∀ᵐ p ∂box, |freq p|≤2*Real.pi := by
  have hp : ∀ᵐ p ∂box, p∈Ioc (-1:ℝ) 1 ×ˢ Ioc (-1:ℝ) 1 := by
    unfold box
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hp] with p hp
  unfold freq
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have hab : |p.1+p.2|≤2 := abs_le.mpr ⟨by linarith [hp.1.1,hp.2.1],by linarith [hp.1.2,hp.2.2]⟩
  nlinarith [Real.pi_pos]

theorem box_mass : box.real Set.univ=4 := by
  unfold box
  simp [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
  norm_num


private def rate (v : ℝ) : ℂ := 20-(v:ℂ)*Complex.I

private theorem rate_re (v : ℝ) : (rate v).re=20 := by simp [rate]
private theorem rate_im (v : ℝ) : (rate v).im = -v := by simp [rate]

private theorem abs_arctan (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx,abs_of_nonneg (Real.arctan_nonneg.mpr hx)]
  · have hx' : x≤0 := le_of_lt (lt_of_not_ge hx)
    have hg : Real.arctan x≤0 := by simpa using Real.arctan_mono hx'
    rw [abs_of_nonpos hx',Real.arctan_neg,abs_of_nonpos hg]

private theorem rate_arg {v : ℝ} (hv : |v|≤2*Real.pi) :
    |(rate v).arg| ≤ Real.arctan (Real.pi/10) := by
  have h : 0<(rate v).re := by rw [rate_re]; norm_num
  have h0 : |(rate v).arg| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  have h' := abs_lt.mp h0
  have he := Real.arctan_tan h'.1 h'.2
  rw [Complex.tan_arg,rate_re,rate_im] at he
  rw [← he,abs_arctan,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤20)]
  apply Real.arctan_mono
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<20)]
  linarith

private theorem rate_pow {v : ℝ} (hv : |v|≤2*Real.pi) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖(rate v)^(-s)‖ ≤ (20:ℝ)^(-s.re) * Real.exp (Real.arctan (Real.pi/10)*|s.im|) := by
  have hn : 20≤‖rate v‖ := (rate_re v).symm ▸ Complex.re_le_norm (rate v)
  have hn0 : 0<‖rate v‖ := (by norm_num : (0:ℝ)<20).trans_le hn
  have hnz : rate v ≠ 0 := norm_pos_iff.mp hn0
  rw [Complex.norm_cpow_of_ne_zero hnz,Complex.neg_re,Complex.neg_im,
    mul_neg,Real.exp_neg,div_inv_eq_mul]
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos (by norm_num) hn (neg_nonpos.mpr hs))
    ?_ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |(rate v).arg*s.im| := le_abs_self _
    _ = |(rate v).arg| * |s.im| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_arg hv) (abs_nonneg _)

private def phase (p : ℝ×ℝ) : ℂ := Complex.exp (-(freq p:ℂ)*Complex.I)
def mixing (s : ℂ) : ℂ := Complex.exp 20/4 * ∫ p, phase p*(rate (freq p))^(-s) ∂box

theorem selector_split (s : ℂ) (hs : 0<s.re) :
    mellin (fun x:ℝ => (GouExactSelector.select x:ℂ)) s =
      Complex.Gamma s * mixing s := by
  rw [mellin_selector hs]
  change Complex.exp (20:ℂ)/4 *
    (∫ p, (phase p*(rate (freq p))^(-s))*Complex.Gamma s ∂box) = _
  rw [MeasureTheory.integral_mul_const]
  unfold mixing
  ring

theorem mixing_bound (s : ℂ) (hs : 0 ≤ s.re) :
    ‖mixing s‖ ≤ Real.exp 20*(20:ℝ)^(-s.re) *
      Real.exp (Real.arctan (Real.pi/10)*|s.im|) := by
  have hb := MeasureTheory.norm_integral_le_of_norm_le_const (μ:=box)
    (C:=(20:ℝ)^(-s.re)*Real.exp (Real.arctan (Real.pi/10)*|s.im|))
    (f:=fun p => phase p*(rate (freq p))^(-s)) (by
      filter_upwards [freq_bound_ae] with p hp
      have hp1 : ‖phase p‖=1 := by
        unfold phase
        simp [Complex.norm_exp,Complex.mul_re]
      rw [norm_mul,hp1,one_mul]
      exact rate_pow hp s hs)
  rw [box_mass] at hb
  unfold mixing
  rw [norm_mul,norm_div,Complex.norm_exp,show (20:ℂ).re=20 by norm_num,show ‖(4:ℂ)‖=4 by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)


end
end ExteriorFourierMix

open Set
namespace ReflectedExteriorConstants
noncomputable section

private theorem atan_upper {x : ℝ} (hx : 0≤x) :
    Real.arctan x ≤ x-x^3/3+x^5/5 := by
  let f : ℝ → ℝ := fun t => t-t^3/3+t^5/5-Real.arctan t
  have hD (t : ℝ) : HasDerivAt f (t^6/(1+t^2)) t := by
    have h1 := (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)
    have h2 := h1.add (((hasDerivAt_id t).pow 5).div_const 5)
    have h3 := h2.sub (Real.hasDerivAt_arctan t)
    convert h3 using 1
    · rfl
    · dsimp
      have hn : (1+t^2)≠0 := (by positivity : 0<1+t^2).ne'
      field_simp [hn]
      ring
  have hm : Monotone f :=
    monotone_of_deriv_nonneg (fun t=>(hD t).differentiableAt) (fun t=>by
      rw [(hD t).deriv]
      positivity)
  have hh := hm hx
  have h0 : f 0=0 := by simp [f]
  rw [h0] at hh
  unfold f at hh
  linarith

theorem exp_gap :
    (5:ℝ)/4 + 1/64 ≤ Real.pi/2-Real.arctan (Real.pi/10) := by
  have hpL : (3.1415:ℝ)≤Real.pi := Real.pi_gt_d4.le
  have hpU : Real.pi≤(3.1416:ℝ) := Real.pi_lt_d4.le
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.1415) hpL 3
  have h5 := pow_le_pow_left₀ Real.pi_pos.le hpU 5
  have ha := atan_upper (x:=Real.pi/10) (by positivity)
  nlinarith

theorem exp_eta {η : ℝ} (hη : η≤1/16) : Real.exp (4*η) ≤ 4/3 := by
  have h : (3:ℝ)/4≤Real.exp (-4*η) := by linarith [Real.add_one_le_exp (-4*η)]
  rw [show -4*η = -(4*η) by ring,Real.exp_neg] at h
  have hv := inv_anti₀ (by norm_num : (0:ℝ)<3/4) h
  rw [inv_inv] at hv
  exact hv.trans_eq (by norm_num)

theorem poly_eta {u η : ℝ} (hu : 0≤u) (hη : η≤1/16) :
    (1+2*u)^η ≤ (6/5)*Real.exp (u/64) := by
  have hu1 : 1≤1+2*u := by linarith
  have hu0 : 0<1+2*u := zero_lt_one.trans_le hu1
  have hmul : 1+2*u≤8*Real.exp (u/4) := by nlinarith [Real.add_one_le_exp (u/4)]
  have hpow : (8:ℝ)^(1/16:ℝ) ≤ 6/5 := by
    calc
      _ ≤ ((6/5:ℝ)^((16:ℕ):ℝ))^(1/16:ℝ) := by
        apply Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
        rw [Real.rpow_natCast]
        norm_num
      _ = _ := by rw [← Real.rpow_mul (by norm_num),show (↑(16:ℕ):ℝ)*(1/16)=1 by norm_num,
        Real.rpow_one]
  calc
    _ ≤ (1+2*u)^(1/16:ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hη
    _ ≤ (8*Real.exp (u/4))^(1/16:ℝ) := Real.rpow_le_rpow hu0.le hmul (by norm_num)
    _ = (8:ℝ)^(1/16:ℝ)*Real.exp (u/64) := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

theorem gamma_real_ratio {a b : ℝ} (ha : 7/32≤a) (hab : a≤b) (hsmall : b-a≤1/16) :
    Real.Gamma a ≤ (3/2)*Real.Gamma b := by
  have ha0 : 0<a := by linarith
  have hb0 := ha0.trans_le hab
  have hb1 : b≤(9/7)*a := by linarith
  have hb2 : b+1≤(41/39)*(a+1) := by linarith
  have hm := mul_le_mul hb1 hb2 (by positivity : 0≤b+1) (by positivity : 0≤(9/7)*a)
  have hG := Real.Gamma_strictMonoOn_Ici.monotoneOn
    (show a+2∈Ici (2:ℝ) by simp [ha0.le]) (show b+2∈Ici (2:ℝ) by simp [hb0.le])
    (by linarith : a+2≤b+2)
  rw [show a+2 = a+1+1 by ring, show b+2 = b+1+1 by ring,
    Real.Gamma_add_one (by linarith : a+1≠0),Real.Gamma_add_one ha0.ne',
    Real.Gamma_add_one (by linarith : b+1≠0),Real.Gamma_add_one hb0.ne'] at hG
  have hG0 := (Real.Gamma_pos_of_pos hb0).le
  have hs : b*(b+1) ≤ (3/2)*(a*(a+1)) := by
    nlinarith [mul_nonneg ha0.le (show 0≤a+1 by positivity)]
  apply (mul_le_mul_iff_right₀ (mul_pos ha0 (by positivity : 0<a+1))).mp
  calc
    _ ≤ (b*(b+1))*Real.Gamma b := by simpa only [mul_left_comm,mul_assoc,mul_comm] using hG
    _ ≤ ((3/2)*(a*(a+1)))*Real.Gamma b := mul_le_mul_of_nonneg_right hs hG0
    _ = _ := by ring

theorem final_constant : ((2:ℝ)*(4/3)*(6/5)^2*(3/2)^2)*8≤128 := by norm_num

end
end ReflectedExteriorConstants

open Set Filter
open scoped Topology BigOperators
namespace ReflectedExteriorGamma
noncomputable section

private def factor (x y : ℝ) : ℝ := x / Real.sqrt (x^2+y^2)

private theorem factor_nonneg {x : ℝ} (hx : 0≤x) (y : ℝ) : 0≤factor x y :=
  div_nonneg hx (Real.sqrt_nonneg _)

private theorem factor_mono {x u : ℝ} (hx : 0<x) (hxu : x≤u) (y : ℝ) :
    factor x y ≤ factor u y := by
  have hu := hx.trans_le hxu
  have hnx : 0<x^2+y^2 := by nlinarith [sq_pos_of_pos hx,sq_nonneg y]
  have hnu : 0<u^2+y^2 := by nlinarith [sq_pos_of_pos hu,sq_nonneg y]
  unfold factor
  apply (div_le_div_iff₀ (Real.sqrt_pos_of_pos hnx) (Real.sqrt_pos_of_pos hnu)).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,mul_pow,Real.sq_sqrt hnx.le,Real.sq_sqrt hnu.le]
  have hs := pow_le_pow_left₀ hx.le hxu 2
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg y)]

private theorem norm_gammaSeq (x y : ℝ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ =
      ‖Complex.GammaSeq (x:ℂ) n‖ * ∏ j ∈ Finset.range (n+1), factor (x+j) y := by
  have hreal (j : ℕ) : ‖(x:ℂ)+(j:ℂ)‖ = x+j := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hcplx (j : ℕ) : ‖(x:ℂ)+(y:ℂ)*Complex.I+(j:ℂ)‖ =
      Real.sqrt ((x+j)^2+y^2) := by
    simp [Complex.norm_eq_sqrt_sq_add_sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hcast : ‖(n:ℂ)^((x:ℂ)+(y:ℂ)*Complex.I)‖=‖(n:ℂ)^(x:ℂ)‖ := by
    simp [Complex.norm_natCast_cpow_of_pos hn,Complex.add_re,Complex.mul_re]
  have hh : (∏ j ∈ Finset.range (n+1), (x+(j:ℝ))) ≠ 0 := by
    exact (Finset.prod_pos (fun _ _=>by positivity)).ne'
  have hh' : (∏ j ∈ Finset.range (n+1), Real.sqrt ((x+j)^2+y^2)) ≠ 0 := by
    refine (Finset.prod_pos fun j _=>Real.sqrt_pos_of_pos ?_).ne'
    have hj : 0<x+(j:ℝ) := by positivity
    nlinarith [sq_pos_of_pos hj,sq_nonneg y]
  simp only [Complex.GammaSeq,norm_div,norm_mul,norm_prod,hreal,hcplx,hcast,factor]
  rw [Finset.prod_div_distrib]
  field_simp [hh,hh']


private def ell (y x : ℝ) : ℝ := Real.log x - Real.log (x^2+y^2)/2
private def ell' (y x : ℝ) : ℝ := y^2/(x*(x^2+y^2))

private theorem den_pos (y : ℝ) {x : ℝ} (hx : 0<x) : 0<x^2+y^2 := by
  nlinarith only [sq_pos_of_pos hx, sq_nonneg y]

private theorem factor_pos (y : ℝ) {x : ℝ} (hx : 0<x) : 0<factor x y :=
  div_pos hx (Real.sqrt_pos_of_pos (den_pos y hx))

private theorem log_factor (y : ℝ) {x : ℝ} (hx : 0<x) :
    Real.log (factor x y)=ell y x := by
  unfold factor ell
  have h := den_pos y hx
  rw [Real.log_div hx.ne' (Real.sqrt_pos_of_pos h).ne',Real.log_sqrt h.le]

private theorem ell_nonpos (y : ℝ) {x : ℝ} (hx : 0<x) : ell y x≤0 := by
  rw [← log_factor y hx]
  apply Real.log_nonpos (factor_pos y hx).le
  exact (div_le_one₀ (Real.sqrt_pos_of_pos (den_pos y hx))).mpr
    ((Real.le_sqrt hx.le (den_pos y hx).le).mpr (by nlinarith [sq_nonneg y]))

private theorem hasDerivAt_ell (y : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (ell y) (ell' y x) x := by
  have h := den_pos y hx
  have ha := Real.hasDerivAt_log hx.ne'
  have hb := (((hasDerivAt_id x).pow 2).add_const (y^2)).log h.ne'
  have hc := ha.sub (hb.div_const 2)
  convert hc using 1
  · rfl
  · unfold ell'
    dsimp
    field_simp [hx.ne',h.ne']
    ring

private theorem ell'_anti (y : ℝ) {x v : ℝ} (hx : 0<x) (hxv : x≤v) :
    ell' y v≤ell' y x := by
  have hv := hx.trans_le hxv
  have hlev : x*(x^2+y^2) ≤ v*(v^2+y^2) :=
    mul_le_mul hxv (add_le_add (pow_le_pow_left₀ hx.le hxv 2) le_rfl)
      (den_pos y hx).le hv.le
  unfold ell'
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hx (den_pos y hx)) hlev

private theorem slope_eq (y : ℝ) {x v : ℝ} (hx : 0<x) (hxv : x<v) :
    ∃ u∈Ioo x v, ell' y u=(ell y v-ell y x)/(v-x) := by
  have hc : ContinuousOn (ell y) (Icc x v) := fun u hu=>
    (hasDerivAt_ell y (hx.trans_le hu.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (ell y) (Ioo x v) := fun u hu=>
    (hasDerivAt_ell y (hx.trans hu.1)).differentiableAt.differentiableWithinAt
  obtain ⟨u,hu,h⟩ := exists_deriv_eq_slope (ell y) hxv hc hd
  rw [(hasDerivAt_ell y (hx.trans hu.1)).deriv] at h
  exact ⟨u,hu,h⟩

private theorem ell_upper (y x η : ℝ) (hx : 0<x) (hη : 0<η) :
    ell y (x+η)-ell y x≤η*ell' y x := by
  obtain ⟨u,hu,he⟩ := slope_eq y hx (lt_add_of_pos_right x hη)
  have hb := ell'_anti y hx hu.1.le
  rw [he,show x+η-x=η by ring,div_le_iff₀ hη] at hb
  simpa only [mul_comm] using hb

private theorem ell_half_first (y η : ℝ) (hη : 0<η) :
    ell y (1/2+η)-ell y (1/2)≤2*η := by
  have hp : ell' y (1/2)≤2 := by
    unfold ell'
    rw [div_le_iff₀ (by positivity : 0 < ((1:ℝ)/2)*(((1:ℝ)/2)^2+y^2))]
    nlinarith
  exact (ell_upper y (1/2) η (by norm_num) hη).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp hη.le)

private theorem ell_step (y x η : ℝ) (hx : 1<x) (hη : 0<η) :
    ell y (x+η)-ell y x≤η*(ell y x-ell y (x-1)) := by
  obtain ⟨u,hu,he⟩ := slope_eq y (show 0<x-1 by linarith) (show x-1<x by linarith)
  have hb := ell'_anti y (show 0<u by linarith [hu.1]) hu.2.le
  rw [he,show x-(x-1)=1 by ring,div_one] at hb
  exact (ell_upper y x η (by linarith) hη).trans (mul_le_mul_of_nonneg_left hb hη.le)

private theorem ell_sum (y η : ℝ) (hη : 0<η) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (ell y ((j:ℝ)+1/2+η)-ell y ((j:ℝ)+1/2))) ≤
      2*η+η*(ell y ((n:ℝ)+1/2)-ell y (1/2)) := by
  induction n with
  | zero =>
    simpa using ell_half_first y η hη
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have hp : (1:ℝ)<(n:ℝ)+1+1/2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have h := ell_step y ((n:ℝ)+1+1/2) η hp hη
    rw [show (n:ℝ)+1+1/2-1=(n:ℝ)+1/2 by ring] at h
    linarith


private theorem ell_half_lower (y : ℝ) : -ell y (1/2)≤Real.log (1+2*|y|) := by
  have hpos : 0<(1:ℝ)/2 := by norm_num
  rw [← log_factor y hpos,← Real.log_inv]
  unfold factor
  rw [inv_div]
  apply Real.log_le_log (by positivity)
  apply (div_le_iff₀ hpos).mpr
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [sq_abs y,abs_nonneg y]

private theorem factor_product_compare (η y : ℝ) (hη : 0<η) (n : ℕ) :
    (∏ j ∈ Finset.range (n+1), factor ((1/2+η)+(j:ℝ)) y) ≤
      Real.exp (2*η)*(1+2*|y|)^η * (∏ j ∈ Finset.range (n+1), factor (1/2+(j:ℝ)) y) := by
  have hp (x : ℝ) (hx : 0<x) :
      (∏ j ∈ Finset.range (n+1), factor (x+(j:ℝ)) y) =
        Real.exp (∑ j ∈ Finset.range (n+1), ell y (x+(j:ℝ))) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    have h0 : 0<x+(j:ℝ) := by positivity
    rw [← log_factor y h0,Real.exp_log (factor_pos y h0)]
  have hs := ell_sum y η hη n
  rw [Finset.sum_sub_distrib] at hs
  have hs' :
      ((∑ j ∈ Finset.range (n+1), ell y ((1/2+η)+(j:ℝ))) -
        (∑ j ∈ Finset.range (n+1), ell y ((1/2)+(j:ℝ)))) ≤
        2*η+η*(ell y ((n:ℝ)+1/2)-ell y (1/2)) := by
    convert hs using 2 <;> apply Finset.sum_congr rfl <;> intro j _ <;> congr 1 <;> ring
  have hnon := ell_nonpos y (show 0 < (n:ℝ)+1/2 by positivity)
  have hr := mul_le_mul_of_nonneg_left (ell_half_lower y) hη.le
  have hn := mul_nonpos_of_nonneg_of_nonpos hη.le hnon
  rw [hp _ (by positivity),hp _ (by norm_num)]
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1+2*|y|),← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem gammaCrossBound {a b : ℝ} (y C : ℝ) (ha : 0<a) (hb : 0<b)
    (hP : ∀ n : ℕ, (∏ j ∈ Finset.range (n+1), factor (a+(j:ℝ)) y) ≤
      C*(∏ j ∈ Finset.range (n+1), factor (b+(j:ℝ)) y)) :
    ‖Complex.Gamma ((a:ℂ)+(y:ℂ)*Complex.I)‖ * Real.Gamma b ≤
      C*(‖Complex.Gamma ((b:ℂ)+(y:ℂ)*Complex.I)‖*Real.Gamma a) := by
  have ht (s : ℂ) := (Complex.GammaSeq_tendsto_Gamma s).norm
  have h := le_of_tendsto_of_tendsto
    ((ht ((a:ℂ)+(y:ℂ)*Complex.I)).mul (ht (b:ℂ)))
    (tendsto_const_nhds.mul ((ht ((b:ℂ)+(y:ℂ)*Complex.I)).mul (ht (a:ℂ))))
    (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change ‖Complex.GammaSeq ((a:ℂ)+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq (b:ℂ) n‖ ≤
        C * (‖Complex.GammaSeq ((b:ℂ)+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq (a:ℂ) n‖)
      rw [norm_gammaSeq a y ha n hn,norm_gammaSeq b y hb n hn]
      have hM := mul_le_mul_of_nonneg_left (hP n)
        (mul_nonneg (norm_nonneg (Complex.GammaSeq (a:ℂ) n)) (norm_nonneg (Complex.GammaSeq (b:ℂ) n)))
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hM)
  simpa only [Complex.Gamma_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos ha),abs_of_pos (Real.Gamma_pos_of_pos hb)] using h

theorem gammaRatioCross (a b y : ℝ) (ha : 0<a) (hab : a≤b) :
    ‖Complex.Gamma ((a:ℂ)+(y:ℂ)*Complex.I)‖ * Real.Gamma b ≤
      ‖Complex.Gamma ((b:ℂ)+(y:ℂ)*Complex.I)‖ * Real.Gamma a := by
  have hp (n : ℕ) :
      (∏ j ∈ Finset.range (n+1), factor (a+(j:ℝ)) y) ≤
        1*(∏ j ∈ Finset.range (n+1), factor (b+(j:ℝ)) y) := by
    rw [one_mul]
    exact Finset.prod_le_prod₀ (fun _ _=>factor_nonneg (by positivity) y)
      (fun j _=>factor_mono (by positivity) (by linarith) y)
  simpa only [one_mul] using gammaCrossBound y 1 ha (ha.trans_le hab) hp

theorem gammaHalfRefine (η y : ℝ) (hη : 0<η) (hη8 : η≤1/16) :
    ‖Complex.Gamma (((1/2+η:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (Real.exp (2*η)*(1+2*|y|)^η) *
         ‖Complex.Gamma ((1/2:ℂ)+(y:ℂ)*Complex.I)‖ := by
  let C := Real.exp (2*η)*(1+2*|y|)^η
  have hC : 0≤C := by unfold C; positivity
  have h : 0<(1:ℝ)/2+η := by positivity
  have hG : Real.Gamma (1/2+η)≤Real.Gamma (1/2) :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn (by norm_num) ⟨h,by linarith⟩ (by linarith)
  have hCross := gammaCrossBound y C h (by norm_num : 0<(1:ℝ)/2)
    (factor_product_compare η y hη)
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hCross
  have hG0 := Real.Gamma_pos_of_pos (by norm_num : 0<(1:ℝ)/2)
  have hGG :
      ‖Complex.Gamma (((1/2+η:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ * Real.Gamma (1/2) ≤
        (C * ‖Complex.Gamma ((1/2:ℂ)+(y:ℂ)*Complex.I)‖) * Real.Gamma (1/2) := by
    refine hCross.trans ?_
    have hp : 0 ≤ C * ‖Complex.Gamma ((1/2:ℂ)+(y:ℂ)*Complex.I)‖ :=
      mul_nonneg hC (norm_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hG hp
  have hh := (mul_le_mul_iff_left₀ hG0).mp hGG
  exact hh


end
end ReflectedExteriorGamma

open Complex
open scoped ComplexConjugate
namespace ReflectedExteriorHalf
noncomputable section

private theorem coshGe (x : ℝ) : Real.exp |x|/2 ≤ Real.cosh x := by
  rw [← Real.cosh_abs x,Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

private theorem sqExp (x : ℝ) : Real.exp (-x/2)^2=Real.exp (-x) := by
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

theorem gammaHalf (y : ℝ) :
    ‖Complex.Gamma ((1/2:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      Real.sqrt (2*Real.pi)*Real.exp (-(Real.pi*|y|)/2) := by
  let s : ℂ := (1/2:ℂ)+(y:ℂ)*Complex.I
  have hs : 1-s=conj s := by
    apply Complex.ext <;> norm_num [s,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have hArg : (Real.pi:ℂ)*s = ((Real.pi*y:ℝ):ℂ)*Complex.I+(Real.pi:ℂ)/2 := by
    unfold s
    push_cast
    ring
  have hSin : ‖Complex.sin ((Real.pi:ℂ)*s)‖=Real.cosh (Real.pi*y) := by
    rw [hArg,Complex.sin_add_pi_div_two,Complex.cos_mul_I,← Complex.ofReal_cosh,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
  have hS := congrArg norm (Complex.Gamma_mul_Gamma_one_sub s)
  rw [norm_mul,norm_div,hs,Complex.Gamma_conj,norm_conj,← pow_two,hSin,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hS
  have hC : Real.exp (Real.pi*|y|)/2 ≤ Real.cosh (Real.pi*y) := by
    simpa only [abs_mul,abs_of_pos Real.pi_pos] using coshGe (Real.pi*y)
  change ‖Complex.Gamma s‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [hS,mul_pow,Real.sq_sqrt (by positivity : 0≤2*Real.pi),sqExp]
  calc
    _ ≤ Real.pi/(Real.exp (Real.pi*|y|)/2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hC
    _ = _ := by rw [Real.exp_neg]; ring

end
end ReflectedExteriorHalf

open Complex
namespace ReflectedExteriorW
noncomputable section

def point (η y : ℝ) : ℂ := (((1/2+η):ℝ):ℂ)+(y:ℂ)*Complex.I
def weight : ℝ → ℂ := fun x=> (GouExactSelector.select x:ℂ)
def rawW (s t : ℂ) : ℂ :=
  Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * mellin weight (s+t)

theorem point_re (η y : ℝ) : (point η y).re=1/2+η := by
  simp [point,Complex.mul_re]

theorem point_im (η y : ℝ) : (point η y).im=y := by
  simp [point,Complex.mul_im]

private theorem individual (η y : ℝ) (hη : 0<η) (hη' : η≤1/16) :
    ‖Complex.Gamma (point η y)‖ ≤
      Real.sqrt (2*Real.pi)*Real.exp (2*η)*(6/5)*
        Real.exp (-(Real.pi/2-1/64)*|y|) := by
  have ha := ReflectedExteriorGamma.gammaHalfRefine η y hη hη'
  have hb := ReflectedExteriorHalf.gammaHalf y
  have hc := ReflectedExteriorConstants.poly_eta (abs_nonneg y) hη'
  have h0 : 0≤Real.exp (2*η)*(1+2*|y|)^η := by positivity
  change ‖Complex.Gamma (((1/2+η:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ ≤ _
  calc
    _ ≤ (Real.exp (2*η)*(1+2*|y|)^η) *
      (Real.sqrt (2*Real.pi)*Real.exp (-(Real.pi*|y|)/2)) := ha.trans (mul_le_mul_of_nonneg_left hb h0)
    _ ≤ (Real.exp (2*η)*((6/5)*Real.exp (|y|/64))) *
      (Real.sqrt (2*Real.pi)*Real.exp (-(Real.pi*|y|)/2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = _ := by
      calc
        _ = Real.sqrt (2*Real.pi)*Real.exp (2*η)*(6/5)*
          (Real.exp (|y|/64)*Real.exp (-(Real.pi*|y|)/2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem bound (η u v : ℝ) (hη : 0<η) (hη' : η≤1/16) :
    ‖rawW (point η u) (point η v)‖ ≤
      (96/25)*Real.pi*Real.exp 20*(20:ℝ)^(-1-2*η)*
        Real.exp (-(5/4)*(|u|+|v|)) := by
  let s := point η u
  let t := point η v
  let K : ℝ := Real.pi/2-1/64
  let θ := Real.arctan (Real.pi/10)
  have hre : (s+t).re=1+2*η := by simp only [s,t,Complex.add_re,point_re]; ring
  have him : (s+t).im=u+v := by simp [s,t,Complex.add_im,point_im]
  have hs : 0 < (s+t).re := by rw [hre]; positivity
  have hG0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hW : rawW s t = Complex.Gamma s*Complex.Gamma t*ExteriorFourierMix.mixing (s+t) := by
    unfold rawW weight
    rw [ExteriorFourierMix.selector_split _ hs]
    field_simp [hG0]
  change ‖rawW s t‖≤_
  rw [hW,norm_mul,norm_mul]
  let B : ℝ := Real.sqrt (2*Real.pi)*Real.exp (2*η)*(6/5)
  have hB : 0≤B := by unfold B; positivity
  have h1 := individual η u hη hη'
  have h2 := individual η v hη hη'
  have h3 := ExteriorFourierMix.mixing_bound (s+t) hs.le
  rw [hre,him,show -(1+2*η)= -1-2*η by ring] at h3
  have hPair := mul_le_mul h1 h2 (norm_nonneg _) (by positivity :
    0≤B*Real.exp (-K*|u|))
  have hAll := mul_le_mul hPair h3 (norm_nonneg _) (by positivity :
    0≤(B*Real.exp (-K*|u|))*(B*Real.exp (-K*|v|)))
  have hExp :
      Real.exp (-K*|u|)*Real.exp (-K*|v|)*Real.exp (θ*|u+v|) ≤
        Real.exp (-(5/4)*(|u|+|v|)) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hθ : 0≤θ := Real.arctan_nonneg.mpr (by positivity)
    have hA := mul_le_mul_of_nonneg_left (abs_add_le u v) hθ
    have hgap : (5:ℝ)/4+θ≤K := by
      unfold K θ
      linarith [ReflectedExteriorConstants.exp_gap]
    have hb := mul_le_mul_of_nonneg_right hgap (add_nonneg (abs_nonneg u) (abs_nonneg v))
    nlinarith only [hA,hb]
  have B2 : B*B ≤ (96/25)*Real.pi := by
    unfold B
    have hS : Real.sqrt (2*Real.pi)*Real.sqrt (2*Real.pi)=2*Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hE : Real.exp (2*η)*Real.exp (2*η)=Real.exp (4*η) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ = (Real.sqrt (2*Real.pi)*Real.sqrt (2*Real.pi)) *
        (Real.exp (2*η)*Real.exp (2*η)) * (6/5*(6/5)) := by ring
      _ ≤ _ := by
        rw [hS,hE]
        nlinarith [mul_le_mul_of_nonneg_left (ReflectedExteriorConstants.exp_eta hη') Real.pi_pos.le]
  refine hAll.trans ?_
  change (B*Real.exp (-K*|u|))*(B*Real.exp (-K*|v|))*
      (Real.exp 20*(20:ℝ)^(-1-2*η)*Real.exp (θ*|u+v|)) ≤ _
  calc
    _ = (B*B) * (Real.exp 20*(20:ℝ)^(-1-2*η)) *
        (Real.exp (-K*|u|)*Real.exp (-K*|v|)*Real.exp (θ*|u+v|)) := by ring
    _ ≤ _ := by
      have hN : 0≤Real.exp 20*(20:ℝ)^(-1-2*η) := by positivity
      have hb := mul_le_mul (mul_le_mul_of_nonneg_right B2 hN) hExp
        (by positivity) (by positivity)
      simpa only [mul_assoc] using hb

end
end ReflectedExteriorW

open Complex
open scoped ComplexConjugate
namespace ReflectedExteriorX
noncomputable section

def xfactor (q e : ℕ) (s : ℂ) : ℂ :=
  ((q:ℂ)/(Real.pi:ℂ))^(1/2-s) * Complex.Gamma ((1-s+(e:ℂ))/2) /
    Complex.Gamma ((s+(e:ℂ))/2)

theorem bound (q e : ℕ) (hq : 0<q) (η y : ℝ) (hη : 0<η) (hη' : η≤1/16) :
    ‖xfactor q e (ReflectedExteriorW.point η y)‖ ≤
      ((q:ℝ)/Real.pi)^(-η)*(3/2) := by
  let s := ReflectedExteriorW.point η y
  let a : ℝ := (1/2-η+e)/2
  let b : ℝ := (1/2+η+e)/2
  let t : ℝ := y/2
  have he0 : (0:ℝ)≤e := by positivity
  have ha : (7:ℝ)/32≤a := by unfold a; linarith
  have ha0 : 0<a := by linarith
  have hab : a≤b := by unfold a b; linarith
  have hb0 := ha0.trans_le hab
  have hab' : b-a≤1/16 := by unfold a b; linarith
  have hza : (1-s+(e:ℂ))/2 = (a:ℂ)+((-t:ℝ):ℂ)*Complex.I := by
    unfold s ReflectedExteriorW.point a t
    push_cast
    ring
  have hzb : (s+(e:ℂ))/2 = (b:ℂ)+(t:ℂ)*Complex.I := by
    unfold s ReflectedExteriorW.point b t
    push_cast
    ring
  have hc : (a:ℂ)+((-t:ℝ):ℂ)*Complex.I = conj ((a:ℂ)+(t:ℂ)*Complex.I) := by
    simp [neg_mul,mul_neg]
  have hΓa : ‖Complex.Gamma ((a:ℂ)+((-t:ℝ):ℂ)*Complex.I)‖ =
      ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ := by
    rw [hc,Complex.Gamma_conj,norm_conj]
  have hΓratio := ReflectedExteriorGamma.gammaRatioCross a b t ha0 hab
  have hΓreal := ReflectedExteriorConstants.gamma_real_ratio ha hab hab'
  have hΓb : 0<‖Complex.Gamma ((b:ℂ)+(t:ℂ)*Complex.I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.mul_re] using hb0))
  have hΓ :
      ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤ (3/2)*‖Complex.Gamma ((b:ℂ)+(t:ℂ)*Complex.I)‖ := by
    apply (mul_le_mul_iff_left₀ (Real.Gamma_pos_of_pos hb0)).mp
    calc
      _ ≤ ‖Complex.Gamma ((b:ℂ)+(t:ℂ)*Complex.I)‖*Real.Gamma a := hΓratio
      _ ≤ ‖Complex.Gamma ((b:ℂ)+(t:ℂ)*Complex.I)‖*((3/2)*Real.Gamma b) :=
        mul_le_mul_of_nonneg_left hΓreal hΓb.le
      _ = _ := by ring
  have hC : 0<(q:ℝ)/Real.pi := div_pos (by exact_mod_cast hq) Real.pi_pos
  have hp : ‖((q:ℂ)/(Real.pi:ℂ))^(1/2-s)‖ = ((q:ℝ)/Real.pi)^(-η) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.norm_cpow_eq_rpow_re_of_pos hC]
    have hr : (1/2-s).re= -η := by
      simp [s,Complex.sub_re,ReflectedExteriorW.point_re]
    rw [hr]
  change ‖xfactor q e s‖≤_
  rw [xfactor,norm_div,norm_mul,hp,hza,hzb,hΓa,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hΓb).mpr hΓ) (by positivity)

end
end ReflectedExteriorX

/- The zeta floor integral is due to the already verified Goldbach density
proof. The finite-prime masks and the elementary local norm bounds are
proved in this file; the explicit constants follow by multiplication. -/

open Finset
open scoped BigOperators
namespace ExteriorEulerBound
noncomputable section

private def u (p : ℕ) (z : ℂ) : ℂ := (p : ℂ) ^ (-z)

private def a (p : ℕ) (z : ℂ) : ℂ := 1 - ((1 - u p z) / ((p : ℂ) - 1)) ^ 2

private def mask (z : ℂ) (T : Finset ℕ) (p : ℕ) : ℂ :=
  if p.Prime ∧ p ∉ T then a p z else 1

private lemma norm_u_le_one (p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖u p z‖ ≤ 1 := by
  rw [u, Complex.norm_natCast_cpow_of_pos (by omega : 0 < p) (-z), Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ p by omega))
    (neg_nonpos.mpr hz)

private lemma norm_mask_sub_one_le (z : ℂ) (hz : 0 ≤ z.re) (T : Finset ℕ) (p : ℕ) :
    ‖mask z T p - 1‖ ≤ 16 / (p : ℝ) ^ 2 := by
  by_cases h : p.Prime ∧ p ∉ T
  · have hpos : (0 : ℝ) < p := by exact_mod_cast h.1.pos
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast h.1.two_le
    have hden : (0 : ℝ) < p - 1 := by linarith
    have hcancel : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hden]
    have hbase : ‖1 - u p z‖ ≤ 2 := calc
      ‖1 - u p z‖ ≤ ‖(1 : ℂ)‖ + ‖u p z‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith [norm_u_le_one p h.1.two_le z hz]
    have hquot : ‖1 - u p z‖ / ((p : ℝ) - 1) ≤ 4 / (p : ℝ) := by
      calc
        _ ≤ 2 / ((p : ℝ) - 1) := div_le_div_of_nonneg_right hbase hden.le
        _ ≤ _ := by rw [div_le_div_iff₀ hden hpos]; linarith
    rw [mask, ite_eq_left h, a]
    rw [show ∀ X : ℂ, 1 - X - 1 = -X by intro X; ring, norm_neg, norm_pow, norm_div, hcancel]
    calc
      _ ≤ (4 / (p : ℝ))^2 := pow_le_pow_left₀ (by positivity) hquot _
      _ = _ := by rw [div_pow]; norm_num
  · simp only [mask, ite_eq_right h, sub_self, norm_zero]
    positivity

private lemma multipliable_mask (z : ℂ) (hz : 0 ≤ z.re) (T : Finset ℕ) :
    Multipliable (mask z T) := by
  have hs : Summable (fun p : ℕ => 16 / (p : ℝ)^2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (16 : ℝ)
  have hs' := hs.of_nonneg_of_le (fun p => norm_nonneg (mask z T p - 1))
    (norm_mask_sub_one_le z hz T)
  convert multipliable_one_add_of_summable hs' using 1
  funext p
  ring

private lemma mask_split (z : ℂ) (hz : 0 ≤ z.re) (T P : Finset ℕ) (hTP : T ⊆ P) :
    (∏' p : ℕ, mask z T p) = (∏ p ∈ P, mask z T p) * ∏' p : ℕ, mask z P p := by
  classical
  have hfin : Multipliable (Set.mulIndicator (P : Set ℕ) (mask z T)) :=
    multipliable_of_hasFiniteMulSupport
      ((P.finite_toSet).subset Set.mulSupport_mulIndicator_subset)
  rw [prod_eq_tprod_mulIndicator]
  rw [← hfin.tprod_mul (multipliable_mask z hz P)]
  apply tprod_congr
  intro p
  by_cases hp : p ∈ P
  · simp [Set.mulIndicator_of_mem, hp, mask]
  · have hpt : p ∉ T := fun h => hp (hTP h)
    simp [Set.mulIndicator_of_notMem, hp, hpt, mask]

private lemma norm_exp_sub_one_left (w : ℂ) (hw : w.re ≤ 0) : ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  let f (t : ℝ) := Complex.exp ((t : ℂ) * w)
  let f' (t : ℝ) := Complex.exp ((t : ℂ) * w) * w
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t := by
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa [f,f'] using (hc.mul_const w).cexp.hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖f' t‖ ≤ ‖w‖ := by
    change ‖Complex.exp ((t : ℂ) * w) * w‖ ≤ ‖w‖
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hw))
  simpa [f] using norm_image_sub_le_of_norm_deriv_le_segment_01' hd hbound

private lemma norm_one_sub_u (p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖1 - u p z‖ ≤ min 2 (‖z‖ * Real.log (p : ℝ)) := by
  let L : ℝ := Real.log (p : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let w : ℂ := (L : ℂ) * (-z)
  have hw : w.re ≤ 0 := by
    simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hL (neg_nonpos.mpr hz)
  have hexp : u p z = Complex.exp w := by
    rw [u, Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
  have hnorm : ‖u p z‖ ≤ 1 := by
    rw [hexp, Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hw
  refine le_min ?_ ?_
  · have hh := norm_sub_le (1 : ℂ) (u p z)
    rw [norm_one] at hh
    linarith
  · calc
      ‖1 - u p z‖ = ‖Complex.exp w - 1‖ := by rw [hexp, norm_sub_rev]
      _ ≤ ‖w‖ := norm_exp_sub_one_left _ hw
      _ = _ := by
        change ‖(L : ℂ) * (-z)‖ = ‖z‖ * L
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, norm_neg, mul_comm]

private def supFactor (n : ℕ) : ℝ := 1+1/((n:ℝ)+1)^2

private lemma supFactor_tail (n : ℕ) :
    (∏ k ∈ Finset.range n, supFactor (k+1)) ≤ 2*((n:ℝ)+1)/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ]
    let x := (n:ℝ)+2
    have hx : 2 ≤ x := by
      unfold x
      have h : (0:ℝ) ≤ n := by positivity
      linarith
    have hx₀ : 0<x := by linarith
    have hm : 0<(x-1)*(x+1) := mul_pos (by linarith) (by linarith)
    have hxx : (x-1)*(x+1) ≤ x^2 := by nlinarith
    have hf : supFactor (n+1) ≤ x^2/((x-1)*(x+1)) := by
      unfold supFactor
      push_cast
      rw [show (n:ℝ)+1+1=x by unfold x; ring]
      calc
        _ ≤ 1+1/((x-1)*(x+1)) :=
          (add_le_add le_rfl (one_div_le_one_div_of_le hm hxx))
        _ = _ := by
          have hx1 : x-1 ≠ 0 := by linarith
          have hx2 : x+1 ≠ 0 := by linarith
          field_simp [hx1,hx2]
          ring
    have hprev : 2*((n:ℝ)+1)/((n:ℝ)+2)=2*(x-1)/x := by unfold x; ring
    rw [hprev] at ih
    calc
      _ ≤ (2*(x-1)/x)*(x^2/((x-1)*(x+1))) :=
        mul_le_mul ih hf (by unfold supFactor; positivity)
          (div_nonneg (by linarith) hx₀.le)
      _ = _ := by
        have hx1 : x-1 ≠ 0 := by linarith
        have hx2 : x+1 ≠ 0 := by linarith
        rw [show 2*((n:ℝ)+1+1)/((n:ℝ)+1+2)=2*x/(x+1) by unfold x; ring]
        field_simp

private lemma supFactor_prod (n : ℕ) : (∏ k ∈ Finset.range n, supFactor k) ≤ 4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Finset.prod_range_succ']
    have hn : 2*((n:ℝ)+1)/((n:ℝ)+2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hb := (supFactor_tail n).trans hn
    norm_num [supFactor] at hb ⊢
    nlinarith

private lemma norm_a_odd (p : ℕ) (z : ℂ) (hp : p.Prime) (hp' : 2<p)
    (hz : 0≤z.re) :
    ‖a p z‖ ≤ supFactor ((p-1)/2-1) := by
  have hpR : (2:ℝ)<p := by exact_mod_cast hp'
  have hp0 : 0<(p:ℝ)-1 := by linarith
  have ho := hp.odd_of_ne_two (by omega : p≠2)
  have he : (p:ℝ)-1 = 2*((((p-1)/2-1:ℕ):ℝ)+1) := by
    obtain ⟨k,hk⟩ := ho
    have h : (p-1)/2-1+1 = k := by omega
    have hkR : (p:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hk
    have hr : ((((p-1)/2-1:ℕ):ℝ)+1) = (k:ℝ) := by exact_mod_cast h
    linarith
  have hden : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp0]
  have hu := (norm_one_sub_u p hp.two_le z hz).trans (min_le_left _ _)
  unfold a supFactor
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖((1-u p z)/((p:ℂ)-1))^2‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_one,norm_pow,norm_div,hden,he]
      have h := div_le_div_of_nonneg_right hu (by positivity :
        0 ≤ 2*((((p-1)/2-1:ℕ):ℝ)+1))
      refine add_le_add (show (1:ℝ)≤1 from le_rfl) ?_
      refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
      field_simp

private lemma tail_bound (z : ℂ) (hz : 0≤z.re) (T : Finset ℕ) :
    ‖∏' p : ℕ, mask z (insert 2 T) p‖ ≤ 4 := by
  classical
  have hf := multipliable_mask z hz (insert 2 T)
  rw [hf.norm_tprod]
  apply hf.norm.tprod_le_of_prod_le
  intro s
  let good : Finset ℕ := s.filter fun p => p.Prime ∧ p ∉ insert 2 T
  let idx : ℕ → ℕ := fun p => (p-1)/2-1
  have hprod : (∏ p ∈ s, ‖mask z (insert 2 T) p‖) = ∏ p ∈ good, ‖a p z‖ := by
    unfold good
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    unfold mask
    split_ifs
    · rfl
    · exact norm_one
  rw [hprod]
  refine (Finset.prod_le_prod_of_injOn₀ (t:=Finset.range (s.sup id + 1)) idx ?_ ?_ ?_ ?_ ?_).trans
    (supFactor_prod _)
  · intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hxt : x≠2 := fun h=>hx'.2 (h ▸ Finset.mem_insert_self 2 T)
    have hyt : y≠2 := fun h=>hy'.2 (h ▸ Finset.mem_insert_self 2 T)
    obtain ⟨a,ha⟩ := hx'.1.odd_of_ne_two hxt
    obtain ⟨b,hb⟩ := hy'.1.odd_of_ne_two hyt
    have hx₂ := hx'.1.two_le
    have hy₂ := hy'.1.two_le
    unfold idx at hxy
    omega
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have hg : p∈s := (Finset.mem_filter.mp hp).1
    have hm : p ≤ s.sup id := Finset.le_sup (f:=id) hg
    rw [Finset.mem_range]
    unfold idx
    omega
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hn₂ : p≠2 := fun h=>hp'.2 (h ▸ Finset.mem_insert_self 2 T)
    have hlt : 2<p := lt_of_le_of_ne hp'.1.two_le hn₂.symm
    exact norm_a_odd p z hp'.1 hlt hz
  · exact fun p _ => norm_nonneg (a p z)
  · intro n _ _
    unfold supFactor
    exact le_add_of_nonneg_right (by positivity)

private lemma a2_bound (z : ℂ) (hz : 0≤z.re) : ‖a 2 z‖ ≤ 3 := by
  have he : a 2 z = u 2 z * (2-u 2 z) := by unfold a; push_cast; norm_num; ring
  have hu := norm_u_le_one 2 le_rfl z hz
  rw [he,norm_mul]
  have hh : ‖(2:ℂ)-u 2 z‖ ≤ 3 := by
    have h := norm_sub_le (2:ℂ) (u 2 z)
    norm_num at h
    linarith
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hh

private lemma mask_bound (z : ℂ) (hz : 0≤z.re) (T : Finset ℕ) :
    ‖∏' p : ℕ, mask z T p‖ ≤ 12 := by
  rw [mask_split z hz T (insert 2 T) (Finset.subset_insert _ _),norm_mul]
  have ht : ‖∏ p ∈ insert 2 T, mask z T p‖ ≤ 3 := by
    have hT : ∏ p ∈ T, mask z T p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp [mask,hp]
    by_cases h2 : 2∈T
    · rw [Finset.insert_eq_of_mem h2,hT,norm_one]
      norm_num
    · rw [Finset.prod_insert h2,hT,mul_one,show mask z T 2=a 2 z by simp [mask,h2,Nat.prime_two]]
      exact a2_bound z hz
  exact (mul_le_mul ht (tail_bound z hz T) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

def flash (p : ℕ) (r : ℂ) : ℂ :=
  (1-(p:ℂ)^(-r))*(1-2/(p:ℂ)+(p:ℂ)^(-r))/(1-1/(p:ℂ))^2

private lemma flash_eq (p : ℕ) (hp : p.Prime) (r : ℂ) :
    flash p r = a p (r-1) := by
  have hp0 : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hr : (p:ℂ)^(-r) = u p (r-1)/(p:ℂ) := by
    rw [show -r = -(r-1)+(-1:ℂ) by ring,Complex.cpow_add _ _ hp0,Complex.cpow_neg_one,
      div_eq_mul_inv]
    rfl
  have hD : (1:ℂ)-1/(p:ℂ) = ((p:ℂ)-1)/(p:ℂ) := by field_simp [hp0]
  unfold flash a
  rw [hr,hD]
  field_simp [hp0,hp1]
  ring

theorem reflectedTail (q : ℕ) (hq : 0<q) (r : ℂ) (hr : 1≤r.re) :
    ‖∏' p:ℕ, if p.Prime ∧ ¬p∣q then flash p r else 1‖ ≤ 12 := by
  have he :
      (∏' p:ℕ, if p.Prime ∧ ¬p∣q then flash p r else 1) =
        ∏' p:ℕ, mask (r-1) q.primeFactors p := by
    apply tprod_congr
    intro p
    have hpEq : (p.Prime ∧ ¬p∣q) ↔ (p.Prime ∧ p∉q.primeFactors) := by
      constructor
      · rintro ⟨hp,hn⟩
        exact ⟨hp,fun hpf=>hn (Nat.mem_primeFactors.mp hpf).2.1⟩
      · rintro ⟨hp,hn⟩
        exact ⟨hp,fun hd=>hn (Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩)⟩
    by_cases hp : p.Prime ∧ ¬p∣q
    · rw [ite_eq_left hp,mask,ite_eq_left (hpEq.mp hp)]
      exact flash_eq p hp.1 r
    · rw [ite_eq_right hp,mask,ite_eq_right (mt hpEq.mpr hp)]
  rw [he]
  exact mask_bound _ (by simp [Complex.sub_re,hr]) _


end
end ExteriorEulerBound


open Set Filter MeasureTheory
namespace ExteriorZetaBound
noncomputable section

private def fracKernel (s : ℂ) (x : ℝ) : ℂ :=
  (((x - (⌊x⌋₊:ℝ):ℝ):ℂ) * (x:ℂ)^(-(s+1)))

private theorem fracKernel_norm (s : ℂ) {x : ℝ} (hx : 0<x) :
    ‖fracKernel s x‖ ≤ x^(-s.re-1) := by
  have hr : ‖(((x - (⌊x⌋₊:ℝ):ℝ):ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx.le))]
    linarith [Nat.lt_floor_add_one x]
  unfold fracKernel
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.neg_re,Complex.add_re,
    Complex.one_re, show -(s.re+1) = -s.re-1 by ring]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) hr

private theorem integral_fracKernel_norm (s : ℂ) (hs : 0<s.re) :
    ‖∫ x:ℝ in Ioi 1, fracKernel s x‖ ≤ s.re⁻¹ := by
  have he : -s.re-1 < -1 := by linarith
  have hib : IntegrableOn (fun x:ℝ => x^(-s.re-1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt he zero_lt_one
  have hi : IntegrableOn (fracKernel s) (Ioi 1) := by
    apply hib.mono' ?_ ?_
    · have hm : Measurable (fracKernel s) := by
        unfold fracKernel
        have hfloor : Measurable (fun x:ℝ => ((⌊x⌋₊:ℕ):ℝ)) :=
          (measurable_of_countable (fun n:ℕ => (n:ℝ))).comp measurable_id.nat_floor
        exact (Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)).mul
          (Complex.measurable_ofReal.pow_const _)
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact fracKernel_norm s (zero_lt_one.trans hx)
  calc
    _ ≤ ∫ x:ℝ in Ioi 1, ‖fracKernel s x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x:ℝ in Ioi 1, x^(-s.re-1) := by
      apply integral_mono_ae hi.norm hib
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact fracKernel_norm s (zero_lt_one.trans hx)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt he zero_lt_one,Real.one_rpow,show -s.re-1+1 = -s.re by ring]
      simp [one_div]

private theorem zeta_div_eq_frac (s : ℂ) (hs : 0<s.re) (hs1 : s ≠ 1) :
    riemannZeta s / s = (s-1)⁻¹ - ∫ x:ℝ in Ioi 1, fracKernel s x := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  rw [riemannZeta_eq_inv_sub_mul hs1,
    GoldbachDensityProgression.zeta_pole_removed_eq_floor_integral s hs]
  unfold fracKernel
  field_simp [hs0,sub_ne_zero.mpr hs1]

theorem zetaRight (s : ℂ) (hs : 1<s.re) :
    ‖riemannZeta s‖ ≤ 1+(s.re-1)⁻¹ := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  let f : ℝ → ℝ := fun x => (x+1)^(-s.re)
  have hterm (n : ℕ) : ‖1/(n+1:ℂ)^s‖ = f n := by
    have hp : 0 < (n:ℝ)+1 := by positivity
    rw [show (n+1:ℂ) = (((n:ℝ)+1:ℝ):ℂ) by norm_cast,norm_div,norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hp,one_div]
    exact (Real.rpow_neg hp.le _).symm
  have hmono : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by have := mem_Ici.mp hx; linarith)
      (by linarith) (by linarith)
  have hint : IntegrableOn f (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith : -s.re < -1) (by norm_num : -(1:ℝ)<0)
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 ≤ f t :=
    fun t ht => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have hsum : Summable (fun n : ℕ => ‖1/(n+1:ℂ)^s‖) := by
    simp_rw [hterm]
    exact hmono.summable_of_integrableOn_Ioi_zero hint hp
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  simp_rw [hterm]
  refine (hmono.tsum_le_integral hint hp).trans_eq ?_
  have hshift : (∫ x:ℝ in Ioi 0, f x) = ∫ x:ℝ in Ioi 1, x^(-s.re) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    let g : ℝ → ℝ := (Ioi (1:ℝ)).indicator fun x=>x^(-s.re)
    have he : (Ioi (0:ℝ)).indicator f = fun x => g (x+1) := by
      funext x
      have hiff : x+1 ∈ Ioi (1:ℝ) ↔ x ∈ Ioi (0:ℝ) := by
        simp only [Set.mem_Ioi]
        constructor <;> intro hh <;> linarith
      unfold g
      by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [Set.indicator,hiff,hx,f]
    rw [he,integral_add_right_eq_self g (1:ℝ)]
  rw [hshift,integral_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one,Real.one_rpow]
  have hf0 : f 0=1 := by simp [f]
  rw [hf0,show -s.re+1 = -(s.re-1) by ring,neg_div_neg_eq,one_div]

private theorem zetaFloorNorm (s : ℂ) (hs : 0<s.re) (hs1 : s≠1) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (‖s-1‖⁻¹+s.re⁻¹) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hf : ‖riemannZeta s/s‖ ≤ ‖s-1‖⁻¹+s.re⁻¹ := by
    rw [zeta_div_eq_frac s hs hs1]
    apply (norm_sub_le _ _).trans
    rw [norm_inv]
    exact add_le_add le_rfl (integral_fracKernel_norm s hs)
  calc
    _ = ‖s‖ * ‖riemannZeta s/s‖ := by
      rw [← norm_mul]
      congr 1
      field_simp [hs0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (norm_nonneg _)

theorem pair (r : ℂ) (δ : ℝ) (hδ : 0<δ) (hδ8 : δ≤1/8) (hr : r.re=1+δ) :
    let y := |r.im|
    let d := Real.sqrt (δ^2+y^2)
    ‖riemannZeta (2-r)‖ ≤ (1+y)*(1/d+8/7) ∧
      ‖riemannZeta r‖ ≤ min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ))) := by
  let y := |r.im|
  let d := Real.sqrt (δ^2+y^2)
  have hre2 : (2-r).re=1-δ := by simp [Complex.sub_re,hr]; ring
  have him2 : |(2-r).im|=y := by simp [y,Complex.sub_im]
  have hr0 : 0<r.re := by rw [hr]; linarith
  have hr1 : 1<r.re := by rw [hr]; linarith
  have hrne : r≠1 := by intro h; rw [h,Complex.one_re] at hr1; exact (lt_irrefl _) hr1
  have hr20 : 0<(2-r).re := by rw [hre2]; linarith
  have hr2ne : 2-r≠1 := by
    intro h
    rw [h,Complex.one_re] at hre2
    linarith
  have hN : ‖r-1‖=d := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hreal : (r-1).re=δ := by simp [Complex.sub_re,hr]
    have himag : (r-1).im=r.im := by simp [Complex.sub_im]
    rw [hreal,himag]
    unfold d y
    rw [sq_abs]
  have hN2 : ‖(2-r)-1‖=d := by
    rw [show (2-r)-1=-(r-1) by ring,norm_neg,hN]
  have hN3 : ‖2-r‖ ≤ 1+y := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [him2,hre2,abs_of_pos (by linarith : 0<1-δ)]
    linarith
  have hN4 : ‖r‖ ≤ 1+δ+y := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_pos hr0,hr]
  have hdpos : 0<d := by
    unfold d
    exact Real.sqrt_pos_of_pos (by nlinarith [sq_pos_of_pos hδ, sq_nonneg y])
  have hrecip : (1-δ)⁻¹ ≤ (8:ℝ)/7 := by
    have h := inv_anti₀ (show (7:ℝ)/8>0 by norm_num) (show (7:ℝ)/8 ≤ 1-δ by linarith)
    exact h.trans_eq (by norm_num)
  refine ⟨?_,le_min ?_ ?_⟩
  · apply (zetaFloorNorm (2-r) hr20 hr2ne).trans
    rw [hN2,hre2,one_div]
    exact mul_le_mul hN3 (add_le_add le_rfl hrecip)
      (add_nonneg (inv_nonneg.mpr hdpos.le) (inv_nonneg.mpr (by linarith))) (by positivity)
  · have h := zetaRight r hr1
    have he : r.re-1=δ := by rw [hr]; ring
    rw [he] at h
    simpa only [one_div] using h
  · apply (zetaFloorNorm r hr0 hrne).trans
    rw [hN,hr,one_div,one_div]
    exact mul_le_mul_of_nonneg_right hN4 (by positivity)


end
end ExteriorZetaBound


open Finset
open scoped BigOperators
namespace ExteriorKernelProof
noncomputable section

def zetaPart (q : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-s))

def tail (q : ℕ) (r : ℂ) : ℂ :=
  ∏' p:ℕ, if p.Prime ∧ ¬p∣q then ExteriorEulerBound.flash p r else 1

def divisorFactor (p : ℕ) (r : ℂ) : ℂ :=
  (1-(p:ℂ)^(-(2-r)))*(1-(p:ℂ)^(-r))/(1-1/(p:ℂ))^2

def divisorBudget (p : ℕ) (δ : ℝ) : ℝ :=
  (1+(p:ℝ)^(-1+δ))*(1+(p:ℝ)^(-1-δ))/(1-1/(p:ℝ))^2

private lemma divisorBudgetNonneg (p : ℕ) (δ : ℝ) : 0≤divisorBudget p δ := by
  unfold divisorBudget
  positivity

private lemma divisorFactorBound (p : ℕ) (hp : p.Prime) (r : ℂ) (δ : ℝ)
    (hr : r.re=1+δ) :
    ‖divisorFactor p r‖ ≤ divisorBudget p δ := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have ho : 0≤1-1/(p:ℝ) := by
    rw [one_div]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hden : ‖(1:ℂ)-1/(p:ℂ)‖=1-1/(p:ℝ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ho]
  have hl : ‖1-(p:ℂ)^(-(2-r))‖ ≤ 1+(p:ℝ)^(-1+δ) := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re,Complex.sub_re,
      show (2:ℂ).re=(2:ℝ) by norm_num,hr,show -(2-(1+δ)) = -1+δ by ring]
  have hh : ‖1-(p:ℂ)^(-r)‖ ≤ 1+(p:ℝ)^(-1-δ) := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re,hr,
      show -(1+δ) = -1-δ by ring]
  rw [divisorFactor,divisorBudget,norm_div,norm_mul,norm_pow,hden]
  exact div_le_div_of_nonneg_right (mul_le_mul hl hh (norm_nonneg _) (by positivity)) (sq_nonneg _)

private lemma factoring (q : ℕ) (r : ℂ) :
    zetaPart q (2-r)*zetaPart q r*tail q r/(∏ p ∈ q.primeFactors,(1-1/(p:ℂ)))^2 =
      (riemannZeta (2-r)*riemannZeta r) *
        (∏ p ∈ q.primeFactors, divisorFactor p r) * tail q r := by
  unfold zetaPart divisorFactor
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow]
  ring

theorem bound (q : ℕ) (hq : 0<q) (r : ℂ) (δ : ℝ) (hδ : 0<δ) (hδ8 : δ≤1/8)
    (hr : r.re=1+δ) :
    let y := |r.im|
    let d := Real.sqrt (δ^2+y^2)
    ‖zetaPart q (2-r)*zetaPart q r*tail q r/(∏ p ∈ q.primeFactors,(1-1/(p:ℂ)))^2‖ ≤
      (20*∏ p ∈ q.primeFactors, divisorBudget p δ)*(1+y)*(1/d+8/7) *
        min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ))) := by
  let y := |r.im|
  let d := Real.sqrt (δ^2+y^2)
  let L := (1+y)*(1/d+8/7)
  let R := min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ)))
  let P := ∏ p ∈ q.primeFactors, divisorBudget p δ
  have hLR : ‖riemannZeta (2-r)‖ ≤ L ∧ ‖riemannZeta r‖ ≤ R := ExteriorZetaBound.pair r δ hδ hδ8 hr
  have hL : 0≤L := (norm_nonneg _).trans hLR.1
  have hR : 0≤R := (norm_nonneg _).trans hLR.2
  have hP : 0≤P := Finset.prod_nonneg (fun p _=>divisorBudgetNonneg p δ)
  have hdiv : ‖∏ p ∈ q.primeFactors, divisorFactor p r‖ ≤ P := by
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) ?_
    intro p hp
    exact divisorFactorBound p (Nat.prime_of_mem_primeFactors hp) r δ hr
  have htail : ‖tail q r‖ ≤ 12 := ExteriorEulerBound.reflectedTail q hq r (by rw [hr]; linarith)
  rw [factoring,norm_mul,norm_mul,norm_mul]
  have h1 := mul_le_mul hLR.1 hLR.2 (norm_nonneg _) hL
  have h2 := mul_le_mul h1 hdiv (norm_nonneg _) (mul_nonneg hL hR)
  have h3 := mul_le_mul h2 htail (norm_nonneg _) (mul_nonneg (mul_nonneg hL hR) hP)
  refine h3.trans ?_
  calc
    _ ≤ L*R*P*20 := mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (mul_nonneg hL hR) hP)
    _ = _ := by unfold L R; ring

end
end ExteriorKernelProof

open Set Filter MeasureTheory
open scoped Topology
namespace ReflectedExteriorTail
noncomputable section

def AA (k x : ℝ) : ℝ := (1+x)/k+1/k^2
def profile (k x : ℝ) : ℝ := (1+|x|)*Real.exp (-k*|x|)

private def raw (k x : ℝ) : ℝ := (1+x)*Real.exp (-k*x)
private def anti (k x : ℝ) : ℝ := -(Real.exp (-k*x)*AA k x)

private theorem deriv_anti {k : ℝ} (hk : 0<k) (x : ℝ) :
    HasDerivAt (anti k) (raw k x) x := by
  have he := ((hasDerivAt_id x).const_mul (-k)).exp
  have ha := (((hasDerivAt_id x).const_add 1).div_const k).add_const (1/k^2)
  have hx := (he.mul ha).neg
  convert hx using 1
  · rfl
  · unfold raw
    dsimp
    field_simp [hk.ne']
    ring

private theorem anti_tendsto {k : ℝ} (hk : 0<k) :
    Tendsto (anti k) atTop (𝓝 0) := by
  have he : Tendsto (fun x:ℝ => Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
  have hx : Tendsto (fun x:ℝ => x*Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have hh := (hx.const_mul (-1/k)).add (he.const_mul (-1/k-1/k^2))
  have hp : Tendsto (fun x:ℝ => (-1/k)*(x*Real.exp (-k*x))+
    (-1/k-1/k^2)*Real.exp (-k*x)) atTop (𝓝 (0:ℝ)) := by
    simpa using hh
  convert hp using 1
  funext x
  unfold anti AA
  ring

private theorem raw_nonneg (k : ℝ) {x : ℝ} (hx : 0≤x) : 0≤raw k x := by
  unfold raw
  positivity

private theorem one_side {k T : ℝ} (hk : 0<k) (hT : 0≤T) :
    IntegrableOn (raw k) (Ioi T) ∧ (∫ x in Ioi T,raw k x)=Real.exp (-k*T)*AA k T := by
  have h := integrableOn_Ioi_deriv_of_nonneg' (a:=T) (fun x _=>deriv_anti hk x)
    (fun x hx=>raw_nonneg k (hT.trans (mem_Ioi.mp hx).le)) (anti_tendsto hk)
  refine ⟨h,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>deriv_anti hk x) h (anti_tendsto hk)]
  simp [anti]

theorem profile_integrable {k : ℝ} (hk : 0<k) : Integrable (profile k) := by
  have hf : IntegrableOn (profile k) (Ioi 0) :=
    (one_side hk le_rfl).1.congr_fun (fun x hx=>by simp [raw,profile,abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hleft : IntegrableOn (profile k) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have m : MeasurableEmbedding (fun x:ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,profile,abs_neg,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  simpa only [IntegrableOn,Iic_union_Ioi,Measure.restrict_univ] using hleft.union hf

theorem profile_nonneg (k x : ℝ) : 0≤profile k x := by unfold profile; positivity

theorem profile_full {k : ℝ} (hk : 0<k) : (∫ x,profile k x)=2*AA k 0 := by
  change (∫ x, raw k |x|)=_
  rw [integral_comp_abs,(one_side hk le_rfl).2]
  simp

def far (T : ℝ) : Set ℝ := {x:ℝ | T < |x|}

theorem far_measurable (T : ℝ) : MeasurableSet (far T) := by
  unfold far
  exact (isOpen_lt continuous_const continuous_abs).measurableSet

theorem profile_far {k T : ℝ} (hk : 0<k) (hT : 0≤T) :
    (∫ x in far T,profile k x)=2*Real.exp (-k*T)*AA k T := by
  rw [← integral_indicator (far_measurable T)]
  have h : (far T).indicator (profile k) = fun x => (Ioi T).indicator (raw k) |x| := by
    funext x
    by_cases hx : T < |x| <;> simp [far,Set.indicator,profile,raw,hx]
  rw [h,integral_comp_abs,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right hT,
    (one_side hk hT).2]
  ring

def outside (T : ℝ) : Set (ℝ×ℝ) := {p:ℝ×ℝ | T < |p.1| ∨ T < |p.2|}
def product (k : ℝ) (p : ℝ×ℝ) : ℝ := profile k p.1*profile k p.2

theorem outside_measurable (T : ℝ) : MeasurableSet (outside T) := by
  change MeasurableSet ({p:ℝ×ℝ | T < |p.1|} ∪ {p:ℝ×ℝ | T < |p.2|})
  exact (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).measurableSet.union
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet

theorem product_integrable {k : ℝ} (hk : 0<k) : Integrable (product k) := by
  rw [Measure.volume_eq_prod]
  exact (profile_integrable hk).mul_prod (profile_integrable hk)

theorem outside_bound {k T : ℝ} (hk : 0<k) (hT : 0≤T) :
    (∫ p in outside T, product k p) ≤ 8*Real.exp (-k*T)*AA k 0*AA k T := by
  let L : Set (ℝ×ℝ) := far T ×ˢ univ
  let R : Set (ℝ×ℝ) := univ ×ˢ far T
  have hL : MeasurableSet L := (far_measurable _).prod MeasurableSet.univ
  have hR : MeasurableSet R := MeasurableSet.univ.prod (far_measurable _)
  have hP := product_integrable hk
  have h :
      ∀ p, (outside T).indicator (product k) p ≤
        L.indicator (product k) p+R.indicator (product k) p := by
    intro p
    have hp : 0≤product k p := mul_nonneg (profile_nonneg _ _) (profile_nonneg _ _)
    by_cases hu : T < |p.1| <;> by_cases hv : T < |p.2| <;>
      simp [outside,L,R,far,indicator,hu,hv,hp]
  have hi := integral_mono (hP.indicator (outside_measurable T))
    ((hP.indicator hL).add (hP.indicator hR)) h
  change (∫ p, (outside T).indicator (product k) p) ≤
    (∫ p, L.indicator (product k) p + R.indicator (product k) p) at hi
  rw [integral_indicator (outside_measurable T),integral_add (hP.indicator hL) (hP.indicator hR),
    integral_indicator hL,integral_indicator hR] at hi
  have hleft : (∫ p in L,product k p) =
      (∫ x in far T, profile k x)*(∫ x,profile k x) := by
    unfold L product
    rw [Measure.volume_eq_prod,setIntegral_prod_mul,setIntegral_univ]
  have hright : (∫ p in R,product k p) =
      (∫ x, profile k x)*(∫ x in far T,profile k x) := by
    unfold R product
    rw [Measure.volume_eq_prod,setIntegral_prod_mul,setIntegral_univ]
  rw [hleft,hright,profile_far hk hT,profile_full hk] at hi
  exact hi.trans_eq (by ring)

end
end ReflectedExteriorTail

open Complex Finset Set MeasureTheory
open scoped BigOperators
namespace ReflectedExteriorCompose
noncomputable section

def kernel (q : ℕ) (r : ℂ) : ℂ :=
  ExteriorKernelProof.zetaPart q (2-r) * ExteriorKernelProof.zetaPart q r *
    ExteriorKernelProof.tail q r / (∏ p ∈ q.primeFactors, (1-1/(p:ℂ)))^2

def budget (q : ℕ) (δ : ℝ) : ℝ :=
  20 * ∏ p ∈ q.primeFactors, ExteriorKernelProof.divisorBudget p δ

theorem budget_nonneg (q : ℕ) (δ : ℝ) : 0≤budget q δ := by
  unfold budget
  exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun p _=>by
    unfold ExteriorKernelProof.divisorBudget
    positivity)

private theorem measurableGamma {f : ℝ×ℝ → ℂ} (hf : Continuous f)
    (hr : ∀ p,0<(f p).re) : Measurable (fun p => Complex.Gamma (f p)) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro p
  have hn (n : ℕ) : f p ≠ -(n:ℂ) := by
    intro h
    have hx := hr p
    rw [h,Complex.neg_re,Complex.natCast_re] at hx
    have hn : (0:ℝ)≤n := by positivity
    linarith
  exact ContinuousAt.comp' (f:=f) (x:=p)
    (Complex.differentiableAt_Gamma _ hn).continuousAt hf.continuousAt

private theorem measurableZeta {f : ℝ×ℝ → ℂ} (hf : Continuous f)
    (hn : ∀ p, f p ≠ 1) : Measurable (fun p => riemannZeta (f p)) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro p
  exact ContinuousAt.comp' (f:=f) (x:=p)
    (differentiableAt_riemannZeta (hn p)).continuousAt hf.continuousAt

private theorem measurableZetaPart (q : ℕ) {f : ℝ×ℝ → ℂ} (hf : Continuous f)
    (hn : ∀ p, f p ≠ 1) : Measurable (fun p => ExteriorKernelProof.zetaPart q (f p)) := by
  apply (measurableZeta hf hn).mul
  have h := q.primeFactors.measurable_fun_prod
    (f:=fun (l:ℕ) (p:ℝ×ℝ) => (1:ℂ)-(l:ℂ)^(-f p))
    (fun l _ => measurable_const.sub (measurable_const.pow (hf.measurable.neg)))
  exact h

private theorem measurableTail (q : ℕ) {f : ℝ×ℝ → ℂ} (hf : Measurable f) :
    Measurable (fun p => ExteriorKernelProof.tail q (f p)) := by
  unfold ExteriorKernelProof.tail
  apply Measurable.tprod
  intro l
  by_cases h : l.Prime ∧ ¬l∣q
  · simp only [ite_eq_left h, ExteriorEulerBound.flash]
    have hp : Measurable (fun p => (l:ℂ)^(-f p)) := measurable_const.pow hf.neg
    exact ((measurable_const.sub hp).mul (measurable_const.add hp)).div measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const

theorem measurableKernel (q : ℕ) {f : ℝ×ℝ → ℂ} (hf : Continuous f)
    (hn : ∀ p, f p ≠ 1) (hn' : ∀ p, 2-f p ≠ 1) :
    Measurable (fun p => kernel q (f p)) := by
  unfold kernel
  exact (((measurableZetaPart q (continuous_const.sub hf) hn').mul
    (measurableZetaPart q hf hn)).mul (measurableTail q hf.measurable)).div measurable_const

private theorem measurableMellin : Measurable (fun s : ℂ => mellin ReflectedExteriorW.weight s) := by
  have hw : Continuous ReflectedExteriorW.weight :=
    Complex.continuous_ofReal.comp GouExactSelector.select_continuous
  have hj : Measurable (fun q:ℂ×ℝ => (q.2:ℂ)^(q.1-1)*ReflectedExteriorW.weight q.2) :=
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow
      (measurable_fst.sub measurable_const)).mul (hw.measurable.comp measurable_snd)
  have hm := (hj.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioi (0:ℝ)))).measurable
  simpa only [mellin,smul_eq_mul] using hm

theorem measurableW {f g : ℝ×ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ p, 0<(f p).re) (hg0 : ∀ p, 0<(g p).re) :
    Measurable (fun p => ReflectedExteriorW.rawW (f p) (g p)) := by
  have hγ := measurableGamma (hf.add hg) (fun p=>by
    change 0<(f p+g p).re
    rw [Complex.add_re]
    exact add_pos (hf0 p) (hg0 p))
  unfold ReflectedExteriorW.rawW
  exact (((measurableGamma hf hf0).mul (measurableGamma hg hg0)).div hγ).mul
    (measurableMellin.comp (hf.add hg).measurable)

theorem measurableX (q e : ℕ) {f : ℝ×ℝ → ℂ} (hf : Continuous f)
    (hf0 : ∀ p,0<(f p).re) (hf1 : ∀ p,(f p).re<1) :
    Measurable (fun p => ReflectedExteriorX.xfactor q e (f p)) := by
  let a (p : ℝ×ℝ) : ℂ := (1-f p+(e:ℂ))/2
  let b (p : ℝ×ℝ) : ℂ := (f p+(e:ℂ))/2
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have he : (0:ℝ)≤e := by positivity
  have ha0 (p : ℝ×ℝ) : 0<(a p).re := by
    have hp := hf1 p
    unfold a
    rw [show (2:ℂ)=(↑(2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.add_re,
      Complex.sub_re,Complex.one_re,Complex.natCast_re]
    linarith
  have hb0 (p : ℝ×ℝ) : 0<(b p).re := by
    have hp := hf0 p
    unfold b
    rw [show (2:ℂ)=(↑(2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.add_re,Complex.natCast_re]
    linarith
  unfold ReflectedExteriorX.xfactor
  exact ((measurable_const.pow (measurable_const.sub hf.measurable)).mul
    (measurableGamma ha ha0)).div (measurableGamma hb hb0)

end
end ReflectedExteriorCompose

open Complex Finset Set MeasureTheory Filter
open scoped BigOperators
namespace ReflectedExteriorCompose
noncomputable section

def integrand (q : ℕ) (η : ℝ) (m₀ m₁ : ℂ) (p : ℝ×ℝ) : ℂ :=
  let s := ReflectedExteriorW.point η p.1
  let t := ReflectedExteriorW.point η p.2
  let X := ReflectedExteriorX.xfactor q
  ReflectedExteriorW.rawW s t * (m₀*X 0 s*X 0 t + m₁*X 1 s*X 1 t) * kernel q (s+t)

def scale (q : ℕ) (η : ℝ) (m₀ m₁ : ℂ) : ℝ :=
  Real.pi * Real.exp 20 * (20:ℝ)^(-1-2*η)*((q:ℝ)/Real.pi)^(-2*η) *
    (‖m₀‖+‖m₁‖)*budget q (2*η)*(1+1/(2*η))*(1/(2*η)+8/7)

private theorem scale_nonneg (q : ℕ) (η : ℝ) (hη : 0<η) (m₀ m₁ : ℂ) :
    0 ≤ scale q η m₀ m₁ := by
  have hb := budget_nonneg q (2*η)
  unfold scale
  positivity

private theorem sum_re (η u v : ℝ) : (ReflectedExteriorW.point η u+ReflectedExteriorW.point η v).re=1+2*η := by
  simp only [Complex.add_re, ReflectedExteriorW.point_re]
  ring

private theorem measurableIntegrand (q : ℕ) (η : ℝ) (hη : 0<η) (hη' : η≤1/16) (m₀ m₁ : ℂ) :
    Measurable (integrand q η m₀ m₁) := by
  let s (p : ℝ×ℝ) : ℂ := ReflectedExteriorW.point η p.1
  let t (p : ℝ×ℝ) : ℂ := ReflectedExteriorW.point η p.2
  have hs : Continuous s := by dsimp [s,ReflectedExteriorW.point]; fun_prop
  have ht : Continuous t := by dsimp [t,ReflectedExteriorW.point]; fun_prop
  have hs0 (p : ℝ×ℝ) : 0<(s p).re := by unfold s; rw [ReflectedExteriorW.point_re]; linarith
  have ht0 (p : ℝ×ℝ) : 0<(t p).re := by unfold t; rw [ReflectedExteriorW.point_re]; linarith
  have hs1 (p : ℝ×ℝ) : (s p).re<1 := by unfold s; rw [ReflectedExteriorW.point_re]; linarith
  have ht1 (p : ℝ×ℝ) : (t p).re<1 := by unfold t; rw [ReflectedExteriorW.point_re]; linarith
  have hn (p : ℝ×ℝ) : s p+t p≠1 := by
    intro h
    have hx := congrArg Complex.re h
    change (ReflectedExteriorW.point η p.1+ReflectedExteriorW.point η p.2).re=(1:ℂ).re at hx
    rw [sum_re,Complex.one_re] at hx
    linarith
  have hn' (p : ℝ×ℝ) : 2-(s p+t p)≠1 := by
    intro h
    apply hn p
    linear_combination -h
  have hk := measurableKernel q (hs.add ht) hn hn'
  have hm (e : ℕ) (m : ℂ) : Measurable (fun p =>
      m * ReflectedExteriorX.xfactor q e (s p) * ReflectedExteriorX.xfactor q e (t p)) :=
    (measurable_const.mul (measurableX q e hs hs0 hs1)).mul (measurableX q e ht ht0 ht1)
  unfold integrand
  exact ((measurableW hs ht hs0 ht0).mul ((hm 0 m₀).add (hm 1 m₁))).mul hk

private theorem kernel_bound (q : ℕ) (hq : 0<q) (η u v : ℝ) (hη : 0<η) (hη' : η≤1/16) :
    ‖kernel q (ReflectedExteriorW.point η u+ReflectedExteriorW.point η v)‖ ≤
      budget q (2*η)*(1+|u|)*(1+|v|)*(1/(2*η)+8/7)*(1+1/(2*η)) := by
  let r := ReflectedExteriorW.point η u+ReflectedExteriorW.point η v
  let δ := 2*η
  let y := |u+v|
  let d := Real.sqrt (δ^2+y^2)
  have hδ : 0<δ := by unfold δ; positivity
  have hδ' : δ≤1/8 := by unfold δ; linarith
  have hr : r.re=1+δ := sum_re η u v
  have him : r.im=u+v := by simp [r,Complex.add_im,ReflectedExteriorW.point_im]
  have h := ExteriorKernelProof.bound q hq r δ hδ hδ' hr
  dsimp only at h
  rw [him] at h
  change ‖kernel q r‖ ≤ budget q δ*(1+y)*(1/d+8/7)*
    min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ))) at h
  have hd : δ≤d := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg y])
  have hD := one_div_le_one_div_of_le hδ hd
  have hY : 1+y≤(1+|u|)*(1+|v|) := by
    unfold y
    nlinarith only [abs_add_le u v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  have hB := budget_nonneg q δ
  have hy : 0≤y := abs_nonneg _
  have hd0 := hδ.trans_le hd
  have h1 : budget q δ*(1+y)*(1/d+8/7) ≤
      budget q δ*((1+|u|)*(1+|v|))*(1/δ+8/7) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hY hB) (add_le_add_left hD _)
      (by positivity) (by positivity)
  refine h.trans ?_
  calc
    _ ≤ (budget q δ*((1+|u|)*(1+|v|))*(1/δ+8/7))*(1+1/δ) :=
      mul_le_mul h1 (min_le_left _ _) (by
        exact le_min (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold δ; ring

private theorem factor_bound (q : ℕ) (hq : 0<q) (η u v : ℝ) (hη : 0<η) (hη' : η≤1/16)
    (m₀ m₁ : ℂ) :
    ‖m₀*ReflectedExteriorX.xfactor q 0 (ReflectedExteriorW.point η u)*ReflectedExteriorX.xfactor q 0 (ReflectedExteriorW.point η v) +
      m₁*ReflectedExteriorX.xfactor q 1 (ReflectedExteriorW.point η u)*ReflectedExteriorX.xfactor q 1 (ReflectedExteriorW.point η v)‖ ≤
      (9/4)*((q:ℝ)/Real.pi)^(-2*η)*(‖m₀‖+‖m₁‖) := by
  let b : ℝ := ((q:ℝ)/Real.pi)^(-η)*(3/2)
  have hb : 0≤b := by unfold b; positivity
  have hqR : 0<(q:ℝ)/Real.pi := div_pos (by exact_mod_cast hq) Real.pi_pos
  have h1 (m : ℂ) (e : ℕ) :
      ‖m*ReflectedExteriorX.xfactor q e (ReflectedExteriorW.point η u)*ReflectedExteriorX.xfactor q e (ReflectedExteriorW.point η v)‖ ≤
      ‖m‖*b*b := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ReflectedExteriorX.bound q e hq η u hη hη')
      (norm_nonneg _)) (ReflectedExteriorX.bound q e hq η v hη hη')
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) hb)
  refine (norm_add_le _ _).trans ((add_le_add (h1 m₀ 0) (h1 m₁ 1)).trans_eq ?_)
  rw [show -2*η= -η + -η by ring,Real.rpow_add hqR]
  unfold b
  ring

theorem point_bound (q : ℕ) (hq : 0<q) (η : ℝ) (hη : 0<η) (hη' : η≤1/16) (m₀ m₁ : ℂ)
    (p : ℝ×ℝ) : ‖integrand q η m₀ m₁ p‖ ≤ (216/25*scale q η m₀ m₁)*ReflectedExteriorTail.product (5/4) p := by
  obtain ⟨u,v⟩ := p
  have hW := ReflectedExteriorW.bound η u v hη hη'
  have hX := factor_bound q hq η u v hη hη' m₀ m₁
  have hK := kernel_bound q hq η u v hη hη'
  have hWX := mul_le_mul hW hX (norm_nonneg _) (by positivity)
  have h := mul_le_mul hWX hK (norm_nonneg _) (by positivity)
  unfold integrand
  dsimp only
  rw [norm_mul,norm_mul]
  refine h.trans_eq ?_
  unfold scale ReflectedExteriorTail.product ReflectedExteriorTail.profile
  dsimp only
  rw [show -(5/4:ℝ)*(|u|+|v|) = -(5/4:ℝ)*|u| + -(5/4:ℝ)*|v| by ring,Real.exp_add]
  ring

theorem finish (q : ℕ) (hq : 0<q) (η T : ℝ) (hη : 0<η) (hη' : η≤1/16) (hT : 0≤T)
    (m₀ m₁ : ℂ) :
    Integrable (integrand q η m₀ m₁) ∧
      (∫ p in ReflectedExteriorTail.outside T, ‖integrand q η m₀ m₁ p‖) ≤
        128*scale q η m₀ m₁*Real.exp (-(5/4)*T)*ReflectedExteriorTail.AA (5/4) 0*ReflectedExteriorTail.AA (5/4) T := by
  let k : ℝ := 5/4
  let S := ReflectedExteriorTail.outside T
  let c : ℝ := (216/25)*scale q η m₀ m₁
  let F := integrand q η m₀ m₁
  have hP := ReflectedExteriorTail.product_integrable (by norm_num : 0<k)
  have hP' : Integrable (fun p => c*ReflectedExteriorTail.product k p) := hP.const_mul c
  have hc : 0≤c := mul_nonneg (by norm_num) (scale_nonneg q η hη m₀ m₁)
  have hf := measurableIntegrand q η hη hη' m₀ m₁
  have hpt (p : ℝ×ℝ) : ‖F p‖≤c*ReflectedExteriorTail.product k p := point_bound q hq η hη hη' m₀ m₁ p
  have hi : Integrable F := hP'.mono' hf.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hi,?_⟩
  calc
    (∫ p in S,‖F p‖) ≤ ∫ p in S,c*ReflectedExteriorTail.product k p :=
      integral_mono hi.norm.integrableOn hP'.integrableOn hpt
    _ = c*(∫ p in S,ReflectedExteriorTail.product k p) := integral_const_mul _ _
    _ ≤ c*(8*Real.exp (-k*T)*ReflectedExteriorTail.AA k 0*ReflectedExteriorTail.AA k T) :=
      mul_le_mul_of_nonneg_left (ReflectedExteriorTail.outside_bound (by norm_num) hT) hc
    _ ≤ _ := by
      have hS := scale_nonneg q η hη m₀ m₁
      have hA (x : ℝ) (hx : 0≤x) : 0≤ReflectedExteriorTail.AA k x := by unfold ReflectedExteriorTail.AA k; positivity
      have h0 := hA 0 le_rfl
      have h1 := hA T hT
      change c*(8*Real.exp (-k*T)*ReflectedExteriorTail.AA k 0*ReflectedExteriorTail.AA k T) ≤ _
      have hm : c*8≤128*scale q η m₀ m₁ := by unfold c; linarith
      calc
        _ = c*8*(Real.exp (-k*T)*ReflectedExteriorTail.AA k 0*ReflectedExteriorTail.AA k T) := by ring
        _ ≤ (128*scale q η m₀ m₁)*(Real.exp (-k*T)*ReflectedExteriorTail.AA k 0*ReflectedExteriorTail.AA k T) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by unfold k; ring

end
end ReflectedExteriorCompose

open Set MeasureTheory Finset Complex
open scoped BigOperators

theorem Conjectures.Goldbach.AlpogeRouteRatiosExplicitReflectedExterior : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * mellin w (s+t)
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) *
      Complex.Gamma ((1-s+(e : ℂ))/2) / Complex.Gamma ((s+(e : ℂ))/2)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let k : ℝ := 5/4
    let A := fun x : ℝ => (1+x)/k+1/k^2
    ∀ (q : ℕ), 3 ≤ q → ∀ (η T : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ T →
      ∀ (m₀ m₁ : ℂ),
        let f := fun p : ℝ × ℝ =>
          let s := point η p.1
          let t := point η p.2
          W s t * (m₀*X q 0 s*X q 0 t + m₁*X q 1 s*X q 1 t) * K q s t
        MeasureTheory.Integrable f ∧
        (∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}, ‖f p‖) ≤
          128 * Real.pi * Real.exp 20 * (20 : ℝ)^(-1-2*η) *
            ((q : ℝ)/Real.pi)^(-2*η) * (‖m₀‖+‖m₁‖) * B q (2*η) *
            (1+1/(2*η)) * (1/(2*η)+8/7) * Real.exp (-k*T) * A 0 * A T) := by
  dsimp only
  intro q hq η T hη hη' hT m₀ m₁
  have hSinc (x : ℝ) :
      (if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))) =
        Real.sinc (Real.pi*(x-1)) := by
    by_cases hx : x=1
    · simp [hx]
    · rw [ite_eq_right hx,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp_rw [hSinc]
  have hArg (s t : ℂ) : (2:ℂ)-s-t = 2-(s+t) := by ring
  have hTail (s t : ℂ) :
      (∏' p:ℕ, if p.Prime ∧ ¬p∣q then
        ((1-(p:ℂ)^(-s-t))*(1-(p:ℂ)^(-(1-t)-t)-(p:ℂ)^(-(1-s)-s)+(p:ℂ)^(-s-t))) /
          ((1-(p:ℂ)^(-(1-t)-t))*(1-(p:ℂ)^(-(1-s)-s))) else 1) =
      ExteriorKernelProof.tail q (s+t) := by
    unfold ExteriorKernelProof.tail
    apply tprod_congr
    intro p
    by_cases hp : p.Prime ∧ ¬p∣q
    · rw [ite_eq_left hp,ite_eq_left hp]
      unfold ExteriorEulerBound.flash
      rw [show -s-t = -(s+t) by ring,show -(1-t)-t = (-1:ℂ) by ring,
        show -(1-s)-s = (-1:ℂ) by ring,Complex.cpow_neg_one,one_div]
      ring
    · rw [ite_eq_right hp,ite_eq_right hp]
  simp_rw [hArg,hTail]
  have h := ReflectedExteriorCompose.finish q (by omega) η T hη hη' hT m₀ m₁
  refine ⟨h.1,?_⟩
  convert h.2 using 1
  · rfl
  · unfold ReflectedExteriorCompose.scale ReflectedExteriorCompose.budget
      ExteriorKernelProof.divisorBudget ReflectedExteriorTail.AA
    ring
