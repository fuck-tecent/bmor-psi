import Mathlib

/- Adapted from the accepted work of kronos-00 (a606aaa77, GouRatiosPointwiseContinuation
Selector and Laplace) and from our double Mellin proof (efd8ead691, Dts0).
Original repository Apache-2.0 license applies. -/

open scoped BigOperators Topology
open MeasureTheory Set Filter Complex

namespace GouExactSelector
noncomputable section

def select (x : ℝ) : ℝ := Real.exp (20*(1-x)) * Real.sinc (Real.pi*(x-1)) ^ 2

theorem sinc_integral (r:ℝ) :
    (∫ t in (-1:ℝ)..1, Complex.exp (((r*t:ℝ):ℂ)*Complex.I)) = 2*(Real.sinc r:ℂ) := by
  by_cases hr:r=0
  · norm_num [hr]
  · rw [intervalIntegral.integral_comp_mul_left (fun t:ℝ=>Complex.exp ((t:ℂ)*Complex.I)) hr]
    simp only [mul_neg, mul_one, integral_exp_mul_I_eq_sinc, Complex.real_smul,
      Complex.ofReal_inv]
    field_simp [show (r:ℂ)≠0 by exact_mod_cast hr]

theorem selector_double_integral (x:ℝ) :
    (select x:ℂ) = Complex.exp (20*(1-(x:ℂ)))/4 *
      ∫ t in (-1:ℝ)..1, ∫ u in (-1:ℝ)..1,
        Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I) := by
  have hprod : (∫ t in (-1:ℝ)..1, ∫ u in (-1:ℝ)..1,
      Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I)) =
      (2*(Real.sinc (Real.pi*(x-1)):ℂ))^2 := by
    have he (t u:ℝ) : Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I) =
        Complex.exp (((Real.pi*(x-1)*t:ℝ):ℂ)*Complex.I)*
        Complex.exp (((Real.pi*(x-1)*u:ℝ):ℂ)*Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [he, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_mul_const, sinc_integral]
    ring
  rw [hprod]
  unfold select
  push_cast
  ring

end
end GouExactSelector

open scoped Topology
open Set Filter MeasureTheory Complex
namespace GouLaplace
noncomputable section

def kernel (s r : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(s-1)*Complex.exp (-r*x)

theorem norm_kernel (s r : ℂ) {x : ℝ} (hx : 0<x) :
    ‖kernel s r x‖ = x^(s.re-1)*Real.exp (-r.re*x) := by
  rw [kernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
  simp [Complex.mul_re]

theorem kernel_integrable {s r : ℂ} (hs : 0<s.re) (hr : 0<r.re) :
    IntegrableOn (kernel s r) (Ioi 0) := by
  have hb : IntegrableOn (fun x:ℝ=>x^(s.re-1)*Real.exp (-r.re*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1)
      (by linarith : -1<s.re-1) (by norm_num : (0:ℝ)<1) hr
  apply hb.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    exact ((continuousAt_cpow_const (a:=(x:ℂ)) (b:=s-1) (Or.inl hx)).comp Complex.continuous_ofReal.continuousAt).mul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (norm_kernel s r hx).le

def transform (s r : ℂ) : ℂ := ∫ x:ℝ in Ioi 0, kernel s r x

theorem kernel_derivative (s r:ℂ) (x:ℝ) :
    HasDerivAt (fun r:ℂ=>kernel s r x) (-(x:ℂ)*kernel s r x) r := by
  have hd := (((hasDerivAt_id r).neg.mul_const (x:ℂ)).cexp).const_mul ((x:ℂ)^(s-1))
  convert hd using 1 <;> dsimp [kernel] <;> ring

theorem transform_differentiable {s:ℂ} (hs:0<s.re) :
    DifferentiableOn ℂ (transform s) {r:ℂ|0<r.re} := by
  intro r hr
  change 0<r.re at hr
  have hb : IntegrableOn (fun x:ℝ=>x^s.re*Real.exp (-(r.re/2)*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1)
      (by linarith : -1<s.re) (by norm_num : (0:ℝ)<1) (by linarith : 0<r.re/2)
  have hmeas (z:ℂ) : AEStronglyMeasurable (kernel s z) (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    exact ((continuousAt_cpow_const (a:=(x:ℂ)) (b:=s-1) (Or.inl hx)).comp Complex.continuous_ofReal.continuousAt).mul (by fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z:ℂ=>kernel s z) (F':=fun z x=>-(x:ℂ)*kernel s z x)
    (s:={z:ℂ|r.re/2<z.re})
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp; linarith))
    (Eventually.of_forall hmeas) (kernel_integrable hs hr)
    (((Complex.continuous_ofReal.neg).aestronglyMeasurable).mul (hmeas r))
    (bound:=fun x:ℝ=>x^s.re*Real.exp (-(r.re/2)*x)) ?_ hb ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z hz
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le, norm_kernel s z hx]
    have hp : x*x^(s.re-1)=x^s.re := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
      congr 1
      ring
    rw [← mul_assoc, hp]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hz.le) hx.le
  · exact Eventually.of_forall fun x=>fun z _=>kernel_derivative s z x

theorem transform_eq {s r:ℂ} (hs:0<s.re) (hr:0<r.re) :
    transform s r = r^(-s)*Complex.Gamma s := by
  have hU : IsOpen {r:ℂ|0<r.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (transform s) {r:ℂ|0<r.re} :=
    (transform_differentiable hs).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun r:ℂ=>r^(-s)*Complex.Gamma s) {r:ℂ|0<r.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (((differentiableAt_id).cpow_const (Or.inl hz)).mul_const _).differentiableWithinAt
  have hre (a:ℝ) (ha:0<a) : transform s (a:ℂ) = (a:ℂ)^(-s)*Complex.Gamma s := by
    unfold transform kernel
    simp_rw [neg_mul]
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs ha, one_div, Complex.cpow_neg,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne)]
  have hlim : Tendsto (fun n:ℕ=>(1+(1/((n:ℝ)+1)):ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hc : (1:ℂ) ∈ closure ({z:ℂ|transform s z=z^(-s)*Complex.Gamma s} \ {1}) := by
    apply mem_closure_of_tendsto (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
    exact Eventually.of_forall fun n=>by
      constructor
      · exact hre _ (by positivity)
      · change ((1+1/((n:ℝ)+1):ℝ):ℂ) ≠ (1:ℂ)
        apply ne_of_apply_ne Complex.re
        change 1+1/((n:ℝ)+1) ≠ 1
        have hp : (0:ℝ)<1/((n:ℝ)+1) := by positivity
        linarith
  exact (hf.eqOn_of_preconnected_of_mem_closure hg
    (convex_halfSpace_re_gt (r:=0)).isPreconnected (by norm_num) hc) hr

def oscillation (v x:ℝ) : ℂ := Complex.exp ((v:ℂ)*Complex.I*((x:ℂ)-1))

theorem oscillation_norm (v x:ℝ) : ‖oscillation v x‖=1 := by
  rw [oscillation, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem oscillatory_kernel_eq (s:ℂ) (v x:ℝ) :
    kernel s 20 x * oscillation v x =
      Complex.exp (-(v:ℂ)*Complex.I)*kernel s (20-(v:ℂ)*Complex.I) x := by
  unfold kernel oscillation
  simp only [mul_assoc]
  rw [← Complex.exp_add]
  calc
    _ = (x:ℂ)^(s-1)*(Complex.exp (-(v:ℂ)*Complex.I)*
        Complex.exp (-(20-(v:ℂ)*Complex.I)*(x:ℂ))) := by
      rw [← Complex.exp_add]
      congr 2
      ring
    _ = _ := by ring

theorem oscillatory_transform {s:ℂ} (hs:0<s.re) (v:ℝ) :
    (∫ x:ℝ in Ioi 0, kernel s 20 x*oscillation v x) =
      Complex.exp (-(v:ℂ)*Complex.I)*(20-(v:ℂ)*Complex.I)^(-s)*Complex.Gamma s := by
  simp_rw [oscillatory_kernel_eq]
  rw [MeasureTheory.integral_const_mul]
  change Complex.exp (-(v:ℂ)*Complex.I)*transform s (20-(v:ℂ)*Complex.I)=_
  rw [transform_eq hs (by norm_num)]
  ring

theorem oscillatory_fubini {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {v:α→ℝ} (hv:Measurable v) {s:ℂ} (hs:0<s.re) :
    (∫ x:ℝ in Ioi 0, kernel s 20 x*(∫ y, oscillation (v y) x ∂μ)) =
      ∫ y, Complex.exp (-(v y:ℂ)*Complex.I)*(20-(v y:ℂ)*Complex.I)^(-s)*Complex.Gamma s ∂μ := by
  have hk : IntegrableOn (kernel s 20) (Ioi 0) := kernel_integrable hs (by norm_num)
  have hbase := hk.comp_snd μ
  have hm : Measurable (fun p:α×ℝ=>oscillation (v p.1) p.2) := by
    unfold oscillation
    fun_prop
  have hint : Integrable (fun p:α×ℝ=>kernel s 20 p.2*oscillation (v p.1) p.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
    apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact Eventually.of_forall fun p=>by
      change ‖kernel s 20 p.2*oscillation (v p.1) p.2‖ ≤ ‖kernel s 20 p.2‖
      rw [norm_mul, oscillation_norm, mul_one]
  rw [show (fun x:ℝ=>kernel s 20 x*(∫ y, oscillation (v y) x ∂μ)) =
    (fun x:ℝ=>∫ y, kernel s 20 x*oscillation (v y) x ∂μ) from by
      funext x; exact (integral_const_mul _ _).symm]
  rw [← integral_integral_swap hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>oscillatory_transform hs (v y)


end
end GouLaplace

open Set Filter MeasureTheory Complex

/- The Fourier box and its integral identity are adapted from the verified
GouRatiosPointwiseContinuation contribution, a606aaa77, Apache License 2.0. -/

namespace DoubleMellinMix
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


theorem measurable_mixing : Measurable mixing := by
  have hF : Continuous (fun z : ℂ × (ℝ × ℝ) =>
      phase z.2 * (rate (freq z.2)) ^ (-z.1)) := by
    have hφ : Continuous (fun z : ℂ × (ℝ × ℝ) => phase z.2) := by
      unfold phase freq; fun_prop
    have hr : Continuous (fun z : ℂ × (ℝ × ℝ) => rate (freq z.2)) := by
      unfold rate freq; fun_prop
    exact hφ.mul (hr.cpow continuous_fst.neg (fun z => Or.inl (by rw [rate_re]; norm_num)))
  have hi := hF.stronglyMeasurable.integral_prod_right' (ν:=box)
  exact (stronglyMeasurable_const.mul hi).measurable

end
end DoubleMellinMix

open Set Filter
open scoped Topology BigOperators
namespace DoubleMellinGamma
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

private theorem limit_ratio (x y : ℝ) (hx : 0<x) (hx1 : x≤1) :
    ‖Complex.Gamma ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      Real.Gamma x * ‖Complex.Gamma (1+(y:ℂ)*Complex.I)‖ := by
  have ht (s : ℂ) := (Complex.GammaSeq_tendsto_Gamma s).norm
  have h := le_of_tendsto_of_tendsto
    ((ht ((x:ℂ)+(y:ℂ)*Complex.I)).mul (ht 1))
    ((ht (1+(y:ℂ)*Complex.I)).mul (ht (x:ℂ)))
    (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq 1 n‖ ≤
        ‖Complex.GammaSeq (1+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq (x:ℂ) n‖
      rw [norm_gammaSeq x y hx n hn,
        show ‖Complex.GammaSeq (1+(y:ℂ)*Complex.I) n‖ =
          ‖Complex.GammaSeq 1 n‖ * ∏ j ∈ Finset.range (n+1), factor (1+j) y from
            by simpa using norm_gammaSeq 1 y zero_lt_one n hn]
      have hp :
          (∏ j ∈ Finset.range (n+1), factor (x+j) y) ≤
            ∏ j ∈ Finset.range (n+1), factor (1+j) y := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact factor_nonneg (by positivity) _
        · intro j _
          exact factor_mono (by positivity) (by linarith) _
      have hm := mul_le_mul_of_nonneg_left hp
        (mul_nonneg (norm_nonneg (Complex.GammaSeq (x:ℂ) n))
          (norm_nonneg (Complex.GammaSeq 1 n)))
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hm)
  rw [Complex.Gamma_one,norm_one,mul_one,Complex.Gamma_ofReal,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos hx)] at h
  exact h.trans_eq (mul_comm _ _)

theorem ratio_bound (x y : ℝ) (hx : 1/2≤x) (hx1 : x≤1) :
    ‖Complex.Gamma ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      Real.sqrt Real.pi*‖Complex.Gamma (1+(y:ℂ)*Complex.I)‖ := by
  have hx0 : 0<x := by linarith
  apply (limit_ratio x y hx0 hx1).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.Gamma_one_half_eq]
  exact Real.Gamma_strictAntiOn_Ioc.antitoneOn (by norm_num) ⟨hx0,hx1⟩ hx

end
end DoubleMellinGamma

open Complex Real
open scoped ComplexConjugate
namespace DoubleMellinBoundary
noncomputable section

/- The reflection calculation is adapted from Xiangmou Qu and contributors,
Goldbach ZetaZeroCountExplicit revision 95e6a12b3, Apache License 2.0. -/

private theorem norm_Gamma_one_sub_mul_I (t : ℝ) :
    ‖Complex.Gamma (1 - (t : ℂ) * I)‖ = ‖Complex.Gamma (1 + (t : ℂ) * I)‖ := by
  have he : 1 - (t : ℂ) * I = conj (1 + (t : ℂ) * I) := by simp [sub_eq_add_neg]
  rw [he, Complex.Gamma_conj, norm_conj]

private theorem norm_Gamma_one_add_mul_I_sq {t : ℝ} (ht : 0 < t) :
    ‖Complex.Gamma (1 + (t : ℂ) * I)‖ ^ 2 =
      Real.pi * t / Real.sinh (Real.pi * t) := by
  have htC : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I))‖ = Real.sinh (Real.pi * t) := by
    have he : (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he, Complex.sin_mul_I, ← Complex.ofReal_sinh (Real.pi * t), norm_mul,
      norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hr := congrArg norm (Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * I))
  rw [norm_mul, norm_div, norm_Gamma_one_sub_mul_I, hsin] at hr
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by simp
  rw [hpi] at hr
  have hc := congrArg norm (Complex.Gamma_add_one ((t : ℂ) * I) htC)
  rw [norm_mul, norm_mul] at hc
  have harg : (t : ℂ) * I + 1 = 1 + (t : ℂ) * I := add_comm _ _
  rw [harg] at hc
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_I, mul_one] at hc
  calc
    _ = t * (‖Complex.Gamma ((t : ℂ) * I)‖ * ‖Complex.Gamma (1 + (t : ℂ) * I)‖) := by
      rw [pow_two, hc]
      ring
    _ = t * (Real.pi / Real.sinh (Real.pi * t)) := by rw [hr]
    _ = _ := by ring

private theorem expSq (a : ℝ) :
    Real.exp (-a/2)^2 = Real.exp (-a) := by
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

private theorem x_div_sinh {x : ℝ} (hx : 0<x) :
    x / Real.sinh x ≤ (1+2*x)*Real.exp (-x) := by
  have hs : 0<Real.sinh x := Real.sinh_pos_iff.mpr hx
  have h1 : (1+2*x)*Real.exp (-2*x)≤1 := by
    calc
      _ ≤ Real.exp (2*x)*Real.exp (-2*x) :=
        mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (2*x))
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,show 2*x + -2*x=0 by ring,Real.exp_zero]
  have hc : Real.exp (-x)*Real.exp x=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hd : Real.exp (-x)*Real.exp (-x)=Real.exp (-2*x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ (1+2*x)*(1-Real.exp (-2*x))/2 := by nlinarith
    _ = _ := by
      rw [Real.sinh_eq]
      have he : Real.exp (-x)*((Real.exp x-Real.exp (-x))/2) =
          (1-Real.exp (-2*x))/2 := by rw [← mul_div_assoc,mul_sub,hc,hd]
      rw [mul_assoc,he]
      ring

theorem line_bound (t : ℝ) :
    ‖Complex.Gamma (1+(t:ℂ)*Complex.I)‖ ≤
      Real.sqrt (1+2*Real.pi*|t|)*Real.exp (-(Real.pi*|t|)/2) := by
  have hnorm : ‖Complex.Gamma (1+(t:ℂ)*Complex.I)‖ =
      ‖Complex.Gamma (1+((|t|:ℝ):ℂ)*Complex.I)‖ := by
    by_cases ht : 0≤t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht), Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]
      exact (norm_Gamma_one_sub_mul_I t).symm
  rw [hnorm]
  by_cases ht : |t|=0
  · simp [ht]
  have ht' : 0 < |t| := lt_of_le_of_ne (abs_nonneg _) (fun hz=>ht hz.symm)
  have hx : 0 < Real.pi*|t| := mul_pos Real.pi_pos ht'
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [norm_Gamma_one_add_mul_I_sq ht',mul_pow,
    Real.sq_sqrt (by positivity : 0≤1+2*Real.pi*|t|),expSq]
  have hh := x_div_sinh hx
  convert hh using 1; ring


end
end DoubleMellinBoundary


namespace DoubleMellinJoin

private theorem gamma_bound (s : ℂ) (hs : 1/2 ≤ s.re) (hs1 : s.re≤1) :
    ‖Complex.Gamma s‖ ≤ Real.sqrt Real.pi *
      (Real.sqrt (1+2*Real.pi*|s.im|) * Real.exp (-(Real.pi*|s.im|)/2)) := by
  have h := DoubleMellinGamma.ratio_bound s.re s.im hs hs1
  rw [Complex.re_add_im] at h
  exact h.trans (mul_le_mul_of_nonneg_left (DoubleMellinBoundary.line_bound s.im) (Real.sqrt_nonneg _))

theorem decay (s t : ℂ) (hs : 1/2 ≤ s.re) (hs1 : s.re≤1) (ht : 1/2≤t.re) :
    t.re≤1 →
      ‖Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) *
        mellin (fun x:ℝ => (GouExactSelector.select x:ℂ)) (s+t)‖ ≤
      Real.pi*Real.exp 20*(20:ℝ)^(-(s+t).re)*
        Real.sqrt (1+2*Real.pi*|s.im|)*Real.sqrt (1+2*Real.pi*|t.im|)*
        Real.exp (-(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/10)*|(s+t).im|) := by
  intro ht1
  have hh : 0<(s+t).re := by rw [Complex.add_re]; linarith
  have hn : Complex.Gamma (s+t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hh
  rw [DoubleMellinMix.selector_split (s+t) hh]
  have hcancel :
      Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) *
        (Complex.Gamma (s+t)*DoubleMellinMix.mixing (s+t)) =
        Complex.Gamma s*Complex.Gamma t*DoubleMellinMix.mixing (s+t) := by
    field_simp [hn]
  rw [hcancel,norm_mul,norm_mul]
  let G (z : ℂ) : ℝ := Real.sqrt Real.pi *
      (Real.sqrt (1+2*Real.pi*|z.im|) * Real.exp (-(Real.pi*|z.im|)/2))
  have hG (z : ℂ) : 0≤G z := by unfold G; positivity
  have hGs : ‖Complex.Gamma s‖ ≤ G s := gamma_bound s hs hs1
  have hGt : ‖Complex.Gamma t‖ ≤ G t := gamma_bound t ht ht1
  have hGst := mul_le_mul hGs hGt (norm_nonneg _) (hG s)
  refine (mul_le_mul hGst (DoubleMellinMix.mixing_bound (s+t) hh.le)
    (norm_nonneg _) (mul_nonneg (hG s) (hG t))).trans_eq ?_
  unfold G
  calc
    _ = (Real.sqrt Real.pi*Real.sqrt Real.pi)*Real.exp 20*(20:ℝ)^(-(s+t).re)*
        Real.sqrt (1+2*Real.pi*|s.im|)*Real.sqrt (1+2*Real.pi*|t.im|)*
          ((Real.exp (-(Real.pi*|s.im|)/2)*Real.exp (-(Real.pi*|t.im|)/2))*
            Real.exp (Real.arctan (Real.pi/10)*|(s+t).im|)) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt Real.pi_pos.le,← Real.exp_add,← Real.exp_add]
      congr 2
      ring

end DoubleMellinJoin
