import Mathlib

/- Adapted from the accepted GouRatiosPointwiseContinuation proof by kronos-00
in a606aaa77. Relevant parts of Selector, Laplace, LaplaceDecay, MellinSelector,
MellinUniform, Parity, and CosineBounds, under the repository Apache-2.0 license. -/

open scoped BigOperators Topology Classical
open Filter MeasureTheory Complex Set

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

open scoped Topology
open Complex
namespace GouLaplaceDecay
noncomputable section

def rate (v:ℝ) : ℂ := 20-(v:ℂ)*Complex.I

theorem rate_re (v:ℝ) : (rate v).re=20 := by simp [rate]
theorem rate_im (v:ℝ) : (rate v).im= -v := by simp [rate]
theorem rate_norm (v:ℝ) : 20≤‖rate v‖ := by
  have hh := Complex.re_le_norm (rate v)
  rwa [rate_re] at hh

theorem rate_arg {v:ℝ} (hv:|v|≤2*Real.pi) : |(rate v).arg|≤Real.pi/6 := by
  have hn := rate_norm v
  have hn0 : 0<‖rate v‖ := by linarith
  have he : Real.arcsin (1/2)=Real.pi/6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hratio : |(rate v).im/‖rate v‖|≤1/2 := by
    rw [abs_div, rate_im, abs_neg, abs_of_pos hn0]
    apply (div_le_iff₀ hn0).mpr
    nlinarith [Real.pi_lt_four]
  rw [Complex.arg_of_re_nonneg (by rw [rate_re]; norm_num), abs_le]
  constructor
  · have hh := Real.arcsin_le_arcsin (abs_le.mp hratio).1
    simpa only [Real.arcsin_neg, he] using hh
  · exact (Real.arcsin_le_arcsin (abs_le.mp hratio).2).trans_eq he

theorem rate_power_bound {v:ℝ} (hv:|v|≤2*Real.pi) (s:ℂ) (hs:0 ≤ s.re) :
    ‖(rate v)^(-s)‖ ≤ Real.exp (Real.pi/6*|s.im|) := by
  have hn := rate_norm v
  have hn0 : 0<‖rate v‖ := by linarith
  have hnz : rate v≠0 := norm_pos_iff.mp hn0
  rw [Complex.norm_cpow_of_ne_zero hnz, Complex.neg_re, Complex.neg_im,
    mul_neg, Real.exp_neg, div_inv_eq_mul]
  have hp : ‖rate v‖^(-s.re)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hs)
  calc
    _ ≤ 1*Real.exp (Real.pi/6*|s.im|) := by
      apply mul_le_mul hp ?_ (Real.exp_pos _).le (by norm_num)
      apply Real.exp_le_exp.mpr
      calc
        (rate v).arg*s.im ≤ |(rate v).arg*s.im| := le_abs_self _
        _ = |(rate v).arg| * |s.im| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (rate_arg hv) (abs_nonneg _)
    _ = _ := one_mul _


end
end GouLaplaceDecay

open scoped Topology
open MeasureTheory Set Filter Complex
namespace GouMellinSelector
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
      ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*(GouLaplaceDecay.rate (freq p))^(-s)*Complex.Gamma s ∂box := by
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
  rfl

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


end
end GouMellinSelector

namespace GouParityRecovery
noncomputable section

def gamma (e : ℕ) (s : ℂ) := Complex.Gammaℝ (s + e)
def h (q e : ℕ) (a b : ℂ) :=
  (q : ℂ) ^ (a + b - 1) * gamma e a * gamma e b /
    (gamma e (1-a) * gamma e (1-b))

theorem gamma_ratio_even {a : ℂ} (ha : 0 < a.re) :
    gamma 0 a / gamma 0 (1-a) = Complex.Gammaℂ a * Complex.cos (Real.pi*a/2) := by
  simp only [gamma, Nat.cast_zero, add_zero]
  apply Complex.Gammaℝ_div_Gammaℝ_one_sub
  intro n hn
  have := congrArg Complex.re hn
  simp at this
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem gamma_ratio_odd {a : ℂ} (ha : 0 < a.re) :
    gamma 1 a / gamma 1 (1-a) = Complex.Gammaℂ a * Complex.sin (Real.pi*a/2) := by
  have hn : ∀ n : ℕ, a ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hg : Complex.Gammaℝ (a+1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  simp only [gamma, Nat.cast_one]
  rw [show 1-a+1 = 2-a by ring, div_eq_mul_inv, Complex.inv_Gammaℝ_two_sub hn]
  field_simp

theorem parity_denominator {q : ℕ} (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    h q 0 a b - h q 1 a b = (q : ℂ) ^ (a+b-1) *
      Complex.Gammaℂ a * Complex.Gammaℂ b * Complex.cos (Real.pi*(a+b)/2) := by
  have hr e : h q e a b = (q : ℂ) ^ (a+b-1) *
      (gamma e a / gamma e (1-a)) * (gamma e b / gamma e (1-b)) := by
    unfold h
    ring
  rw [hr 0, hr 1, gamma_ratio_even ha, gamma_ratio_even hb,
    gamma_ratio_odd ha, gamma_ratio_odd hb,
    show (Real.pi : ℂ)*(a+b)/2 = Real.pi*a/2 + Real.pi*b/2 by ring,
    Complex.cos_add]
  ring

theorem parity_denominator_ne {q : ℕ} [NeZero q] {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re)
    (hlo : 1 < a.re + b.re) (hhi : a.re + b.re < 2) :
    h q 0 a b - h q 1 a b ≠ 0 := by
  rw [parity_denominator a b ha hb]
  have hg (z : ℂ) (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne q)))
      (hg a ha)) (hg b hb)
  intro hc
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
  have hr := congrArg Complex.re hk
  simp at hr
  have heq : a.re + b.re = 2*(k:ℝ)+1 := by nlinarith [Real.pi_pos]
  have hkp : (0:ℝ) < k := by linarith
  have hkl : (k:ℝ) < 1 := by linarith
  have : (0:ℤ) < k := by exact_mod_cast hkp
  have : k < (1:ℤ) := by exact_mod_cast hkl
  omega


theorem parity_numerator {q : ℕ} (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    h q 0 a b + h q 1 a b = (q : ℂ) ^ (a+b-1) *
      Complex.Gammaℂ a * Complex.Gammaℂ b * Complex.cos (Real.pi*(a-b)/2) := by
  have hr e : h q e a b = (q : ℂ) ^ (a+b-1) *
      (gamma e a / gamma e (1-a)) * (gamma e b / gamma e (1-b)) := by
    unfold h
    ring
  rw [hr 0, hr 1, gamma_ratio_even ha, gamma_ratio_even hb,
    gamma_ratio_odd ha, gamma_ratio_odd hb,
    show (Real.pi : ℂ)*(a-b)/2 = Real.pi*a/2 - Real.pi*b/2 by ring,
    Complex.cos_sub]
  ring

theorem parity_quotient {q : ℕ} [NeZero q] {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) :
    (h q 0 a b + h q 1 a b) / (h q 0 a b - h q 1 a b) =
      Complex.cos (Real.pi*(a-b)/2) / Complex.cos (Real.pi*(a+b)/2) := by
  have hg (z : ℂ) (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  rw [parity_numerator a b ha hb, parity_denominator a b ha hb]
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne q))) (hg a ha)) (hg b hb))

end
end GouParityRecovery

open scoped Topology
open Complex Set
namespace GouCosineBounds
noncomputable section

theorem cos_real_part (z:ℂ) : (Complex.cos z).re=Real.cos z.re*Real.cosh z.im := by
  rw [Complex.cos,Complex.div_ofNat_re,Complex.add_re,Complex.exp_re,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,
    mul_zero,mul_one,zero_sub,sub_zero,add_zero,Real.cos_neg,neg_neg]
  rw [Real.cosh_eq]
  ring

theorem cos_norm_upper (z:ℂ) : ‖Complex.cos z‖≤Real.exp |z.im| := by
  rw [Complex.cos,norm_div]
  simp only [show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_im,mul_zero,mul_one,zero_sub,neg_neg]
  have h1:=Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2:=Real.exp_le_exp.mpr (le_abs_self z.im)
  linarith

theorem cos_norm_lower (z:ℂ) : |Real.cos z.re| *Real.exp |z.im|/2≤‖Complex.cos z‖ := by
  have hc : Real.exp |z.im|/2≤Real.cosh z.im := by
    rw [← Real.cosh_abs,Real.cosh_eq]
    have hh:=Real.exp_pos (-|z.im|)
    linarith
  calc
    _ = |Real.cos z.re| *(Real.exp |z.im|/2) := by ring
    _ ≤ |Real.cos z.re| *Real.cosh z.im := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = |(Complex.cos z).re| := by rw [cos_real_part,abs_mul,abs_of_pos (Real.cosh_pos _)]
    _ ≤ _ := Complex.abs_re_le_norm _


end
end GouCosineBounds

open GouLaplaceDecay GouMellinSelector
namespace GouMellinUniform
noncomputable section

def mixing (z:ℂ) : ℂ := Complex.exp 20/4*
  ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*(rate (freq p))^(-z) ∂box

theorem mixing_bound {z:ℂ} (hz:0 ≤ z.re) : ‖mixing z‖≤Real.exp 20*Real.exp (Real.pi/6*|z.im|) := by
  have hint := norm_integral_le_of_norm_le_const (μ:=box)
    (C:=Real.exp (Real.pi/6*|z.im|)) (f:=fun p=>Complex.exp (-(freq p:ℂ)*Complex.I)*(rate (freq p))^(-z)) ?_
  · rw [box_mass] at hint
    unfold mixing
    rw [norm_mul,norm_div,Complex.norm_exp]
    simp only [show (20:ℂ).re=20 by norm_num,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    have hh:=mul_le_mul_of_nonneg_left hint (show 0≤Real.exp 20/4 by positivity)
    nlinarith
  · filter_upwards [freq_bound_ae] with p hp
    rw [norm_mul,Complex.norm_exp]
    have he : (-(freq p:ℂ)*Complex.I).re=0 := by simp
    rw [he,Real.exp_zero,one_mul]
    exact rate_power_bound hp z hz

end
end GouMellinUniform
