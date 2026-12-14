import Mathlib

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

/-!
# Mellin transform of the concentrated triangular selector

We evaluate the triangle transform at arbitrary real frequencies, move the
degree into the Mellin parameter, and keep the resulting Gamma recurrence as
a finite product.  The triangle has mass one, so no factor of two is lost.

Adapted from the Goldbach project (Apache-2.0), with changes to the rate,
frequency range, weight and Mellin parameter:
* galanodelz, RedBGouRatiosTruePrimePairFloor/ArithmeticAux1 (b073bab28),
  triangle_integral and the interval calculation in fejer_integral.
* kronos-00, GouRatiosPointwiseContinuation/Laplace (a606aaa77), transform_eq and
  oscillatory_fubini_weighted.
* dts0, AlpogeRouteRatiosExplicitDoubleMellinDecay (d980e3cc5), rate_pow and
  DoubleMellinBoundary.line_bound.
* seancorliss39-maker, AlpogeRouteRatiosSqrtMellinEnvelope (7a31a2ea0),
  the Gamma comparison on the strip [1,2].
-/

open scoped Topology ComplexConjugate
open Set Filter MeasureTheory Complex
namespace ConcentratedKernel84
noncomputable section

theorem triangle_integral : ∫ ξ in (-1 : ℝ)..1, (1 - |ξ|) = 1 := by
  have hc : Continuous fun ξ : ℝ => 1 - |ξ| := continuous_const.sub continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have h1 : ∫ ξ in (-1 : ℝ)..0, (1 - |ξ|) = ∫ ξ in (-1 : ℝ)..0, (1 + ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonpos hξ.2]
    ring
  have h2 : ∫ ξ in (0 : ℝ)..1, (1 - |ξ|) = ∫ ξ in (0 : ℝ)..1, (1 - ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonneg hξ.1]
  have h3 : ∫ ξ in (-1 : ℝ)..0, (1 + ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun y : ℝ => y + y * y / 2) (1 + x) x := by
      intro x _
      have h := (hasDerivAt_id' x).add (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  have h4 : ∫ ξ in (0 : ℝ)..1, (1 - ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y - y * y / 2) (1 - x) x := by
      intro x _
      have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h3, h4]
  norm_num

theorem continuous_fejer_integrand (a : ℂ) :
    Continuous fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Fourier–Laplace transform of the triangle away from zero. -/
theorem fejer_integral (a : ℂ) (ha : a ≠ 0) :
    ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      (Complex.exp a + Complex.exp (-a) - 2) / a ^ 2 := by
  have hc := continuous_fejer_integrand a
  have hE : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)))
      (a * Complex.exp (a * (ξ : ℂ))) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a ξ := by
      simpa using ((hasDerivAt_id' ξ).ofReal_comp).const_mul a
    simpa [mul_comm] using h1.cexp
  have hLp : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => ((1 + y : ℝ) : ℂ)) 1 ξ := by
    intro ξ
    simpa using ((hasDerivAt_id' ξ).const_add 1).ofReal_comp
  have hLm : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => ((1 - y : ℝ) : ℂ)) (-1) ξ := by
    intro ξ
    simpa using ((hasDerivAt_id' ξ).const_sub 1).ofReal_comp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have hI1 : ∫ ξ in (-1 : ℝ)..0, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      ∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonpos hξ.2, sub_neg_eq_add]
  have hI2 : ∫ ξ in (0 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonneg hξ.1]
  have hcp : Continuous fun ξ : ℝ => ((1 + ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcm : Continuous fun ξ : ℝ => ((1 - ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hd1 : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt
      (fun y : ℝ => ((1 + y : ℝ) : ℂ) * Complex.exp (a * (y : ℂ)) / a -
        Complex.exp (a * (y : ℂ)) / a ^ 2)
      (((1 + x : ℝ) : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h := (((hLp x).mul (hE x)).div_const a).sub ((hE x).div_const (a ^ 2))
    convert h using 1
    field_simp
    ring
  have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun y : ℝ => ((1 - y : ℝ) : ℂ) * Complex.exp (a * (y : ℂ)) / a +
        Complex.exp (a * (y : ℂ)) / a ^ 2)
      (((1 - x : ℝ) : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h := (((hLm x).mul (hE x)).div_const a).add ((hE x).div_const (a ^ 2))
    convert h using 1
    field_simp
    ring
  rw [hI1, hI2, intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcp.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hcm.intervalIntegrable _ _)]
  have e1 : a * ((-1 : ℝ) : ℂ) = -a := by push_cast; ring
  have e2 : a * ((1 : ℝ) : ℂ) = a := by push_cast; ring
  have e3 : a * ((0 : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [e1, e2, e3, Complex.exp_zero]
  push_cast
  field_simp
  ring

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
  convert hd using 1 <;> dsimp [kernel]; ring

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
    kernel s 84 x * oscillation v x =
      Complex.exp (-(v:ℂ)*Complex.I)*kernel s (84-(v:ℂ)*Complex.I) x := by
  unfold kernel oscillation
  simp only [mul_assoc]
  rw [← Complex.exp_add]
  calc
    _ = (x:ℂ)^(s-1)*(Complex.exp (-(v:ℂ)*Complex.I)*
        Complex.exp (-(84-(v:ℂ)*Complex.I)*(x:ℂ))) := by
      rw [← Complex.exp_add]
      congr 2
      ring
    _ = _ := by ring

theorem oscillatory_transform {s:ℂ} (hs:0<s.re) (v:ℝ) :
    (∫ x:ℝ in Ioi 0, kernel s 84 x*oscillation v x) =
      Complex.exp (-(v:ℂ)*Complex.I)*(84-(v:ℂ)*Complex.I)^(-s)*Complex.Gamma s := by
  simp_rw [oscillatory_kernel_eq]
  rw [MeasureTheory.integral_const_mul]
  change Complex.exp (-(v:ℂ)*Complex.I)*transform s (84-(v:ℂ)*Complex.I)=_
  rw [transform_eq hs (by norm_num)]
  ring

theorem oscillatory_fubini_weighted {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {v:α→ℝ} (hv:Measurable v) {A:α→ℂ} (hA:Integrable A μ) {s:ℂ} (hs:0<s.re) :
    (∫ x:ℝ in Ioi 0, kernel s 84 x*(∫ y, A y*oscillation (v y) x ∂μ)) =
      ∫ y, A y*(Complex.exp (-(v y:ℂ)*Complex.I)*(84-(v y:ℂ)*Complex.I)^(-s)*Complex.Gamma s) ∂μ := by
  have hk : IntegrableOn (kernel s 84) (Ioi 0) := kernel_integrable hs (by norm_num)
  have hbase := hA.mul_prod hk
  have hm : Measurable (fun p:α×ℝ=>oscillation (v p.1) p.2) := by
    unfold oscillation
    fun_prop
  have hint : Integrable (fun p:α×ℝ=>A p.1*kernel s 84 p.2*oscillation (v p.1) p.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
    apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact Eventually.of_forall fun p=>by
      change ‖(A p.1*kernel s 84 p.2)*oscillation (v p.1) p.2‖ ≤ ‖A p.1*kernel s 84 p.2‖
      rw [norm_mul, oscillation_norm, mul_one]
  have he (x:ℝ) : kernel s 84 x*(∫ y, A y*oscillation (v y) x ∂μ) =
      ∫ y, A y*kernel s 84 x*oscillation (v y) x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by ring
  simp_rw [he]
  rw [← integral_integral_swap hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    simp_rw [mul_assoc]
    rw [integral_const_mul, oscillatory_transform hs]
    ring

private theorem triangle_set :
    (∫ ξ : ℝ in Icc (-1 : ℝ) 1, 1 - |ξ|) = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  exact triangle_integral

private theorem triangle_sinc (r : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1,
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (2 * (r : ℂ) * I * (θ : ℂ))) =
      (Real.sinc r : ℂ) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hr : r = 0
  · subst r
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.sinc_zero, Complex.ofReal_one, one_pow]
    rw [intervalIntegral.integral_ofReal, triangle_integral, Complex.ofReal_one]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [fejer_integral _ (by exact mul_ne_zero (mul_ne_zero two_ne_zero hr') I_ne_zero)]
  rw [← neg_mul, ← Complex.two_cos, Complex.cos_two_mul_eq_one_sub,
      Real.sinc_of_ne_zero hr, Complex.ofReal_div, Complex.ofReal_sin]
  rw [mul_pow (2 * (r : ℂ)) I, Complex.I_sq]
  field_simp
  ring

private def freq (θ : ℝ) : ℝ := 2 * Real.pi * θ
private def tri (θ : ℝ) : ℂ := ((1 - |θ| : ℝ) : ℂ)

private theorem tri_integrable :
    IntegrableOn tri (Icc (-1 : ℝ) 1) :=
  (show Continuous tri by unfold tri; fun_prop).integrableOn_Icc

private theorem tri_transform (x : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1, tri θ * oscillation (freq θ) x) =
      (Real.sinc (Real.pi * (x - 1)) : ℂ) ^ 2 := by
  rw [← triangle_sinc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  unfold tri oscillation freq
  push_cast
  ring_nf

private def rate (v : ℝ) : ℂ := 84-(v:ℂ)*Complex.I

private theorem rate_re (v : ℝ) : (rate v).re=84 := by simp [rate]
private theorem rate_im (v : ℝ) : (rate v).im = -v := by simp [rate]

private theorem abs_arctan (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx,abs_of_nonneg (Real.arctan_nonneg.mpr hx)]
  · have hx' : x≤0 := le_of_lt (lt_of_not_ge hx)
    have hg : Real.arctan x≤0 := by simpa using Real.arctan_mono hx'
    rw [abs_of_nonpos hx',Real.arctan_neg,abs_of_nonpos hg]

private theorem rate_arg {v : ℝ} (hv : |v|≤2*Real.pi) :
    |(rate v).arg| ≤ Real.arctan (Real.pi/42) := by
  have h : 0<(rate v).re := by rw [rate_re]; norm_num
  have h0 : |(rate v).arg| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  have h' := abs_lt.mp h0
  have he := Real.arctan_tan h'.1 h'.2
  rw [Complex.tan_arg,rate_re,rate_im] at he
  rw [← he,abs_arctan,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤84)]
  apply Real.arctan_mono
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<84)]
  linarith

private theorem rate_pow {v : ℝ} (hv : |v|≤2*Real.pi) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖(rate v)^(-s)‖ ≤ (84:ℝ)^(-s.re) * Real.exp (Real.arctan (Real.pi/42)*|s.im|) := by
  have hn : 84≤‖rate v‖ := (rate_re v).symm ▸ Complex.re_le_norm (rate v)
  have hn0 : 0<‖rate v‖ := (by norm_num : (0:ℝ)<84).trans_le hn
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


private def density (s : ℂ) (θ : ℝ) : ℂ :=
  tri θ * Complex.exp (-(freq θ : ℂ) * I) * (rate (freq θ)) ^ (-s)

private theorem density_bound (s : ℂ) (hs : 0 ≤ s.re) :
    ‖∫ θ : ℝ in Icc (-1 : ℝ) 1, density s θ‖ ≤
      (84 : ℝ)^(-s.re) * Real.exp (Real.arctan (Real.pi/42)*|s.im|) := by
  let C := (84 : ℝ)^(-s.re) * Real.exp (Real.arctan (Real.pi/42)*|s.im|)
  have hi : IntegrableOn (fun θ : ℝ => (1 - |θ|) * C) (Icc (-1 : ℝ) 1) :=
    (show Continuous (fun θ : ℝ => (1 - |θ|) * C) by fun_prop).integrableOn_Icc
  refine (MeasureTheory.norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have ha : |θ| ≤ 1 := abs_le.mpr hθ
    have hv : |freq θ| ≤ 2 * Real.pi := by
      rw [freq, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
      exact mul_le_of_le_one_right (by positivity) ha
    have hphase : ‖Complex.exp (-(freq θ : ℂ) * I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    rw [density, norm_mul, norm_mul, hphase, mul_one, tri, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ha)]
    exact mul_le_mul_of_nonneg_left (rate_pow hv s hs) (sub_nonneg.mpr ha)
  · rw [MeasureTheory.integral_mul_const, triangle_set, one_mul]

private theorem gamma_rise (z : ℂ) (hz : 0 < z.re) (n : ℕ) :
    Complex.Gamma (z + (n : ℂ)) = Complex.Gamma z *
      ∏ j ∈ Finset.range n, (z + (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z + (n : ℂ) ≠ 0 := by
      intro hzero
      have hh := congrArg Complex.re hzero
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h, ih, Finset.prod_range_succ]
    ring

private theorem product_estimate (z : ℂ) (hz : 0 < z.re) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (z + (j : ℂ))‖ ≤
      ∏ j ∈ Finset.range n, (z.re + (j : ℝ) + |z.im|) := by
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  have h := Complex.norm_le_abs_re_add_abs_im (z + (j : ℂ))
  simpa only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, add_zero,
    abs_of_pos (show 0 < z.re + (j : ℝ) by positivity)] using h


private def select (x : ℝ) : ℝ :=
  x^64 * Real.exp (84 * (1 - x)) * Real.sinc (Real.pi * (x - 1)) ^ 2

/-- The degree of the polynomial shifts the Mellin variable, not the frequency. -/
private theorem integrand (z : ℂ) (x : ℝ) (hx : 0 < x) :
    (x : ℂ)^(z - 1) * (select x : ℂ) =
      (Real.exp 84 : ℂ) * (kernel (z + 64) 84 x *
        (∫ θ : ℝ in Icc (-1 : ℝ) 1, tri θ * oscillation (freq θ) x)) := by
  rw [tri_transform, select, kernel]
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : Real.exp (84 * (1 - x)) = Real.exp 84 * Real.exp (-84 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : (x : ℂ) ^ (z + 64 - 1) = (x : ℂ) ^ (z - 1) * (x : ℂ) ^ (64 : ℕ) := by
    rw [show z + 64 - 1 = z - 1 + ((64 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hx', Complex.cpow_natCast]
  rw [he, hpow]
  push_cast
  ring

private theorem mellin_select (z : ℂ) (hz : 0 < z.re) :
    mellin (fun x : ℝ => (select x : ℂ)) z =
      (Real.exp 84 : ℂ) * Complex.Gamma (z + 64) *
        ∫ θ : ℝ in Icc (-1 : ℝ) 1, density (z + 64) θ := by
  have hz64 : 0 < (z + 64).re := by simp; linarith
  have hf := oscillatory_fubini_weighted (volume.restrict (Icc (-1 : ℝ) 1))
    (show Measurable freq by unfold freq; fun_prop) tri_integrable hz64
  unfold mellin
  simp only [smul_eq_mul]
  calc
    _ = ∫ x : ℝ in Ioi 0, (Real.exp 84 : ℂ) * (kernel (z + 64) 84 x *
          (∫ θ : ℝ in Icc (-1 : ℝ) 1, tri θ * oscillation (freq θ) x)) := by
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => integrand z x hx
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, hf, mul_assoc,
        ← MeasureTheory.integral_const_mul (Complex.Gamma (z + 64))]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ _
      unfold density rate
      ring

private theorem selector_kernel (s t z : ℂ) (hz : 0 < z.re) :
    Complex.Gamma (s + 1/2) * Complex.Gamma (t + 1/2) / Complex.Gamma z *
        mellin (fun x : ℝ => (select x : ℂ)) z =
      (Real.exp 84 : ℂ) * Complex.Gamma (s + 1/2) * Complex.Gamma (t + 1/2) *
      (∏ j ∈ Finset.range 64, (z + (j : ℂ))) *
      ∫ θ : ℝ in Icc (-1 : ℝ) 1, density (z + 64) θ := by
  have hr := gamma_rise z hz 64
  push_cast at hr
  rw [mellin_select z hz, hr]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hz]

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

namespace SqrtKernelEstimate
noncomputable section
/- The finite Gamma-product comparison is adapted from the project's ExplicitDoubleMellinDecay (Apache-2.0), with upper endpoint two. -/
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

private theorem limit_ratio (x y : ℝ) (hx : 0<x) (hx1 : x≤2) :
    ‖Complex.Gamma ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      Real.Gamma x * ‖Complex.Gamma (2+(y:ℂ)*Complex.I)‖ := by
  have ht (s : ℂ) := (Complex.GammaSeq_tendsto_Gamma s).norm
  have h := le_of_tendsto_of_tendsto
    ((ht ((x:ℂ)+(y:ℂ)*Complex.I)).mul (ht 2))
    ((ht (2+(y:ℂ)*Complex.I)).mul (ht (x:ℂ)))
    (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq 2 n‖ ≤
        ‖Complex.GammaSeq (2+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq (x:ℂ) n‖
      rw [norm_gammaSeq x y hx n hn,
        show ‖Complex.GammaSeq (2+(y:ℂ)*Complex.I) n‖ =
          ‖Complex.GammaSeq 2 n‖ * ∏ j ∈ Finset.range (n+1), factor (2+j) y from
            by simpa using norm_gammaSeq 2 y (by norm_num) n hn]
      have hp :
          (∏ j ∈ Finset.range (n+1), factor (x+j) y) ≤
            ∏ j ∈ Finset.range (n+1), factor (2+j) y := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact factor_nonneg (by positivity) _
        · intro j _
          exact factor_mono (by positivity) (by linarith) _
      have hm := mul_le_mul_of_nonneg_left hp
        (mul_nonneg (norm_nonneg (Complex.GammaSeq (x:ℂ) n))
          (norm_nonneg (Complex.GammaSeq 2 n)))
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hm)
  have htwo : Complex.Gamma 2 = 1 := by simp
  rw [htwo,norm_one,mul_one,Complex.Gamma_ofReal,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos hx)] at h
  exact h.trans_eq (mul_comm _ _)


theorem gamma_strip (z : ℂ) (hz : 1 ≤ z.re) (hz' : z.re ≤ 2) :
    ‖Complex.Gamma z‖ ≤ (Real.sqrt (1+|z.im|^2) * Real.sqrt (1+2*Real.pi*|z.im|)) *
      Real.exp (-(Real.pi*|z.im|)/2) := by
  have hb := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hz') (sub_nonneg.mpr hz)
    (show (2-z.re)+(z.re-1)=1 by ring)
  simp only [smul_eq_mul,Real.Gamma_one,Real.Gamma_two] at hb
  rw [show (2-z.re)*1+(z.re-1)*2=z.re by ring] at hb
  have hg : Real.Gamma z.re ≤ 1 := by linarith
  have hr := limit_ratio z.re z.im (by linarith) hz'
  rw [Complex.re_add_im] at hr
  let b : ℂ := 1+(z.im:ℂ)*Complex.I
  have hb0 : b ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [b] at this
  have hshift : 2+(z.im:ℂ)*Complex.I = b+1 := by dsimp [b]; ring
  have hnb : ‖b‖ = Real.sqrt (1+|z.im|^2) := by
    simp [b,Complex.norm_eq_sqrt_sq_add_sq,sq_abs]
  rw [hshift,Complex.Gamma_add_one b hb0,norm_mul,hnb] at hr
  calc
    _ ≤ Real.Gamma z.re * (Real.sqrt (1+|z.im|^2)*‖Complex.Gamma b‖) := hr
    _ ≤ 1 * (Real.sqrt (1+|z.im|^2)*‖Complex.Gamma b‖) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ ≤ 1 * (Real.sqrt (1+|z.im|^2)*(Real.sqrt (1+2*Real.pi*|z.im|)*Real.exp (-(Real.pi*|z.im|)/2))) := by
      gcongr
      exact DoubleMellinBoundary.line_bound z.im
    _ = _ := by ring

end
end SqrtKernelEstimate


private theorem strip_bound (s : ℂ) (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 3/2) :
    ‖Complex.Gamma (s + 1/2)‖ ≤ (Real.sqrt (1+|s.im|^2) * Real.sqrt (1+2*Real.pi*|s.im|)) *
      Real.exp (-(Real.pi*|s.im|)/2) := by
  have h := SqrtKernelEstimate.gamma_strip (s+1/2) (by simp; linarith) (by simp; linarith)
  simpa only [Complex.add_im, show ((1/2:ℂ)).im = 0 by norm_num, add_zero] using h

private theorem envelope (s t z : ℂ) (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 3/2)
    (ht : 1/2 ≤ t.re) (ht' : t.re ≤ 3/2) (hz : 0 < z.re) :
    ‖(Real.exp 84 : ℂ) * Complex.Gamma (s + 1/2) * Complex.Gamma (t + 1/2) *
      (∏ j ∈ Finset.range 64, (z + (j : ℂ))) *
      ∫ θ : ℝ in Icc (-1 : ℝ) 1, density (z + 64) θ‖ ≤
    Real.exp 84*(84 : ℝ)^(-z.re-64)*
      (Real.sqrt (1+|s.im|^2)*Real.sqrt (1+2*Real.pi*|s.im|))*
      (Real.sqrt (1+|t.im|^2)*Real.sqrt (1+2*Real.pi*|t.im|))*
      (∏ j ∈ Finset.range 64, (z.re+(j : ℝ)+|z.im|))*
      Real.exp (-(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/42)*|z.im|) := by
  have hd := density_bound (z + 64) (by simp; linarith)
  rw [Complex.add_re, Complex.add_im, show (64 : ℂ).re = 64 by norm_num,
      show (64 : ℂ).im = 0 by norm_num, add_zero, neg_add, ← sub_eq_add_neg] at hd
  have h1 := strip_bound s hs hs'
  have h2 := strip_bound t ht ht'
  have h3 := product_estimate z hz 64
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have ha := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 84).le
  have hb := mul_le_mul ha h2 (norm_nonneg _) ((by positivity : 0 ≤ Real.exp 84 * ‖Complex.Gamma (s+1/2)‖).trans ha)
  have hc := mul_le_mul hb h3 (norm_nonneg _) ((by positivity : 0 ≤ Real.exp 84 * ‖Complex.Gamma (s+1/2)‖ * ‖Complex.Gamma (t+1/2)‖).trans hb)
  refine (mul_le_mul hc hd (norm_nonneg _) (by
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans hc)).trans_eq ?_
  rw [show -(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/42)*|z.im| =
    (-(Real.pi*|s.im|)/2 + -(Real.pi*|t.im|)/2) + Real.arctan (Real.pi/42)*|z.im| by ring,
    Real.exp_add, Real.exp_add]
  ring

private theorem density_formula (z : ℂ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1, density (z + 64) θ) =
      ∫ θ : ℝ in Icc (-1 : ℝ) 1,
        ((1-|θ| : ℝ) : ℂ)*Complex.exp (-(2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)) *
          (84-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)^(-z-64) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  unfold density rate freq tri
  push_cast
  rw [show -(z+64) = -z-64 by ring, neg_mul ((2 : ℂ)*↑Real.pi*↑θ) I]

end
end ConcentratedKernel84

open ConcentratedKernel84

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*(sinc u)^2
    let W := fun s t : ℂ =>
      Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/Complex.Gamma (s+t+1) *
        mellin (fun u => (w u : ℂ)) (s+t+1)
    let g := fun y : ℝ => Real.sqrt (1+|y|^2)*Real.sqrt (1+2*Real.pi*|y|)
    ∀ s t : ℂ, 1/2 ≤ s.re → s.re ≤ 3/2 → 1/2 ≤ t.re → t.re ≤ 3/2 →
      let z := s+t+1
      let f := fun θ : ℝ =>
        ((1-|θ| : ℝ) : ℂ)*Complex.exp (-(2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)) *
          (84-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)^(-z-64)
      let scale := (Real.exp 84 : ℂ)*Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)*
        (∏ j ∈ Finset.range 64, (z+(j : ℂ)))
      W s t = scale*(∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, f θ) ∧
      ‖W s t‖ ≤ Real.exp 84*(84 : ℝ)^(-z.re-64)*g s.im*g t.im*
        (∏ j ∈ Finset.range 64, (z.re+(j : ℝ)+|z.im|))*
        Real.exp (-(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/42)*|z.im|)) := by
  dsimp only
  intro s t hs hs' ht ht'
  have hFun (x : ℝ) :
      (if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))) =
        Real.sinc (Real.pi*(x-1)) := by
    by_cases hx : x=1
    · simp [hx]
    · rw [ite_eq_right hx, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp_rw [hFun]
  let z := s+t+1
  have hz : 0 < z.re := by change 0 < (s.re+t.re)+1; linarith
  have h := selector_kernel s t z hz
  unfold select at h
  exact ⟨h.trans (congrArg (fun y : ℂ =>
    (Real.exp 84 : ℂ) * Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) *
      (∏ j ∈ Finset.range 64, (z + (j : ℂ))) * y) (density_formula z)),
    (congrArg (fun y : ℂ => ‖y‖) h).trans_le (envelope s t z hs hs' ht ht' hz)⟩

end LaplaceMajorModelPackage
