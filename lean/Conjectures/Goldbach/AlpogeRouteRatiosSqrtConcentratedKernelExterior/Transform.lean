import Conjectures.Goldbach.AlpogeRouteRatiosExplicitDoubleMellinDecay
import Mathlib

/- 将 e5700ab6 版 GouRatiosPointwiseContinuation.Laplace 与
   AlpogeRouteRatiosExplicitDoubleMellinDecay 的频率积分用于衰减率 84。 -/
open Set Filter MeasureTheory Complex GouLaplace DoubleMellinMix
namespace ConcentratedTransform
noncomputable section
theorem oscillatory_kernel_eq (s:ℂ) (v x:ℝ) :
    kernel s 84 x * GouLaplace.oscillation v x =
      Complex.exp (-(v:ℂ)*Complex.I)*kernel s (84-(v:ℂ)*Complex.I) x := by
  unfold kernel GouLaplace.oscillation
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
    (∫ x:ℝ in Ioi 0, kernel s 84 x*GouLaplace.oscillation v x) =
      Complex.exp (-(v:ℂ)*Complex.I)*(84-(v:ℂ)*Complex.I)^(-s)*Complex.Gamma s := by
  simp_rw [ConcentratedTransform.oscillatory_kernel_eq]
  rw [MeasureTheory.integral_const_mul]
  change Complex.exp (-(v:ℂ)*Complex.I)*transform s (84-(v:ℂ)*Complex.I)=_
  rw [transform_eq hs (by norm_num)]
  ring

theorem oscillatory_fubini {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {v:α→ℝ} (hv:Measurable v) {s:ℂ} (hs:0<s.re) :
    (∫ x:ℝ in Ioi 0, kernel s 84 x*(∫ y, GouLaplace.oscillation (v y) x ∂μ)) =
      ∫ y, Complex.exp (-(v y:ℂ)*Complex.I)*(84-(v y:ℂ)*Complex.I)^(-s)*Complex.Gamma s ∂μ := by
  have hk : IntegrableOn (kernel s 84) (Ioi 0) := kernel_integrable hs (by norm_num)
  have hbase := hk.comp_snd μ
  have hm : Measurable (fun p:α×ℝ=>GouLaplace.oscillation (v p.1) p.2) := by
    unfold GouLaplace.oscillation
    fun_prop
  have hint : Integrable (fun p:α×ℝ=>kernel s 84 p.2*GouLaplace.oscillation (v p.1) p.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
    apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact Eventually.of_forall fun p=>by
      change ‖kernel s 84 p.2*GouLaplace.oscillation (v p.1) p.2‖ ≤ ‖kernel s 84 p.2‖
      rw [norm_mul, oscillation_norm, mul_one]
  rw [show (fun x:ℝ=>kernel s 84 x*(∫ y, GouLaplace.oscillation (v y) x ∂μ)) =
    (fun x:ℝ=>∫ y, kernel s 84 x*GouLaplace.oscillation (v y) x ∂μ) from by
      funext x; exact (integral_const_mul _ _).symm]
  rw [← integral_integral_swap hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>ConcentratedTransform.oscillatory_transform hs (v y)

def select (x : ℝ) := Real.exp (84*(1-x))*Real.sinc (Real.pi*(x-1))^2
theorem box84 (x : ℝ) : (select x:ℂ) = Complex.exp 84/4*Complex.exp (-84*(x:ℂ))*
      (∫ p, GouLaplace.oscillation (freq p) x ∂box) := by
  have h := DoubleMellinMix.selector_box x
  have he : (select x:ℂ) = Complex.exp (64*(1-(x:ℂ)))*(GouExactSelector.select x:ℂ) := by
    unfold select GouExactSelector.select
    push_cast
    rw [show (84:ℂ)*(1-(x:ℂ)) = 64*(1-x)+20*(1-x) by ring,Complex.exp_add]
    ring
  rw [he,h]
  have he' : Complex.exp (64*(1-(x:ℂ)))*Complex.exp 20*Complex.exp (-20*(x:ℂ)) =
    Complex.exp 84*Complex.exp (-84*(x:ℂ)) := by
    simp only [← Complex.exp_add];congr 1;ring
  linear_combination (∫ p, GouLaplace.oscillation (freq p) x ∂box)/4 * he'
theorem mellin_selector {s:ℂ} (hs:0<s.re) :
    mellin (fun x:ℝ=>(select x:ℂ)) s = Complex.exp 84/4 *
      ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*((84-(freq p:ℂ)*Complex.I))^(-s)*Complex.Gamma s ∂box := by
  have hf := ConcentratedTransform.oscillatory_fubini box freq_measurable hs
  unfold mellin
  simp only [smul_eq_mul]
  have he (x:ℝ) : (x:ℂ)^(s-1)*(select x:ℂ) =
      (Complex.exp 84/4)*(GouLaplace.kernel s 84 x *
        (∫ p, GouLaplace.oscillation (freq p) x ∂box)) := by
    rw [box84]
    unfold GouLaplace.kernel
    ring
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul, hf]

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

private def phase (p : ℝ×ℝ) : ℂ := Complex.exp (-(freq p:ℂ)*Complex.I)
def blend (s : ℂ) : ℂ := Complex.exp 84/4 * ∫ p, phase p*(rate (freq p))^(-s) ∂box

theorem selector_split (s : ℂ) (hs : 0<s.re) :
    mellin (fun x:ℝ => (select x:ℂ)) s =
      Complex.Gamma s * blend s := by
  rw [mellin_selector hs]
  change Complex.exp (84:ℂ)/4 *
    (∫ p, (phase p*(rate (freq p))^(-s))*Complex.Gamma s ∂box) = _
  rw [MeasureTheory.integral_mul_const]
  unfold blend
  ring

theorem mixing_bound (s : ℂ) (hs : 0 ≤ s.re) :
    ‖blend s‖ ≤ Real.exp 84*(84:ℝ)^(-s.re) *
      Real.exp (Real.arctan (Real.pi/42)*|s.im|) := by
  have hb := MeasureTheory.norm_integral_le_of_norm_le_const (μ:=box)
    (C:=(84:ℝ)^(-s.re)*Real.exp (Real.arctan (Real.pi/42)*|s.im|))
    (f:=fun p => phase p*(rate (freq p))^(-s)) (by
      filter_upwards [freq_bound_ae] with p hp
      have hp1 : ‖phase p‖=1 := by
        unfold phase
        simp [Complex.norm_exp,Complex.mul_re]
      rw [norm_mul,hp1,one_mul]
      exact rate_pow hp s hs)
  rw [box_mass] at hb
  unfold blend
  rw [norm_mul,norm_div,Complex.norm_exp,show (84:ℂ).re=84 by norm_num,show ‖(4:ℂ)‖=4 by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)


end
end ConcentratedTransform
