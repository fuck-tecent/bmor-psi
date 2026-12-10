import Mathlib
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

theorem oscillatory_fubini_weighted {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {v:α→ℝ} (hv:Measurable v) {A:α→ℂ} (hA:Integrable A μ) {s:ℂ} (hs:0<s.re) :
    (∫ x:ℝ in Ioi 0, kernel s 20 x*(∫ y, A y*oscillation (v y) x ∂μ)) =
      ∫ y, A y*(Complex.exp (-(v y:ℂ)*Complex.I)*(20-(v y:ℂ)*Complex.I)^(-s)*Complex.Gamma s) ∂μ := by
  have hk : IntegrableOn (kernel s 20) (Ioi 0) := kernel_integrable hs (by norm_num)
  have hbase := hA.mul_prod hk
  have hm : Measurable (fun p:α×ℝ=>oscillation (v p.1) p.2) := by
    unfold oscillation
    fun_prop
  have hint : Integrable (fun p:α×ℝ=>A p.1*kernel s 20 p.2*oscillation (v p.1) p.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
    apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact Eventually.of_forall fun p=>by
      change ‖(A p.1*kernel s 20 p.2)*oscillation (v p.1) p.2‖ ≤ ‖A p.1*kernel s 20 p.2‖
      rw [norm_mul, oscillation_norm, mul_one]
  have he (x:ℝ) : kernel s 20 x*(∫ y, A y*oscillation (v y) x ∂μ) =
      ∫ y, A y*kernel s 20 x*oscillation (v y) x ∂μ := by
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

end
end GouLaplace
