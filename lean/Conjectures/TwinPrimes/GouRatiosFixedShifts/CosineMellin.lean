import Conjectures.TwinPrimes.GouRatiosFixedShifts.Model

/- The Laplace formula is adapted from GouRatiosPointwiseContinuation.Laplace at a072e191a. -/
open scoped Topology
open Set Filter MeasureTheory Complex
namespace GouFixed.CosineMellin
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
  convert hd using 1
  all_goals dsimp [kernel]
  ring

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

private def wave (c t v : ℝ) : ℂ := Complex.exp (-(c:ℂ)*I*t*v)

private lemma wave_norm (c t v : ℝ) : ‖wave c t v‖=1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private def side (c : ℝ) (g : ℝ → ℂ) (v : ℝ) := ∫ t in Ioi (0:ℝ), g t * wave c t v

private theorem damped_side {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0<a) (c : ℝ)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    (∫ v in Ioi (0:ℝ), kernel s a v * side c g v) =
      ∫ t in Ioi (0:ℝ), g t * (((a:ℂ)+(c:ℂ)*I*t)^(-s)*Gamma s) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hk := kernel_integrable hs (show 0<(a:ℂ).re from ha)
  have hbase := hg.mul_prod hk
  have hm : Measurable (fun p : ℝ×ℝ => wave c p.1 p.2) := by unfold wave; fun_prop
  have hint : Integrable (fun p : ℝ×ℝ => g p.1*kernel s a p.2*wave c p.1 p.2) (μ.prod μ) := by
    apply hbase.norm.mono' (hbase.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖(g p.1*kernel s a p.2)*wave c p.1 p.2‖ ≤ ‖g p.1*kernel s a p.2‖
      rw [norm_mul, wave_norm, mul_one]
  have eqi (v : ℝ) : kernel s a v * side c g v =
      ∫ t in Ioi (0:ℝ), g t*kernel s a v*wave c t v := by
    unfold side
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun t => by ring
  have eqk (t v : ℝ) : kernel s a v * wave c t v = kernel s ((a:ℂ)+(c:ℂ)*I*t) v := by
    unfold kernel wave
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [eqi]
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp_rw [mul_assoc, eqk]
  rw [integral_const_mul]
  change g t * transform s _ = _
  rw [transform_eq hs (by simp [Complex.mul_re, ha]), mul_assoc (c:ℂ)]

private lemma cpow_majorant {c t : ℝ} (hc : c ≠ 0) (ht : 0<t) (a : ℝ) {s : ℂ} (hs : 0<s.re) :
    ‖((a:ℂ)+(c:ℂ)*I*t)^(-s)‖ ≤
      |c|^(-s.re)*Real.exp (Real.pi * |s.im|)*t^(-s.re) := by
  let z : ℂ := (a:ℂ)+(c:ℂ)*I*t
  have him : z.im = c*t := by simp [z, Complex.mul_im]
  have hab : |c| * t ≤ ‖z‖ := by
    simpa only [him,abs_mul,abs_of_pos ht] using Complex.abs_im_le_norm z
  have hb : 0 < |c| * t := mul_pos (abs_pos.mpr hc) ht
  have hn : z≠0 := norm_pos_iff.mp (hb.trans_le hab)
  change ‖z ^(-s)‖ ≤ _
  rw [Complex.norm_cpow_of_ne_zero hn, Complex.neg_re, Complex.neg_im, div_eq_mul_inv,
    ← Real.exp_neg, mul_neg, neg_neg]
  have harg : z.arg*s.im ≤ Real.pi * |s.im| :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact Complex.abs_arg_le_pi _)
  have hx := Real.rpow_le_rpow_of_nonpos hb hab (neg_nonpos.mpr hs.le)
  rw [Real.mul_rpow (abs_nonneg _) ht.le] at hx
  calc _ ≤ (|c|^(-s.re)*t^(-s.re))*Real.exp (Real.pi * |s.im|) :=
            mul_le_mul hx (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)
       _ = _ := by ring

private lemma undamp {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : c ≠ 0)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) (hw : MellinConvergent g (1-s)) :
    Tendsto (fun a : ℝ => ∫ t in Ioi (0:ℝ), g t * (((a:ℂ)+(c:ℂ)*I*t)^(-s)*Gamma s))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0:ℝ), g t * (((c:ℂ)*I*t)^(-s)*Gamma s))) := by
  let K := |c|^(-s.re)*Real.exp (Real.pi * |s.im|)*‖Gamma s‖
  have hW : IntegrableOn (fun t : ℝ => t^(-s.re)*‖g t‖) (Ioi 0) := by
    refine hw.norm.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => K*(t^(-s.re)*‖g t‖)) ?_ ?_
    (hW.const_mul K) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hh : Continuous (fun t : ℝ => ((a:ℂ)+(c:ℂ)*I*t)^(-s)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hsl : (a:ℂ)+(c:ℂ)*I*t ∈ slitPlane := .inl (by simpa [Complex.mul_re] using (show 0<a from ha))
      exact (continuousAt_cpow_const (b:=-s) hsl).comp (f:=fun x : ℝ => (a:ℂ)+(c:ℂ)*I*x) (by fun_prop)
    exact hg.aestronglyMeasurable.mul ((hh.mul continuous_const).aestronglyMeasurable)
  · exact .of_forall fun a => by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      simp only [norm_mul]
      have h := cpow_majorant hc ht a hs
      calc _ ≤ ‖g t‖*((|c|^(-s.re)*Real.exp (Real.pi * |s.im|)*t^(-s.re))*‖Gamma s‖) := by gcongr
           _ = _ := by dsimp [K]; ring
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have hsl : (c:ℂ)*I*t ∈ slitPlane := Or.inr (by
      simp [Complex.mul_im, hc, (show t≠0 from ne_of_gt ht)])
    have hh : Tendsto (fun a:ℝ => (a:ℂ)+(c:ℂ)*I*t) (𝓝[>] 0) (𝓝 ((c:ℂ)*I*t)) := by
      simpa using ((Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.add_const ((c:ℂ)*I*t)).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (((continuousAt_cpow_const (b:=-s) hsl).tendsto.comp hh).mul_const _)

private lemma side_bound (c v : ℝ) (g : ℝ → ℂ) :
    ‖side c g v‖ ≤ ∫ t in Ioi (0:ℝ), ‖g t‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [wave_norm]

private lemma side_cont (c : ℝ) {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Continuous (side c g) := by
  unfold side
  apply continuous_of_dominated (bound:=fun t => ‖g t‖)
  · intro v
    exact hg.aestronglyMeasurable.mul (show Measurable (fun t => wave c t v) by unfold wave; fun_prop).aestronglyMeasurable
  · intro v
    exact .of_forall fun t => by simp [wave_norm]
  · exact hg.norm
  · exact .of_forall fun t => continuous_const.mul (by unfold wave; fun_prop)

private lemma side_int (c : ℝ) {s : ℂ} {a : ℝ} (hs : 0<s.re) (ha : 0<a)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun v => kernel s a v * side c g v) (Ioi 0) := by
  have hk := kernel_integrable hs (show 0<(a:ℂ).re from ha)
  refine (hk.norm.mul_const (∫ t in Ioi (0:ℝ), ‖g t‖)).mono' (hk.aestronglyMeasurable.mul
    (side_cont c hg).aestronglyMeasurable) ?_
  exact .of_forall fun v => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (side_bound c v g) (norm_nonneg _))

def spectrum (g : ℝ → ℂ) (v : ℝ) := side (2*Real.pi) g v + side (-(2*Real.pi)) g v

private lemma scale_power (s p : ℂ) {t : ℝ} (ht : 0<t) :
    (p*(t:ℂ))^s=p^s*(t:ℂ)^s := by
  apply Complex.mul_cpow _ s
  rw [Complex.arg_ofReal_of_nonneg ht.le, add_zero]
  exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

private lemma inverse_waves (s : ℂ) :
    (((2*Real.pi:ℝ):ℂ)*I)^(-s)+(((-(2*Real.pi):ℝ):ℂ)*I)^(-s) =
      2*(2*(Real.pi:ℂ))^(-s)*cos ((Real.pi:ℂ)*s/2) := by
  let p := (2*Real.pi : ℝ)
  have hp : 0<p := by dsimp [p]; positivity
  change ((p:ℂ)*I)^(-s)+(((-p:ℝ):ℂ)*I)^(-s)=_
  rw [show (p:ℂ)*I=I*p by ring, show (((-p:ℝ):ℂ)*I)=(-I)*(p:ℂ) by push_cast; ring,
    scale_power _ _ hp, scale_power _ _ hp, Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_I, Complex.log_neg_I,
    Complex.cos]
  dsimp [p]
  push_cast
  ring_nf

private lemma wave_limit (s : ℂ) (c : ℝ) {g : ℝ → ℂ} :
    (∫ t in Ioi (0:ℝ), g t * (((c:ℂ)*I*t)^(-s)*Gamma s)) =
      (((c:ℂ)*I)^(-s)*Gamma s)*mellin g (1-s) := by
  unfold mellin
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [scale_power _ _ ht,show (1:ℂ)-s-1= -s by ring, smul_eq_mul]
  ring

theorem spectrum_mellin {g : ℝ → ℂ} {s : ℂ} (hs : 0<s.re)
    (hg : IntegrableOn g (Ioi 0)) (hw : MellinConvergent g (1-s))
    (hφ : MellinConvergent (spectrum g) s) :
    mellin (spectrum g) s = GouFixed.Model.Xi s * mellin g (1-s) := by
  let c : ℝ := 2*Real.pi
  have hc : c≠0 := by dsimp [c]; positivity
  let F (a v : ℝ) := kernel s a v*spectrum g v
  have hlim : Tendsto (fun a => ∫ v in Ioi (0:ℝ), F a v) (𝓝[>] 0) (𝓝 (mellin (spectrum g) s)) := by
    let f (v : ℝ) := (v:ℂ)^(s-1)*spectrum g v
    have hf : IntegrableOn f (Ioi 0) := hφ
    have hEq (a v : ℝ) : F a v=f v * Complex.exp (-(a:ℂ)*v) := by
      unfold F kernel f
      ring
    unfold mellin
    apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖f v‖) ?_ ?_ hf.norm ?_
    · exact .of_forall fun a => by
        have hmeas : AEStronglyMeasurable (fun v : ℝ => f v*Complex.exp (-(a:ℂ)*v)) (volume.restrict (Ioi 0)) :=
          hf.aestronglyMeasurable.mul (by fun_prop)
        exact hmeas.congr (.of_forall fun v => (hEq a v).symm)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with v hv
      rw [hEq,norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [Complex.norm_exp,Real.exp_le_one_iff]
      simp [Complex.mul_re]
      exact mul_nonneg (le_of_lt ha) (le_of_lt hv)
    · exact .of_forall fun v => by
        simp_rw [hEq]
        have hzero : ContinuousAt (fun a:ℝ => f v*Complex.exp (-(a:ℂ)*v)) 0 := by fun_prop
        simpa [f] using (hzero.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have hl := (undamp hs hc hg hw).add (undamp hs (neg_ne_zero.mpr hc) hg hw)
  rw [wave_limit, wave_limit] at hl
  have heq : ∀ᶠ a in 𝓝[>] (0:ℝ), (∫ v in Ioi (0:ℝ), F a v) =
      (∫ t in Ioi (0:ℝ), g t*(((a:ℂ)+(c:ℂ)*I*t)^(-s)*Gamma s)) +
      (∫ t in Ioi (0:ℝ), g t*(((a:ℂ)+((-c:ℝ):ℂ)*I*t)^(-s)*Gamma s)) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [F,spectrum,mul_add]
    rw [integral_add (side_int c hs ha hg) (side_int (-c) hs ha hg),
      damped_side hs ha c hg,damped_side hs ha (-c) hg]
  have hab := tendsto_nhds_unique (hlim.congr' heq) hl
  rw [hab, ← add_mul, ← add_mul, inverse_waves]
  unfold GouFixed.Model.Xi
  ring

open scoped FourierTransform in
theorem spectrum_eq_fourier {g : ℝ → ℂ} (hg : Integrable g) (he : ∀ t, g (-t)=g t)
    (v : ℝ) : spectrum g v = 𝓕 g v := by
  let f (t:ℝ) := g t * wave (2*Real.pi) t v
  have hf : Integrable f := by
    apply hg.norm.mono' (hg.aestronglyMeasurable.mul
      (show Measurable (fun t => wave (2*Real.pi) t v) by unfold wave; fun_prop).aestronglyMeasurable)
    exact .of_forall fun t => by simp [wave_norm]
  have hneg (t:ℝ) : g t * wave (-(2*Real.pi)) t v = f (-t) := by
    simp only [f,he,wave,Complex.ofReal_neg, neg_neg]
    congr 2
    ring
  unfold spectrum side
  simp_rw [hneg]
  rw [integral_comp_neg_Ioi,neg_zero]
  change (∫ t in Ioi (0:ℝ), f t) + (∫ t in Iic (0:ℝ), f t) = _
  rw [← compl_Ioi, integral_add_compl measurableSet_Ioi hf, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp [f,wave]
  rw [mul_comm (g t)]
  congr 2
  push_cast
  ring

end
end GouFixed.CosineMellin
