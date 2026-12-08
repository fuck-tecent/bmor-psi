import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisJensen
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisBorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
-- Ported from AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HorizontalLogKernel in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


open Complex Real Set Metric Finset MeromorphicOn
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem abs_log_norm_sub_le_of_ne_zero {g : ℂ → ℂ} {c z : ℂ} {r R M : ℝ} (hr : 0≤r)
    (hrR : r<R) (hg : DifferentiableOn ℂ g (ball c R))
    (hn : ∀ w∈ball c R, g w≠0) (hb : ∀ w∈ball c R, ‖g w/g c‖≤M)
    (hz : z∈closedBall c r) :
    |Real.log ‖g z‖-Real.log ‖g c‖| ≤ 2*r/(R-r)*Real.log M := by
  have hR := hr.trans_lt hrR
  have hc := hn c (mem_ball_self hR)
  have hz' := closedBall_subset_ball hrR hz
  obtain ⟨h,hd,hc',he,_⟩ := exists_holomorphic_log_on_ball hR hg hn
  have hre (w : ℂ) (hw : w∈ball c R) : (h w).re=Real.log ‖g w/g c‖ := by
    rw [←he w hw,Complex.norm_exp,Real.log_exp]
  have H := borel_caratheodory_sub_on_closedBall hr hrR hd (fun w hw => (hre w hw).le.trans
    (Real.log_le_log (norm_pos_iff.mpr (div_ne_zero (hn w hw) hc)) (hb w hw))) hz
  rw [hc',sub_zero,Complex.zero_re,sub_zero] at H
  have h := (Complex.abs_re_le_norm (h z)).trans H
  rwa [hre z hz',norm_div,Real.log_div (norm_ne_zero_iff.mpr (hn z hz')) (norm_ne_zero_iff.mpr hc)] at h

theorem disk_log_norm_factorization {f : ℂ→ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0<r) (hrR : r<R) (hM : 0<M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c≠0)
    (hb : ∀ z∈sphere c R, ‖f z/f c‖≤M) :
    ∃ (Z : Finset ℂ) (g : ℂ→ℂ), (Z:Set ℂ)=zeroSet f c r ∧
      (∑ u∈Z,(analyticOrderNatAt f u:ℝ))≤Real.log M/Real.log (R/r) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ w∈closedBall c r,g w≠0) ∧
      (∀ w∈closedBall c R, ‖g w/g c‖≤M*(r/(R-r))^(∑ u∈Z,analyticOrderNatAt f u)) ∧
      ∀ z∈closedBall c r, z∉Z → Real.log ‖f z‖ =
        (∑ u∈Z,(analyticOrderNatAt f u:ℝ)*Real.log ‖z-u‖)+Real.log ‖g z‖ := by
  classical
  let D := MeromorphicOn.divisor f (closedBall c r)
  let Z := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  have hf' := hf.mono (closedBall_subset_closedBall hrR.le)
  have hZ : (Z:Set ℂ)=zeroSet f c r := by
    simpa only [Z,Set.Finite.coe_toFinset,D] using divisor_support_eq_zeroSet hr.le hf' hc
  have hmem {u : ℂ} (hu : u∈Z) : u∈closedBall c r ∧ f u=0 := by
    apply mem_zeroSet.mp; rw [←hZ]; exact hu
  have hD (u : ℂ) (hu : u∈Z) : D u=(analyticOrderNatAt f u:ℤ) := by
    dsimp only [D]
    rw [AnalyticOnNhd.divisor_apply hf' (hmem hu).1,←Nat.cast_analyticOrderNatAt
      (analyticOrderAt_ne_top_of_closedBall hr.le hf' hc (hmem hu).1)]
    simp
  obtain ⟨g,hg,hn,hgb,hfac,_⟩ := extract_ball_zero_factors hr hrR hf hc hb
  have hcnt : (∑ u∈Z,(D u).toNat)=∑ u∈Z,analyticOrderNatAt f u := by
    apply sum_congr rfl
    intro u hu
    simp [hD u hu]
  refine ⟨Z,g,hZ,?_,hg,hn,?_,?_⟩
  · have H := zeroCount_le_log_div_log hr hrR (mul_pos hM (norm_pos_iff.mpr hc)) hf hc
      (fun z hz => by have H := hb z hz; rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr hc)] at H)
    rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc),zeroCount_eq_sum_analyticOrderNatAt hr.le hf' hc hZ] at H
    exact_mod_cast H
  · intro w hw
    exact (hgb w hw).trans_eq (by rw [←hcnt])
  · intro z hz hnot
    have hne {u : ℂ} (hu : u∈Z) : z-u≠0 := sub_ne_zero.mpr (fun he => hnot (he ▸ hu))
    have hprod : ∏ u∈Z,(z-u)^D u=∏ u∈Z,(z-u)^analyticOrderNatAt f u := by
      apply prod_congr rfl
      intro u hu
      simp [hD u hu]
    have H := hfac z (closedBall_subset_closedBall hrR.le hz)
      (fun h => hnot ((D.finiteSupport (isCompact_closedBall _ _)).mem_toFinset.mpr h))
    rw [show (∏ u∈Z,(z-u)^D u)=_ from hprod] at H
    rw [H,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr
      (fun u hu => pow_ne_zero _ (hne hu)))) (norm_ne_zero_iff.mpr (hn z hz)),Complex.norm_prod]
    rw [Real.log_prod (fun u hu => norm_ne_zero_iff.mpr (pow_ne_zero _ (hne hu)))]
    simp [norm_pow,Real.log_pow]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end

section


open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable def horizontalLogKernel (u : ℂ) (t x : ℝ) : ℝ :=
  Real.log ‖(x:ℂ)+(t:ℂ)*I-u‖

private theorem horizontal_norm_pos {u : ℂ} {x : ℝ} (hx : x≠u.re) (t : ℝ) :
    0<‖(x:ℂ)+(t:ℂ)*I-u‖ := by
  apply (abs_pos.mpr (sub_ne_zero.mpr hx)).trans_le
  simpa using Complex.abs_re_le_norm ((x:ℂ)+(t:ℂ)*I-u)

private theorem abs_kernel_bound {u : ℂ} {x : ℝ} (hx : x≠u.re) (t : ℝ) :
    |horizontalLogKernel u t x| ≤ |x|+|t|+‖u‖+|Real.log (x-u.re)| := by
  let z := (x:ℂ)+(t:ℂ)*I-u
  have hr : |x-u.re|≤‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hh : ‖z‖≤|x|+|t|+‖u‖ := by
    calc ‖z‖ ≤ ‖(x:ℂ)+(t:ℂ)*I‖+‖u‖ := norm_sub_le ..
         _ ≤ (‖(x:ℂ)‖+‖(t:ℂ)*I‖)+‖u‖ := by gcongr; exact norm_add_le ..
         _ = _ := by simp [norm_mul,Real.norm_eq_abs]
  have hlow := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hx)) hr
  rw [Real.log_abs] at hlow
  change |Real.log ‖z‖|≤_
  exact abs_le.mpr ⟨by linarith only [hlow,neg_abs_le (Real.log (x-u.re)),norm_nonneg z,hh],
    by linarith only [Real.log_le_self (norm_nonneg z),hh,abs_nonneg (Real.log (x-u.re))]⟩

private theorem kernel_majorant (u : ℂ) (a b t₀ : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x|+(|t₀|+1)+‖u‖+|Real.log (x-u.re)|) volume a b := by
  have hi := (intervalIntegrable_log' (a:=a-u.re) (b:=b-u.re)).comp_sub_right u.re
  simp only [sub_add_cancel] at hi
  have hc : Continuous (fun x : ℝ => |x|+(|t₀|+1)+‖u‖) := by fun_prop
  exact (hc.intervalIntegrable a b).add hi.abs

private theorem measurable_kernel (u : ℂ) (t : ℝ) : Measurable (horizontalLogKernel u t) := by
  unfold horizontalLogKernel
  fun_prop

theorem intervalIntegrable_horizontalLogKernel (u : ℂ) (t a b : ℝ) :
    IntervalIntegrable (horizontalLogKernel u t) volume a b := by
  rw [intervalIntegrable_iff]
  apply (intervalIntegrable_iff.mp (kernel_majorant u a b t)).mono'
    (measurable_kernel u t).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae (volume.ae_ne u.re)] with x hx
  rw [Real.norm_eq_abs]
  linarith only [abs_kernel_bound hx t]

theorem continuous_integral_horizontalLogKernel (u : ℂ) (a b : ℝ) :
    Continuous (fun t => ∫ x in a..b, horizontalLogKernel u t x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  apply intervalIntegral.continuousAt_of_dominated_interval (bound:=fun x => |x|+(|t₀|+1)+‖u‖+|Real.log (x-u.re)|)
  · exact Eventually.of_forall fun t => (measurable_kernel u t).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ (by norm_num : (0:ℝ)<1)] with t ht
    filter_upwards [volume.ae_ne u.re] with x hx
    intro _
    rw [Real.norm_eq_abs]
    have hh : |t-t₀|<1 := by simpa [Real.dist_eq] using ht
    linarith only [abs_kernel_bound hx t,abs_sub_abs_le_abs_sub t t₀,hh]
  · exact kernel_majorant u a b t₀
  · filter_upwards [volume.ae_ne u.re] with x hx
    intro _
    unfold horizontalLogKernel
    have h : ContinuousAt (fun t : ℝ => ‖(x:ℂ)+(t:ℂ)*I-u‖) t₀ := by fun_prop
    exact h.log (horizontal_norm_pos hx t₀).ne'

theorem horizontalLogKernel_integral_abs_bound {a b K : ℝ} (hab : a≤b) (hK : 0≤K) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : ℂ) (t : ℝ), ‖u-(t:ℂ)*I‖≤K →
      (∫ x in a..b, |horizontalLogKernel u t x|)≤C := by
  let V := ∫ x in a..b, |x|+K
  let J := ∫ x in (a-K)..(b+K), |Real.log x|
  refine ⟨V+J,add_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => add_nonneg (abs_nonneg _) hK))
    (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => abs_nonneg _)),?_⟩
  intro u t hu
  let v := u-(t:ℂ)*I
  have hre := (Complex.abs_re_le_norm v).trans hu
  have hlog := (intervalIntegrable_log' (a:=a-v.re) (b:=b-v.re)).comp_sub_right v.re
  simp only [sub_add_cancel] at hlog
  have hc : Continuous (fun x : ℝ => |x|+K) := by fun_prop
  have hb : (∫ x in a..b, |horizontalLogKernel u t x|)≤
      ∫ x in a..b, (|x|+K)+|Real.log (x-v.re)| := by
    apply intervalIntegral.integral_mono_ae hab (intervalIntegrable_horizontalLogKernel u t a b).abs
      ((hc.intervalIntegrable ..).add hlog.abs)
    filter_upwards [volume.ae_ne v.re] with x hx
    have he : horizontalLogKernel u t x=horizontalLogKernel v 0 x := by
      unfold horizontalLogKernel v
      simp only [Complex.ofReal_zero,zero_mul,add_zero]
      congr 2
      ring
    rw [he]
    have hh := abs_kernel_bound hx 0
    rw [abs_zero,add_zero] at hh
    linarith only [hh,hu]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable ..) hlog.abs,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => |Real.log x|)] at hb
  apply hb.trans
  apply add_le_add le_rfl
  exact intervalIntegral.integral_mono_interval (by linarith [(abs_le.mp hre).2]) (by linarith)
    (by linarith [(abs_le.mp hre).1]) (Eventually.of_forall (fun x => abs_nonneg _)) intervalIntegrable_log'.abs

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end
