import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.IntegratedRatios
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SmoothedLine
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Averaging
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouIntegratedRatios GouSmoothedBounds GouLaplaceDecay GouMellinSelector GouAveraging
namespace GouMellinLaplace
noncomputable section

theorem scaled_power {N:ℝ} (hN:0<N) (v:ℝ) (s:ℂ) :
    (scaled N v)^(-s)=(N:ℂ)^s*(rate v)^(-s) := by
  have hr:rate v≠0:=by intro he; have hh:=rate_re v; rw [he] at hh; norm_num at hh
  have hnc:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have he:scaled N v=((N⁻¹:ℝ):ℂ)*rate v:=by simp [scaled,div_eq_mul_inv,mul_comm]
  rw [he,Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast (inv_ne_zero hN.ne')) hr),
    Complex.log_ofReal_mul (inv_pos.mpr hN) hr,Real.log_inv,
    Complex.cpow_def_of_ne_zero hnc,Complex.cpow_def_of_ne_zero hr,← Complex.exp_add,
    ← Complex.ofReal_log hN.le]
  push_cast
  congr 1
  ring

theorem logderiv_continuous (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    (χ:DirichletCharacter ℂ q) {η:ℝ} (hη:0<η) (hη1:η ≤ 1/16) :
    Continuous (fun y:ℝ=>logDeriv χ.LFunction (point η y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let s:=point η y
  have hsr:s.re=1/2+η:=point_re _ _
  have hne:s≠1:=by intro h; rw [h] at hsr; norm_num at hsr; linarith
  have hL:χ.LFunction s≠0:=by
    intro hz
    have hh:=hGRH q χ s (by linarith) (by linarith) hz
    linarith
  have han:AnalyticAt ℂ χ.LFunction s:=by
    have hh:AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ:Set ℂ):=
      (show DifferentiableOn ℂ χ.LFunction ({1}ᶜ:Set ℂ) from fun w hw=>
        (DirichletCharacter.differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt).analyticOnNhd isOpen_compl_singleton
    exact hh s hne
  exact (han.deriv.div han hL).continuousAt.comp (f:=point η) (by unfold point; fun_prop)

def T {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N η:ℝ) (p:ℝ×ℝ) (y:ℝ) : ℂ :=
  twistIntegrand χ (scaled N (freq p)) (point η y)

theorem T_continuous (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
    {N η:ℝ} (hN:0<N) (hη:0<η) (hη1:η ≤ 1/16) :
    Continuous (fun x:(ℝ×ℝ)×ℝ=>T χ N η x.1 x.2) := by
  unfold T twistIntegrand gammaKernel
  have hld:Continuous (fun x:(ℝ×ℝ)×ℝ=>logDeriv χ.LFunction (point η x.2)):=
    (logderiv_continuous hGRH q χ hη hη1).comp continuous_snd
  have hpoint:Continuous (fun x:(ℝ×ℝ)×ℝ=>point η x.2):=by unfold point; fun_prop
  have hG:Continuous (fun x:(ℝ×ℝ)×ℝ=>Complex.Gamma (point η x.2)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (GouGammaUniform.gamma_continuousAt (by rw [point_re]; linarith)).comp hpoint.continuousAt
  have hz:Continuous (fun x:(ℝ×ℝ)×ℝ=>scaled N (freq x.1)):=by unfold scaled rate freq; fun_prop
  exact hld.neg.mul (hG.mul (hz.cpow hpoint.neg (fun x=>by
    apply Or.inl
    rw [scaled_re hN]
    positivity)))

theorem T_bound (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) (hη1:η ≤ 1/16) :
    ∃K:ℝ,0<K ∧ ∀(q:ℕ) [NeZero q],∀χ:DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀N:ℝ,0<N → ∀p:ℝ×ℝ,|freq p| ≤ 2*Real.pi → ∀y:ℝ,
      ‖T χ N η p y‖ ≤ K*(q:ℝ)*N^(1/2+η)*Real.exp (-|y|) := by
  obtain ⟨A,hA,hG⟩:=GouGammaUniform.gamma_norm_bound
  obtain ⟨B,hB,hP⟩:=GouExpEnvelope.polynomial_decay 2 (c:=Real.pi/3) (b:=1) (by linarith [Real.pi_gt_three])
  let C:=GouLogDerivBound.ldC η
  have hC:0<C:=GouLogDerivBound.ldC_pos hη
  refine ⟨2*C*A*B,by positivity,?_⟩
  intro q _ χ hp N hN p hfreq y
  let s:=point η y
  have hs:s.re=1/2+η:=point_re _ _
  have hi:s.im=y:=point_im _ _
  have hn:1/4 ≤ ‖s-1‖:=by
    have hh:=Complex.abs_re_le_norm (s-1)
    rw [Complex.sub_re,Complex.one_re,hs,abs_of_neg (by linarith)] at hh
    linarith
  have hld:‖logDeriv χ.LFunction s‖ ≤ 2*C*(q:ℝ)*(1+|y|):=by
    have hh:=GouLogDerivBound.logDeriv_strip χ hp (hGRH q χ) hη (by rw [hs]) (by linarith) hn
    rw [hi] at hh
    have hq:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
    have hl:=Real.log_le_sub_one_of_pos (show 0<(q:ℝ)*(2+|y|) by positivity)
    have hlog:Real.log ((q:ℝ)*(2+|y|)) ≤ 2*(q:ℝ)*(1+|y|):=by nlinarith [mul_nonneg hq.le (abs_nonneg y)]
    exact hh.trans ((mul_le_mul_of_nonneg_left hlog hC.le).trans_eq (by ring))
  have hga:‖Complex.Gamma s‖ ≤ A*(1+|y|)*Real.exp (-(Real.pi/2)*|y|):=by simpa only [hi] using hG s (by linarith) (by linarith)
  have hr:‖(rate (freq p))^(-s)‖ ≤ Real.exp (Real.pi/6*|y|):=by
    simpa only [hi] using rate_power_bound hfreq s (by linarith)
  change ‖-logDeriv χ.LFunction s*(Complex.Gamma s*(scaled N (freq p))^(-s))‖ ≤ _
  rw [scaled_power hN,norm_mul,norm_neg,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN,hs]
  have he:Real.exp (-(Real.pi/2)*|y|)*Real.exp (Real.pi/6*|y|)=Real.exp (-(Real.pi/3)*|y|):=by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (2*C*(q:ℝ)*(1+|y|))*((A*(1+|y|)*Real.exp (-(Real.pi/2)*|y|))*(N^(1/2+η)*Real.exp (Real.pi/6*|y|))) := by gcongr
    _ = (2*C*A)*(q:ℝ)*N^(1/2+η)*((1+|y|)^2*Real.exp (-(Real.pi/3)*|y|)) := by
      rw [← he]; ring
    _ ≤ (2*C*A)*(q:ℝ)*N^(1/2+η)*(B*Real.exp (-|y|)) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hP |y| (abs_nonneg y)) (by positivity)
    _ = _ := by ring

end
end GouMellinLaplace
