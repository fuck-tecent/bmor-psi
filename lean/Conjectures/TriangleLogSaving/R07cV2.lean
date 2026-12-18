import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Gamma.Stirling
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
noncomputable section
open Complex Real MeasureTheory Filter Set intervalIntegral AnalyticNumberTheory.AnalyticTools.Gamma
open scoped Topology
namespace R07cV2Proof
def eFn (x:ℝ):ℂ:=Complex.exp (I * (x:ℂ))
def zFn (x:ℝ):ℂ:=1 / 4 + I * (x:ℂ) / 2
def vFn (x:ℝ):ℝ:=((deriv Complex.Gamma (zFn x) / Complex.Gamma (zFn x)).re - Real.log π) / 2
lemma eFn_continuous:Continuous eFn:=by
 unfold eFn
 fun_prop
lemma eFn_hasDerivAt (u:ℝ → ℝ) (u' x:ℝ) (hu:HasDerivAt u u' x) :
  HasDerivAt (fun y => eFn (u y)) (I * (u':ℂ) * eFn (u x)) x:=by
 have huC:HasDerivAt (fun y:ℝ => (u y:ℂ)) (u':ℂ) x:=hu.ofReal_comp
 have hmul:HasDerivAt (fun y:ℝ => I * (u y:ℂ)) (I * (u':ℂ)) x:=huC.const_mul I
 simpa [eFn, mul_comm, mul_left_comm, mul_assoc] using hmul.cexp
lemma norm_eFn (x:ℝ):‖eFn x‖ = 1:=by
 unfold eFn
 rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
lemma norm_eFn_sub_eFn_le (a b:ℝ):‖eFn a - eFn b‖ ≤ |a - b|:=by
 have hc:∀ x ∈ uIcc b a, HasDerivAt eFn (I * eFn x) x:=by
  intro x _
  simpa using eFn_hasDerivAt id 1 x (hasDerivAt_id x)
 have hbd:∀ x ∈ uIcc b a, ‖I * eFn x‖ ≤ (1:ℝ):=by
  intro x _
  rw [norm_mul, norm_I, norm_eFn, one_mul]
 have h:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun x hx => (hc x hx).hasDerivWithinAt) hbd (convex_uIcc b a)
  (left_mem_uIcc) (right_mem_uIcc)
 simpa [one_mul, norm_eq_abs] using h
lemma zFn_mem_slitPlane (x:ℝ):zFn x ∈ slitPlane:=by
 rw [Complex.mem_slitPlane_iff]
 left
 simp [zFn]
lemma zFn_hasDerivAt (x:ℝ):HasDerivAt zFn (I / 2) x:=by
 have h1:HasDerivAt (fun t:ℝ => (t:ℂ)) 1 x:=(hasDerivAt_id x).ofReal_comp
 have h2:HasDerivAt (fun t:ℝ => (1 / 4:ℂ) + I * (t:ℂ) / 2)
   (0 + I * 1 / 2) x:=(hasDerivAt_const x (1 / 4:ℂ)).add ((h1.const_mul I).div_const 2)
 exact h2.congr_deriv (by ring)
lemma norm_closedBall_slitPlane {x:ℝ} (hx:16 ≤ x) {w:ℂ}
  (hw:w ∈ Metric.closedBall (zFn x) (x / 8)) :
  w ∈ slitPlane ∧ (3:ℝ) * x / 8 ≤ w.im ∧ (3:ℝ) * x / 8 ≤ ‖w‖ ∧ |w.re| ≤ w.im:=by
 have hdist:‖w - zFn x‖ ≤ x / 8:=by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
 have hre_sub:|w.re - 1 / 4| ≤ x / 8:=by
  have h1:=(abs_re_le_norm (w - zFn x)).trans hdist
  simpa [zFn] using h1
 have him_sub:|w.im - x / 2| ≤ x / 8:=by
  have h1:=(abs_im_le_norm (w - zFn x)).trans hdist
  simpa [zFn] using h1
 have him:3 * x / 8 ≤ w.im:=by linarith [(abs_le.mp him_sub).1]
 have hw_im_pos:0 < w.im:=by linarith
 have hw_slit:w ∈ slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  right
  exact hw_im_pos.ne'
 have hre_abs:|w.re| ≤ x / 4:=by
  have:=abs_le.mp hre_sub
  exact abs_le.mpr ⟨by linarith, by linarith⟩
 have hre_le_im:|w.re| ≤ w.im:=by linarith
 have hnorm:3 * x / 8 ≤ ‖w‖:=him.trans (abs_im_le_norm w |>.trans' (le_abs_self w.im))
 exact ⟨hw_slit, him, hnorm, hre_le_im⟩
lemma cos_half_arg_inv_cubed_le {w:ℂ} (him:0 < w.im) (hre:|w.re| ≤ w.im) :
  (Real.cos (w.arg / 2))⁻¹ ^ 3 ≤ 27:=by
 have hw_ne:w ≠ 0:=by
  intro h
  rw [h, Complex.zero_im] at him
  linarith
 have hw_pos:0 < ‖w‖:=norm_pos_iff.mpr hw_ne
 have hsq:w.re ^ 2 ≤ w.im ^ 2:=by
  rw [← sq_abs w.re]
  exact sq_le_sq' (by linarith [abs_nonneg w.re]) hre
 have hnormSq:‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2:=by
  rw [← normSq_eq_norm_sq, normSq_apply]
  ring
 have hre_sq:2 * w.re ^ 2 ≤ ‖w‖ ^ 2:=by linarith
 have hneg:-(‖w‖ * (3 / 4:ℝ)) ≤ w.re:=by
  have h916:(w.re) ^ 2 ≤ (‖w‖ * (3 / 4:ℝ)) ^ 2:=by
   have:(0:ℝ) ≤ ‖w‖ ^ 2:=sq_nonneg _
   linarith
  exact (abs_le_of_sq_le_sq' h916 (by positivity)).1
 have hcos_eq:Real.cos w.arg = w.re / ‖w‖:=by
  have h:=Complex.norm_mul_cos_arg w
  field_simp [hw_pos.ne']
  linarith
 have hcos_ge:(-3 / 4:ℝ) ≤ Real.cos w.arg:=by
  rw [hcos_eq, le_div_iff₀ hw_pos]
  linarith
 have hcos2:1 / 8 ≤ Real.cos (w.arg / 2) ^ 2:=by
  have h:=Real.cos_two_mul (w.arg / 2)
  rw [show 2 * (w.arg / 2) = w.arg by ring] at h
  nlinarith
 have hw_slit:w ∈ slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  exact Or.inr him.ne'
 have hc_pos:0 < Real.cos (w.arg / 2):=cos_half_arg_pos_of_mem_slitPlane hw_slit
 have hinv_le:(Real.cos (w.arg / 2))⁻¹ ≤ 3:=by
  rw [inv_le_iff_one_le_mul₀ hc_pos]
  have hsq1:(1:ℝ) ≤ (3 * Real.cos (w.arg / 2)) ^ 2:=by linarith
  have hc_le:1 / 3 ≤ Real.cos (w.arg / 2):=by
   have:=le_of_sq_le_sq (by nlinarith:(1 / 3:ℝ) ^ 2 ≤ Real.cos (w.arg / 2) ^ 2) hc_pos.le
   exact this
  linarith
 calc
  (Real.cos (w.arg / 2))⁻¹ ^ 3 ≤ (3:ℝ) ^ 3:=pow_le_pow_left₀ (inv_nonneg.mpr hc_pos.le) hinv_le 3
  _ = 27:=by norm_num
lemma stirlingRemainder_deriv_ball_bound {x:ℝ} (hx:16 ≤ x) {w:ℂ}
  (hw:w ∈ Metric.closedBall (zFn x) (x / 8)) :
  ‖deriv stirlingRemainder w‖ ≤ 20 / x ^ 2:=by
 obtain ⟨hslit, him, hnorm, hre⟩:=norm_closedBall_slitPlane hx hw
 have him_pos:0 < w.im:=by linarith
 have hc3:=cos_half_arg_inv_cubed_le him_pos hre
 have hbd:=norm_deriv_stirlingRemainder_le hslit
 have hnorm_sq:(9:ℝ) * x ^ 2 / 64 ≤ ‖w‖ ^ 2:=by
  have:(3 * x / 8) ^ 2 ≤ ‖w‖ ^ 2:=pow_le_pow_left₀ (by positivity) hnorm 2
  linarith
 have hxpos:0 < x:=by linarith
 calc
  ‖deriv stirlingRemainder w‖
    ≤ (1 + (Real.cos (w.arg / 2))⁻¹ ^ 3) / (12 * ‖w‖ ^ 2):=hbd
  _ ≤ (1 + 27) / (12 * (9 * x ^ 2 / 64)):=by gcongr
  _ = 448 / (27 * x ^ 2):=by ring
  _ ≤ 20 / x ^ 2:=by
    have hx2:0 < x ^ 2:=sq_pos_of_pos hxpos
    rw [div_le_div_iff₀ (by positivity) hx2]
    nlinarith
lemma stirlingRemainder_higher_derivs {x:ℝ} (hx:16 ≤ x) :
  ‖deriv (deriv stirlingRemainder) (zFn x)‖ ≤ 160 / x ^ 3 ∧ ‖iteratedDeriv 2 (deriv stirlingRemainder) (zFn x)‖ ≤ 2600 / x ^ 4:=by
 let R:ℂ → ℂ:=deriv stirlingRemainder
 have hR_ana:AnalyticOnNhd ℂ R slitPlane:=analyticOnNhd_stirlingRemainder.deriv
 have hball_sub:Metric.closedBall (zFn x) (x / 8) ⊆ slitPlane:=fun w hw =>
  (norm_closedBall_slitPlane hx hw).1
 have hR_diff:DiffContOnCl ℂ R (Metric.ball (zFn x) (x / 8)):=by
  have hd:DifferentiableOn ℂ R (Metric.closedBall (zFn x) (x / 8)):=fun w hw => (hR_ana w (hball_sub hw)).differentiableAt.differentiableWithinAt
  exact ⟨hd.mono Metric.ball_subset_closedBall, hd.continuousOn.mono (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)⟩
 have hC:∀ w ∈ Metric.sphere (zFn x) (x / 8), ‖R w‖ ≤ 20 / x ^ 2:=fun w hw =>
  stirlingRemainder_deriv_ball_bound hx (Metric.sphere_subset_closedBall hw)
 have hr:0 < x / 8:=by positivity
 have h1:‖iteratedDeriv 1 R (zFn x)‖ ≤ (1:ℕ).factorial * (20 / x ^ 2) / (x / 8) ^ 1:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr hR_diff hC
 have h2:‖iteratedDeriv 2 R (zFn x)‖ ≤ (2:ℕ).factorial * (20 / x ^ 2) / (x / 8) ^ 2:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hR_diff hC
 rw [iteratedDeriv_one] at h1
 constructor
 ·
  refine h1.trans_eq ?_
  simp [Nat.factorial]
  ring
 ·
  refine h2.trans ?_
  have hfac2:((2:ℕ).factorial:ℝ) = 2:=by norm_num
  rw [hfac2]
  have hx4:0 < x ^ 4:=pow_pos (by linarith:0 < x) 4
  have:(2:ℝ) * (20 / x ^ 2) / (x / 8) ^ 2 = 2560 / x ^ 4:=by ring
  rw [this]
  gcongr
  norm_num
def sRem1:ℂ → ℂ:=deriv stirlingRemainder
def sRem2:ℂ → ℂ:=deriv sRem1
def sRem3:ℂ → ℂ:=deriv sRem2
lemma sRem2_eq (z:ℂ) :
  sRem2 z = deriv (deriv stirlingRemainder) z:=rfl
lemma sRem3_eq (z:ℂ) :
  sRem3 z = iteratedDeriv 2 (deriv stirlingRemainder) z:=by
 unfold sRem3 sRem2 sRem1
 rw [iteratedDeriv_succ, iteratedDeriv_one]
def vd1 (x:ℝ):ℝ:=x / (2 * (1 / 4 + x ^ 2)) + x / (2 * (1 / 4 + x ^ 2) ^ 2) - (sRem2 (zFn x)).im / 4
def vd2 (x:ℝ):ℝ:=(1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3) - (sRem3 (zFn x)).re / 8
lemma vFn_eq (x:ℝ) :
  vFn x = Real.log (1 / 4 + x ^ 2) / 4 - 1 / (4 * (1 / 4 + x ^ 2)) + (sRem1 (zFn x)).re / 2 - (Real.log 4 / 4 + Real.log π / 2):=by
 have hz:zFn x ∈ slitPlane:=zFn_mem_slitPlane x
 have hst:=digamma_eq_stirling hz
 have hdig:deriv Complex.Gamma (zFn x) / Complex.Gamma (zFn x) = AnalyticNumberTheory.AnalyticTools.Gamma.digamma (zFn x):=rfl
 have hlog_re:(Complex.log (zFn x)).re = Real.log ‖zFn x‖:=log_re (zFn x)
 have hnorm_sq:‖zFn x‖ ^ 2 = (1 / 4 + x ^ 2) / 4:=by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp [zFn]
  ring
 have hlog_norm:Real.log ‖zFn x‖ = (Real.log (1 / 4 + x ^ 2) - Real.log 4) / 2:=by
  have h2:2 * Real.log ‖zFn x‖ = Real.log (‖zFn x‖ ^ 2):=by
   rw [Real.log_pow]
   norm_num
  have h3:Real.log ((1 / 4 + x ^ 2) / 4) = Real.log (1 / 4 + x ^ 2) - Real.log 4:=Real.log_div (by positivity) (by norm_num)
  rw [hnorm_sq, h3] at h2
  linarith
 have hinv_re:(1 / (2 * zFn x)).re = 1 / (2 * (1 / 4 + x ^ 2)):=by
  have h2z:2 * zFn x = (1 / 2:ℂ) + I * (x:ℂ):=by
   simp [zFn]
   ring
  rw [h2z, one_div, Complex.inv_re]
  have hnsq:normSq ((1 / 2:ℂ) + I * (x:ℂ)) = 1 / 4 + x ^ 2:=by
   rw [normSq_apply]
   simp
   ring
  rw [hnsq]
  simp
  ring
 unfold vFn sRem1
 rw [hdig, hst]
 have hre:(Complex.log (zFn x) - 1 / (2 * zFn x) + deriv stirlingRemainder (zFn x)).re = (Complex.log (zFn x)).re - (1 / (2 * zFn x)).re + (deriv stirlingRemainder (zFn x)).re:=by simp
 rw [hre, hlog_re, hlog_norm, hinv_re]
 have hden:(1 / 4 + x ^ 2:ℝ) ≠ 0:=by positivity
 field_simp [hden]
 ring
lemma sRem1_hasDerivAt (x:ℝ) :
  HasDerivAt (fun t:ℝ => (sRem1 (zFn t)).re / 2) (-(sRem2 (zFn x)).im / 4) x:=by
 have h_ana:AnalyticOnNhd ℂ sRem1 slitPlane:=analyticOnNhd_stirlingRemainder.deriv
 have h_diff:HasDerivAt sRem1 (sRem2 (zFn x)) (zFn x):=(h_ana (zFn x) (zFn_mem_slitPlane x)).differentiableAt.hasDerivAt
 have hz:HasDerivAt (fun t:ℝ => sRem1 (zFn t)) ((I / 2) * sRem2 (zFn x)) x:=HasDerivAt.scomp x h_diff (zFn_hasDerivAt x)
 have hclm:HasDerivAt (fun t:ℝ => Complex.reCLM (sRem1 (zFn t)))
   (Complex.reCLM ((I / 2) * sRem2 (zFn x))) x:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hz
 have hdiv:HasDerivAt (fun t:ℝ => (sRem1 (zFn t)).re / 2)
   (Complex.reCLM ((I / 2) * sRem2 (zFn x)) / 2) x:=hclm.div_const 2
 refine hdiv.congr_deriv ?_
 simp [Complex.reCLM_apply]
 ring
lemma sRem2_hasDerivAt (x:ℝ) :
  HasDerivAt (fun t:ℝ => (sRem2 (zFn t)).im / 4) ((sRem3 (zFn x)).re / 8) x:=by
 have h_ana:AnalyticOnNhd ℂ sRem2 slitPlane:=analyticOnNhd_stirlingRemainder.deriv.deriv
 have h_diff:HasDerivAt sRem2 (sRem3 (zFn x)) (zFn x):=(h_ana (zFn x) (zFn_mem_slitPlane x)).differentiableAt.hasDerivAt
 have hz:HasDerivAt (fun t:ℝ => sRem2 (zFn t)) ((I / 2) * sRem3 (zFn x)) x:=HasDerivAt.scomp x h_diff (zFn_hasDerivAt x)
 have hclm:HasDerivAt (fun t:ℝ => Complex.imCLM (sRem2 (zFn t)))
   (Complex.imCLM ((I / 2) * sRem3 (zFn x))) x:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hz
 have hdiv:HasDerivAt (fun t:ℝ => (sRem2 (zFn t)).im / 4)
   (Complex.imCLM ((I / 2) * sRem3 (zFn x)) / 4) x:=hclm.div_const 4
 refine hdiv.congr_deriv ?_
 simp [Complex.imCLM_apply]
 ring
lemma vFn_hasDerivAt (x:ℝ):HasDerivAt vFn (vd1 x) x:=by
 have hu:HasDerivAt (fun s:ℝ => 1 / 4 + s ^ 2) (2 * x) x:=by
  have h1:=(hasDerivAt_const x (1 / 4:ℝ)).add ((hasDerivAt_id' x).pow 2)
  refine h1.congr_deriv ?_
  ring
 have hpos:(1 / 4 + x ^ 2:ℝ) ≠ 0:=by positivity
 have hlog:HasDerivAt (fun t:ℝ => Real.log (1 / 4 + t ^ 2) / 4)
   (x / (2 * (1 / 4 + x ^ 2))) x:=by
  have h1:=(hu.log hpos).div_const 4
  refine h1.congr_deriv ?_
  field_simp [hpos]
  ring
 have hinv:HasDerivAt (fun t:ℝ => 1 / (4 * (1 / 4 + t ^ 2)))
   (-(x / (2 * (1 / 4 + x ^ 2) ^ 2))) x:=by
  have h1:HasDerivAt (fun t:ℝ => (4 * (1 / 4 + t ^ 2))⁻¹)
    (-(4 * (2 * x)) / (4 * (1 / 4 + x ^ 2)) ^ 2) x:=(hu.const_mul 4).inv (by positivity)
  have h2:HasDerivAt (fun t:ℝ => 1 / (4 * (1 / 4 + t ^ 2)))
    (-(4 * (2 * x)) / (4 * (1 / 4 + x ^ 2)) ^ 2) x:=by
   simpa only [one_div] using h1
  refine h2.congr_deriv ?_
  field_simp [hpos]
  ring
 have hadd:=((hlog.sub hinv).add (sRem1_hasDerivAt x)).sub
  (hasDerivAt_const x (Real.log 4 / 4 + Real.log π / 2))
 have hfn:vFn = fun t:ℝ => Real.log (1 / 4 + t ^ 2) / 4 - 1 / (4 * (1 / 4 + t ^ 2)) + (sRem1 (zFn t)).re / 2 - (Real.log 4 / 4 + Real.log π / 2):=funext vFn_eq
 rw [hfn]
 refine hadd.congr_deriv ?_
 unfold vd1
 ring
lemma vd1_hasDerivAt (x:ℝ):HasDerivAt vd1 (vd2 x) x:=by
 have hpos:(1 / 4 + x ^ 2:ℝ) ≠ 0:=by positivity
 have hu:HasDerivAt (fun t:ℝ => 1 / 4 + t ^ 2) (2 * x) x:=by
  have h1:=(hasDerivAt_const x (1 / 4:ℝ)).add ((hasDerivAt_id' x).pow 2)
  refine h1.congr_deriv ?_
  ring
 have ht1:HasDerivAt (fun t:ℝ => t / (2 * (1 / 4 + t ^ 2)))
   ((1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2)) x:=by
  have h1:=(hasDerivAt_id' x).div (hu.const_mul 2) (by positivity)
  refine h1.congr_deriv ?_
  field_simp [hpos]
  ring
 have hu2:HasDerivAt (fun t:ℝ => (1 / 4 + t ^ 2) ^ 2) (2 * (1 / 4 + x ^ 2) * (2 * x)) x:=by
  have:=hu.pow 2
  refine this.congr_deriv ?_
  ring
 have ht2:HasDerivAt (fun t:ℝ => t / (2 * (1 / 4 + t ^ 2) ^ 2))
   ((1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3)) x:=by
  have h1:=(hasDerivAt_id' x).div (hu2.const_mul 2) (by positivity)
  refine h1.congr_deriv ?_
  field_simp [hpos]
  ring
 exact (ht1.add ht2).sub (sRem2_hasDerivAt x)
lemma vFn_continuous:Continuous vFn:=continuous_iff_continuousAt.mpr fun x => (vFn_hasDerivAt x).continuousAt
lemma vFn_approx {x:ℝ} (hx:16 ≤ x) :
  |vFn x - Real.log (x / (2 * π)) / 2| ≤ 12 / x ^ 2:=by
 have hxpos:0 < x:=by linarith
 have hx2:0 < x ^ 2:=sq_pos_of_pos hxpos
 have h14:1 / 4 + x ^ 2 = x ^ 2 * (1 + 1 / (4 * x ^ 2)):=by
  field_simp [hxpos.ne']
  ring
 have hlog1:Real.log (1 / 4 + x ^ 2) = 2 * Real.log x + Real.log (1 + 1 / (4 * x ^ 2)):=by
  rw [h14, Real.log_mul hx2.ne' (by positivity), Real.log_pow]
  norm_num
 have hlog2:Real.log (x / (2 * π)) = Real.log x - Real.log 2 - Real.log π:=by
  rw [Real.log_div hxpos.ne' (by positivity), Real.log_mul (by norm_num) pi_pos.ne']
  ring
 have hlog4:Real.log 4 = 2 * Real.log 2:=by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
 have hball:zFn x ∈ Metric.closedBall (zFn x) (x / 8):=Metric.mem_closedBall_self (by positivity)
 have hR:|(sRem1 (zFn x)).re| ≤ 20 / x ^ 2:=(abs_re_le_norm _).trans (stirlingRemainder_deriv_ball_bound hx hball)
 have hlog_err:0 ≤ Real.log (1 + 1 / (4 * x ^ 2)) ∧ Real.log (1 + 1 / (4 * x ^ 2)) ≤ 1 / (4 * x ^ 2):=by
  refine ⟨Real.log_nonneg (by linarith [div_nonneg (by norm_num:(0:ℝ) ≤ 1) (by positivity:(0:ℝ) ≤ 4 * x ^ 2)]), ?_⟩
  have h:=Real.log_le_sub_one_of_pos (by positivity:0 < 1 + 1 / (4 * x ^ 2))
  linarith
 have hinv_err:0 ≤ 1 / (4 * (1 / 4 + x ^ 2)) ∧ 1 / (4 * (1 / 4 + x ^ 2)) ≤ 1 / (4 * x ^ 2):=by
  refine ⟨by positivity, ?_⟩
  gcongr
  linarith
 rw [vFn_eq, hlog1, hlog2, hlog4]
 have hdiff :
   (2 * Real.log x + Real.log (1 + 1 / (4 * x ^ 2))) / 4 - 1 / (4 * (1 / 4 + x ^ 2)) + (sRem1 (zFn x)).re / 2 - (2 * Real.log 2 / 4 + Real.log π / 2) - (Real.log x - Real.log 2 - Real.log π) / 2 =
   Real.log (1 + 1 / (4 * x ^ 2)) / 4 - 1 / (4 * (1 / 4 + x ^ 2)) + (sRem1 (zFn x)).re / 2:=by
  ring
 rw [hdiff]
 have hR2:|(sRem1 (zFn x)).re / 2| ≤ 10 / x ^ 2:=by
  rw [abs_div, abs_of_pos (by norm_num:(0:ℝ) < 2)]
  calc
   |(sRem1 (zFn x)).re| / 2 ≤ (20 / x ^ 2) / 2:=by gcongr
   _ = 10 / x ^ 2:=by ring
 have h12:|Real.log (1 + 1 / (4 * x ^ 2)) / 4 - 1 / (4 * (1 / 4 + x ^ 2))| ≤ 1 / (4 * x ^ 2):=by
  rw [abs_le]
  constructor <;> linarith
 have htri:=abs_add_le
  (Real.log (1 + 1 / (4 * x ^ 2)) / 4 - 1 / (4 * (1 / 4 + x ^ 2)))
  ((sRem1 (zFn x)).re / 2)
 have hcomb:1 / (4 * x ^ 2) + 10 / x ^ 2 ≤ 12 / x ^ 2:=by
  have:1 / (4 * x ^ 2) + 10 / x ^ 2 = (1 / 4 + 10) / x ^ 2:=by ring
  rw [this]
  gcongr
  norm_num
 linarith
lemma vd1_approx {x:ℝ} (hx:16 ≤ x) :
  |vd1 x - 1 / (2 * x)| ≤ 42 / x ^ 3:=by
 have hxpos:0 < x:=by linarith
 have hx3:0 < x ^ 3:=pow_pos hxpos 3
 have hden:(0:ℝ) < 1 / 4 + x ^ 2:=by positivity
 have ht1:x / (2 * (1 / 4 + x ^ 2)) - 1 / (2 * x) = -1 / (8 * x * (1 / 4 + x ^ 2)):=by
  field_simp [hxpos.ne', hden.ne']
  ring
 have ht1_abs:|-1 / (8 * x * (1 / 4 + x ^ 2))| ≤ 1 / (8 * x ^ 3):=by
  rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
  have:8 * x ^ 3 ≤ 8 * x * (1 / 4 + x ^ 2):=by nlinarith
  exact one_div_le_one_div_of_le (by positivity) this
 have ht2_abs:|x / (2 * (1 / 4 + x ^ 2) ^ 2)| ≤ 1 / (2 * x ^ 3):=by
  rw [abs_of_nonneg (by positivity)]
  have hpow:x ^ 4 ≤ (1 / 4 + x ^ 2) ^ 2:=by nlinarith
  have:x / (2 * (1 / 4 + x ^ 2) ^ 2) ≤ x / (2 * x ^ 4):=by gcongr
  refine this.trans_eq ?_
  field_simp [hxpos.ne']
 have hR1:|-(sRem2 (zFn x)).im / 4| ≤ 40 / x ^ 3:=by
  have h1:=(abs_im_le_norm _).trans (stirlingRemainder_higher_derivs hx).1
  rw [← sRem2_eq] at h1
  rw [abs_div, abs_neg, abs_of_pos (by norm_num:(0:ℝ) < 4)]
  calc
   |(sRem2 (zFn x)).im| / 4 ≤ (160 / x ^ 3) / 4:=by gcongr
   _ = 40 / x ^ 3:=by ring
 unfold vd1
 have hsplit:x / (2 * (1 / 4 + x ^ 2)) + x / (2 * (1 / 4 + x ^ 2) ^ 2) - (sRem2 (zFn x)).im / 4 - 1 / (2 * x) = (x / (2 * (1 / 4 + x ^ 2)) - 1 / (2 * x)) + x / (2 * (1 / 4 + x ^ 2) ^ 2) +
   (-(sRem2 (zFn x)).im / 4):=by
  ring
 rw [hsplit, ht1]
 have htri1:=abs_add_le
  (-1 / (8 * x * (1 / 4 + x ^ 2)) + x / (2 * (1 / 4 + x ^ 2) ^ 2))
  (-(sRem2 (zFn x)).im / 4)
 have htri2:=abs_add_le (-1 / (8 * x * (1 / 4 + x ^ 2))) (x / (2 * (1 / 4 + x ^ 2) ^ 2))
 have hcomb:1 / (8 * x ^ 3) + 1 / (2 * x ^ 3) + 40 / x ^ 3 ≤ 42 / x ^ 3:=by
  have:1 / (8 * x ^ 3) + 1 / (2 * x ^ 3) + 40 / x ^ 3 = (1 / 8 + 1 / 2 + 40) / x ^ 3:=by ring
  rw [this]
  gcongr
  norm_num
 linarith
lemma vd2_approx {x:ℝ} (hx:16 ≤ x) :
  |vd2 x + 1 / (2 * x ^ 2)| ≤ 330 / x ^ 4:=by
 have hxpos:0 < x:=by linarith
 have hx2:0 < x ^ 2:=sq_pos_of_pos hxpos
 have hx4:0 < x ^ 4:=pow_pos hxpos 4
 have hden:(0:ℝ) < 1 / 4 + x ^ 2:=by positivity
 have ht1:(1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + 1 / (2 * x ^ 2) = (3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2):=by
  field_simp [hx2.ne', hden.ne']
  ring
 have ht1_abs:|(3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2)| ≤ 1 / (2 * x ^ 4):=by
  rw [abs_of_nonneg (by positivity)]
  have hnum:3 * x ^ 2 / 4 + 1 / 16 ≤ x ^ 2:=by nlinarith
  have hden_ge:2 * x ^ 6 ≤ 2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2:=by
   have:x ^ 4 ≤ (1 / 4 + x ^ 2) ^ 2:=by nlinarith
   nlinarith
  have hstep:(3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2) ≤ x ^ 2 / (2 * x ^ 6):=div_le_div₀ (by positivity) hnum (by positivity) hden_ge
  refine hstep.trans_eq ?_
  field_simp [hxpos.ne']
 have ht2_abs:|(1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3)| ≤ 3 / (2 * x ^ 4):=by
  rw [abs_div, abs_of_pos (by positivity:(0:ℝ) < 2 * (1 / 4 + x ^ 2) ^ 3)]
  have hnum:|1 / 4 - 3 * x ^ 2| ≤ 3 * x ^ 2:=by
   rw [abs_le]
   constructor <;> nlinarith
  have hden_ge:2 * x ^ 6 ≤ 2 * (1 / 4 + x ^ 2) ^ 3:=by
   have h1:x ^ 2 ≤ 1 / 4 + x ^ 2:=by linarith
   have h2:(x ^ 2) ^ 3 ≤ (1 / 4 + x ^ 2) ^ 3:=pow_le_pow_left₀ (by positivity) h1 3
   linarith [show (x ^ 2) ^ 3 = x ^ 6 by ring]
  have hstep:|1 / 4 - 3 * x ^ 2| / (2 * (1 / 4 + x ^ 2) ^ 3) ≤ (3 * x ^ 2) / (2 * x ^ 6):=div_le_div₀ (by positivity) hnum (by positivity) hden_ge
  refine hstep.trans_eq ?_
  field_simp [hxpos.ne']
 have hR2:|-(sRem3 (zFn x)).re / 8| ≤ 325 / x ^ 4:=by
  have h2:=(abs_re_le_norm _).trans (stirlingRemainder_higher_derivs hx).2
  rw [← sRem3_eq] at h2
  rw [abs_div, abs_neg, abs_of_pos (by norm_num:(0:ℝ) < 8)]
  calc
   |(sRem3 (zFn x)).re| / 8 ≤ (2600 / x ^ 4) / 8:=by gcongr
   _ = 325 / x ^ 4:=by ring
 unfold vd2
 have hsplit:(1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3) - (sRem3 (zFn x)).re / 8 + 1 / (2 * x ^ 2) = ((1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + 1 / (2 * x ^ 2)) +
   (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3) + (-(sRem3 (zFn x)).re / 8):=by
  ring
 rw [hsplit, ht1]
 have htri1:=abs_add_le
  ((3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2) + (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3))
  (-(sRem3 (zFn x)).re / 8)
 have htri2:=abs_add_le
  ((3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2))
  ((1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3))
 have hcomb:1 / (2 * x ^ 4) + 3 / (2 * x ^ 4) + 325 / x ^ 4 ≤ 330 / x ^ 4:=by
  have:1 / (2 * x ^ 4) + 3 / (2 * x ^ 4) + 325 / x ^ 4 = (1 / 2 + 3 / 2 + 325) / x ^ 4:=by ring
  rw [this]
  gcongr
  norm_num
 linarith
def θFn (x:ℝ):ℝ:=∫ r in (0:ℝ)..x, vFn r
def ΘFn (a x:ℝ):ℝ:=θFn x - θFn (x - a)
def DFn (a x:ℝ):ℝ:=vFn x - vFn (x - a)
def GFn (t b x:ℝ):ℝ:=smoothTransition (x - t) * smoothTransition (b - x)
lemma θFn_hasDerivAt (x:ℝ):HasDerivAt θFn (vFn x) x:=by
 have hint:IntervalIntegrable vFn volume 0 x:=vFn_continuous.intervalIntegrable 0 x
 exact integral_hasDerivAt_right hint
  (vFn_continuous.stronglyMeasurableAtFilter _ _) vFn_continuous.continuousAt
lemma ΘFn_hasDerivAt (a x:ℝ):HasDerivAt (ΘFn a) (DFn a x) x:=by
 have h1:=θFn_hasDerivAt x
 have hsub:HasDerivAt (fun y:ℝ => y - a) 1 x:=(hasDerivAt_id' x).sub_const a
 have h2:=(θFn_hasDerivAt (x - a)).comp (x:=x) (h:=fun y:ℝ => y - a) hsub
 have h3:=h1.sub h2
 refine h3.congr_deriv ?_
 unfold DFn
 ring
lemma DFn_hasDerivAt (a x:ℝ) :
  HasDerivAt (DFn a) (vd1 x - vd1 (x - a)) x:=by
 have h1:=vFn_hasDerivAt x
 have hsub:HasDerivAt (fun y:ℝ => y - a) 1 x:=(hasDerivAt_id' x).sub_const a
 have h2:=(vFn_hasDerivAt (x - a)).comp (x:=x) (h:=fun y:ℝ => y - a) hsub
 exact (h1.sub h2).congr_deriv (by ring)
lemma DFn_deriv_eq (a x:ℝ):deriv (DFn a) x = vd1 x - vd1 (x - a):=(DFn_hasDerivAt a x).deriv
lemma DFn_deriv_hasDerivAt (a x:ℝ) :
  HasDerivAt (deriv (DFn a)) (vd2 x - vd2 (x - a)) x:=by
 have hfn:deriv (DFn a) = fun y => vd1 y - vd1 (y - a):=funext (DFn_deriv_eq a)
 rw [hfn]
 have h1:=vd1_hasDerivAt x
 have hsub:HasDerivAt (fun y:ℝ => y - a) 1 x:=(hasDerivAt_id' x).sub_const a
 have h2:=(vd1_hasDerivAt (x - a)).comp (x:=x) (h:=fun y:ℝ => y - a) hsub
 exact (h1.sub h2).congr_deriv (by ring)
lemma DFn_continuous (a:ℝ):Continuous (DFn a):=continuous_iff_continuousAt.mpr fun x => (DFn_hasDerivAt a x).continuousAt
lemma GFn_hasDerivAt {t b x:ℝ} :
  HasDerivAt (GFn t b)
   (deriv smoothTransition (x - t) * smoothTransition (b - x) - smoothTransition (x - t) * deriv smoothTransition (b - x)) x:=by
 have hd:Differentiable ℝ smoothTransition:=(smoothTransition.contDiff (n:=1)).differentiable (by norm_num)
 have hsub1:HasDerivAt (fun y:ℝ => y - t) 1 x:=(hasDerivAt_id' x).sub_const t
 have hsub2:HasDerivAt (fun y:ℝ => b - y) (-1) x:=((hasDerivAt_const x b).sub (hasDerivAt_id' x)).congr_deriv (by ring)
 have h1:=(hd (x - t)).hasDerivAt.comp (x:=x) (h:=fun y:ℝ => y - t) hsub1
 have h2:=(hd (b - x)).hasDerivAt.comp (x:=x) (h:=fun y:ℝ => b - y) hsub2
 have hmul:=h1.mul h2
 exact hmul.congr_deriv (by dsimp; ring)
lemma GFn_continuous (t b:ℝ):Continuous (GFn t b):=continuous_iff_continuousAt.mpr fun _ => GFn_hasDerivAt.continuousAt
lemma GFn_eq_one {t b x:ℝ} (ht:t + 1 ≤ x) (hb:x ≤ b - 1):GFn t b x = 1:=by
 unfold GFn
 rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith), mul_one]
lemma GFn_nonneg_le_one (t b x:ℝ):0 ≤ GFn t b x ∧ GFn t b x ≤ 1:=by
 unfold GFn
 refine ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), ?_⟩
 calc
  smoothTransition (x - t) * smoothTransition (b - x)
    ≤ 1 * smoothTransition (b - x):=by
     gcongr
     · exact smoothTransition.nonneg _
     · exact smoothTransition.le_one _
  _ ≤ 1:=by simpa using smoothTransition.le_one (b - x)
lemma params_basic {Cw t:ℝ} (hCw:1 ≤ Cw)
  (ht0:max (10 ^ 70:ℝ) (10 ^ 20 * Cw ^ 4) ≤ t) :
  let b:=t + 2 * √ t
  let K:=(⌊√ (b / (2 * π))⌋₊:ℝ)
  (10 ^ 34:ℝ) ≤ K ∧ 10 ^ 9 * Cw ^ 2 ≤ K ∧ 70 ≤ Real.log K ∧ 10 ^ 17 ≤ √ K ∧ 30000 * Cw ≤ √ K ∧ 6.25 * K ^ 2 ≤ t ∧ t ≤ b ∧ b ≤ 6.32 * K ^ 2 ∧ 5 * K ≤ 2 * √ t ∧ 2 * √ t ≤ 51 / 10 * K:=by
 intro b K
 have ht70:(10 ^ 70:ℝ) ≤ t:=le_trans (le_max_left _ _) ht0
 have htCw:(10 ^ 20:ℝ) * Cw ^ 4 ≤ t:=le_trans (le_max_right _ _) ht0
 have ht_pos:0 < t:=by positivity
 have htb:t ≤ b:=by
  dsimp [b]
  linarith [sqrt_nonneg t]
 have hpi_gt:(3.14:ℝ) < π:=pi_gt_d2
 have hpi_lt:π < (3.15:ℝ):=pi_lt_d2
 have hb_div_pos:0 ≤ b / (2 * π):=by positivity
 have hK_lt:√ (b / (2 * π)) < K + 1:=Nat.lt_floor_add_one _
 have hK_le:K ≤ √ (b / (2 * π)):=Nat.floor_le (sqrt_nonneg _)
 have hsq_lt:b / (2 * π) < (K + 1) ^ 2:=by
  have h1:=pow_lt_pow_left₀ hK_lt (sqrt_nonneg _) (by norm_num:2 ≠ 0)
  rwa [Real.sq_sqrt hb_div_pos] at h1
 have hK_nonneg:0 ≤ K:=Nat.cast_nonneg _
 have hsq_le:K ^ 2 ≤ b / (2 * π):=by
  have h1:=pow_le_pow_left₀ hK_nonneg hK_le 2
  rwa [Real.sq_sqrt hb_div_pos] at h1
 have hb_lt7:t / 7 < (K + 1) ^ 2:=by
  have h1:t / 7 ≤ b / (2 * π):=div_le_div₀ (by positivity) htb (by positivity) (by linarith)
  linarith
 have hK34:(10 ^ 34:ℝ) ≤ K:=by
  by_contra hlt
  push Not at hlt
  have hKp1:K + 1 < 2 * 10 ^ 34:=by linarith
  have hsq:(K + 1) ^ 2 < (2 * 10 ^ 34:ℝ) ^ 2:=pow_lt_pow_left₀ hKp1 (by linarith) (by norm_num)
  have:(2 * 10 ^ 34:ℝ) ^ 2 ≤ t / 7:=by linarith
  linarith
 have hKCw:10 ^ 9 * Cw ^ 2 ≤ K:=by
  by_contra hlt
  push Not at hlt
  have hKp1:K + 1 < 2 * 10 ^ 9 * Cw ^ 2:=by
   have:1 ≤ 10 ^ 9 * Cw ^ 2:=by nlinarith
   linarith
  have hsq:(K + 1) ^ 2 < (2 * 10 ^ 9 * Cw ^ 2:ℝ) ^ 2:=pow_lt_pow_left₀ hKp1 (by linarith) (by norm_num)
  have:(2 * 10 ^ 9 * Cw ^ 2:ℝ) ^ 2 = 4 * 10 ^ 18 * Cw ^ 4:=by ring
  linarith
 have hKpos:0 < K:=by linarith
 have hK1000:1000 ≤ K:=le_trans (by norm_num) hK34
 have hb_ge:6.28 * K ^ 2 ≤ b:=by
  have h1:K ^ 2 * (2 * π) ≤ b:=(le_div_iff₀ (by positivity)).mp hsq_le
  have h2:6.28 * K ^ 2 ≤ (2 * π) * K ^ 2:=by gcongr; linarith
  linarith [mul_comm (K ^ 2) (2 * π)]
 have hb_le:b ≤ 6.32 * K ^ 2:=by
  have h1:b < (K + 1) ^ 2 * (2 * π):=(div_lt_iff₀ (by positivity)).mp hsq_lt
  have h2:(2 * π) * (K + 1) ^ 2 ≤ 6.3 * (K + 1) ^ 2:=by gcongr; linarith
  have hK2:1000 * K ≤ K ^ 2:=by
   calc
    1000 * K ≤ K * K:=by gcongr
    _ = K ^ 2:=by ring
  have h3:6.3 * (K + 1) ^ 2 ≤ 6.32 * K ^ 2:=by
   have:(K + 1) ^ 2 = K ^ 2 + 2 * K + 1:=by ring
   linarith
  linarith [mul_comm ((K + 1) ^ 2) (2 * π)]
 have ht_le:t ≤ 6.32 * K ^ 2:=htb.trans hb_le
 have h2sqrt_ub:2 * √ t ≤ 51 / 10 * K:=by
  have hsq:t ≤ (2.52 * K) ^ 2:=by
   have:(2.52 * K) ^ 2 = 6.3504 * K ^ 2:=by ring
   have:0 ≤ K ^ 2:=sq_nonneg K
   linarith
  have hrt:√ t ≤ 2.52 * K:=(sqrt_le_sqrt hsq).trans_eq (sqrt_sq (by positivity))
  linarith
 have ht_ge:6.25 * K ^ 2 ≤ t:=by
  have hdef:t = b - 2 * √ t:=by dsimp [b]; ring
  have hK_sq:51 / 10 * K ≤ 0.03 * K ^ 2:=by
   calc
    51 / 10 * K ≤ (3 / 100) * (1000 * K):=by linarith
    _ ≤ (3 / 100) * (K * K):=by gcongr
    _ = 0.03 * K ^ 2:=by ring
  linarith
 have h2sqrt_lb:5 * K ≤ 2 * √ t:=by
  have hsq:(2.5 * K) ^ 2 ≤ t:=by linarith [show (2.5 * K) ^ 2 = 6.25 * K ^ 2 by ring]
  have hrt:2.5 * K ≤ √ t:=by
   rw [← sqrt_sq (by positivity:(0:ℝ) ≤ 2.5 * K)]
   exact sqrt_le_sqrt hsq
  linarith
 have hlogK:70 ≤ Real.log K:=by
  have hexp:Real.exp 70 ≤ K:=by
   have h70:Real.exp 70 = (Real.exp 1) ^ 70:=by
    rw [← Real.exp_nat_mul]
    norm_num
   have hpow:(Real.exp 1) ^ 70 ≤ (3:ℝ) ^ 70:=pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_three.le 70
   have hnum:(3:ℝ) ^ 70 ≤ 10 ^ 34:=by norm_num
   linarith
  calc
   (70:ℝ) = Real.log (Real.exp 70):=(Real.log_exp 70).symm
   _ ≤ Real.log K:=Real.log_le_log (exp_pos 70) hexp
 have hsqrtK17:(10 ^ 17:ℝ) ≤ √ K:=by
  rw [← sqrt_sq (by positivity:(0:ℝ) ≤ 10 ^ 17)]
  exact sqrt_le_sqrt (by linarith [show (10 ^ 17:ℝ) ^ 2 = 10 ^ 34 by norm_num])
 have hsqrtKCw:30000 * Cw ≤ √ K:=by
  rw [← sqrt_sq (by positivity:(0:ℝ) ≤ 30000 * Cw)]
  exact sqrt_le_sqrt (by nlinarith [hKCw])
 exact ⟨hK34, hKCw, hlogK, hsqrtK17, hsqrtKCw, ht_ge, htb, hb_le, h2sqrt_lb, h2sqrt_ub⟩
lemma vd1_x_bounds {K x:ℝ} (hK:1000 ≤ K) (hx_lb:6.25 * K ^ 2 ≤ x)
  (hx_ub:x ≤ 6.32 * K ^ 2) :
  1 / (14 * K ^ 2) ≤ vd1 x ∧ vd1 x ≤ 1 / (11 * K ^ 2):=by
 have hKpos:0 < K:=by linarith
 have hx16:16 ≤ x:=by nlinarith
 have hd1:=vd1_approx hx16
 have hd1_err:42 / x ^ 3 ≤ 1 / K ^ 4:=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx3:(6 * K ^ 2) ^ 3 ≤ x ^ 3:=pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hK5:1000 * K ^ 4 ≤ K ^ 5:=by
   have:K ^ 5 = K * K ^ 4:=by ring
   nlinarith [pow_pos hKpos 4]
  have hK6:1000 * K ^ 5 ≤ K ^ 6:=by
   have:K ^ 6 = K * K ^ 5:=by ring
   nlinarith [pow_pos hKpos 5]
  nlinarith [show (6 * K ^ 2) ^ 3 = 216 * K ^ 6 by ring]
 have hx_inv_lb:1 / (13 * K ^ 2) ≤ 1 / (2 * x):=div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have hx_inv_ub:1 / (2 * x) ≤ 1 / (12 * K ^ 2):=div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have he_lb:1 / K ^ 4 ≤ 1 / (182 * K ^ 2):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq:(1000 * K) ^ 2 ≤ (K ^ 2) ^ 2:=pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  linarith [show (1000 * K) ^ 2 = 1000 ^ 2 * K ^ 2 by ring, show (K ^ 2) ^ 2 = K ^ 4 by ring]
 have he_ub:1 / K ^ 4 ≤ 1 / (132 * K ^ 2):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq:(1000 * K) ^ 2 ≤ (K ^ 2) ^ 2:=pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  linarith [show (1000 * K) ^ 2 = 1000 ^ 2 * K ^ 2 by ring, show (K ^ 2) ^ 2 = K ^ 4 by ring]
 have h1:1 / (13 * K ^ 2) - 1 / (182 * K ^ 2) = 1 / (14 * K ^ 2):=by
  field_simp [hKpos.ne']
  ring
 have h2:1 / (12 * K ^ 2) + 1 / (132 * K ^ 2) = 1 / (11 * K ^ 2):=by
  field_simp [hKpos.ne']
  ring
 constructor
 · linarith [(abs_le.mp hd1).1]
 · linarith [(abs_le.mp hd1).2]
lemma D_val_bounds_aux {K a t b x:ℝ}
  (hK:1000 ≤ K) (hlogK:70 ≤ Real.log K)
  (ht_ge:6.25 * K ^ 2 ≤ t) (hb_le:b ≤ 6.32 * K ^ 2)
  (h2sqrt_ub:b - t ≤ 51 / 10 * K) (ha_def:a = t - K / 2)
  (hx:x ∈ Icc t b) :
  K / 2 ≤ x - a ∧ x - a ≤ 6 * K ∧ Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2:=by
 have hKpos:0 < K:=by linarith
 have hxa_lb:K / 2 ≤ x - a:=by rw [ha_def]; linarith [hx.1]
 have hxa_ub_sharp:x - a ≤ 5.6 * K:=by rw [ha_def]; linarith [hx.2]
 have hxa_ub:x - a ≤ 6 * K:=by linarith
 have hx_lb:6.25 * K ^ 2 ≤ x:=le_trans ht_ge hx.1
 have hx_ub:x ≤ 6.32 * K ^ 2:=le_trans hx.2 hb_le
 have hx16:16 ≤ x:=by nlinarith
 have hxa16:16 ≤ x - a:=by linarith
 have hxpos:0 < x:=by linarith
 have hxapos:0 < x - a:=by linarith
 have hv1:=vFn_approx hx16
 have hv2:=vFn_approx hxa16
 have he1:12 / x ^ 2 ≤ 1 / K ^ 2:=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have:1000 * K ≤ x:=by nlinarith
  nlinarith
 have he2:12 / (x - a) ^ 2 ≤ 48 / K ^ 2:=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have:K ^ 2 / 4 ≤ (x - a) ^ 2:=by nlinarith
  linarith
 have hlog_sub:Real.log (x / (2 * π)) / 2 - Real.log ((x - a) / (2 * π)) / 2 = Real.log (x / (x - a)) / 2:=by
  have h2pi:(2 * π) ≠ 0:=by positivity
  rw [Real.log_div hxpos.ne' h2pi, Real.log_div hxapos.ne' h2pi, Real.log_div hxpos.ne' hxapos.ne']
  ring
 have hratio_lb:21 / 20 * K ≤ x / (x - a):=by
  rw [le_div_iff₀ hxapos]
  have:21 / 20 * K * (x - a) ≤ 5.88 * K ^ 2:=by nlinarith
  linarith
 have hratio_ub:x / (x - a) ≤ 13 * K:=by
  rw [div_le_iff₀ hxapos]
  nlinarith
 have hlog_ratio_lb:Real.log K / 2 + 1 / 42 ≤ Real.log (x / (x - a)) / 2:=by
  have hlog_mul:Real.log (21 / 20 * K) = Real.log (21 / 20) + Real.log K:=Real.log_mul (by norm_num) hKpos.ne'
  have hlog_2120:(1 / 21:ℝ) ≤ Real.log (21 / 20):=by
   have h1:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 20 / 21)
   have h2:Real.log (20 / 21:ℝ) = -Real.log (21 / 20):=by
    rw [← Real.log_inv]
    norm_num
   linarith
  have hmono:=Real.log_le_log (by positivity) hratio_lb
  linarith
 have hlog_ratio_ub:Real.log (x / (x - a)) / 2 ≤ Real.log K / 2 + 2:=by
  have hlog_mul:Real.log (13 * K) = Real.log 13 + Real.log K:=Real.log_mul (by norm_num) hKpos.ne'
  have hlog_13:Real.log 13 ≤ 4:=by
   have hexp:(13:ℝ) ≤ Real.exp 4:=by
    have h4:(2 ^ 4:ℝ) ≤ (Real.exp 1) ^ 4:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
    have he4:(Real.exp 1) ^ 4 = Real.exp 4:=by
     rw [← Real.exp_nat_mul]
     norm_num
    linarith
   calc
    Real.log 13 ≤ Real.log (Real.exp 4):=Real.log_le_log (by norm_num) hexp
    _ = 4:=Real.log_exp 4
  have hmono:=Real.log_le_log (by positivity) hratio_ub
  linarith
 have hD_err:|DFn a x - Real.log (x / (x - a)) / 2| ≤ 49 / K ^ 2:=by
  unfold DFn
  have h1:=abs_sub_le_iff.mp hv1
  have h2:=abs_sub_le_iff.mp hv2
  have h49eq:1 / K ^ 2 + 48 / K ^ 2 = 49 / K ^ 2:=by ring
  rw [abs_le]
  constructor <;> linarith
 have h49:49 / K ^ 2 ≤ 1 / 42:=by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
 have hD_lb:Real.log K / 2 ≤ DFn a x:=by linarith [(abs_le.mp hD_err).1]
 have hD_ub:DFn a x ≤ Real.log K + 2:=by
  have hK70:49 / K ^ 2 ≤ Real.log K / 2:=by linarith
  linarith [(abs_le.mp hD_err).2]
 exact ⟨hxa_lb, hxa_ub, hD_lb, hD_ub⟩
lemma D_deriv_bounds_aux {K a t b x:ℝ}
  (hK:1000 ≤ K) (hK5000:5000 ≤ K)
  (ht_ge:6.25 * K ^ 2 ≤ t) (hb_le:b ≤ 6.32 * K ^ 2)
  (h2sqrt_ub:b - t ≤ 51 / 10 * K) (ha_def:a = t - K / 2)
  (hx:x ∈ Icc t b) :
  -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)):=by
 have hKpos:0 < K:=by linarith
 have hxa_lb:K / 2 ≤ x - a:=by rw [ha_def]; linarith [hx.1]
 have hxa_ub:x - a ≤ 6 * K:=by rw [ha_def]; linarith [hx.2]
 have hx_lb:6.25 * K ^ 2 ≤ x:=le_trans ht_ge hx.1
 have hx_ub:x ≤ 6.32 * K ^ 2:=le_trans hx.2 hb_le
 have hxa16:16 ≤ x - a:=by linarith
 obtain ⟨hv1_lb, hv1_ub⟩:=vd1_x_bounds hK hx_lb hx_ub
 have hd2:=vd1_approx hxa16
 have hd2_err:42 / (x - a) ^ 3 ≤ 336 / K ^ 3:=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow:(K / 2) ^ 3 ≤ (x - a) ^ 3:=pow_le_pow_left₀ (by positivity) hxa_lb 3
  have hK3:K ^ 3 ≤ 8 * (x - a) ^ 3:=by linarith [show (K / 2) ^ 3 = K ^ 3 / 8 by ring]
  linarith
 have hxa_inv_lb:1 / (12 * K) ≤ 1 / (2 * (x - a)):=div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have hxa_inv_ub:1 / (2 * (x - a)) ≤ 1 / K:=div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have hd_eq:deriv (DFn a) x = vd1 x - vd1 (x - a):=DFn_deriv_eq a x
 have hK_sq:1000 * K ≤ K ^ 2:=(mul_le_mul_of_nonneg_right hK hKpos.le).trans_eq (by ring)
 have hK_cu:1000 * K ^ 2 ≤ K ^ 3:=(mul_le_mul_of_nonneg_right hK (sq_nonneg K)).trans_eq (by ring)
 have hK_6:1000 ^ 2 * K ≤ K ^ 3:=le_trans ((mul_le_mul_of_nonneg_left hK_sq (by norm_num:(0:ℝ) ≤ 1000)).trans_eq' (by ring)) hK_cu
 have hD'_lb:-(1 / K) ≤ deriv (DFn a) x:=by
  have h1:336 / K ^ 3 ≤ 1 / (14 * K ^ 2):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have h5k:5000 * K ^ 2 ≤ K ^ 3:=(mul_le_mul_of_nonneg_right hK5000 (sq_nonneg K)).trans_eq (by ring)
   have h4k:336 * (14 * K ^ 2) ≤ 5000 * K ^ 2:=by
    calc
     336 * (14 * K ^ 2) = 4704 * K ^ 2:=by ring
     _ ≤ 5000 * K ^ 2:=mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg K)
   linarith
  linarith [(abs_le.mp hd2).2]
 have hD'_ub:deriv (DFn a) x ≤ -(1 / (14 * K)):=by
  have hdiff:1 / (12 * K) - 1 / (14 * K) = 1 / (84 * K):=by
   field_simp [hKpos.ne']
   ring
  have ha1:336 / K ^ 3 ≤ 1 / (200 * K):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have h1:=mul_le_mul_of_nonneg_right (by norm_num:(336 * 200:ℝ) ≤ 1000 ^ 2) hKpos.le
   linarith
  have hb1:1 / (11 * K ^ 2) ≤ 1 / (200 * K):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have h1:=mul_le_mul_of_nonneg_right (by norm_num:(200:ℝ) ≤ 11 * 1000) hKpos.le
   have h2:=mul_le_mul_of_nonneg_left hK_sq (by norm_num:(0:ℝ) ≤ 11)
   linarith
  have hc1:1 / (200 * K) + 1 / (200 * K) ≤ 1 / (84 * K):=by
   rw [show 1 / (200 * K) + 1 / (200 * K) = 1 / (100 * K) by ring]
   exact div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
  linarith [(abs_le.mp hd2).1]
 exact ⟨hD'_lb, hD'_ub⟩
lemma D_deriv2_bounds_aux {K a t b x:ℝ}
  (hK:1000 ≤ K) (ht_ge:6.25 * K ^ 2 ≤ t)
  (_h2sqrt_ub:b - t ≤ 51 / 10 * K) (ha_def:a = t - K / 2)
  (hx:x ∈ Icc t b) :
  |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2:=by
 have hKpos:0 < K:=by linarith
 have hK_sq:1000 * K ≤ K ^ 2:=(mul_le_mul_of_nonneg_right hK hKpos.le).trans_eq (by ring)
 have hK_cu:1000 * K ^ 2 ≤ K ^ 3:=(mul_le_mul_of_nonneg_right hK (sq_nonneg K)).trans_eq (by ring)
 have hxa_lb:K / 2 ≤ x - a:=by rw [ha_def]; linarith [hx.1]
 have hx_lb:6.25 * K ^ 2 ≤ x:=le_trans ht_ge hx.1
 have hx16:16 ≤ x:=by nlinarith
 have hxa16:16 ≤ x - a:=by linarith
 have hdd1:=vd2_approx hx16
 have hdd2:=vd2_approx hxa16
 have hv2_x:|vd2 x| ≤ 1 / K ^ 3:=by
  have hK4_x2:36 * K ^ 4 ≤ x ^ 2:=by
   calc
    36 * K ^ 4 = (6 * K ^ 2) ^ 2:=by ring
    _ ≤ x ^ 2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hK4:K ^ 3 ≤ K ^ 4:=by
   have h:=mul_le_mul_of_nonneg_right (by linarith:(1:ℝ) ≤ K) (pow_nonneg hKpos.le 3)
   linarith [show K * K ^ 3 = K ^ 4 by ring]
  have hx2_lb:K ^ 3 ≤ x ^ 2:=by linarith [sq_nonneg (K ^ 2)]
  have h1:1 / (2 * x ^ 2) ≤ 1 / (2 * K ^ 3):=div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
  have h2:330 / x ^ 4 ≤ 1 / (2 * K ^ 3):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hsq:K ^ 6 ≤ x ^ 4:=by
    have:=pow_le_pow_left₀ (by positivity) hx2_lb 2
    linarith [show (K ^ 3) ^ 2 = K ^ 6 by ring, show (x ^ 2) ^ 2 = x ^ 4 by ring]
   have h1000_2:(1000:ℝ) ^ 2 ≤ 1000 * K:=(mul_le_mul_of_nonneg_left hK (by norm_num:(0:ℝ) ≤ 1000)).trans_eq' (by ring)
   have hK3:(1000:ℝ) ^ 2 ≤ K ^ 3:=by linarith [sq_nonneg K]
   have hm:=(mul_le_mul_of_nonneg_right (by linarith:(660:ℝ) ≤ K ^ 3)
    (pow_nonneg hKpos.le 3)).trans_eq (by ring:K ^ 3 * K ^ 3 = K ^ 6)
   linarith
  have htri:=abs_le.mp hdd1
  have hsum:1 / (2 * K ^ 3) + 1 / (2 * K ^ 3) = 1 / K ^ 3:=by ring
  have hpos_x:0 ≤ 1 / (2 * x ^ 2):=by positivity
  rw [abs_le]
  constructor <;> linarith
 have hv2_xa:|vd2 (x - a)| ≤ 5 / (2 * K ^ 2):=by
  have h1:1 / (2 * (x - a) ^ 2) ≤ 2 / K ^ 2:=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hsq:(K / 2) ^ 2 ≤ (x - a) ^ 2:=pow_le_pow_left₀ (by positivity) hxa_lb 2
   linarith [show (K / 2) ^ 2 = K ^ 2 / 4 by ring]
  have h2:330 / (x - a) ^ 4 ≤ 1 / (2 * K ^ 2):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hpow:(K / 2) ^ 4 ≤ (x - a) ^ 4:=pow_le_pow_left₀ (by positivity) hxa_lb 4
   have hK4:1000 ^ 2 * K ^ 2 ≤ K ^ 4:=by
    have:=pow_le_pow_left₀ (by positivity) hK_sq 2
    linarith [show (1000 * K) ^ 2 = 1000 ^ 2 * K ^ 2 by ring, show (K ^ 2) ^ 2 = K ^ 4 by ring]
   have hnum:=mul_le_mul_of_nonneg_right (by norm_num:(660 * 16:ℝ) ≤ 1000 ^ 2) (sq_nonneg K)
   linarith [show (K / 2) ^ 4 = K ^ 4 / 16 by ring]
  have htri:=abs_le.mp hdd2
  have hsum:2 / K ^ 2 + 1 / (2 * K ^ 2) = 5 / (2 * K ^ 2):=by ring
  have hpos_xa:0 ≤ 1 / (2 * (x - a) ^ 2):=by positivity
  rw [abs_le]
  constructor <;> linarith
 have h1:1 / K ^ 3 ≤ 1 / (2 * K ^ 2):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [sq_nonneg K]
 have hsum:1 / (2 * K ^ 2) + 5 / (2 * K ^ 2) = 3 / K ^ 2:=by ring
 have htri:=abs_sub (vd2 x) (vd2 (x - a))
 linarith
lemma D_bounds_on_Icc {Cw t:ℝ} (hCw:1 ≤ Cw)
  (ht0:max (10 ^ 70:ℝ) (10 ^ 20 * Cw ^ 4) ≤ t) :
  let b:=t + 2 * √ t
  let K:=(⌊√ (b / (2 * π))⌋₊:ℝ)
  let a:=t - K / 2
  ∀ x ∈ Icc t b, K / 2 ≤ x - a ∧ x - a ≤ 6 * K ∧ Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧ -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) ∧ |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2:=by
 intro b K a x hx
 obtain ⟨hK34, _, hlogK, _, _, ht_ge, _, hb_le, _, h2sqrt_ub⟩:=params_basic hCw ht0
 have hb_sub:b - t ≤ 51 / 10 * K:=by
  dsimp [b]
  linarith
 obtain ⟨h1, h2, h3, h4⟩:=D_val_bounds_aux (le_trans (by norm_num) hK34) hlogK ht_ge hb_le hb_sub rfl hx
 obtain ⟨h5, h6⟩:=D_deriv_bounds_aux (le_trans (by norm_num) hK34) (le_trans (by norm_num) hK34)
  ht_ge hb_le hb_sub rfl hx
 have h7:=D_deriv2_bounds_aux (le_trans (by norm_num) hK34) ht_ge hb_sub rfl hx
 exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
def G1 (t b x:ℝ):ℝ :=
 deriv smoothTransition (x - t) * smoothTransition (b - x) -
  smoothTransition (x - t) * deriv smoothTransition (b - x)
def G2 (t b x:ℝ):ℝ :=
 deriv (deriv smoothTransition) (x - t) * smoothTransition (b - x) -
  2 * deriv smoothTransition (x - t) * deriv smoothTransition (b - x) +
  smoothTransition (x - t) * deriv (deriv smoothTransition) (b - x)
lemma smoothTransition_deriv2_bounds :
  ∃ C1 C2:ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
   (∀ y:ℝ, |deriv smoothTransition y| ≤ C1) ∧
   (∀ y:ℝ, |deriv (deriv smoothTransition) y| ≤ C2) ∧
   (∀ y:ℝ, y ≤ 0 ∨ 1 ≤ y → deriv smoothTransition y = 0 ∧ deriv (deriv smoothTransition) y = 0):=by
 have hcd2:ContDiff ℝ 2 smoothTransition:=smoothTransition.contDiff (n:=2)
 have hcd1:ContDiff ℝ 1 (deriv smoothTransition):=(contDiff_succ_iff_deriv.mp hcd2).2.2
 have hc1:Continuous (deriv smoothTransition):=hcd1.continuous
 have hc2:Continuous (deriv (deriv smoothTransition)):=hcd1.continuous_deriv (by norm_num)
 have hcomp:IsCompact (Icc (0:ℝ) 1):=isCompact_Icc
 obtain ⟨x1, -, hx1⟩:=hcomp.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hc1.abs.continuousOn
 obtain ⟨x2, -, hx2⟩:=hcomp.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hc2.abs.continuousOn
 refine ⟨max 1 |deriv smoothTransition x1|, max 1 |deriv (deriv smoothTransition) x2|,
  le_max_left _ _, le_max_left _ _, ?_, ?_, ?_⟩
 ·
  intro y
  by_cases hy0:y < 0
  ·
   have hev:smoothTransition =ᶠ[𝓝 y] fun _ => (0:ℝ):=by
    filter_upwards [eventually_lt_nhds hy0] with z hz
    exact smoothTransition.zero_of_nonpos hz.le
   rw [hev.deriv_eq, deriv_const]; simp
  ·
   by_cases hy1:1 < y
   ·
    have hev:smoothTransition =ᶠ[𝓝 y] fun _ => (1:ℝ):=by
     filter_upwards [eventually_gt_nhds hy1] with z hz
     exact smoothTransition.one_of_one_le hz.le
    rw [hev.deriv_eq, deriv_const]; simp
   · exact (hx1 ⟨not_lt.mp hy0, not_lt.mp hy1⟩).trans (le_max_right _ _)
 ·
  intro y
  by_cases hy0:y < 0
  ·
   have hev:deriv smoothTransition =ᶠ[𝓝 y] fun _ => (0:ℝ):=by
    filter_upwards [eventually_lt_nhds hy0] with z hz
    have h0:smoothTransition =ᶠ[𝓝 z] fun _ => (0:ℝ):=by
     filter_upwards [eventually_lt_nhds hz] with w hw
     exact smoothTransition.zero_of_nonpos hw.le
    rw [h0.deriv_eq, deriv_const]
   rw [hev.deriv_eq, deriv_const]; simp
  ·
   by_cases hy1:1 < y
   ·
    have hev:deriv smoothTransition =ᶠ[𝓝 y] fun _ => (0:ℝ):=by
     filter_upwards [eventually_gt_nhds hy1] with z hz
     have h1:smoothTransition =ᶠ[𝓝 z] fun _ => (1:ℝ):=by
      filter_upwards [eventually_gt_nhds hz] with w hw
      exact smoothTransition.one_of_one_le hw.le
     rw [h1.deriv_eq, deriv_const]
    rw [hev.deriv_eq, deriv_const]; simp
   · exact (hx2 ⟨not_lt.mp hy0, not_lt.mp hy1⟩).trans (le_max_right _ _)
 ·
  have hleft1:∀ y < 0, deriv smoothTransition y = 0:=fun y hy => by
   have hev:smoothTransition =ᶠ[𝓝 y] fun _ => (0:ℝ):=by
    filter_upwards [eventually_lt_nhds hy] with z hz
    exact smoothTransition.zero_of_nonpos hz.le
   rw [hev.deriv_eq, deriv_const]
  have hright1:∀ y, 1 < y → deriv smoothTransition y = 0:=fun y hy => by
   have hev:smoothTransition =ᶠ[𝓝 y] fun _ => (1:ℝ):=by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact smoothTransition.one_of_one_le hz.le
   rw [hev.deriv_eq, deriv_const]
  have hleft2:∀ y < 0, deriv (deriv smoothTransition) y = 0:=fun y hy => by
   have hev:deriv smoothTransition =ᶠ[𝓝 y] fun _ => (0:ℝ):=by
    filter_upwards [eventually_lt_nhds hy] with z hz
    exact hleft1 z hz
   rw [hev.deriv_eq, deriv_const]
  have hright2:∀ y, 1 < y → deriv (deriv smoothTransition) y = 0:=fun y hy => by
   have hev:deriv smoothTransition =ᶠ[𝓝 y] fun _ => (0:ℝ):=by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact hright1 z hz
   rw [hev.deriv_eq, deriv_const]
  have hzero1:deriv smoothTransition 0 = 0:=by
   have heq:∀ᶠ y in 𝓝[<] (0:ℝ), 0 = deriv smoothTransition y :=
    eventually_nhdsWithin_of_forall fun y hy => (hleft1 y hy).symm
   exact tendsto_nhds_unique (hc1.continuousAt.continuousWithinAt) (tendsto_const_nhds.congr' heq)
  have hone1:deriv smoothTransition 1 = 0:=by
   have heq:∀ᶠ y in 𝓝[>] (1:ℝ), 0 = deriv smoothTransition y :=
    eventually_nhdsWithin_of_forall fun y hy => (hright1 y hy).symm
   exact tendsto_nhds_unique (hc1.continuousAt.continuousWithinAt) (tendsto_const_nhds.congr' heq)
  have hzero2:deriv (deriv smoothTransition) 0 = 0:=by
   have heq:∀ᶠ y in 𝓝[<] (0:ℝ), 0 = deriv (deriv smoothTransition) y :=
    eventually_nhdsWithin_of_forall fun y hy => (hleft2 y hy).symm
   exact tendsto_nhds_unique (hc2.continuousAt.continuousWithinAt) (tendsto_const_nhds.congr' heq)
  have hone2:deriv (deriv smoothTransition) 1 = 0:=by
   have heq:∀ᶠ y in 𝓝[>] (1:ℝ), 0 = deriv (deriv smoothTransition) y :=
    eventually_nhdsWithin_of_forall fun y hy => (hright2 y hy).symm
   exact tendsto_nhds_unique (hc2.continuousAt.continuousWithinAt) (tendsto_const_nhds.congr' heq)
  intro y hy
  rcases hy with hy0 | hy1
  ·
   rcases lt_or_eq_of_le hy0 with hlt | rfl
   · exact ⟨hleft1 y hlt, hleft2 y hlt⟩
   · exact ⟨hzero1, hzero2⟩
  ·
   rcases lt_or_eq_of_le hy1 with hlt | rfl
   · exact ⟨hright1 y hlt, hright2 y hlt⟩
   · exact ⟨hone1, hone2⟩
lemma G1_hasDerivAt (t b x:ℝ):HasDerivAt (GFn t b) (G1 t b x) x:=by simpa [G1] using (GFn_hasDerivAt (t:=t) (b:=b) (x:=x))
lemma G2_hasDerivAt (t b x:ℝ):HasDerivAt (G1 t b) (G2 t b x) x:=by
 have hcd2:ContDiff ℝ 2 smoothTransition:=smoothTransition.contDiff (n:=2)
 have hcd1:ContDiff ℝ 1 (deriv smoothTransition):=(contDiff_succ_iff_deriv.mp hcd2).2.2
 have hd1:Differentiable ℝ smoothTransition:=hcd2.differentiable (by norm_num)
 have hd2:Differentiable ℝ (deriv smoothTransition):=hcd1.differentiable (by norm_num)
 have hs1:HasDerivAt (fun y:ℝ => y - t) 1 x:=(hasDerivAt_id' x).sub_const t
 have hs2:HasDerivAt (fun y:ℝ => b - y) (-1) x:=((hasDerivAt_const x b).sub (hasDerivAt_id' x)).congr_deriv (by ring)
 have ha:=(hd2 (x - t)).hasDerivAt.comp (x:=x) (h:=fun y => y - t) hs1
 have hb:=(hd1 (b - x)).hasDerivAt.comp (x:=x) (h:=fun y => b - y) hs2
 have hc:=(hd1 (x - t)).hasDerivAt.comp (x:=x) (h:=fun y => y - t) hs1
 have hd:=(hd2 (b - x)).hasDerivAt.comp (x:=x) (h:=fun y => b - y) hs2
 have hsub:=(ha.mul hb).sub (hc.mul hd)
 exact hsub.congr_deriv (by unfold G2; simp only [Function.comp_apply]; ring)
lemma G1_continuous (t b:ℝ):Continuous (G1 t b) :=
 continuous_iff_continuousAt.mpr fun x => (G2_hasDerivAt t b x).continuousAt
lemma G2_continuous (t b:ℝ):Continuous (G2 t b):=by
 have hcd2:ContDiff ℝ 2 smoothTransition:=smoothTransition.contDiff (n:=2)
 have hcd1:ContDiff ℝ 1 (deriv smoothTransition):=(contDiff_succ_iff_deriv.mp hcd2).2.2
 have hc0:Continuous smoothTransition:=hcd2.continuous
 have hc1:Continuous (deriv smoothTransition):=hcd1.continuous
 have hc2:Continuous (deriv (deriv smoothTransition)):=hcd1.continuous_deriv (by norm_num)
 unfold G2
 fun_prop
lemma G1_G2_props {t b C1 C2:ℝ} (hC1:1 ≤ C1) (hC2:1 ≤ C2)
  (hbd1:∀ y:ℝ, |deriv smoothTransition y| ≤ C1)
  (hbd2:∀ y:ℝ, |deriv (deriv smoothTransition) y| ≤ C2)
  (hzero:∀ y:ℝ, y ≤ 0 ∨ 1 ≤ y → deriv smoothTransition y = 0 ∧ deriv (deriv smoothTransition) y = 0) :
  GFn t b t = 0 ∧ GFn t b b = 0 ∧ G1 t b t = 0 ∧ G1 t b b = 0 ∧
   (∀ x:ℝ, |G1 t b x| ≤ 2 * C1 ∧ |G2 t b x| ≤ 2 * C2 + 2 * C1 ^ 2) ∧
   (∀ x ∈ Icc (t + 1) (b - 1), GFn t b x = 1 ∧ G1 t b x = 0 ∧ G2 t b x = 0):=by
 have htG:GFn t b t = 0:=by unfold GFn; rw [sub_self, smoothTransition.zero, zero_mul]
 have hbG:GFn t b b = 0:=by unfold GFn; rw [sub_self, smoothTransition.zero, mul_zero]
 have hz0:=(hzero 0 (Or.inl le_rfl)).1
 have htG1:G1 t b t = 0:=by unfold G1; rw [sub_self, smoothTransition.zero, hz0]; ring
 have hbG1:G1 t b b = 0:=by unfold G1; rw [sub_self, smoothTransition.zero, hz0]; ring
 have hglob:∀ x:ℝ, |G1 t b x| ≤ 2 * C1 ∧ |G2 t b x| ≤ 2 * C2 + 2 * C1 ^ 2:=fun x => by
  have hwn1:=smoothTransition.nonneg (x - t)
  have hwl1:=smoothTransition.le_one (x - t)
  have hwn2:=smoothTransition.nonneg (b - x)
  have hwl2:=smoothTransition.le_one (b - x)
  have ha1:=hbd1 (x - t); have ha2:=hbd1 (b - x)
  have hb1:=hbd2 (x - t); have hb2:=hbd2 (b - x)
  have hw1_abs:|smoothTransition (x - t)| ≤ 1:=abs_le.mpr ⟨by linarith, hwl1⟩
  have hw2_abs:|smoothTransition (b - x)| ≤ 1:=abs_le.mpr ⟨by linarith, hwl2⟩
  constructor
  ·
   unfold G1
   have htri:=abs_sub (deriv smoothTransition (x - t) * smoothTransition (b - x))
    (smoothTransition (x - t) * deriv smoothTransition (b - x))
   rw [abs_mul, abs_mul] at htri
   have hp1:|deriv smoothTransition (x - t)| * |smoothTransition (b - x)| ≤ C1 * 1 :=
    mul_le_mul ha1 hw2_abs (abs_nonneg _) (by linarith)
   have hp2:|smoothTransition (x - t)| * |deriv smoothTransition (b - x)| ≤ 1 * C1 :=
    mul_le_mul hw1_abs ha2 (abs_nonneg _) (by positivity)
   linarith
  ·
   unfold G2
   have h1:=abs_add_le (deriv (deriv smoothTransition) (x - t) * smoothTransition (b - x) -
    2 * deriv smoothTransition (x - t) * deriv smoothTransition (b - x))
    (smoothTransition (x - t) * deriv (deriv smoothTransition) (b - x))
   have h2:=abs_sub (deriv (deriv smoothTransition) (x - t) * smoothTransition (b - x))
    (2 * deriv smoothTransition (x - t) * deriv smoothTransition (b - x))
   rw [abs_mul] at h1
   rw [abs_mul, abs_mul, abs_mul, show |(2:ℝ)| = 2 by norm_num] at h2
   have hp1:|deriv (deriv smoothTransition) (x - t)| * |smoothTransition (b - x)| ≤ C2 * 1 :=
    mul_le_mul hb1 hw2_abs (abs_nonneg _) (by linarith)
   have hp2:2 * |deriv smoothTransition (x - t)| * |deriv smoothTransition (b - x)| ≤ 2 * C1 * C1:=by
    have:=mul_le_mul ha1 ha2 (abs_nonneg _) (by linarith)
    linarith
   have hp3:|smoothTransition (x - t)| * |deriv (deriv smoothTransition) (b - x)| ≤ 1 * C2 :=
    mul_le_mul hw1_abs hb2 (abs_nonneg _) (by positivity)
   linarith
 have hint:∀ x ∈ Icc (t + 1) (b - 1), GFn t b x = 1 ∧ G1 t b x = 0 ∧ G2 t b x = 0:=fun x hx => by
  have hx1:1 ≤ x - t:=by linarith [hx.1]
  have hx2:1 ≤ b - x:=by linarith [hx.2]
  have hz1:=hzero (x - t) (Or.inr hx1)
  have hz2:=hzero (b - x) (Or.inr hx2)
  refine ⟨GFn_eq_one hx.1 hx.2, ?_, ?_⟩
  · unfold G1; rw [hz1.1, hz2.1]; ring
  · unfold G2; rw [hz1.1, hz1.2, hz2.1, hz2.2]; ring
 exact ⟨htG, hbG, htG1, hbG1, hglob, hint⟩
lemma D_diff_le_six {K a t b x:ℝ} (hK:1000 ≤ K) (ha_def:a = t - K / 2)
  (htb:5 * K ≤ b - t) (h2sqrt_ub:b - t ≤ 51 / 10 * K) (hx:x ∈ Icc t b)
  (hD':∀ y ∈ Icc t b, |deriv (DFn a) y| ≤ 1 / K) :
  |DFn a (a + 3 * K) - DFn a x| ≤ 6:=by
 have hKpos:0 < K:=by linarith
 have htb_le:t ≤ b:=by linarith
 have hx0:a + 3 * K ∈ Icc t b:=by
  rw [ha_def]
  constructor <;> linarith
 have hconv:Convex ℝ (uIcc x (a + 3 * K)):=convex_uIcc _ _
 have hderiv:∀ y ∈ uIcc x (a + 3 * K), HasDerivWithinAt (DFn a) (deriv (DFn a) y) (uIcc x (a + 3 * K)) y:=fun y _ => by
  have hd:=DFn_hasDerivAt a y
  rw [← DFn_deriv_eq a y] at hd
  exact hd.hasDerivWithinAt
 have hbd:∀ y ∈ uIcc x (a + 3 * K), ‖deriv (DFn a) y‖ ≤ 1 / K:=fun y hy => by
  have hy_tb:y ∈ Icc t b:=(uIcc_subset_Icc hx hx0) hy
  simpa [norm_eq_abs] using hD' y hy_tb
 have hmvt:=hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd right_mem_uIcc left_mem_uIcc
 rw [norm_eq_abs, norm_eq_abs, abs_sub_comm, abs_sub_comm x (a + 3 * K)] at hmvt
 have hlen:|(a + 3 * K) - x| ≤ 51 / 10 * K:=by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hx0.1, hx0.2]
 calc
  |DFn a (a + 3 * K) - DFn a x| ≤ (1 / K) * |(a + 3 * K) - x|:=hmvt
  _ ≤ (1 / K) * (51 / 10 * K):=mul_le_mul_of_nonneg_left hlen (by positivity)
  _ = 51 / 10:=by field_simp [hKpos.ne']
  _ ≤ 6:=by norm_num
def ψFn (a L s:ℝ) (m:ℤ) (x:ℝ):ℝ:=(L + s) * x - 2 * (m:ℝ) * ΘFn a x
def ψd1 (a L s:ℝ) (m:ℤ) (x:ℝ):ℝ:=(L + s) - 2 * (m:ℝ) * DFn a x
def ψd2 (a:ℝ) (m:ℤ) (x:ℝ):ℝ:=-2 * (m:ℝ) * deriv (DFn a) x
def ψd3 (a:ℝ) (m:ℤ) (x:ℝ):ℝ:=-2 * (m:ℝ) * (vd2 x - vd2 (x - a))
lemma ψFn_hasDerivAt (a L s:ℝ) (m:ℤ) (x:ℝ):HasDerivAt (ψFn a L s m) (ψd1 a L s m x) x:=by
 have h1:HasDerivAt (fun y => (L + s) * y) (L + s) x:=((hasDerivAt_id' x).const_mul (L + s)).congr_deriv (by ring)
 have h2:=(ΘFn_hasDerivAt a x).const_mul (2 * (m:ℝ))
 exact (h1.sub h2).congr_deriv (by unfold ψd1; ring)
lemma ψd1_hasDerivAt (a L s:ℝ) (m:ℤ) (x:ℝ):HasDerivAt (ψd1 a L s m) (ψd2 a m x) x:=by
 have h1:=hasDerivAt_const x (L + s)
 have hd:=DFn_hasDerivAt a x
 rw [← DFn_deriv_eq a x] at hd
 have h2:=hd.const_mul (2 * (m:ℝ))
 exact (h1.sub h2).congr_deriv (by unfold ψd2; ring)
lemma ψd2_hasDerivAt (a:ℝ) (m:ℤ) (x:ℝ):HasDerivAt (ψd2 a m) (ψd3 a m x) x :=
 ((DFn_deriv_hasDerivAt a x).const_mul (-2 * (m:ℝ))).congr_deriv (by unfold ψd3; ring)
lemma ψd1_continuous (a L s:ℝ) (m:ℤ):Continuous (ψd1 a L s m) :=
 continuous_iff_continuousAt.mpr fun x => (ψd1_hasDerivAt a L s m x).continuousAt
lemma ψd2_continuous (a:ℝ) (m:ℤ):Continuous (ψd2 a m) :=
 continuous_iff_continuousAt.mpr fun x => (ψd2_hasDerivAt a m x).continuousAt
lemma ψ_deriv_bounds {K a L s x:ℝ} {m:ℤ} (hm:m ≠ 2)
  (hK:1000 ≤ K) (hlogK:70 ≤ Real.log K)
  (hL:L = 4 * DFn a (a + 3 * K)) (hs:|s| ≤ 1 / 2)
  (hD_diff:|DFn a (a + 3 * K) - DFn a x| ≤ 6)
  (hD_lb:Real.log K / 2 ≤ DFn a x)
  (hD'_abs:|deriv (DFn a) x| ≤ 1 / K)
  (hD''_abs:|vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2) :
  let k:=|(m:ℝ) - 2|
  1 ≤ k ∧ (1 / 2) * k * Real.log K ≤ |ψd1 a L s m x| ∧ |ψd2 a m x| ≤ 6 * k / K ∧ |ψd3 a m x| ≤ 18 * k / K ^ 2:=by
 intro k
 have hm_int:(m - 2:ℤ) ≠ 0:=sub_ne_zero.mpr hm
 have hk_ge1:1 ≤ k:=by
  have h1:(1:ℤ) ≤ |m - 2|:=Int.one_le_abs hm_int
  have h2:(1:ℝ) ≤ ((|m - 2|:ℤ):ℝ):=by exact_mod_cast h1
  simpa [k] using h2
 have hm_le:|(m:ℝ)| ≤ 3 * k:=by
  have h1:|(m:ℝ)| ≤ |(m:ℝ) - 2| + 2:=by
   have:=abs_add_le ((m:ℝ) - 2) 2
   simpa using this
  linarith
 have hKpos:0 < K:=by linarith
 have hψ1_lb:(1 / 2) * k * Real.log K ≤ |ψd1 a L s m x|:=by
  have hsplit:ψd1 a L s m x = (4 - 2 * (m:ℝ)) * DFn a x + (4 * (DFn a (a + 3 * K) - DFn a x) + s):=by unfold ψd1; rw [hL]; ring
  have htri:|4 - 2 * (m:ℝ)| * |DFn a x| - |4 * (DFn a (a + 3 * K) - DFn a x) + s| ≤ |ψd1 a L s m x|:=by
   have h1:=abs_sub_abs_le_abs_sub ((4 - 2 * (m:ℝ)) * DFn a x) (-(4 * (DFn a (a + 3 * K) - DFn a x) + s))
   rw [sub_neg_eq_add, ← hsplit, abs_neg, abs_mul] at h1
   linarith
  have hmain:k * Real.log K ≤ |4 - 2 * (m:ℝ)| * |DFn a x|:=by
   have h42:|4 - 2 * (m:ℝ)| = 2 * k:=by rw [show 4 - 2 * (m:ℝ) = (-2) * ((m:ℝ) - 2) by ring, abs_mul, show |(-2:ℝ)| = 2 by norm_num]
   have hDnn:0 ≤ DFn a x:=by linarith
   rw [h42, abs_of_nonneg hDnn]
   calc
    k * Real.log K = (2 * k) * (Real.log K / 2):=by ring
    _ ≤ (2 * k) * DFn a x:=mul_le_mul_of_nonneg_left hD_lb (by positivity)
  have herr:|4 * (DFn a (a + 3 * K) - DFn a x) + s| ≤ 25:=by
   have h1:=abs_add_le (4 * (DFn a (a + 3 * K) - DFn a x)) s
   rw [abs_mul, show |(4:ℝ)| = 4 by norm_num] at h1
   linarith
  have h25:25 ≤ (1 / 2) * k * Real.log K:=by nlinarith
  linarith
 have hψ2_bd:|ψd2 a m x| ≤ 6 * k / K:=by
  unfold ψd2
  rw [abs_mul, abs_mul, show |(-2:ℝ)| = 2 by norm_num]
  calc
   2 * |(m:ℝ)| * |deriv (DFn a) x| ≤ 2 * (3 * k) * (1 / K) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hD'_abs (abs_nonneg _) (by positivity)
   _ = 6 * k / K:=by ring
 have hψ3_bd:|ψd3 a m x| ≤ 18 * k / K ^ 2:=by
  unfold ψd3
  rw [abs_mul, abs_mul, show |(-2:ℝ)| = 2 by norm_num]
  calc
   2 * |(m:ℝ)| * |vd2 x - vd2 (x - a)| ≤ 2 * (3 * k) * (3 / K ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hD''_abs (abs_nonneg _) (by positivity)
   _ = 18 * k / K ^ 2:=by ring
 exact ⟨hk_ge1, hψ1_lb, hψ2_bd, hψ3_bd⟩
lemma vd2_continuous:Continuous vd2:=by
 have hs3:Continuous (fun x:ℝ => sRem3 (zFn x)):=by
  rw [continuous_iff_continuousAt]
  intro x
  have hana:AnalyticOnNhd ℂ sRem3 slitPlane:=analyticOnNhd_stirlingRemainder.deriv.deriv.deriv
  have h1:ContinuousAt sRem3 (zFn x):=(hana (zFn x) (zFn_mem_slitPlane x)).continuousAt
  have h2:ContinuousAt zFn x:=(zFn_hasDerivAt x).continuousAt
  exact h1.comp h2
 have hc1:Continuous (fun x:ℝ => (1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2)) :=
  (continuous_const.sub (continuous_pow 2)).div
   (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow 2))
   (fun x => ne_of_gt (by positivity:(0:ℝ) < 2 * (1 / 4 + x ^ 2) ^ 2))
 have hc2:Continuous (fun x:ℝ => (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3)) :=
  (continuous_const.sub (continuous_const.mul (continuous_pow 2))).div
   (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow 3))
   (fun x => ne_of_gt (by positivity:(0:ℝ) < 2 * (1 / 4 + x ^ 2) ^ 3))
 have hc3:Continuous (fun x:ℝ => (sRem3 (zFn x)).re / 8) :=
  (Complex.continuous_re.comp hs3).div_const 8
 exact (hc1.add hc2).sub hc3
lemma Q1'_bd_pure {C1 C2 K logK k Gv G1v G2v Dv D1v D2v ψ1 ψ2 ψ3:ℝ}
  (hK:10 ^ 34 ≤ K) (hlogK:70 ≤ logK) (hC1:1 ≤ C1) (hC2:1 ≤ C2) (hk:1 ≤ k)
  (hG:0 ≤ Gv ∧ Gv ≤ 1) (hG1:|G1v| ≤ 2 * C1) (hG2:|G2v| ≤ 2 * C2 + 2 * C1 ^ 2)
  (hD:0 ≤ Dv ∧ Dv ≤ 2 * logK) (hD1:|D1v| ≤ 1 / K) (hD2:|D2v| ≤ 3 / K ^ 2)
  (hψ1:(1 / 2) * k * logK ≤ |ψ1|) (hψ2:|ψ2| ≤ 6 * k / K) (hψ3:|ψ3| ≤ 18 * k / K ^ 2) :
  let NA:=G1v * Dv + Gv * D1v
  let NA':=G2v * Dv + 2 * G1v * D1v + Gv * D2v
  let NB:=Gv * Dv * ψ2
  let NB':=NA * ψ2 + Gv * Dv * ψ3
  |(NA' / ψ1 ^ 2 - 2 * NA * ψ2 / ψ1 ^ 3) - (NB' / ψ1 ^ 3 - 3 * NB * ψ2 / ψ1 ^ 4)| ≤
   (2 * C2 + 2 * C1 ^ 2 + 4 * C1 + 4) / k ^ 2:=by
 intro NA NA' NB NB'
 have hKpos:0 < K:=by positivity
 have hK100:100 ≤ K:=le_trans (by norm_num) hK
 have hlog_pos:0 < logK:=by linarith
 have hk_pos:0 < k:=by linarith
 have hNA_abs:|NA| ≤ (4 * C1 + 1) * logK:=by
  dsimp [NA]
  have htri:=abs_add_le (G1v * Dv) (Gv * D1v)
  rw [abs_mul, abs_mul, abs_of_nonneg hD.1, abs_of_nonneg hG.1] at htri
  have p1:|G1v| * Dv ≤ (2 * C1) * (2 * logK):=mul_le_mul hG1 hD.2 hD.1 (by positivity)
  have p2:Gv * |D1v| ≤ 1 * (1 / K):=mul_le_mul hG.2 hD1 (abs_nonneg _) (by positivity)
  have h1K:1 / K ≤ logK:=(div_le_one_of_le₀ (by linarith) hKpos.le).trans (by linarith)
  linarith
 have hNA'_abs:|NA'| ≤ (4 * C2 + 4 * C1 ^ 2 + 4 * C1 + 3) * logK:=by
  dsimp [NA']
  have h1:=abs_add_le (G2v * Dv + 2 * G1v * D1v) (Gv * D2v)
  have h2:=abs_add_le (G2v * Dv) (2 * G1v * D1v)
  rw [abs_mul, abs_of_nonneg hG.1] at h1
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hD.1, show |(2:ℝ)| = 2 by norm_num] at h2
  have p1:|G2v| * Dv ≤ (2 * C2 + 2 * C1 ^ 2) * (2 * logK):=mul_le_mul hG2 hD.2 hD.1 (by positivity)
  have p2:2 * |G1v| * |D1v| ≤ 4 * C1 * (1 / K):=by have:=mul_le_mul hG1 hD1 (abs_nonneg _) (by positivity); linarith
  have p3:Gv * |D2v| ≤ 1 * (3 / K ^ 2):=mul_le_mul hG.2 hD2 (abs_nonneg _) (by positivity)
  have h1K:1 / K ≤ logK:=(div_le_one_of_le₀ (by linarith) hKpos.le).trans (by linarith)
  have h3K:3 / K ^ 2 ≤ 3 * logK:=by
   have:3 / K ^ 2 ≤ 3:=by rw [div_le_iff₀ (by positivity)]; nlinarith
   linarith
  have p2b:4 * C1 * (1 / K) ≤ 4 * C1 * logK:=by have:=mul_le_mul_of_nonneg_left h1K (by positivity:0 ≤ 4 * C1); linarith
  linarith
 have hψ1_sq:k ^ 2 * logK ^ 2 / 4 ≤ |ψ1| ^ 2:=by linarith [pow_le_pow_left₀ (by positivity) hψ1 2]
 have hψ1_cu:k ^ 3 * logK ^ 3 / 8 ≤ |ψ1| ^ 3:=by linarith [pow_le_pow_left₀ (by positivity) hψ1 3]
 have hψ1_4:k ^ 4 * logK ^ 4 / 16 ≤ |ψ1| ^ 4:=by linarith [pow_le_pow_left₀ (by positivity) hψ1 4]
 have ht1:|NA' / ψ1 ^ 2| ≤ (2 * C2 + 2 * C1 ^ 2 + 2 * C1 + 1) / k ^ 2:=by
  rw [abs_div, abs_pow]
  calc
   |NA'| / |ψ1| ^ 2 ≤ ((4 * C2 + 4 * C1 ^ 2 + 4 * C1 + 3) * logK) / (k ^ 2 * logK ^ 2 / 4) :=
    div_le_div₀ (by positivity) hNA'_abs (by positivity) hψ1_sq
   _ = (4 * (4 * C2 + 4 * C1 ^ 2 + 4 * C1 + 3) / logK) / k ^ 2:=by field_simp [hk_pos.ne', hlog_pos.ne']
   _ ≤ (2 * C2 + 2 * C1 ^ 2 + 2 * C1 + 1) / k ^ 2:=by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hlog_pos]; nlinarith
 have hNB_abs:|NB| ≤ 12 * k * logK / K:=by
  dsimp [NB]; rw [abs_mul, abs_mul, abs_of_nonneg hG.1, abs_of_nonneg hD.1]
  have p1:Gv * Dv ≤ 1 * (2 * logK):=mul_le_mul hG.2 hD.2 hD.1 (by positivity)
  have p2:=mul_le_mul p1 hψ2 (abs_nonneg _) (by positivity)
  linarith [show 1 * (2 * logK) * (6 * k / K) = 12 * k * logK / K by ring]
 have hNB'_abs:|NB'| ≤ (24 * C1 + 42) * k * logK / K:=by
  dsimp [NB']; have h1:=abs_add_le (NA * ψ2) (Gv * Dv * ψ3)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG.1, abs_of_nonneg hD.1] at h1
  have p1:|NA| * |ψ2| ≤ ((4 * C1 + 1) * logK) * (6 * k / K):=mul_le_mul hNA_abs hψ2 (abs_nonneg _) (by positivity)
  have p2:Gv * Dv * |ψ3| ≤ (1 * (2 * logK)) * (18 * k / K ^ 2) :=
   mul_le_mul (mul_le_mul hG.2 hD.2 hD.1 (by positivity)) hψ3 (abs_nonneg _) (by positivity)
  have hK36:36 * k * logK / K ^ 2 ≤ 36 * k * logK / K:=div_le_div_of_nonneg_left (by positivity) hKpos (by nlinarith only [hK100])
  have hsum_nb:((4 * C1 + 1) * logK) * (6 * k / K) + 36 * k * logK / K = (24 * C1 + 42) * k * logK / K:=by ring
  linarith [hsum_nb, show 1 * (2 * logK) * (18 * k / K ^ 2) = 36 * k * logK / K ^ 2 by ring]
 have ht2:|2 * NA * ψ2 / ψ1 ^ 3| ≤ (C1 + 1) / k ^ 2:=by
  rw [abs_div, abs_pow, abs_mul, abs_mul, show |(2:ℝ)| = 2 by norm_num]
  have hnum:2 * |NA| * |ψ2| ≤ 12 * (4 * C1 + 1) * k * logK / K:=by
   have:=mul_le_mul hNA_abs hψ2 (abs_nonneg _) (by positivity)
   linarith [show 2 * ((4 * C1 + 1) * logK) * (6 * k / K) = 12 * (4 * C1 + 1) * k * logK / K by ring]
  calc
   2 * |NA| * |ψ2| / |ψ1| ^ 3 ≤ (12 * (4 * C1 + 1) * k * logK / K) / (k ^ 3 * logK ^ 3 / 8) :=
    div_le_div₀ (by positivity) hnum (by positivity) hψ1_cu
   _ = (96 * (4 * C1 + 1) / (K * logK ^ 2)) / k ^ 2:=by field_simp [hk_pos.ne', hKpos.ne', hlog_pos.ne']; ring
   _ ≤ (C1 + 1) / k ^ 2:=by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hKL:384 ≤ K * logK ^ 2:=by nlinarith only [hK100, hlogK]
    nlinarith only [hC1, hKL]
 have ht3:|NB' / ψ1 ^ 3| ≤ (C1 + 1) / k ^ 2:=by
  rw [abs_div, abs_pow]
  calc
   |NB'| / |ψ1| ^ 3 ≤ ((24 * C1 + 42) * k * logK / K) / (k ^ 3 * logK ^ 3 / 8) :=
    div_le_div₀ (by positivity) hNB'_abs (by positivity) hψ1_cu
   _ = (8 * (24 * C1 + 42) / (K * logK ^ 2)) / k ^ 2:=by field_simp [hk_pos.ne', hKpos.ne', hlog_pos.ne']
   _ ≤ (C1 + 1) / k ^ 2:=by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hKL:336 ≤ K * logK ^ 2:=by nlinarith only [hK100, hlogK]
    nlinarith only [hC1, hKL]
 have ht4:|3 * NB * ψ2 / ψ1 ^ 4| ≤ 1 / k ^ 2:=by
  rw [abs_div, abs_pow, abs_mul, abs_mul, show |(3:ℝ)| = 3 by norm_num]
  have hnum:3 * |NB| * |ψ2| ≤ 216 * k ^ 2 * logK / K ^ 2:=by
   have:=mul_le_mul hNB_abs hψ2 (abs_nonneg _) (by positivity)
   linarith [show 3 * (12 * k * logK / K) * (6 * k / K) = 216 * k ^ 2 * logK / K ^ 2 by ring]
  calc
   3 * |NB| * |ψ2| / |ψ1| ^ 4 ≤ (216 * k ^ 2 * logK / K ^ 2) / (k ^ 4 * logK ^ 4 / 16) :=
    div_le_div₀ (by positivity) hnum (by positivity) hψ1_4
   _ = (3456 / (K ^ 2 * logK ^ 3)) / k ^ 2:=by field_simp [hk_pos.ne', hKpos.ne', hlog_pos.ne']; ring
   _ ≤ 1 / k ^ 2:=by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_one (by positivity)]
    have hL2:(4900:ℝ) ≤ logK ^ 2:=by nlinarith only [hlogK]
    have hKL2:(10000:ℝ) ≤ K * logK ^ 2:=by nlinarith only [hK100, hL2]
    have hKL3:(10000:ℝ) ≤ K * logK ^ 3:=by nlinarith only [hKL2, hlogK]
    nlinarith only [hKL3, hK100]
 have htri1:=abs_sub (NA' / ψ1 ^ 2 - 2 * NA * ψ2 / ψ1 ^ 3) (NB' / ψ1 ^ 3 - 3 * NB * ψ2 / ψ1 ^ 4)
 have htri2:=abs_sub (NA' / ψ1 ^ 2) (2 * NA * ψ2 / ψ1 ^ 3)
 have htri3:=abs_sub (NB' / ψ1 ^ 3) (3 * NB * ψ2 / ψ1 ^ 4)
 have hsum_fin:(2 * C2 + 2 * C1 ^ 2 + 2 * C1 + 1) / k ^ 2 + (C1 + 1) / k ^ 2 + ((C1 + 1) / k ^ 2 + 1 / k ^ 2) =
   (2 * C2 + 2 * C1 ^ 2 + 4 * C1 + 4) / k ^ 2:=by ring
 linarith
lemma Q1'_int_pure {K logK k Dv D1v D2v ψ1 ψ2 ψ3:ℝ}
  (hK:10 ^ 34 ≤ K) (hlogK:70 ≤ logK) (hk:1 ≤ k)
  (hD:0 ≤ Dv ∧ Dv ≤ 2 * logK) (hD1:|D1v| ≤ 1 / K) (hD2:|D2v| ≤ 3 / K ^ 2)
  (hψ1:(1 / 2) * k * logK ≤ |ψ1|) (hψ2:|ψ2| ≤ 6 * k / K) (hψ3:|ψ3| ≤ 18 * k / K ^ 2) :
  let NA:=0 * Dv + 1 * D1v
  let NA':=0 * Dv + 2 * 0 * D1v + 1 * D2v
  let NB:=1 * Dv * ψ2
  let NB':=NA * ψ2 + 1 * Dv * ψ3
  |(NA' / ψ1 ^ 2 - 2 * NA * ψ2 / ψ1 ^ 3) - (NB' / ψ1 ^ 3 - 3 * NB * ψ2 / ψ1 ^ 4)| ≤
   4 / (k ^ 2 * K):=by
 intro NA NA' NB NB'
 have hKpos:0 < K:=by positivity
 have hK100:100 ≤ K:=le_trans (by norm_num) hK
 have hlog_pos:0 < logK:=by linarith
 have hk_pos:0 < k:=by linarith
 have hNA_eq:NA = D1v:=by dsimp [NA]; ring
 have hNA'_eq:NA' = D2v:=by dsimp [NA']; ring
 have hNB_eq:NB = Dv * ψ2:=by dsimp [NB]; ring
 have hNB'_eq:NB' = D1v * ψ2 + Dv * ψ3:=by dsimp [NB']; rw [hNA_eq]; ring
 have hψ1_sq:k ^ 2 * logK ^ 2 / 4 ≤ |ψ1| ^ 2:=by linarith [pow_le_pow_left₀ (by positivity) hψ1 2]
 have hψ1_cu:k ^ 3 * logK ^ 3 / 8 ≤ |ψ1| ^ 3:=by linarith [pow_le_pow_left₀ (by positivity) hψ1 3]
 have hψ1_4:k ^ 4 * logK ^ 4 / 16 ≤ |ψ1| ^ 4:=by linarith [pow_le_pow_left₀ (by positivity) hψ1 4]
 have hL2:(4900:ℝ) ≤ logK ^ 2:=by nlinarith only [hlogK]
 have hKL2:(10000:ℝ) ≤ K * logK ^ 2:=by nlinarith only [hK100, hL2]
 have hKL3:(10000:ℝ) ≤ K * logK ^ 3:=by nlinarith only [hKL2, hlogK]
 have ht1:|NA' / ψ1 ^ 2| ≤ 1 / (k ^ 2 * K):=by
  rw [hNA'_eq, abs_div, abs_pow]
  calc
   |D2v| / |ψ1| ^ 2 ≤ (3 / K ^ 2) / (k ^ 2 * logK ^ 2 / 4):=div_le_div₀ (by positivity) hD2 (by positivity) hψ1_sq
   _ = (12 / (K * logK ^ 2)) / (k ^ 2 * K):=by field_simp [hk_pos.ne', hKpos.ne', hlog_pos.ne']; ring
   _ ≤ 1 / (k ^ 2 * K):=by refine div_le_div_of_nonneg_right ?_ (by positivity); rw [div_le_one (by positivity)]; linarith
 have ht2:|2 * NA * ψ2 / ψ1 ^ 3| ≤ 1 / (k ^ 2 * K):=by
  rw [hNA_eq, abs_div, abs_pow, abs_mul, abs_mul, show |(2:ℝ)| = 2 by norm_num]
  have hnum:2 * |D1v| * |ψ2| ≤ 12 * k / K ^ 2:=by
   have:=mul_le_mul hD1 hψ2 (abs_nonneg _) (by positivity)
   linarith [show 2 * (1 / K) * (6 * k / K) = 12 * k / K ^ 2 by ring]
  calc
   2 * |D1v| * |ψ2| / |ψ1| ^ 3 ≤ (12 * k / K ^ 2) / (k ^ 3 * logK ^ 3 / 8) :=
    div_le_div₀ (by positivity) hnum (by positivity) hψ1_cu
   _ = (96 / (K * logK ^ 3)) / (k ^ 2 * K):=by field_simp [hk_pos.ne', hKpos.ne', hlog_pos.ne']; ring
   _ ≤ 1 / (k ^ 2 * K):=by refine div_le_div_of_nonneg_right ?_ (by positivity); rw [div_le_one (by positivity)]; linarith
 have hNB_abs:|NB| ≤ 12 * k * logK / K:=by
  rw [hNB_eq, abs_mul, abs_of_nonneg hD.1]
  have:=mul_le_mul hD.2 hψ2 (abs_nonneg _) (by positivity)
  linarith [show 2 * logK * (6 * k / K) = 12 * k * logK / K by ring]
 have hNB'_abs:|NB'| ≤ 42 * k * logK / K ^ 2:=by
  rw [hNB'_eq]; have htri:=abs_add_le (D1v * ψ2) (Dv * ψ3)
  rw [abs_mul, abs_mul, abs_of_nonneg hD.1] at htri
  have p1:|D1v| * |ψ2| ≤ 6 * k * logK / K ^ 2:=by
   have h1:=mul_le_mul hD1 hψ2 (abs_nonneg _) (by positivity)
   have h2:6 * k / K ^ 2 ≤ 6 * k * logK / K ^ 2:=div_le_div_of_nonneg_right (by nlinarith only [hk, hlogK]) (by positivity)
   linarith [show (1 / K) * (6 * k / K) = 6 * k / K ^ 2 by ring]
  have p2:Dv * |ψ3| ≤ 36 * k * logK / K ^ 2:=by
   have:=mul_le_mul hD.2 hψ3 (abs_nonneg _) (by positivity)
   linarith [show 2 * logK * (18 * k / K ^ 2) = 36 * k * logK / K ^ 2 by ring]
  linarith [show 6 * k * logK / K ^ 2 + 36 * k * logK / K ^ 2 = 42 * k * logK / K ^ 2 by ring]
 have ht3:|NB' / ψ1 ^ 3| ≤ 1 / (k ^ 2 * K):=by
  rw [abs_div, abs_pow]
  calc
   |NB'| / |ψ1| ^ 3 ≤ (42 * k * logK / K ^ 2) / (k ^ 3 * logK ^ 3 / 8) :=
    div_le_div₀ (by positivity) hNB'_abs (by positivity) hψ1_cu
   _ = (336 / (K * logK ^ 2)) / (k ^ 2 * K):=by field_simp [hk_pos.ne', hKpos.ne', hlog_pos.ne']; ring
   _ ≤ 1 / (k ^ 2 * K):=by refine div_le_div_of_nonneg_right ?_ (by positivity); rw [div_le_one (by positivity)]; linarith
 have ht4:|3 * NB * ψ2 / ψ1 ^ 4| ≤ 1 / (k ^ 2 * K):=by
  rw [abs_div, abs_pow, abs_mul, abs_mul, show |(3:ℝ)| = 3 by norm_num]
  have hnum:3 * |NB| * |ψ2| ≤ 216 * k ^ 2 * logK / K ^ 2:=by
   have:=mul_le_mul hNB_abs hψ2 (abs_nonneg _) (by positivity)
   linarith [show 3 * (12 * k * logK / K) * (6 * k / K) = 216 * k ^ 2 * logK / K ^ 2 by ring]
  calc
   3 * |NB| * |ψ2| / |ψ1| ^ 4 ≤ (216 * k ^ 2 * logK / K ^ 2) / (k ^ 4 * logK ^ 4 / 16) :=
    div_le_div₀ (by positivity) hnum (by positivity) hψ1_4
   _ = (3456 / (K * logK ^ 3)) / (k ^ 2 * K):=by field_simp [hk_pos.ne', hKpos.ne', hlog_pos.ne']; ring
   _ ≤ 1 / (k ^ 2 * K):=by refine div_le_div_of_nonneg_right ?_ (by positivity); rw [div_le_one (by positivity)]; linarith
 have htri1:=abs_sub (NA' / ψ1 ^ 2 - 2 * NA * ψ2 / ψ1 ^ 3) (NB' / ψ1 ^ 3 - 3 * NB * ψ2 / ψ1 ^ 4)
 have htri2:=abs_sub (NA' / ψ1 ^ 2) (2 * NA * ψ2 / ψ1 ^ 3)
 have htri3:=abs_sub (NB' / ψ1 ^ 3) (3 * NB * ψ2 / ψ1 ^ 4)
 have hsum4:1 / (k ^ 2 * K) + 1 / (k ^ 2 * K) + (1 / (k ^ 2 * K) + 1 / (k ^ 2 * K)) = 4 / (k ^ 2 * K):=by ring
 linarith
lemma term_norm_le {a L s t b K C1 C2:ℝ} {m:ℤ} (hm:m ≠ 2)
  (hK:10 ^ 34 ≤ K) (hlogK:70 ≤ Real.log K) (hC1:1 ≤ C1) (hC2:1 ≤ C2)
  (hL:L = 4 * DFn a (a + 3 * K)) (hs:|s| ≤ 1 / 2)
  (htb:5 * K ≤ b - t) (h2sqrt_ub:b - t ≤ 51 / 10 * K) (ha_def:a = t - K / 2)
  (hG_props:GFn t b t = 0 ∧ GFn t b b = 0 ∧ G1 t b t = 0 ∧ G1 t b b = 0 ∧
   (∀ x:ℝ, |G1 t b x| ≤ 2 * C1 ∧ |G2 t b x| ≤ 2 * C2 + 2 * C1 ^ 2) ∧
   (∀ x ∈ Icc (t + 1) (b - 1), GFn t b x = 1 ∧ G1 t b x = 0 ∧ G2 t b x = 0))
  (hD_bounds:∀ x ∈ Icc t b,
   Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧
   -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) ∧
   |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2) :
  ‖(-1:ℂ) ^ m / (π:ℂ) * ∫ x in t..b, ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s m x)‖ ≤
   (4 * C2 + 4 * C1 ^ 2 + 8 * C1 + 33) / ((m:ℝ) - 2) ^ 2:=by
 have hKpos:0 < K:=by positivity
 have hK1000:1000 ≤ K:=le_trans (by norm_num) hK
 have htb_le:t ≤ b:=by linarith
 have ht1_le:t + 1 ≤ b - 1:=by linarith
 have hpre_norm:‖(-1:ℂ) ^ m / (π:ℂ)‖ = 1 / π:=by rw [norm_div, norm_zpow, norm_neg, norm_one, one_zpow, norm_real, norm_of_nonneg pi_pos.le]
 rw [norm_mul, hpre_norm]
 set k:=|(m:ℝ) - 2|
 have hk2_eq:k ^ 2 = ((m:ℝ) - 2) ^ 2:=sq_abs _
 set f:ℝ → ℂ:=fun x => ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s m x)
 set NA:ℝ → ℝ:=fun x => G1 t b x * DFn a x + GFn t b x * deriv (DFn a) x
 set NA':ℝ → ℝ:=fun x => G2 t b x * DFn a x + 2 * G1 t b x * deriv (DFn a) x + GFn t b x * (vd2 x - vd2 (x - a))
 set F1:ℝ → ℝ:=fun x => NA x / ψd1 a L s m x - GFn t b x * DFn a x * ψd2 a m x / (ψd1 a L s m x) ^ 2
 set NB:ℝ → ℝ:=fun x => GFn t b x * DFn a x * ψd2 a m x
 set NB':ℝ → ℝ:=fun x => NA x * ψd2 a m x + GFn t b x * DFn a x * ψd3 a m x
 set A':ℝ → ℝ:=fun x => NA' x / (ψd1 a L s m x) ^ 2 - 2 * NA x * ψd2 a m x / (ψd1 a L s m x) ^ 3
 set B':ℝ → ℝ:=fun x => NB' x / (ψd1 a L s m x) ^ 3 - 3 * NB x * ψd2 a m x / (ψd1 a L s m x) ^ 4
 set Q1':ℝ → ℝ:=fun x => A' x - B' x
 have hD'_tb:∀ y ∈ Icc t b, |deriv (DFn a) y| ≤ 1 / K:=fun y hy => by
  have hD:=hD_bounds y hy
  have hneg:-(1 / (14 * K)) ≤ 1 / K:=by
   have:(0:ℝ) ≤ 1 / (14 * K):=by positivity
   linarith [show (0:ℝ) ≤ 1 / K from by positivity]
  exact abs_le.mpr ⟨hD.2.2.1, le_trans hD.2.2.2.1 hneg⟩
 have hψ_all:∀ x ∈ Icc t b, 1 ≤ k ∧ (1 / 2) * k * Real.log K ≤ |ψd1 a L s m x| ∧
   |ψd2 a m x| ≤ 6 * k / K ∧ |ψd3 a m x| ≤ 18 * k / K ^ 2:=fun x hx =>
  ψ_deriv_bounds hm hK1000 hlogK hL hs (D_diff_le_six hK1000 ha_def htb h2sqrt_ub hx hD'_tb)
   (hD_bounds x hx).1 (hD'_tb x hx) (hD_bounds x hx).2.2.2.2
 have hψ1_ne:∀ x ∈ uIcc t b, ψd1 a L s m x ≠ 0:=fun x hx => by
  rw [uIcc_of_le htb_le] at hx
  have h1:=(hψ_all x hx).2.1
  have hk1:=(hψ_all x hx).1
  have hpos:0 < (1 / 2) * k * Real.log K:=by nlinarith
  exact abs_pos.mp (lt_of_lt_of_le hpos h1)
 have hNA_deriv:∀ x:ℝ, HasDerivAt NA (NA' x) x:=fun x => by
  have hG:=G1_hasDerivAt t b x
  have hG1:=G2_hasDerivAt t b x
  have hD:=DFn_hasDerivAt a x; rw [← DFn_deriv_eq a x] at hD
  have hD1:=DFn_deriv_hasDerivAt a x
  exact ((hG1.mul hD).add (hG.mul hD1)).congr_deriv (by dsimp [NA, NA']; ring)
 have hNB_deriv:∀ x:ℝ, HasDerivAt NB (NB' x) x:=fun x => by
  have hG:=G1_hasDerivAt t b x
  have hD:=DFn_hasDerivAt a x; rw [← DFn_deriv_eq a x] at hD
  have hψ2:=ψd2_hasDerivAt a m x
  exact (((hG.mul hD).mul hψ2)).congr_deriv (by dsimp [NA, NB, NB'])
 have hcD':Continuous (deriv (DFn a)):=continuous_iff_continuousAt.mpr fun y => (DFn_deriv_hasDerivAt a y).continuousAt
 have hcD'':Continuous (fun y => vd2 y - vd2 (y - a)):=vd2_continuous.sub (vd2_continuous.comp (continuous_id.sub continuous_const))
 have hcG:=GFn_continuous t b
 have hcG1:=G1_continuous t b
 have hcG2:=G2_continuous t b
 have hcD:=DFn_continuous a
 have hcψ1:=ψd1_continuous a L s m
 have hcψ2:=ψd2_continuous a m
 have hcψ3:Continuous (ψd3 a m):=continuous_const.mul hcD''
 have hcNA:Continuous NA:=(hcG1.mul hcD).add (hcG.mul hcD')
 have hcNA':Continuous NA':=((hcG2.mul hcD).add ((continuous_const.mul hcG1).mul hcD')).add (hcG.mul hcD'')
 have hcNB:Continuous NB:=(hcG.mul hcD).mul hcψ2
 have hcNB':Continuous NB':=(hcNA.mul hcψ2).add ((hcG.mul hcD).mul hcψ3)
 let u1R:ℝ → ℝ:=fun x => GFn t b x * DFn a x / ψd1 a L s m x
 let u1:ℝ → ℂ:=fun x => (-I) * (u1R x:ℂ)
 let u1':ℝ → ℂ:=fun x => (-I) * (F1 x:ℂ)
 let v:ℝ → ℂ:=fun x => eFn (ψFn a L s m x)
 let v':ℝ → ℂ:=fun x => I * (ψd1 a L s m x:ℂ) * eFn (ψFn a L s m x)
 let u2R:ℝ → ℝ:=fun x => -(F1 x / ψd1 a L s m x)
 let u2:ℝ → ℂ:=fun x => (u2R x:ℂ)
 let u2':ℝ → ℂ:=fun x => -(Q1' x:ℂ)
 have hu1:∀ x ∈ uIcc t b, HasDerivAt u1 (u1' x) x:=fun x hx => by
  have hne:=hψ1_ne x hx
  have hD:=DFn_hasDerivAt a x; rw [← DFn_deriv_eq a x] at hD
  have hGD:=(G1_hasDerivAt t b x).mul hD
  have huR:HasDerivAt u1R (F1 x) x:=(hGD.div (ψd1_hasDerivAt a L s m x) hne).congr_deriv (by
   dsimp [NA, F1]; field_simp [hne])
  exact (huR.ofReal_comp).const_mul (-I)
 have hu2:∀ x ∈ uIcc t b, HasDerivAt u2 (u2' x) x:=fun x hx => by
  have hne:=hψ1_ne x hx
  have hψd:=ψd1_hasDerivAt a L s m x
  have hψ2d:HasDerivAt (fun y => ψd1 a L s m y ^ 2) (2 * ψd1 a L s m x * ψd2 a m x) x:=by
   have hp:HasDerivAt (fun y => ψd1 a L s m y * ψd1 a L s m y) (2 * ψd1 a L s m x * ψd2 a m x) x :=
    (hψd.mul hψd).congr_deriv (by ring)
   simpa only [← sq] using hp
  have hψ3d:HasDerivAt (fun y => ψd1 a L s m y ^ 3) (3 * ψd1 a L s m x ^ 2 * ψd2 a m x) x:=by
   have hp:HasDerivAt (fun y => ψd1 a L s m y ^ 2 * ψd1 a L s m y) (3 * ψd1 a L s m x ^ 2 * ψd2 a m x) x :=
    (hψ2d.mul hψd).congr_deriv (by ring)
   simpa only [pow_succ] using hp
  have hA:HasDerivAt (fun y => NA y / (ψd1 a L s m y) ^ 2) (A' x) x :=
   ((hNA_deriv x).div hψ2d (pow_ne_zero 2 hne)).congr_deriv (by dsimp [A']; field_simp [hne])
  have hB:HasDerivAt (fun y => NB y / (ψd1 a L s m y) ^ 3) (B' x) x :=
   ((hNB_deriv x).div hψ3d (pow_ne_zero 3 hne)).congr_deriv (by dsimp [B']; field_simp [hne])
  have hneg:=(hA.sub hB).neg
  have hfn:u2R = fun y => -(NA y / (ψd1 a L s m y) ^ 2 - NB y / (ψd1 a L s m y) ^ 3):=by ext y; dsimp [u2R, F1, NB]; by_cases hy:ψd1 a L s m y = 0 <;> simp [hy]; ring
  dsimp [u2]
  rw [hfn]
  exact (hneg.ofReal_comp).congr_deriv (by dsimp [u2', Q1']; push_cast; ring)
 have hv:∀ x ∈ uIcc t b, HasDerivAt v (v' x) x:=fun x _ =>
  eFn_hasDerivAt (ψFn a L s m) (ψd1 a L s m x) x (ψFn_hasDerivAt a L s m x)
 have hcF1:ContinuousOn F1 (uIcc t b):=fun x hx =>
  (((hcNA.continuousAt.div (hcψ1.continuousAt) (hψ1_ne x hx)).sub
   (((hcG.mul hcD).mul hcψ2).continuousAt.div ((hcψ1.continuousAt).pow 2) (pow_ne_zero 2 (hψ1_ne x hx))))).continuousWithinAt
 have hcQ1':ContinuousOn Q1' (uIcc t b):=fun x hx => by
  have hne:=hψ1_ne x hx
  have hcA':ContinuousAt A' x :=
   (hcNA'.continuousAt.div ((hcψ1.continuousAt).pow 2) (pow_ne_zero 2 hne)).sub
    (((continuous_const.mul hcNA).mul hcψ2).continuousAt.div ((hcψ1.continuousAt).pow 3) (pow_ne_zero 3 hne))
  have hcB':ContinuousAt B' x :=
   (hcNB'.continuousAt.div ((hcψ1.continuousAt).pow 3) (pow_ne_zero 3 hne)).sub
    (((continuous_const.mul hcNB).mul hcψ2).continuousAt.div ((hcψ1.continuousAt).pow 4) (pow_ne_zero 4 hne))
  exact (hcA'.sub hcB').continuousWithinAt
 have hcu1':ContinuousOn u1' (uIcc t b):=continuousOn_const.mul (continuous_ofReal.continuousOn.comp hcF1 (mapsTo_univ _ _))
 have hcu2':ContinuousOn u2' (uIcc t b):=(continuous_ofReal.continuousOn.comp hcQ1' (mapsTo_univ _ _)).neg
 have hcv':ContinuousOn v' (uIcc t b):=by
  have hcψ:Continuous (ψFn a L s m):=continuous_iff_continuousAt.mpr fun y => (ψFn_hasDerivAt a L s m y).continuousAt
  exact ((continuousOn_const.mul (continuous_ofReal.continuousOn.comp hcψ1.continuousOn (mapsTo_univ _ _))).mul
   (eFn_continuous.comp hcψ).continuousOn)
 have hibp1:=integral_mul_deriv_eq_deriv_mul hu1 hv hcu1'.intervalIntegrable hcv'.intervalIntegrable
 have hibp2:=integral_mul_deriv_eq_deriv_mul hu2 hv hcu2'.intervalIntegrable hcv'.intervalIntegrable
 have hf_eq:∫ x in t..b, f x = ∫ x in t..b, u1 x * v' x:=integral_congr fun x hx => by
  have hne:=hψ1_ne x hx
  dsimp [f, u1, u1R, v']
  push_cast
  field_simp [hne]
  rw [I_sq]; ring
 have hu1_zero:u1 b * v b - u1 t * v t = 0:=by
  dsimp [u1, u1R]
  rw [hG_props.1, hG_props.2.1]; simp
 have hu1'v_eq:∫ x in t..b, u1' x * v x = ∫ x in t..b, u2 x * v' x:=integral_congr fun x hx => by
  have hne:=hψ1_ne x hx
  dsimp [u1', u2, u2R, v', v]
  push_cast
  field_simp [hne]
 have hu2_zero:u2 b * v b - u2 t * v t = 0:=by
  have hFt:F1 t = 0:=by dsimp [F1, NA]; rw [hG_props.1, hG_props.2.2.1]; simp
  have hFb:F1 b = 0:=by dsimp [F1, NA]; rw [hG_props.2.1, hG_props.2.2.2.1]; simp
  dsimp [u2, u2R]; rw [hFt, hFb]; simp
 have hint_eq:∫ x in t..b, f x = ∫ x in t..b, u2' x * v x:=by rw [hf_eq, hibp1, hu1_zero, zero_sub, hu1'v_eq, hibp2, hu2_zero, zero_sub, neg_neg]
 have hnorm_u2'v:∀ x, ‖u2' x * v x‖ = |Q1' x|:=fun x => by
  dsimp [u2', v]
  rw [norm_mul, norm_neg, norm_real, norm_eq_abs, norm_eFn, mul_one]
 have hQ1'_bd:∀ x ∈ Icc t b, |Q1' x| ≤ (2 * C2 + 2 * C1 ^ 2 + 4 * C1 + 4) / k ^ 2:=fun x hx => by
  have hG:=GFn_nonneg_le_one t b x
  have hG12:=hG_props.2.2.2.2.1 x
  have hD:=hD_bounds x hx
  have hψ:=hψ_all x hx
  exact Q1'_bd_pure hK hlogK hC1 hC2 hψ.1 hG hG12.1 hG12.2 ⟨by linarith, by linarith⟩
   (hD'_tb x hx) hD.2.2.2.2 hψ.2.1 hψ.2.2.1 hψ.2.2.2
 have hQ1'_int:∀ x ∈ Icc (t + 1) (b - 1), |Q1' x| ≤ 4 / (k ^ 2 * K):=fun x hx => by
  have hx_tb:x ∈ Icc t b:=⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hG:=hG_props.2.2.2.2.2 x hx
  have hD:=hD_bounds x hx_tb
  have hψ:=hψ_all x hx_tb
  have hres:=Q1'_int_pure (Dv:=DFn a x) hK hlogK hψ.1 ⟨by linarith [hD.1], by linarith [hD.2.1]⟩
   (hD'_tb x hx_tb) hD.2.2.2.2 hψ.2.1 hψ.2.2.1 hψ.2.2.2
  simpa [Q1', A', B', NA, NA', NB, NB', hG.1, hG.2.1, hG.2.2] using hres
 have hc_abs:ContinuousOn (fun x => |Q1' x|) (uIcc t b):=hcQ1'.abs
 have hc1:ContinuousOn (fun x => |Q1' x|) (uIcc t (t + 1)) :=
  hc_abs.mono (by rw [uIcc_of_le (by linarith), uIcc_of_le htb_le]; exact Icc_subset_Icc le_rfl (by linarith))
 have hc2:ContinuousOn (fun x => |Q1' x|) (uIcc (t + 1) (b - 1)) :=
  hc_abs.mono (by rw [uIcc_of_le ht1_le, uIcc_of_le htb_le]; exact Icc_subset_Icc (by linarith) (by linarith))
 have hc3:ContinuousOn (fun x => |Q1' x|) (uIcc (b - 1) b) :=
  hc_abs.mono (by rw [uIcc_of_le (by linarith), uIcc_of_le htb_le]; exact Icc_subset_Icc (by linarith) le_rfl)
 have hc12:ContinuousOn (fun x => |Q1' x|) (uIcc t (b - 1)) :=
  hc_abs.mono (by rw [uIcc_of_le (by linarith), uIcc_of_le htb_le]; exact Icc_subset_Icc le_rfl (by linarith))
 have hadd1:=integral_add_adjacent_intervals (μ:=volume) (hc1.intervalIntegrable (μ:=volume)) (hc2.intervalIntegrable (μ:=volume))
 have hadd2:=integral_add_adjacent_intervals (μ:=volume) (hc12.intervalIntegrable (μ:=volume)) (hc3.intervalIntegrable (μ:=volume))
 have hint_Q1_split:∫ x in t..b, |Q1' x| = (∫ x in t..(t + 1), |Q1' x|) + (∫ x in (t + 1)..(b - 1), |Q1' x|) + ∫ x in (b - 1)..b, |Q1' x|:=by rw [← hadd1] at hadd2; exact hadd2.symm
 have hbd_L:∫ x in t..(t + 1), |Q1' x| ≤ (2 * C2 + 2 * C1 ^ 2 + 4 * C1 + 4) / k ^ 2:=by
  have hm:=integral_mono_on (by linarith:t ≤ t + 1) (hc1.intervalIntegrable (μ:=volume)) (continuousOn_const.intervalIntegrable (μ:=volume))
   (fun x hx => hQ1'_bd x ⟨hx.1, by linarith [hx.2]⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith
 have hbd_R:∫ x in (b - 1)..b, |Q1' x| ≤ (2 * C2 + 2 * C1 ^ 2 + 4 * C1 + 4) / k ^ 2:=by
  have hm:=integral_mono_on (by linarith:b - 1 ≤ b) (hc3.intervalIntegrable (μ:=volume)) (continuousOn_const.intervalIntegrable (μ:=volume))
   (fun x hx => hQ1'_bd x ⟨by linarith [hx.1], hx.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith
 have hbd_M:∫ x in (t + 1)..(b - 1), |Q1' x| ≤ 25 / k ^ 2:=by
  have hm:=integral_mono_on ht1_le (hc2.intervalIntegrable (μ:=volume)) (continuousOn_const.intervalIntegrable (μ:=volume)) hQ1'_int
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hk_pos:0 < k:=by linarith [(hψ_all t ⟨le_rfl, htb_le⟩).1]
  have hlen:b - 1 - (t + 1) ≤ 51 / 10 * K:=by linarith
  have h1:(b - 1 - (t + 1)) * (4 / (k ^ 2 * K)) ≤ (51 / 10 * K) * (4 / (k ^ 2 * K)) :=
   mul_le_mul_of_nonneg_right hlen (by positivity)
  have h2:(51 / 10 * K) * (4 / (k ^ 2 * K)) = (20.4:ℝ) / k ^ 2:=by field_simp [hKpos.ne', hk_pos.ne']; ring
  have h3:(20.4:ℝ) / k ^ 2 ≤ 25 / k ^ 2:=div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith
 have hnorm_f:‖∫ x in t..b, f x‖ ≤ ∫ x in t..b, |Q1' x|:=by
  rw [hint_eq]
  have h1:=norm_integral_le_integral_norm (μ:=volume) htb_le (f:=fun x => u2' x * v x)
  have hcongr:∫ x in t..b, ‖u2' x * v x‖ = ∫ x in t..b, |Q1' x|:=integral_congr fun x _ => hnorm_u2'v x
  linarith
 have htot:‖∫ x in t..b, f x‖ ≤ (4 * C2 + 4 * C1 ^ 2 + 8 * C1 + 33) / k ^ 2:=by
  have hsum:(2 * C2 + 2 * C1 ^ 2 + 4 * C1 + 4) / k ^ 2 + 25 / k ^ 2 + (2 * C2 + 2 * C1 ^ 2 + 4 * C1 + 4) / k ^ 2 =
    (4 * C2 + 4 * C1 ^ 2 + 8 * C1 + 33) / k ^ 2:=by ring
  linarith
 have hpi1:(1 / π:ℝ) ≤ 1:=div_le_one_of_le₀ (by linarith [pi_gt_three]) pi_pos.le
 calc
  1 / π * ‖∫ x in t..b, f x‖ ≤ 1 * ((4 * C2 + 4 * C1 ^ 2 + 8 * C1 + 33) / k ^ 2) :=
   mul_le_mul hpi1 htot (norm_nonneg _) (by norm_num)
  _ = (4 * C2 + 4 * C1 ^ 2 + 8 * C1 + 33) / ((m:ℝ) - 2) ^ 2:=by rw [hk2_eq, one_mul]
def HConst (C1 C2:ℝ):ℝ :=
 ((∑' m:ℤ, if m = 2 then (0:ℝ) else (4 * C2 + 4 * C1 ^ 2 + 8 * C1 + 33) / ((m:ℝ) - 2) ^ 2) + 1) ^ 2
lemma term_summable_and_H_bound {a L t b K C1 C2:ℝ}
  (hK:10 ^ 34 ≤ K) (hlogK:70 ≤ Real.log K) (hC1:1 ≤ C1) (hC2:1 ≤ C2)
  (hL:L = 4 * DFn a (a + 3 * K))
  (htb:5 * K ≤ b - t) (h2sqrt_ub:b - t ≤ 51 / 10 * K) (ha_def:a = t - K / 2)
  (hG_props:GFn t b t = 0 ∧ GFn t b b = 0 ∧ G1 t b t = 0 ∧ G1 t b b = 0 ∧
   (∀ x:ℝ, |G1 t b x| ≤ 2 * C1 ∧ |G2 t b x| ≤ 2 * C2 + 2 * C1 ^ 2) ∧
   (∀ x ∈ Icc (t + 1) (b - 1), GFn t b x = 1 ∧ G1 t b x = 0 ∧ G2 t b x = 0))
  (hD_bounds:∀ x ∈ Icc t b,
   Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧
   -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) ∧
   |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2) :
  let term:ℝ → ℤ → ℂ:=fun s m => if m = 2 then 0 else
   (-1:ℂ) ^ m / (π:ℂ) * ∫ x in t..b, ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s m x)
  let J:=Icc (-1 / 2:ℝ) (1 / 2)
  let H:ℝ → ℝ:=fun s => Real.exp (-2 * |s|) * ‖∑' m:ℤ, term s m‖ ^ 2
  0 < HConst C1 C2 ∧ (∀ s ∈ J, Summable (fun m => ‖term s m‖)) ∧
   IntegrableOn H J ∧ ∫ s in J, H s ≤ HConst C1 C2 * Real.log K ^ 2:=by
 intro term J H
 set M0:ℝ:=4 * C2 + 4 * C1 ^ 2 + 8 * C1 + 33
 have hM0_pos:0 < M0:=by positivity
 set u:ℤ → ℝ:=fun m => if m = 2 then 0 else M0 / ((m:ℝ) - 2) ^ 2
 have hu_nn:∀ m:ℤ, 0 ≤ u m:=fun m => by dsimp [u]; split_ifs <;> positivity
 have hsum_u:Summable u:=by
  have hnat:Summable (fun n:ℕ => (1:ℝ) / (n:ℝ) ^ 2):=Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hint:Summable (fun m:ℤ => (1:ℝ) / (m:ℝ) ^ 2):=by
   rw [summable_int_iff_summable_nat_and_neg]
   refine ⟨hnat, ?_⟩
   simp
  have hu0:Summable (fun m:ℤ => if m = 0 then (0:ℝ) else M0 / (m:ℝ) ^ 2):=by exact Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => by split_ifs <;> [positivity; exact le_of_eq (by ring)]) (hint.mul_left M0)
  have hshift:(fun m:ℤ => if m = 2 then (0:ℝ) else M0 / ((m:ℝ) - 2) ^ 2) =
    (fun m:ℤ => if m - 2 = 0 then (0:ℝ) else M0 / ((m - 2:ℤ):ℝ) ^ 2):=by
   ext m; simp [sub_eq_zero]
  change Summable (fun m:ℤ => if m = 2 then (0:ℝ) else M0 / ((m:ℝ) - 2) ^ 2)
  rw [hshift]
  exact hu0.comp_injective (fun x y h => by linarith)
 have hterm_bd:∀ (m:ℤ) (s:ℝ), s ∈ J → ‖term s m‖ ≤ u m:=fun m s hs => by
  have hs_abs:|s| ≤ 1 / 2:=abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  dsimp [term, u]
  by_cases hm:m = 2
  · simp [hm]
  ·
   simp only [hm, ↓reduceIte]
   exact term_norm_le hm hK hlogK hC1 hC2 hL hs_abs htb h2sqrt_ub ha_def hG_props hD_bounds
 have hterm_sum:∀ s ∈ J, Summable (fun m => ‖term s m‖):=fun s hs =>
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hterm_bd m s hs) hsum_u
 have hterm_cont:∀ m:ℤ, ContinuousOn (fun s => term s m) J:=fun m => by
  refine Continuous.continuousOn ?_
  by_cases hm:m = 2
  ·
   have hz:(fun s:ℝ => term s m) = fun _ => 0:=by ext s; simp [term, hm]
   rw [hz]; exact continuous_const
  ·
   have hc0:Continuous (fun s:ℝ => ∫ x in t..b, ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s m x)):=by
    rw [Metric.continuous_iff]
    intro s ε hε
    have htb_le:t ≤ b:=by linarith
    set Bmax:ℝ:=max |t| |b| + 1
    have hBpos:0 < Bmax:=by positivity
    set Mlen:ℝ:=(b - t + 1) * (Real.log K + 2) * Bmax + 1
    have hMlen:0 < Mlen:=by positivity
    refine ⟨ε / Mlen, div_pos hε hMlen, fun s' hs' => ?_⟩
    rw [Real.dist_eq] at hs'
    rw [dist_eq_norm]
    have hc_int:∀ r:ℝ, Continuous (fun x => ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L r m x)):=fun r =>
     (continuous_ofReal.comp ((GFn_continuous t b).mul (DFn_continuous a))).mul
      (eFn_continuous.comp (continuous_iff_continuousAt.mpr fun x => (ψFn_hasDerivAt a L r m x).continuousAt))
    rw [← intervalIntegral.integral_sub ((hc_int s').intervalIntegrable t b) ((hc_int s).intervalIntegrable t b)]
    have hpt:∀ x ∈ Icc t b, ‖((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s' m x) -
      ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s m x)‖ ≤
      |s' - s| * ((Real.log K + 2) * Bmax):=fun x hx => by
     rw [← mul_sub, norm_mul, norm_real, norm_eq_abs]
     have hG:=GFn_nonneg_le_one t b x
     have hD:=hD_bounds x hx
     have hGD:|GFn t b x * DFn a x| ≤ Real.log K + 2:=by
      rw [abs_of_nonneg (mul_nonneg hG.1 (by linarith [hD.1]))]
      calc
       GFn t b x * DFn a x ≤ 1 * (Real.log K + 2):=mul_le_mul hG.2 hD.2.1 (by linarith [hD.1]) (by positivity)
       _ = Real.log K + 2:=one_mul _
     have he:‖eFn (ψFn a L s' m x) - eFn (ψFn a L s m x)‖ ≤ |s' - s| * |x|:=by
      have h1:=norm_eFn_sub_eFn_le (ψFn a L s' m x) (ψFn a L s m x)
      have h2:ψFn a L s' m x - ψFn a L s m x = (s' - s) * x:=by unfold ψFn; ring
      rw [h2, abs_mul] at h1
      exact h1
     have hxB:|x| ≤ Bmax:=by
      rw [abs_le]
      have h1:=abs_le.mp (le_max_left |t| |b|:|t| ≤ max |t| |b|)
      have h2:=abs_le.mp (le_max_right |t| |b|:|b| ≤ max |t| |b|)
      constructor <;> linarith [hx.1, hx.2]
     calc
      |GFn t b x * DFn a x| * ‖eFn (ψFn a L s' m x) - eFn (ψFn a L s m x)‖ ≤
        (Real.log K + 2) * (|s' - s| * Bmax) :=
       mul_le_mul hGD (he.trans (mul_le_mul_of_nonneg_left hxB (abs_nonneg _))) (norm_nonneg _) (by linarith [hD.1])
      _ = |s' - s| * ((Real.log K + 2) * Bmax):=by ring
    have hnorm:=norm_integral_le_of_norm_le_const (a:=t) (b:=b)
     (C:=|s' - s| * ((Real.log K + 2) * Bmax)) fun x hx => by
      rw [uIoc_of_le htb_le] at hx; exact hpt x ⟨hx.1.le, hx.2⟩
    have hle1:‖(∫ x in t..b, ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s' m x) -
      ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s m x))‖ < ε:=by
     have hb_pos:0 ≤ b - t:=by linarith
     calc
      _ ≤ |s' - s| * ((Real.log K + 2) * Bmax) * |b - t|:=hnorm
      _ = |s' - s| * ((b - t) * (Real.log K + 2) * Bmax):=by rw [abs_of_nonneg hb_pos]; ring
      _ < (ε / Mlen) * Mlen:=by
       have hlt:|s' - s| < ε / Mlen:=hs'
       have hle:(b - t) * (Real.log K + 2) * Bmax ≤ Mlen:=by
        have:0 ≤ (Real.log K + 2) * Bmax:=by positivity
        nlinarith
       nlinarith [abs_nonneg (s' - s)]
      _ = ε:=div_mul_cancel₀ ε hMlen.ne'
    simpa [dist_eq_norm] using hle1
   have hfn:(fun s:ℝ => term s m) =
     fun s => (-1:ℂ) ^ m / (π:ℂ) * ∫ x in t..b, ((GFn t b x * DFn a x:ℝ):ℂ) * eFn (ψFn a L s m x):=by
    ext s; simp [term, hm]
   rw [hfn]
   exact Continuous.mul continuous_const hc0
 have htsum_cont:ContinuousOn (fun s => ∑' m:ℤ, term s m) J :=
  continuousOn_tsum hterm_cont hsum_u hterm_bd
 have hH_cont:ContinuousOn H J :=
  (Continuous.continuousOn (by fun_prop)).mul ((htsum_cont.norm).pow 2)
 have hH_int:IntegrableOn H J:=hH_cont.integrableOn_Icc
 set S_u:=∑' m:ℤ, u m
 have hSu_nn:0 ≤ S_u:=tsum_nonneg hu_nn
 have hCH_eq:HConst C1 C2 = (S_u + 1) ^ 2:=rfl
 have hCH_pos:0 < HConst C1 C2:=by rw [hCH_eq]; positivity
 have hH_le_pt:∀ s ∈ J, H s ≤ HConst C1 C2 * Real.log K ^ 2:=fun s hs => by
  have hnorm_sum:‖∑' m:ℤ, term s m‖ ≤ S_u:=by
   calc
    ‖∑' m:ℤ, term s m‖ ≤ ∑' m:ℤ, ‖term s m‖:=norm_tsum_le_tsum_norm (hterm_sum s hs)
    _ ≤ ∑' m:ℤ, u m:=(hterm_sum s hs).tsum_le_tsum (fun m => hterm_bd m s hs) hsum_u
  have hexp_le:Real.exp (-2 * |s|) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith [abs_nonneg s])
  have hsq:‖∑' m:ℤ, term s m‖ ^ 2 ≤ HConst C1 C2:=by
   rw [hCH_eq]
   calc
    ‖∑' m:ℤ, term s m‖ ^ 2 ≤ S_u ^ 2:=pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    _ ≤ (S_u + 1) ^ 2:=by nlinarith
  have hlog1:1 ≤ Real.log K ^ 2:=by nlinarith
  calc
   H s = Real.exp (-2 * |s|) * ‖∑' m:ℤ, term s m‖ ^ 2:=rfl
   _ ≤ 1 * HConst C1 C2:=mul_le_mul hexp_le hsq (by positivity) (by norm_num)
   _ = HConst C1 C2 * 1:=by ring
   _ ≤ HConst C1 C2 * Real.log K ^ 2:=mul_le_mul_of_nonneg_left hlog1 hCH_pos.le
 have hH_int_le:∫ s in J, H s ≤ HConst C1 C2 * Real.log K ^ 2:=by
  have hset:∫ s in J, H s = ∫ s in (-1 / 2:ℝ)..(1 / 2), H s:=by
   dsimp [J]
   rw [integral_Icc_eq_integral_Ioc, integral_of_le (by norm_num:(-1 / 2:ℝ) ≤ 1 / 2)]
  rw [hset]
  have hm:=integral_mono_on (by norm_num:(-1 / 2:ℝ) ≤ 1 / 2)
   (by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hH_int.mono_set Ioc_subset_Icc_self)
   (continuousOn_const.intervalIntegrable (μ:=volume)) hH_le_pt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [show (1 / 2:ℝ) - (-1 / 2) = 1 by ring]
 exact ⟨hCH_pos, hterm_sum, hH_int, hH_int_le⟩
lemma integrable_exp_neg_two_abs:Integrable (fun s:ℝ => Real.exp (-2 * |s|)):=by
 have hpos:IntegrableOn (fun s:ℝ => Real.exp (-2 * s)) (Ioi 0) volume :=
  integrableOn_exp_mul_Ioi (a:=-2) (by norm_num) 0
 have hind:Integrable (indicator (Ioi (0:ℝ)) (fun s => Real.exp (-2 * s))) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr hpos
 have hsum:Integrable (fun s:ℝ =>
   indicator (Ioi (0:ℝ)) (fun x => Real.exp (-2 * x)) s +
    indicator (Ioi (0:ℝ)) (fun x => Real.exp (-2 * x)) (-s)) :=
  hind.add hind.comp_neg
 refine hsum.congr ?_
 filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0:ℝ))] with s hs
 change s ≠ 0 at hs
 rcases lt_or_gt_of_ne hs with hlt | hgt
 ·
  have hn:0 < -s:=neg_pos.mpr hlt
  rw [indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem hn, zero_add, abs_of_neg hlt]
 ·
  have hn:¬ 0 < -s:=by linarith
  rw [indicator_of_mem hgt, indicator_of_notMem hn, add_zero, abs_of_pos hgt]
lemma fourier_exp_neg_two_abs (u:ℝ) :
  Integrable (fun s:ℝ => ((Real.exp (-2 * |s|):ℝ):ℂ) * eFn (s * u)) ∧
   ∫ s:ℝ, ((Real.exp (-2 * |s|):ℝ):ℂ) * eFn (s * u) = ((4 / (4 + u ^ 2):ℝ):ℂ):=by
 let fC:ℝ → ℂ:=fun s => ((Real.exp (-2 * |s|):ℝ):ℂ) * eFn (s * u)
 have hf_cont:Continuous fC :=
  (continuous_ofReal.comp ((continuous_const.mul continuous_abs).rexp)).mul
   (eFn_continuous.comp (continuous_id.mul continuous_const))
 have hf_int:Integrable fC:=by
  refine integrable_exp_neg_two_abs.mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  dsimp [fC]
  rw [norm_mul, norm_real, norm_of_nonneg (exp_pos _).le, norm_eFn, mul_one]
 have hf_split:∫ s:ℝ, fC s = (∫ s in Iic (0:ℝ), fC s) + ∫ s in Ioi (0:ℝ), fC s:=by
  have h:=integral_add_compl (measurableSet_Iic:MeasurableSet (Iic (0:ℝ))) hf_int
  rw [compl_Iic] at h
  exact h.symm
 have hIoi_eq:∫ s in Ioi (0:ℝ), fC s = 1 / ((2:ℂ) - I * (u:ℂ)):=by
  let c:ℂ:=(-2:ℂ) + I * (u:ℂ)
  have hc_ne:c ≠ 0:=by intro h; have:=congrArg Complex.re h; simp [c] at this
  have hcongr:∫ s in Ioi (0:ℝ), fC s = ∫ s in Ioi (0:ℝ), Complex.exp (c * (s:ℂ)):=by
   refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
   change 0 < s at hs
   dsimp [fC, eFn, c]
   rw [abs_of_pos hs, Complex.ofReal_exp, ← Complex.exp_add]
   congr 1; push_cast; ring
  rw [hcongr]
  have h_int_exp:IntegrableOn (fun s:ℝ => Complex.exp (c * (s:ℂ))) (Ioi (0:ℝ)):=by
   have hsub:IntegrableOn fC (Ioi (0:ℝ)):=hf_int.integrableOn
   refine hsub.congr_fun (fun s hs => ?_) measurableSet_Ioi
   change 0 < s at hs
   dsimp [fC, eFn, c]
   rw [abs_of_pos hs, Complex.ofReal_exp, ← Complex.exp_add]
   congr 1; push_cast; ring
  have hF_deriv:∀ s ∈ Ioi (0:ℝ), HasDerivAt (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c) (Complex.exp (c * (s:ℂ))) s:=by
   intro s _
   have h1:HasDerivAt (fun x:ℝ => c * (x:ℂ)) c s:=by simpa using ((hasDerivAt_id' s).ofReal_comp).const_mul c
   have h2:=(h1.cexp).div_const c
   refine h2.congr_deriv ?_
   field_simp [hc_ne]
  have hF_cont:ContinuousWithinAt (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c) (Ici 0) 0:=by
   have hc0:Continuous (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c):=by fun_prop
   exact hc0.continuousAt.continuousWithinAt
  have hF_tend:Tendsto (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c) atTop (𝓝 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   have hnorm:∀ x:ℝ, ‖Complex.exp (c * (x:ℂ)) / c‖ = Real.exp (-2 * x) / ‖c‖:=fun x => by
    rw [norm_div, Complex.norm_exp]
    have hre:(c * (x:ℂ)).re = -2 * x:=by simp [c]
    rw [hre]
   simp_rw [hnorm]
   have ht:Tendsto (fun x:ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num:(-2:ℝ) < 0))
   simpa using ht.div_const ‖c‖
  have hint:=integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv h_int_exp hF_tend
  rw [hint]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub]
  have hceq:-((1:ℂ) / c) = 1 / ((2:ℂ) - I * (u:ℂ)):=by dsimp [c]; rw [one_div, one_div, ← inv_neg]; congr 1; ring
  exact hceq
 have hIic_eq:∫ s in Iic (0:ℝ), fC s = 1 / ((2:ℂ) + I * (u:ℂ)):=by
  let c:ℂ:=(2:ℂ) + I * (u:ℂ)
  have hc_ne:c ≠ 0:=by intro h; have:=congrArg Complex.re h; simp [c] at this
  have hcongr:∫ s in Iic (0:ℝ), fC s = ∫ s in Iic (0:ℝ), Complex.exp (c * (s:ℂ)):=by
   refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
   change s ≤ 0 at hs
   dsimp [fC, eFn, c]
   rw [abs_of_nonpos hs, Complex.ofReal_exp, ← Complex.exp_add]
   congr 1; push_cast; ring
  rw [hcongr]
  have h_int_exp:IntegrableOn (fun s:ℝ => Complex.exp (c * (s:ℂ))) (Iic (0:ℝ)):=by
   have hsub:IntegrableOn fC (Iic (0:ℝ)):=hf_int.integrableOn
   refine hsub.congr_fun (fun s hs => ?_) measurableSet_Iic
   change s ≤ 0 at hs
   dsimp [fC, eFn, c]
   rw [abs_of_nonpos hs, Complex.ofReal_exp, ← Complex.exp_add]
   congr 1; push_cast; ring
  have hF_deriv:∀ s ∈ Iio (0:ℝ), HasDerivAt (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c) (Complex.exp (c * (s:ℂ))) s:=by
   intro s _
   have h1:HasDerivAt (fun x:ℝ => c * (x:ℂ)) c s:=by simpa using ((hasDerivAt_id' s).ofReal_comp).const_mul c
   have h2:=(h1.cexp).div_const c
   refine h2.congr_deriv ?_
   field_simp [hc_ne]
  have hF_cont:ContinuousWithinAt (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c) (Iic 0) 0:=by
   have hc0:Continuous (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c):=by fun_prop
   exact hc0.continuousAt.continuousWithinAt
  have hF_tend:Tendsto (fun x:ℝ => Complex.exp (c * (x:ℂ)) / c) atBot (𝓝 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   have hnorm:∀ x:ℝ, ‖Complex.exp (c * (x:ℂ)) / c‖ = Real.exp (2 * x) / ‖c‖:=fun x => by
    rw [norm_div, Complex.norm_exp]
    have hre:(c * (x:ℂ)).re = 2 * x:=by simp [c]
    rw [hre]
   simp_rw [hnorm]
   have ht:Tendsto (fun x:ℝ => Real.exp (2 * x)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num:(0:ℝ) < 2))
   simpa using ht.div_const ‖c‖
  have hint:=integral_Iic_of_hasDerivAt_of_tendsto hF_cont hF_deriv h_int_exp hF_tend
  rw [hint]
  simp [c]
 have hsum_val:1 / ((2:ℂ) + I * (u:ℂ)) + 1 / ((2:ℂ) - I * (u:ℂ)) = ((4 / (4 + u ^ 2):ℝ):ℂ):=by
  have h1:(2:ℂ) + I * (u:ℂ) ≠ 0:=fun h => by have:=congrArg Complex.re h; simp at this
  have h2:(2:ℂ) - I * (u:ℂ) ≠ 0:=fun h => by have:=congrArg Complex.re h; simp at this
  have h3:(4:ℂ) + (u:ℂ) ^ 2 ≠ 0:=by
   have:(0:ℝ) < 4 + u ^ 2:=by positivity
   exact_mod_cast this.ne'
  push_cast
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring_nf
  simp [I_sq]
 refine ⟨hf_int, ?_⟩
 rw [hf_split, hIic_eq, hIoi_eq, hsum_val]
lemma exists_cos_Theta_zeros_finset {a t b K:ℝ}
  (hK:10 ^ 34 ≤ K) (hlogK:70 ≤ Real.log K) (htb_le:t ≤ b) (hbt:b - t ≤ 51 / 10 * K)
  (hD:∀ x ∈ Icc t b, Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2) :
  ∃ R:Finset ℝ, (∀ x:ℝ, x ∈ R ↔ x ∈ Icc t b ∧ Real.cos (ΘFn a x) = 0) ∧
   ∃ kOf:ℝ → ℤ, (∀ x ∈ R, ΘFn a x = (2 * (kOf x:ℝ) + 1) * π / 2) ∧
    InjOn kOf R ∧ (R.card:ℝ) ≤ 5 * K * Real.log K:=by
 have hΘ_cont:Continuous (ΘFn a):=continuous_iff_continuousAt.mpr fun x => (ΘFn_hasDerivAt a x).continuousAt
 have hΘ_mono:StrictMonoOn (ΘFn a) (Icc t b):=by
  refine strictMonoOn_of_deriv_pos (convex_Icc t b) hΘ_cont.continuousOn fun x hx => ?_
  have hx_tb:x ∈ Icc t b:=interior_subset hx
  rw [(ΘFn_hasDerivAt a x).deriv]
  linarith [(hD x hx_tb).1]
 let kMin:ℤ:=⌊(ΘFn a t - π / 2) / π⌋
 let kMax:ℤ:=⌈(ΘFn a b - π / 2) / π⌉
 let target:ℤ → ℝ:=fun k => (2 * (k:ℝ) + 1) * π / 2
 let ks:Finset ℤ:=(Finset.Icc kMin kMax).filter (fun k => target k ∈ Icc (ΘFn a t) (ΘFn a b))
 have hex_root:∀ k ∈ ks, ∃ x ∈ Icc t b, ΘFn a x = target k:=fun k hk => by
  have hk_mem:=(Finset.mem_filter.mp hk).2
  exact intermediate_value_Icc htb_le hΘ_cont.continuousOn hk_mem
 let pick:ℤ → ℝ:=fun k => if h:k ∈ ks then Classical.choose (hex_root k h) else t
 have hpick_spec:∀ k ∈ ks, pick k ∈ Icc t b ∧ ΘFn a (pick k) = target k:=fun k hk => by
  simp only [pick, hk, ↓reduceDIte]; exact Classical.choose_spec (hex_root k hk)
 let R:Finset ℝ:=ks.image pick
 have hR_iff:∀ x:ℝ, x ∈ R ↔ x ∈ Icc t b ∧ Real.cos (ΘFn a x) = 0:=fun x => by
  constructor
  ·
   intro hx
   rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
   have hs:=hpick_spec k hk
   refine ⟨hs.1, ?_⟩
   rw [Real.cos_eq_zero_iff]
   exact ⟨k, hs.2⟩
  ·
   rintro ⟨hx_tb, hcos⟩
   rw [Real.cos_eq_zero_iff] at hcos
   rcases hcos with ⟨k, hk_eq⟩
   have hval_mem:target k ∈ Icc (ΘFn a t) (ΘFn a b):=by
    dsimp [target]; rw [← hk_eq]
    exact ⟨hΘ_mono.monotoneOn (left_mem_Icc.mpr htb_le) hx_tb hx_tb.1,
       hΘ_mono.monotoneOn hx_tb (right_mem_Icc.mpr htb_le) hx_tb.2⟩
   have htar_eq:(target k - π / 2) / π = (k:ℝ):=by dsimp [target]; field_simp [pi_pos.ne']; ring
   have hk_ge:kMin ≤ k:=by
    dsimp [kMin]
    rw [Int.floor_le_iff]
    have h1:(ΘFn a t - π / 2) / π ≤ (k:ℝ):=by
     rw [← htar_eq]
     exact div_le_div_of_nonneg_right (by linarith [hval_mem.1]) pi_pos.le
    linarith
   have hk_le:k ≤ kMax:=by
    dsimp [kMax]
    rw [Int.le_ceil_iff]
    have h1:(k:ℝ) ≤ (ΘFn a b - π / 2) / π:=by
     rw [← htar_eq]
     exact div_le_div_of_nonneg_right (by linarith [hval_mem.2]) pi_pos.le
    linarith
   have hk_mem:k ∈ ks:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, hval_mem⟩
   have hs:=hpick_spec k hk_mem
   have huniq:pick k = x:=hΘ_mono.injOn hs.1 hx_tb (hs.2.trans hk_eq.symm)
   rw [← huniq]
   exact Finset.mem_image_of_mem pick hk_mem
 let kOf:ℝ → ℤ:=fun x => ⌊(ΘFn a x) / π⌋
 have hkOf_eq:∀ x ∈ R, ΘFn a x = target (kOf x):=fun x hx => by
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  have hs:=hpick_spec k hk
  have hdiv:ΘFn a (pick k) / π = (k:ℝ) + 1 / 2:=by rw [hs.2]; dsimp [target]; field_simp [pi_pos.ne']
  have hk_fl:kOf (pick k) = k:=by dsimp [kOf]; rw [hdiv, add_comm, Int.floor_add_intCast]; norm_num
  rw [hk_fl]; exact hs.2
 have hkOf_inj:InjOn kOf R:=fun x hx y hy hxy => by
  have hx_tb:=(hR_iff x).mp hx |>.1
  have hy_tb:=(hR_iff y).mp hy |>.1
  have hΘ_eq:ΘFn a x = ΘFn a y:=by rw [hkOf_eq x hx, hkOf_eq y hy, hxy]
  exact hΘ_mono.injOn hx_tb hy_tb hΘ_eq
 have hΘ_diff:ΘFn a b - ΘFn a t ≤ (b - t) * (Real.log K + 2):=by
  have hconv:Convex ℝ (Icc t b):=convex_Icc t b
  have hd:∀ x ∈ Icc t b, HasDerivWithinAt (ΘFn a) (DFn a x) (Icc t b) x:=fun x _ =>
   (ΘFn_hasDerivAt a x).hasDerivWithinAt
  have hbd:∀ x ∈ Icc t b, ‖DFn a x‖ ≤ Real.log K + 2:=fun x hx => by
   have:=hD x hx
   rw [norm_eq_abs, abs_of_nonneg (by linarith)]
   exact this.2
  have hmvt:=hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
   (right_mem_Icc.mpr htb_le) (left_mem_Icc.mpr htb_le)
  rw [norm_eq_abs, norm_eq_abs, abs_sub_comm (ΘFn a t), abs_sub_comm t b, abs_of_nonneg (sub_nonneg.mpr htb_le)] at hmvt
  have hle:=le_trans (le_abs_self _) hmvt
  linarith [mul_comm (Real.log K + 2) (b - t)]
 have hcard:(R.card:ℝ) ≤ 5 * K * Real.log K:=by
  have hle1:R.card ≤ ks.card:=Finset.card_image_le
  have hle2:ks.card ≤ (Finset.Icc kMin kMax).card:=Finset.card_filter_le _ _
  have hcard_Icc:(Finset.Icc kMin kMax).card = (kMax + 1 - kMin).toNat:=by rw [Int.card_Icc]
  have hmin_lb:(ΘFn a t - π / 2) / π - 1 < (kMin:ℝ):=Int.sub_one_lt_floor _
  have hmax_ub:(kMax:ℝ) < (ΘFn a b - π / 2) / π + 1:=Int.ceil_lt_add_one _
  have hfrac:(ΘFn a b - ΘFn a t) / π = (ΘFn a b - π / 2) / π - (ΘFn a t - π / 2) / π:=by rw [div_sub_div_same]; congr 1; ring
  have hdiff_k:((kMax + 1 - kMin:ℤ):ℝ) ≤ (ΘFn a b - ΘFn a t) / π + 3:=by push_cast; linarith
  have hcard_real:(R.card:ℝ) ≤ ((kMax + 1 - kMin:ℤ):ℝ):=by
   have h1:(R.card:ℝ) ≤ ((kMax + 1 - kMin).toNat:ℝ):=by exact_mod_cast hle1.trans (hle2.trans hcard_Icc.le)
   have hkmin_le_max:kMin ≤ kMax + 1:=by
    have:(kMin:ℝ) ≤ (kMax:ℝ) + 1:=by
     have h0:0 ≤ ΘFn a b - ΘFn a t:=sub_nonneg.mpr (hΘ_mono.monotoneOn (left_mem_Icc.mpr htb_le) (right_mem_Icc.mpr htb_le) htb_le)
     have hle_Θ:(ΘFn a t - π / 2) / π ≤ (ΘFn a b - π / 2) / π :=
      div_le_div_of_nonneg_right (by linarith [h0]) pi_pos.le
     have hk1:(kMin:ℝ) ≤ (ΘFn a t - π / 2) / π:=Int.floor_le _
     have hk2:(ΘFn a b - π / 2) / π ≤ (kMax:ℝ):=Int.le_ceil _
     linarith
    exact_mod_cast this
   have hnonneg:0 ≤ kMax + 1 - kMin:=sub_nonneg.mpr hkmin_le_max
   have:((kMax + 1 - kMin).toNat:ℝ) = ((kMax + 1 - kMin:ℤ):ℝ):=by exact_mod_cast Int.toNat_of_nonneg hnonneg
   linarith
  have hKpos:0 < K:=by positivity
  have h1:(ΘFn a b - ΘFn a t) / π ≤ (51 / 10 * K) * (Real.log K + 2) / 3:=by
   have hnum:ΘFn a b - ΘFn a t ≤ (51 / 10 * K) * (Real.log K + 2) :=
    hΘ_diff.trans (mul_le_mul_of_nonneg_right hbt (by linarith))
   exact div_le_div₀ (by positivity) hnum (by norm_num) pi_gt_three.le
  have h2:(51 / 10 * K) * (Real.log K + 2) / 3 + 3 ≤ 5 * K * Real.log K:=by
   have hK100:100 ≤ K:=le_trans (by norm_num) hK
   nlinarith only [hK100, hlogK]
  linarith
 exact ⟨R, hR_iff, kOf, hkOf_eq, hkOf_inj, hcard⟩
lemma sum_Icc_telescope_eq (N M:ℕ) (_hN:1 ≤ N) (hNM:N ≤ M) :
  ∑ j ∈ Finset.Icc (N + 1) M, ((1:ℝ) / ((j:ℝ) - 1) - 1 / (j:ℝ)) = 1 / (N:ℝ) - 1 / (M:ℝ):=by
 induction M, hNM using Nat.le_induction with
 | base =>
  have hemp:Finset.Icc (N + 1) N = ∅:=Finset.Icc_eq_empty (by omega)
  rw [hemp, Finset.sum_empty, sub_self]
 | succ m hm ih =>
  have hsub:Finset.Icc (N + 1) (m + 1) = insert (m + 1) (Finset.Icc (N + 1) m):=by ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot:m + 1 ∉ Finset.Icc (N + 1) m:=by simp
  rw [hsub, Finset.sum_insert hnot, ih]
  push_cast
  ring
lemma P_integrable_and_bound {a t b K L:ℝ}
  (_hK:10 ^ 34 ≤ K) (hlogK:70 ≤ Real.log K) (_htb_le:t ≤ b)
  (hD:∀ x ∈ Icc t b, Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2)
  (R:Finset ℝ) (hR_iff:∀ x:ℝ, x ∈ R ↔ x ∈ Icc t b ∧ Real.cos (ΘFn a x) = 0)
  (kOf:ℝ → ℤ) (hkOf_eq:∀ x ∈ R, ΘFn a x = (2 * (kOf x:ℝ) + 1) * π / 2)
  (hkOf_inj:InjOn kOf R) (hcard:(R.card:ℝ) ≤ 5 * K * Real.log K) :
  let P:ℝ → ℝ:=fun s => Real.exp (-2 * |s|) * ‖∑ x ∈ R, eFn ((L + s) * x)‖ ^ 2
  Integrable P ∧ ∫ s:ℝ, P s ≤ 20 * K * Real.log K ^ 2:=by
 intro P
 have hP_cont:Continuous P:=by dsimp [P, eFn]; fun_prop
 have hP_int:Integrable P:=by
  refine (integrable_exp_neg_two_abs.mul_const ((R.card:ℝ) ^ 2)).mono' hP_cont.aestronglyMeasurable
   (ae_of_all _ fun s => ?_)
  dsimp [P]
  have hnorm_sum:‖∑ x ∈ R, eFn ((L + s) * x)‖ ≤ (R.card:ℝ):=by
   calc
    ‖∑ x ∈ R, eFn ((L + s) * x)‖ ≤ ∑ x ∈ R, ‖eFn ((L + s) * x)‖:=norm_sum_le R _
    _ = ∑ _x ∈ R, (1:ℝ):=Finset.sum_congr rfl fun x _ => norm_eFn _
    _ = (R.card:ℝ):=by simp
  have hsq:‖∑ x ∈ R, eFn ((L + s) * x)‖ ^ 2 ≤ (R.card:ℝ) ^ 2 :=
   pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  have hnn:0 ≤ Real.exp (-2 * |s|) * ‖∑ x ∈ R, eFn ((L + s) * x)‖ ^ 2:=by positivity
  rw [abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hsq (exp_pos _).le
 have hP_re:((∫ s:ℝ, P s:ℝ):ℂ) = ∫ s:ℝ, ((P s:ℝ):ℂ) :=
  integral_ofReal.symm
 have hP_expand:∀ s:ℝ, ((P s:ℝ):ℂ) =
   ∑ x ∈ R, ∑ y ∈ R, eFn (L * (x - y)) * (((Real.exp (-2 * |s|):ℝ):ℂ) * eFn (s * (x - y))):=fun s => by
  dsimp [P]
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hconj:starRingEnd ℂ (eFn ((L + s) * y)) = eFn (-((L + s) * y)):=by
   dsimp [eFn]
   rw [← Complex.exp_conj]
   congr 1; simp [Complex.conj_I]
  rw [hconj]
  dsimp [eFn]
  rw [← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring
 have h_int_pair:∀ x y:ℝ, Integrable (fun s:ℝ =>
   eFn (L * (x - y)) * (((Real.exp (-2 * |s|):ℝ):ℂ) * eFn (s * (x - y)))):=fun x y =>
  (fourier_exp_neg_two_abs (x - y)).1.const_mul _
 have h_int_x:∀ x ∈ R, Integrable (fun s =>
   ∑ y ∈ R, eFn (L * (x - y)) * (((Real.exp (-2 * |s|):ℝ):ℂ) * eFn (s * (x - y)))):=by
  intro x _
  have:∀ T:Finset ℝ, Integrable (fun s =>
    ∑ y ∈ T, eFn (L * (x - y)) * (((Real.exp (-2 * |s|):ℝ):ℂ) * eFn (s * (x - y)))):=by
   intro T; induction T using Finset.induction_on with
   | empty => simp
   | insert y T hy ih =>
    simp_rw [Finset.sum_insert hy]
    exact (h_int_pair x y).add ih
  exact this R
 have h_sum_int:∀ (T:Finset ℝ) (f:ℝ → ℝ → ℂ),
   (∀ x ∈ T, Integrable (f x)) →
   ∫ s:ℝ, ∑ x ∈ T, f x s = ∑ x ∈ T, ∫ s:ℝ, f x s:=by
  have h_int_fin:∀ (T:Finset ℝ) (f:ℝ → ℝ → ℂ),
    (∀ x ∈ T, Integrable (f x)) →
    Integrable (fun s => ∑ x ∈ T, f x s):=by
   intro T f hf
   induction T using Finset.induction_on with
   | empty => simp
   | insert x T hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x T)).add
     (ih fun z hz => hf z (Finset.mem_insert_of_mem hz))
  intro T f hf
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
   simp_rw [Finset.sum_insert hx]
   rw [integral_add (hf x (Finset.mem_insert_self x T))
      (h_int_fin T f fun z hz => hf z (Finset.mem_insert_of_mem hz)),
     ih fun z hz => hf z (Finset.mem_insert_of_mem hz)]
 have hint_P_eq:((∫ s:ℝ, P s:ℝ):ℂ) =
   ∑ x ∈ R, ∑ y ∈ R, eFn (L * (x - y)) * ((4 / (4 + (x - y) ^ 2):ℝ):ℂ):=by
  rw [hP_re]
  simp_rw [hP_expand]
  rw [h_sum_int R _ h_int_x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h_sum_int R _ (fun y _ => h_int_pair x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [MeasureTheory.integral_const_mul, (fourier_exp_neg_two_abs (x - y)).2]
 have hint_P_le:∫ s:ℝ, P s ≤ ∑ x ∈ R, ∑ y ∈ R, 4 / (4 + (x - y) ^ 2):=by
  have hnn:0 ≤ ∫ s:ℝ, P s:=integral_nonneg fun s => by dsimp [P]; positivity
  have hnorm:‖((∫ s:ℝ, P s:ℝ):ℂ)‖ = ∫ s:ℝ, P s:=by rw [Complex.norm_real, norm_of_nonneg hnn]
  rw [← hnorm, hint_P_eq]
  calc
   ‖∑ x ∈ R, ∑ y ∈ R, eFn (L * (x - y)) * ((4 / (4 + (x - y) ^ 2):ℝ):ℂ)‖ ≤
     ∑ x ∈ R, ‖∑ y ∈ R, eFn (L * (x - y)) * ((4 / (4 + (x - y) ^ 2):ℝ):ℂ)‖:=norm_sum_le R _
   _ ≤ ∑ x ∈ R, ∑ y ∈ R, ‖eFn (L * (x - y)) * ((4 / (4 + (x - y) ^ 2):ℝ):ℂ)‖ :=
    Finset.sum_le_sum fun x _ => norm_sum_le R _
   _ = ∑ x ∈ R, ∑ y ∈ R, 4 / (4 + (x - y) ^ 2):=by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [norm_mul, norm_eFn, one_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
 have hspacing:∀ x ∈ R, ∀ y ∈ R,
   (π / (Real.log K + 2)) * |(kOf x:ℝ) - (kOf y:ℝ)| ≤ |x - y|:=fun x hx y hy => by
  have hx_tb:=(hR_iff x).mp hx |>.1
  have hy_tb:=(hR_iff y).mp hy |>.1
  have hconv:Convex ℝ (Icc t b):=convex_Icc t b
  have hd:∀ z ∈ Icc t b, HasDerivWithinAt (ΘFn a) (DFn a z) (Icc t b) z:=fun z _ =>
   (ΘFn_hasDerivAt a z).hasDerivWithinAt
  have hbd:∀ z ∈ Icc t b, ‖DFn a z‖ ≤ Real.log K + 2:=fun z hz => by
   rw [norm_eq_abs, abs_of_nonneg (by linarith [(hD z hz).1])]
   exact (hD z hz).2
  have hmvt:=hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hx_tb hy_tb
  rw [norm_eq_abs, norm_eq_abs] at hmvt
  have hΘ_diff:|ΘFn a x - ΘFn a y| = π * |(kOf x:ℝ) - (kOf y:ℝ)|:=by
   rw [hkOf_eq x hx, hkOf_eq y hy]
   rw [show (2 * (kOf x:ℝ) + 1) * π / 2 - (2 * (kOf y:ℝ) + 1) * π / 2 = π * ((kOf x:ℝ) - (kOf y:ℝ)) by ring]
   rw [abs_mul, abs_of_pos pi_pos]
  rw [abs_sub_comm (ΘFn a y), abs_sub_comm y x] at hmvt
  rw [hΘ_diff] at hmvt
  have hlog_pos:0 < Real.log K + 2:=by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hlog_pos]
  linarith [mul_comm (Real.log K + 2) |x - y|]
 have hinner_bd:∀ x ∈ R, ∑ y ∈ R, 4 / (4 + (x - y) ^ 2) ≤ 4 * Real.log K:=fun x hx => by
  set Δ:ℝ:=π / (Real.log K + 2)
  have hΔ_pos:0 < Δ:=div_pos pi_pos (by linarith)
  set N:ℕ:=Nat.ceil (2 / Δ) + 1
  have hN1:1 ≤ N:=Nat.succ_le_succ (Nat.zero_le _)
  have hN_eq:(N:ℝ) = (Nat.ceil (2 / Δ):ℝ) + 1:=by simp [N]
  have hN2:(2:ℝ) / Δ ≤ (N:ℝ):=by
   have:=Nat.le_ceil (2 / Δ)
   linarith
  have hN_ge2:2 ≤ N:=by
   have hΔ_lt:Δ < 2:=by
    have hpi:π < 3.15:=pi_lt_d2
    have hden:(72:ℝ) ≤ Real.log K + 2:=by linarith
    dsimp [Δ]
    rw [div_lt_iff₀ (by linarith)]
    linarith
   have h1:1 < 2 / Δ:=(one_lt_div hΔ_pos).mpr hΔ_lt
   have:1 ≤ Nat.ceil (2 / Δ):=Nat.ceil_pos.mpr (by linarith)
   have:N = Nat.ceil (2 / Δ) + 1:=rfl
   omega
  let nearR:=R.filter (fun y => (kOf y - kOf x).natAbs ≤ N)
  let farR:=R.filter (fun y => N < (kOf y - kOf x).natAbs)
  have hpart:∑ y ∈ R, 4 / (4 + (x - y) ^ 2) =
    (∑ y ∈ nearR, 4 / (4 + (x - y) ^ 2)) + (∑ y ∈ farR, 4 / (4 + (x - y) ^ 2)):=by
   have:=Finset.sum_filter_add_sum_filter_not R (fun y => (kOf y - kOf x).natAbs ≤ N)
    (fun y => 4 / (4 + (x - y) ^ 2))
   simpa [nearR, farR, not_le] using this.symm
  have hnear_bd:∑ y ∈ nearR, 4 / (4 + (x - y) ^ 2) ≤ 4 / Δ + 5:=by
   have hterm1:∀ y ∈ nearR, 4 / (4 + (x - y) ^ 2) ≤ 1:=fun y _ =>
    div_le_one_of_le₀ (by linarith [sq_nonneg (x - y)]) (by positivity)
   have hsum1:∑ y ∈ nearR, 4 / (4 + (x - y) ^ 2) ≤ (nearR.card:ℝ):=by simpa using Finset.sum_le_card_nsmul nearR _ 1 hterm1
   have hinj_diff:InjOn (fun y => kOf y - kOf x) nearR:=fun y1 hy1 y2 hy2 heq =>
    hkOf_inj (Finset.filter_subset _ R hy1) (Finset.filter_subset _ R hy2) (by linarith)
   have him_sub:nearR.image (fun y => kOf y - kOf x) ⊆ Finset.Icc (-(N:ℤ)) (N:ℤ):=fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hle:=(Finset.mem_filter.mp hy).2
    have hle_z:|kOf y - kOf x| ≤ (N:ℤ):=by
     rw [Int.abs_eq_natAbs]
     exact_mod_cast hle
    rw [Finset.mem_Icc]; exact abs_le.mp hle_z
   have hcard_near:nearR.card ≤ 2 * N + 1:=by
    rw [← Finset.card_image_of_injOn hinj_diff]
    have h1:=Finset.card_le_card him_sub
    rw [Int.card_Icc] at h1
    omega
   have hN_ub:(N:ℝ) ≤ 2 / Δ + 2:=by
    have:=Nat.ceil_lt_add_one (by positivity:0 ≤ 2 / Δ)
    linarith
   have h1:(nearR.card:ℝ) ≤ 2 * (N:ℝ) + 1:=by exact_mod_cast hcard_near
   linarith [show 2 * (2 / Δ + 2) + 1 = 4 / Δ + 5 by ring]
  have hfar_bd:∑ y ∈ farR, 4 / (4 + (x - y) ^ 2) ≤ 4 / Δ:=by
   set Mmax:ℕ:=(farR.sup fun y => (kOf y - kOf x).natAbs) + N + 1
   let g:ℝ → ℕ × Bool:=fun y => ((kOf y - kOf x).natAbs, decide (kOf x ≤ kOf y))
   let dom:Finset (ℕ × Bool):=(Finset.Icc (N + 1) Mmax) ×ˢ ({true, false}:Finset Bool)
   have hg_inj:InjOn g farR:=fun y1 hy1 y2 hy2 heq => by
    dsimp [g] at heq
    have h1:=congrArg Prod.fst heq
    have h2:=congrArg Prod.snd heq
    have hsign:kOf x ≤ kOf y1 ↔ kOf x ≤ kOf y2:=by simpa [decide_eq_decide] using h2
    have hk_eq:kOf y1 = kOf y2:=by
     by_cases hle1:kOf x ≤ kOf y1
     ·
      have hle2:=hsign.mp hle1
      have habs1:(kOf y1 - kOf x).natAbs = (kOf y2 - kOf x).natAbs:=h1
      omega
     ·
      have hlt2:¬ kOf x ≤ kOf y2:=fun h => hle1 (hsign.mpr h)
      have habs1:(kOf y1 - kOf x).natAbs = (kOf y2 - kOf x).natAbs:=h1
      omega
    exact hkOf_inj (Finset.filter_subset _ R hy1) (Finset.filter_subset _ R hy2) hk_eq
   have hg_mem:∀ y ∈ farR, g y ∈ dom:=fun y hy => by
    dsimp [g, dom]
    rw [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨(Finset.mem_filter.mp hy).2, ?_⟩, by cases decide (kOf x ≤ kOf y) <;> simp⟩
    have hsup:(kOf y - kOf x).natAbs ≤ farR.sup fun z => (kOf z - kOf x).natAbs :=
     Finset.le_sup (f:=fun z => (kOf z - kOf x).natAbs) hy
    have hMmax:Mmax = (farR.sup fun z => (kOf z - kOf x).natAbs) + N + 1:=rfl
    omega
   let w:ℕ × Bool → ℝ:=fun jb => 4 / (4 + ((jb.1:ℝ) * Δ) ^ 2)
   have hterm_le:∀ y ∈ farR, 4 / (4 + (x - y) ^ 2) ≤ w (g y):=fun y hy => by
    have hyR:=Finset.filter_subset _ R hy
    have hsp:=hspacing x hx y hyR
    have habs_eq:|(kOf x:ℝ) - (kOf y:ℝ)| = ((kOf y - kOf x).natAbs:ℝ):=by rw [abs_sub_comm, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_eq] at hsp
    have hsq_le:((g y).1:ℝ) ^ 2 * Δ ^ 2 ≤ (x - y) ^ 2:=by
     have hsq:=pow_le_pow_left₀ (by positivity) hsp 2
     rw [sq_abs] at hsq
     linarith [show (Δ * ((kOf y - kOf x).natAbs:ℝ)) ^ 2 = ((g y).1:ℝ) ^ 2 * Δ ^ 2 by ring]
    dsimp [w]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    linarith [show ((g y).1:ℝ) ^ 2 * Δ ^ 2 = (((g y).1:ℝ) * Δ) ^ 2 by ring]
   have hsum_far1:∑ y ∈ farR, 4 / (4 + (x - y) ^ 2) ≤ ∑ y ∈ farR, w (g y):=Finset.sum_le_sum hterm_le
   have hsum_far2:∑ y ∈ farR, w (g y) ≤ ∑ jb ∈ dom, w jb:=by
    calc
     ∑ y ∈ farR, w (g y) = ∑ jb ∈ farR.image g, w jb :=
      (Finset.sum_image (fun y1 hy1 y2 hy2 heq => hg_inj hy1 hy2 heq)).symm
     _ ≤ ∑ jb ∈ dom, w jb :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
       rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hg_mem y hy)
       (fun _ _ _ => by dsimp [w]; positivity)
   have hdom_eq:∑ jb ∈ dom, w jb = 2 * ∑ j ∈ Finset.Icc (N + 1) Mmax, 4 / (4 + ((j:ℝ) * Δ) ^ 2):=by
    dsimp [dom, w]
    rw [Finset.sum_product]
    have hbool:∀ j:ℕ, ∑ b ∈ ({true, false}:Finset Bool), (4:ℝ) / (4 + ((j:ℝ) * Δ) ^ 2) =
      2 * (4 / (4 + ((j:ℝ) * Δ) ^ 2)):=fun j => by
     rw [Finset.sum_pair (by decide)]; ring
    simp_rw [hbool, ← Finset.mul_sum]
   have htel_step:∀ j ∈ Finset.Icc (N + 1) Mmax,
     4 / (4 + ((j:ℝ) * Δ) ^ 2) ≤ (4 / Δ ^ 2) * ((1:ℝ) / ((j:ℝ) - 1) - 1 / (j:ℝ)):=fun j hj => by
    rw [Finset.mem_Icc] at hj
    have hj2:(2:ℝ) ≤ (j:ℝ):=by exact_mod_cast le_trans hN_ge2 (by omega)
    have hjpos:(0:ℝ) < (j:ℝ):=by linarith
    have hj1pos:(0:ℝ) < (j:ℝ) - 1:=by linarith
    have hsub_eq:(1:ℝ) / ((j:ℝ) - 1) - 1 / (j:ℝ) = 1 / ((j:ℝ) * ((j:ℝ) - 1)):=by field_simp [hjpos.ne', hj1pos.ne']; ring
    rw [hsub_eq]
    have h1:4 / (4 + ((j:ℝ) * Δ) ^ 2) ≤ 4 / ((j:ℝ) * Δ) ^ 2 :=
     div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2:4 / ((j:ℝ) * Δ) ^ 2 ≤ (4 / Δ ^ 2) * (1 / ((j:ℝ) * ((j:ℝ) - 1))):=by
     rw [show 4 / ((j:ℝ) * Δ) ^ 2 = (4 / Δ ^ 2) * (1 / ((j:ℝ) * (j:ℝ))) by field_simp [hjpos.ne', hΔ_pos.ne']]
     refine mul_le_mul_of_nonneg_left ?_ (by positivity)
     refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
     nlinarith
    exact h1.trans h2
   have htel_sum:∑ j ∈ Finset.Icc (N + 1) Mmax, 4 / (4 + ((j:ℝ) * Δ) ^ 2) ≤
     (4 / Δ ^ 2) * (1 / (N:ℝ)):=by
    calc
     _ ≤ ∑ j ∈ Finset.Icc (N + 1) Mmax, (4 / Δ ^ 2) * ((1:ℝ) / ((j:ℝ) - 1) - 1 / (j:ℝ)) :=
      Finset.sum_le_sum htel_step
     _ = (4 / Δ ^ 2) * ∑ j ∈ Finset.Icc (N + 1) Mmax, ((1:ℝ) / ((j:ℝ) - 1) - 1 / (j:ℝ)) :=
      (Finset.mul_sum _ _ _).symm
     _ = (4 / Δ ^ 2) * (1 / (N:ℝ) - 1 / (Mmax:ℝ)):=by rw [sum_Icc_telescope_eq N Mmax hN1 (by omega)]
     _ ≤ (4 / Δ ^ 2) * (1 / (N:ℝ)):=by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have:(0:ℝ) ≤ 1 / (Mmax:ℝ):=by positivity
      linarith
   have hN_inv:(1:ℝ) / (N:ℝ) ≤ Δ / 2:=by
    have hN_pos:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN1
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    have:2 ≤ (N:ℝ) * Δ:=by
     calc
      2 = (2 / Δ) * Δ:=by field_simp [hΔ_pos.ne']
      _ ≤ (N:ℝ) * Δ:=mul_le_mul_of_nonneg_right hN2 hΔ_pos.le
    linarith
   have hfin:2 * ((4 / Δ ^ 2) * (1 / (N:ℝ))) ≤ 4 / Δ:=by
    calc
     2 * ((4 / Δ ^ 2) * (1 / (N:ℝ))) ≤ 2 * ((4 / Δ ^ 2) * (Δ / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_inv (by positivity)) (by norm_num)
     _ = 4 / Δ:=by field_simp [hΔ_pos.ne']
   linarith
  have h8:8 / Δ + 5 ≤ 4 * Real.log K:=by
   have heq:8 / Δ = 8 * (Real.log K + 2) / π:=by dsimp [Δ]; field_simp [pi_pos.ne']
   have hpi:8 * (Real.log K + 2) / π ≤ 8 * (Real.log K + 2) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) pi_gt_three.le
   linarith
  linarith [show 4 / Δ + 5 + 4 / Δ = 8 / Δ + 5 by ring]
 have hdouble:∑ x ∈ R, ∑ y ∈ R, 4 / (4 + (x - y) ^ 2) ≤ (R.card:ℝ) * (4 * Real.log K):=by
  calc
   ∑ x ∈ R, ∑ y ∈ R, 4 / (4 + (x - y) ^ 2) ≤ ∑ _x ∈ R, 4 * Real.log K:=Finset.sum_le_sum hinner_bd
   _ = (R.card:ℝ) * (4 * Real.log K):=by simp
 have hfinal:(R.card:ℝ) * (4 * Real.log K) ≤ 20 * K * Real.log K ^ 2:=by
  calc
   (R.card:ℝ) * (4 * Real.log K) ≤ (5 * K * Real.log K) * (4 * Real.log K) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
   _ = 20 * K * Real.log K ^ 2:=by ring
 exact ⟨hP_int, le_trans hint_P_le (le_trans hdouble hfinal)⟩
end R07cV2Proof
open R07cV2Proof
open R07cV2Proof Real MeasureTheory Filter Set intervalIntegral in
theorem Conjectures.TriangleLogSaving.R07cV2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let z : ℝ → ℂ := fun x => 1/4+Complex.I*(x:ℂ)/2
let v : ℝ → ℝ := fun x =>
 ((deriv Complex.Gamma (z x) / Complex.Gamma (z x)).re-Real.log Real.pi)/2
let θ : ℝ → ℝ := fun x => ∫ r in (0:ℝ)..x, v r
let w := Real.smoothTransition
∃ C t₀ : ℝ, 0 < C ∧ 100 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
let b := t+2*Real.sqrt t
let K := (⌊Real.sqrt (b/(2*Real.pi))⌋₊:ℝ)
let a := t-K/2
let Θ : ℝ → ℝ := fun x => θ x-θ (x-a)
let D : ℝ → ℝ := fun x => v x-v (x-a)
let L := 4*D (a+3*K)
let G : ℝ → ℝ := fun x => w (x-t)*w (b-x)
let term : ℝ → ℤ → ℂ := fun s m => if m = 2 then 0 else
 (-1:ℂ)^m/(Real.pi:ℂ) * ∫ x in t..b,
  ((G x * D x:ℝ):ℂ)*e ((L+s)*x-2*(m:ℝ)*Θ x)
let J := Set.Icc (-1/2:ℝ) (1/2)
let H : ℝ → ℝ := fun s => Real.exp (-2*|s|)*‖∑' m : ℤ, term s m‖^2
(∀ s ∈ J, Summable (fun m => ‖term s m‖)) ∧
MeasureTheory.IntegrableOn H J ∧ (∫ s in J, H s) ≤ C*Real.log K^2 ∧
∃ R : Finset ℝ, (∀ x : ℝ, x ∈ R ↔ x ∈ Set.Icc t b ∧ Real.cos (Θ x) = 0) ∧
let P : ℝ → ℝ := fun s => Real.exp (-2*|s|)*‖∑ x ∈ R, e ((L+s)*x)‖^2
MeasureTheory.Integrable P ∧ (∫ s : ℝ, P s) ≤ C*K*Real.log K^2) := by
 dsimp only
 obtain ⟨C1, C2, hC1, hC2, hbd1, hbd2, hzero⟩:=smoothTransition_deriv2_bounds
 refine ⟨max 20 (HConst C1 C2), (10 ^ 70:ℝ), by positivity, by norm_num, fun t ht0 => ?_⟩
 set b:=t + 2 * Real.sqrt t
 set K:=(⌊Real.sqrt (b / (2 * π))⌋₊:ℝ)
 set a:=t - K / 2
 set L:=4 * DFn a (a + 3 * K)
 have ht0':max (10 ^ 70:ℝ) (10 ^ 20 * (1:ℝ) ^ 4) ≤ t:=by
  have:max (10 ^ 70:ℝ) (10 ^ 20 * (1:ℝ) ^ 4) = (10 ^ 70:ℝ):=max_eq_left (by norm_num)
  linarith
 obtain ⟨hK34, _, hlogK, _, _, ht_ge, htb_le, hb_le, h2sqrt_lb, h2sqrt_ub⟩ :=
  params_basic (Cw:=1) le_rfl ht0'
 have hD_all:=D_bounds_on_Icc (Cw:=1) le_rfl ht0'
 have htb_diff:5 * K ≤ b - t:=by dsimp [b]; linarith
 have hbt_ub:b - t ≤ 51 / 10 * K:=by dsimp [b]; linarith
 have hG_props:=G1_G2_props (t:=t) (b:=b) hC1 hC2 hbd1 hbd2 hzero
 have hD_bounds5:∀ x ∈ Icc t b,
   Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧
   -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) ∧
   |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2:=fun x hx =>
  (hD_all x hx).2.2
 have hD_bounds2:∀ x ∈ Icc t b,
   Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2:=fun x hx =>
  ⟨(hD_all x hx).2.2.1, (hD_all x hx).2.2.2.1⟩
 obtain ⟨hCH_pos, hterm_sum, hH_int, hH_le⟩ :=
  term_summable_and_H_bound hK34 hlogK hC1 hC2 rfl htb_diff hbt_ub rfl hG_props hD_bounds5
 obtain ⟨R, hR_iff, kOf, hkOf_eq, hkOf_inj, hcard⟩ :=
  exists_cos_Theta_zeros_finset hK34 hlogK htb_le hbt_ub hD_bounds2
 obtain ⟨hP_int, hP_le⟩ :=
  P_integrable_and_bound (L:=L) hK34 hlogK htb_le hD_bounds2 R hR_iff kOf hkOf_eq hkOf_inj hcard
 have hKpos:0 < K:=by positivity
 have hlogK_nn:0 ≤ Real.log K ^ 2:=sq_nonneg _
 have hC_geH:HConst C1 C2 ≤ max 20 (HConst C1 C2):=le_max_right _ _
 have hC_ge20:(20:ℝ) ≤ max 20 (HConst C1 C2):=le_max_left _ _
 refine ⟨hterm_sum, hH_int, hH_le.trans (mul_le_mul_of_nonneg_right hC_geH hlogK_nn), R, hR_iff, hP_int, ?_⟩
 calc
  (∫ s:ℝ, Real.exp (-2 * |s|) * ‖∑ x ∈ R, eFn ((L + s) * x)‖ ^ 2) ≤
    20 * K * Real.log K ^ 2:=hP_le
  _ ≤ max 20 (HConst C1 C2) * K * Real.log K ^ 2:=by
   have:20 * (K * Real.log K ^ 2) ≤ max 20 (HConst C1 C2) * (K * Real.log K ^ 2) :=
    mul_le_mul_of_nonneg_right hC_ge20 (by positivity)
   linarith
