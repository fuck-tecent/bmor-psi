import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Gamma.Stirling
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
open Complex Real MeasureTheory Filter Set intervalIntegral AnalyticNumberTheory.AnalyticTools.Gamma
open scoped Topology
namespace R07bV2Proof
def eFn (x : ℝ) : ℂ := Complex.exp (I * (x : ℂ))
def zFn (x : ℝ) : ℂ := 1 / 4 + I * (x : ℂ) / 2
noncomputable def vFn (x : ℝ) : ℝ := ((deriv Complex.Gamma (zFn x) / Complex.Gamma (zFn x)).re - Real.log π) / 2
lemma eFn_continuous : Continuous eFn := by
 unfold eFn
 fun_prop
lemma eFn_hasDerivAt (u : ℝ → ℝ) (u' x : ℝ) (hu : HasDerivAt u u' x) :
   HasDerivAt (fun y => eFn (u y)) (I * (u' : ℂ) * eFn (u x)) x := by
 have huC : HasDerivAt (fun y : ℝ => (u y : ℂ)) (u' : ℂ) x := hu.ofReal_comp
 have hmul : HasDerivAt (fun y : ℝ => I * (u y : ℂ)) (I * (u' : ℂ)) x := huC.const_mul I
 simpa [eFn, mul_comm, mul_left_comm, mul_assoc] using hmul.cexp
lemma norm_eFn (x : ℝ) : ‖eFn x‖ = 1 := by
 unfold eFn
 rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
lemma norm_eFn_sub_eFn_le (a b : ℝ) : ‖eFn a - eFn b‖ ≤ |a - b| := by
 have hc : ∀ x ∈ uIcc b a, HasDerivAt eFn (I * eFn x) x := by
   intro x _
   simpa using eFn_hasDerivAt id 1 x (hasDerivAt_id x)
 have hbd : ∀ x ∈ uIcc b a, ‖I * eFn x‖ ≤ (1 : ℝ) := by
   intro x _
   rw [norm_mul, norm_I, norm_eFn, one_mul]
 have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun x hx => (hc x hx).hasDerivWithinAt) hbd (convex_uIcc b a)
   (left_mem_uIcc) (right_mem_uIcc)
 simpa [one_mul, Real.norm_eq_abs] using h
lemma zFn_mem_slitPlane (x : ℝ) : zFn x ∈ slitPlane := by
 rw [Complex.mem_slitPlane_iff]
 left
 simp [zFn]
lemma zFn_ne_zero (x : ℝ) : zFn x ≠ 0 := slitPlane_ne_zero (zFn_mem_slitPlane x)
lemma zFn_hasDerivAt (x : ℝ) : HasDerivAt zFn (I / 2) x := by
 have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
 have h2 : HasDerivAt (fun t : ℝ => (1 / 4 : ℂ) + I * (t : ℂ) / 2)
     (0 + I * 1 / 2) x := (hasDerivAt_const x (1 / 4 : ℂ)).add ((h1.const_mul I).div_const 2)
 exact h2.congr_deriv (by ring)
lemma norm_closedBall_slitPlane {x : ℝ} (hx : 16 ≤ x) {w : ℂ}
   (hw : w ∈ Metric.closedBall (zFn x) (x / 8)) :
   w ∈ slitPlane ∧ (3 : ℝ) * x / 8 ≤ w.im ∧ (3 : ℝ) * x / 8 ≤ ‖w‖ ∧ |w.re| ≤ w.im := by
 have hdist : ‖w - zFn x‖ ≤ x / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
 have hre_sub : |w.re - 1 / 4| ≤ x / 8 := by
   have h1 := (abs_re_le_norm (w - zFn x)).trans hdist
   simpa [zFn] using h1
 have him_sub : |w.im - x / 2| ≤ x / 8 := by
   have h1 := (abs_im_le_norm (w - zFn x)).trans hdist
   simpa [zFn] using h1
 have him : 3 * x / 8 ≤ w.im := by linarith [(abs_le.mp him_sub).1]
 have hw_im_pos : 0 < w.im := by linarith
 have hw_slit : w ∈ slitPlane := by
   rw [Complex.mem_slitPlane_iff]
   right
   exact hw_im_pos.ne'
 have hre_abs : |w.re| ≤ x / 4 := by
   have := abs_le.mp hre_sub
   exact abs_le.mpr ⟨by linarith, by linarith⟩
 have hre_le_im : |w.re| ≤ w.im := by linarith
 have hnorm : 3 * x / 8 ≤ ‖w‖ := him.trans (abs_im_le_norm w |>.trans' (le_abs_self w.im))
 exact ⟨hw_slit, him, hnorm, hre_le_im⟩
lemma cos_half_arg_inv_cubed_le {w : ℂ} (him : 0 < w.im) (hre : |w.re| ≤ w.im) :
   (Real.cos (w.arg / 2))⁻¹ ^ 3 ≤ 27 := by
 have hw_ne : w ≠ 0 := by
   intro h
   rw [h, Complex.zero_im] at him
   linarith
 have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
 have hsq : w.re ^ 2 ≤ w.im ^ 2 := by
   rw [← sq_abs w.re]
   exact sq_le_sq' (by linarith [abs_nonneg w.re]) hre
 have hnormSq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
   rw [← normSq_eq_norm_sq, normSq_apply]
   ring
 have hre_sq : 2 * w.re ^ 2 ≤ ‖w‖ ^ 2 := by linarith
 have hneg : -(‖w‖ * (3 / 4 : ℝ)) ≤ w.re := by
   have h916 : (w.re) ^ 2 ≤ (‖w‖ * (3 / 4 : ℝ)) ^ 2 := by
     have : (0 : ℝ) ≤ ‖w‖ ^ 2 := sq_nonneg _
     linarith
   exact (abs_le_of_sq_le_sq' h916 (by positivity)).1
 have hcos_eq : Real.cos w.arg = w.re / ‖w‖ := by
   have h := Complex.norm_mul_cos_arg w
   field_simp [hw_pos.ne']
   linarith
 have hcos_ge : (-3 / 4 : ℝ) ≤ Real.cos w.arg := by
   rw [hcos_eq, le_div_iff₀ hw_pos]
   linarith
 have hcos2 : 1 / 8 ≤ Real.cos (w.arg / 2) ^ 2 := by
   have h := Real.cos_two_mul (w.arg / 2)
   rw [show 2 * (w.arg / 2) = w.arg by ring] at h
   nlinarith
 have hw_slit : w ∈ slitPlane := by
   rw [Complex.mem_slitPlane_iff]
   exact Or.inr him.ne'
 have hc_pos : 0 < Real.cos (w.arg / 2) := cos_half_arg_pos_of_mem_slitPlane hw_slit
 have hinv_le : (Real.cos (w.arg / 2))⁻¹ ≤ 3 := by
   rw [inv_le_iff_one_le_mul₀ hc_pos]
   have hsq1 : (1 : ℝ) ≤ (3 * Real.cos (w.arg / 2)) ^ 2 := by linarith
   have hc_le : 1 / 3 ≤ Real.cos (w.arg / 2) := by
     have := le_of_sq_le_sq (by nlinarith : (1 / 3 : ℝ) ^ 2 ≤ Real.cos (w.arg / 2) ^ 2) hc_pos.le
     exact this
   linarith
 calc
   (Real.cos (w.arg / 2))⁻¹ ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr hc_pos.le) hinv_le 3
   _ = 27 := by norm_num
lemma stirlingRemainder_deriv_ball_bound {x : ℝ} (hx : 16 ≤ x) {w : ℂ}
   (hw : w ∈ Metric.closedBall (zFn x) (x / 8)) :
   ‖deriv stirlingRemainder w‖ ≤ 20 / x ^ 2 := by
 obtain ⟨hslit, him, hnorm, hre⟩ := norm_closedBall_slitPlane hx hw
 have him_pos : 0 < w.im := by linarith
 have hc3 := cos_half_arg_inv_cubed_le him_pos hre
 have hbd := norm_deriv_stirlingRemainder_le hslit
 have hnorm_sq : (9 : ℝ) * x ^ 2 / 64 ≤ ‖w‖ ^ 2 := by
   have : (3 * x / 8) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm 2
   linarith
 have hxpos : 0 < x := by linarith
 calc
   ‖deriv stirlingRemainder w‖
       ≤ (1 + (Real.cos (w.arg / 2))⁻¹ ^ 3) / (12 * ‖w‖ ^ 2) := hbd
   _ ≤ (1 + 27) / (12 * (9 * x ^ 2 / 64)) := by gcongr
   _ = 448 / (27 * x ^ 2) := by ring
   _ ≤ 20 / x ^ 2 := by
       have hx2 : 0 < x ^ 2 := sq_pos_of_pos hxpos
       rw [div_le_div_iff₀ (by positivity) hx2]
       nlinarith
lemma stirlingRemainder_higher_derivs {x : ℝ} (hx : 16 ≤ x) :
   ‖deriv (deriv stirlingRemainder) (zFn x)‖ ≤ 160 / x ^ 3 ∧ ‖iteratedDeriv 2 (deriv stirlingRemainder) (zFn x)‖ ≤ 2600 / x ^ 4 := by
 let R : ℂ → ℂ := deriv stirlingRemainder
 have hR_ana : AnalyticOnNhd ℂ R slitPlane := analyticOnNhd_stirlingRemainder.deriv
 have hball_sub : Metric.closedBall (zFn x) (x / 8) ⊆ slitPlane := fun w hw =>
   (norm_closedBall_slitPlane hx hw).1
 have hR_diff : DiffContOnCl ℂ R (Metric.ball (zFn x) (x / 8)) := by
   have hd : DifferentiableOn ℂ R (Metric.closedBall (zFn x) (x / 8)) := fun w hw => (hR_ana w (hball_sub hw)).differentiableAt.differentiableWithinAt
   exact ⟨hd.mono Metric.ball_subset_closedBall, hd.continuousOn.mono (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)⟩
 have hC : ∀ w ∈ Metric.sphere (zFn x) (x / 8), ‖R w‖ ≤ 20 / x ^ 2 := fun w hw =>
   stirlingRemainder_deriv_ball_bound hx (Metric.sphere_subset_closedBall hw)
 have hr : 0 < x / 8 := by positivity
 have h1 : ‖iteratedDeriv 1 R (zFn x)‖ ≤ (1 : ℕ).factorial * (20 / x ^ 2) / (x / 8) ^ 1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr hR_diff hC
 have h2 : ‖iteratedDeriv 2 R (zFn x)‖ ≤ (2 : ℕ).factorial * (20 / x ^ 2) / (x / 8) ^ 2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hR_diff hC
 rw [iteratedDeriv_one] at h1
 constructor
 · refine h1.trans_eq ?_
   simp [Nat.factorial]
   ring
 · refine h2.trans ?_
   have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
   rw [hfac2]
   have hx4 : 0 < x ^ 4 := pow_pos (by linarith : 0 < x) 4
   have : (2 : ℝ) * (20 / x ^ 2) / (x / 8) ^ 2 = 2560 / x ^ 4 := by ring
   rw [this]
   gcongr
   norm_num
noncomputable def sRem1 : ℂ → ℂ := deriv stirlingRemainder
noncomputable def sRem2 : ℂ → ℂ := deriv sRem1
noncomputable def sRem3 : ℂ → ℂ := deriv sRem2
lemma sRem2_eq (z : ℂ) :
   sRem2 z = deriv (deriv stirlingRemainder) z := rfl
lemma sRem3_eq (z : ℂ) :
   sRem3 z = iteratedDeriv 2 (deriv stirlingRemainder) z := by
 unfold sRem3 sRem2 sRem1
 rw [iteratedDeriv_succ, iteratedDeriv_one]
noncomputable def vd1 (x : ℝ) : ℝ := x / (2 * (1 / 4 + x ^ 2)) + x / (2 * (1 / 4 + x ^ 2) ^ 2) - (sRem2 (zFn x)).im / 4
noncomputable def vd2 (x : ℝ) : ℝ := (1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3) - (sRem3 (zFn x)).re / 8
lemma vFn_eq (x : ℝ) :
   vFn x = Real.log (1 / 4 + x ^ 2) / 4 - 1 / (4 * (1 / 4 + x ^ 2)) + (sRem1 (zFn x)).re / 2 - (Real.log 4 / 4 + Real.log π / 2) := by
 have hz : zFn x ∈ slitPlane := zFn_mem_slitPlane x
 have hst := digamma_eq_stirling hz
 have hdig : deriv Complex.Gamma (zFn x) / Complex.Gamma (zFn x) = AnalyticNumberTheory.AnalyticTools.Gamma.digamma (zFn x) := rfl
 have hlog_re : (Complex.log (zFn x)).re = Real.log ‖zFn x‖ := log_re (zFn x)
 have hnorm_sq : ‖zFn x‖ ^ 2 = (1 / 4 + x ^ 2) / 4 := by
   rw [← normSq_eq_norm_sq, normSq_apply]
   simp [zFn]
   ring
 have hlog_norm : Real.log ‖zFn x‖ = (Real.log (1 / 4 + x ^ 2) - Real.log 4) / 2 := by
   have h2 : 2 * Real.log ‖zFn x‖ = Real.log (‖zFn x‖ ^ 2) := by
     rw [Real.log_pow]
     norm_num
   have h3 : Real.log ((1 / 4 + x ^ 2) / 4) = Real.log (1 / 4 + x ^ 2) - Real.log 4 := Real.log_div (by positivity) (by norm_num)
   rw [hnorm_sq, h3] at h2
   linarith
 have hinv_re : (1 / (2 * zFn x)).re = 1 / (2 * (1 / 4 + x ^ 2)) := by
   have h2z : 2 * zFn x = (1 / 2 : ℂ) + I * (x : ℂ) := by
     simp [zFn]
     ring
   rw [h2z, one_div, Complex.inv_re]
   have hnsq : normSq ((1 / 2 : ℂ) + I * (x : ℂ)) = 1 / 4 + x ^ 2 := by
     rw [normSq_apply]
     simp
     ring
   rw [hnsq]
   simp
   ring
 unfold vFn sRem1
 rw [hdig, hst]
 have hre : (Complex.log (zFn x) - 1 / (2 * zFn x) + deriv stirlingRemainder (zFn x)).re = (Complex.log (zFn x)).re - (1 / (2 * zFn x)).re + (deriv stirlingRemainder (zFn x)).re := by simp
 rw [hre, hlog_re, hlog_norm, hinv_re]
 have hden : (1 / 4 + x ^ 2 : ℝ) ≠ 0 := by positivity
 field_simp [hden]
 ring
lemma sRem1_hasDerivAt (x : ℝ) :
   HasDerivAt (fun t : ℝ => (sRem1 (zFn t)).re / 2) (-(sRem2 (zFn x)).im / 4) x := by
 have h_ana : AnalyticOnNhd ℂ sRem1 slitPlane := analyticOnNhd_stirlingRemainder.deriv
 have h_diff : HasDerivAt sRem1 (sRem2 (zFn x)) (zFn x) := (h_ana (zFn x) (zFn_mem_slitPlane x)).differentiableAt.hasDerivAt
 have hz : HasDerivAt (fun t : ℝ => sRem1 (zFn t)) ((I / 2) * sRem2 (zFn x)) x := HasDerivAt.scomp x h_diff (zFn_hasDerivAt x)
 have hclm : HasDerivAt (fun t : ℝ => Complex.reCLM (sRem1 (zFn t)))
     (Complex.reCLM ((I / 2) * sRem2 (zFn x))) x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hz
 have hdiv : HasDerivAt (fun t : ℝ => (sRem1 (zFn t)).re / 2)
     (Complex.reCLM ((I / 2) * sRem2 (zFn x)) / 2) x := hclm.div_const 2
 refine hdiv.congr_deriv ?_
 simp [Complex.reCLM_apply]
 ring
lemma sRem2_hasDerivAt (x : ℝ) :
   HasDerivAt (fun t : ℝ => (sRem2 (zFn t)).im / 4) ((sRem3 (zFn x)).re / 8) x := by
 have h_ana : AnalyticOnNhd ℂ sRem2 slitPlane := analyticOnNhd_stirlingRemainder.deriv.deriv
 have h_diff : HasDerivAt sRem2 (sRem3 (zFn x)) (zFn x) := (h_ana (zFn x) (zFn_mem_slitPlane x)).differentiableAt.hasDerivAt
 have hz : HasDerivAt (fun t : ℝ => sRem2 (zFn t)) ((I / 2) * sRem3 (zFn x)) x := HasDerivAt.scomp x h_diff (zFn_hasDerivAt x)
 have hclm : HasDerivAt (fun t : ℝ => Complex.imCLM (sRem2 (zFn t)))
     (Complex.imCLM ((I / 2) * sRem3 (zFn x))) x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hz
 have hdiv : HasDerivAt (fun t : ℝ => (sRem2 (zFn t)).im / 4)
     (Complex.imCLM ((I / 2) * sRem3 (zFn x)) / 4) x := hclm.div_const 4
 refine hdiv.congr_deriv ?_
 simp [Complex.imCLM_apply]
 ring
lemma vFn_hasDerivAt (x : ℝ) : HasDerivAt vFn (vd1 x) x := by
 have hu : HasDerivAt (fun s : ℝ => 1 / 4 + s ^ 2) (2 * x) x := by
   have h1 := (hasDerivAt_const x (1 / 4 : ℝ)).add ((hasDerivAt_id' x).pow 2)
   refine h1.congr_deriv ?_
   ring
 have hpos : (1 / 4 + x ^ 2 : ℝ) ≠ 0 := by positivity
 have hlog : HasDerivAt (fun t : ℝ => Real.log (1 / 4 + t ^ 2) / 4)
     (x / (2 * (1 / 4 + x ^ 2))) x := by
   have h1 := (hu.log hpos).div_const 4
   refine h1.congr_deriv ?_
   field_simp [hpos]
   ring
 have hinv : HasDerivAt (fun t : ℝ => 1 / (4 * (1 / 4 + t ^ 2)))
     (-(x / (2 * (1 / 4 + x ^ 2) ^ 2))) x := by
   have h1 : HasDerivAt (fun t : ℝ => (4 * (1 / 4 + t ^ 2))⁻¹)
       (-(4 * (2 * x)) / (4 * (1 / 4 + x ^ 2)) ^ 2) x := (hu.const_mul 4).inv (by positivity)
   have h2 : HasDerivAt (fun t : ℝ => 1 / (4 * (1 / 4 + t ^ 2)))
       (-(4 * (2 * x)) / (4 * (1 / 4 + x ^ 2)) ^ 2) x := by
     simpa only [one_div] using h1
   refine h2.congr_deriv ?_
   field_simp [hpos]
   ring
 have hadd := ((hlog.sub hinv).add (sRem1_hasDerivAt x)).sub
   (hasDerivAt_const x (Real.log 4 / 4 + Real.log π / 2))
 have hfn : vFn = fun t : ℝ => Real.log (1 / 4 + t ^ 2) / 4 - 1 / (4 * (1 / 4 + t ^ 2)) + (sRem1 (zFn t)).re / 2 - (Real.log 4 / 4 + Real.log π / 2) := funext vFn_eq
 rw [hfn]
 refine hadd.congr_deriv ?_
 unfold vd1
 ring
lemma vd1_hasDerivAt (x : ℝ) : HasDerivAt vd1 (vd2 x) x := by
 have hpos : (1 / 4 + x ^ 2 : ℝ) ≠ 0 := by positivity
 have hu : HasDerivAt (fun t : ℝ => 1 / 4 + t ^ 2) (2 * x) x := by
   have h1 := (hasDerivAt_const x (1 / 4 : ℝ)).add ((hasDerivAt_id' x).pow 2)
   refine h1.congr_deriv ?_
   ring
 have ht1 : HasDerivAt (fun t : ℝ => t / (2 * (1 / 4 + t ^ 2)))
     ((1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2)) x := by
   have h1 := (hasDerivAt_id' x).div (hu.const_mul 2) (by positivity)
   refine h1.congr_deriv ?_
   field_simp [hpos]
   ring
 have hu2 : HasDerivAt (fun t : ℝ => (1 / 4 + t ^ 2) ^ 2) (2 * (1 / 4 + x ^ 2) * (2 * x)) x := by
   have := hu.pow 2
   refine this.congr_deriv ?_
   ring
 have ht2 : HasDerivAt (fun t : ℝ => t / (2 * (1 / 4 + t ^ 2) ^ 2))
     ((1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3)) x := by
   have h1 := (hasDerivAt_id' x).div (hu2.const_mul 2) (by positivity)
   refine h1.congr_deriv ?_
   field_simp [hpos]
   ring
 exact (ht1.add ht2).sub (sRem2_hasDerivAt x)
lemma vFn_deriv_eq (x : ℝ) : deriv vFn x = vd1 x := (vFn_hasDerivAt x).deriv
lemma vd1_deriv_eq (x : ℝ) : deriv vd1 x = vd2 x := (vd1_hasDerivAt x).deriv
lemma vFn_continuous : Continuous vFn := continuous_iff_continuousAt.mpr fun x => (vFn_hasDerivAt x).continuousAt
lemma vd1_continuous : Continuous vd1 := continuous_iff_continuousAt.mpr fun x => (vd1_hasDerivAt x).continuousAt
lemma vFn_approx {x : ℝ} (hx : 16 ≤ x) :
   |vFn x - Real.log (x / (2 * π)) / 2| ≤ 12 / x ^ 2 := by
 have hxpos : 0 < x := by linarith
 have hx2 : 0 < x ^ 2 := sq_pos_of_pos hxpos
 have h14 : 1 / 4 + x ^ 2 = x ^ 2 * (1 + 1 / (4 * x ^ 2)) := by
   field_simp [hxpos.ne']
   ring
 have hlog1 : Real.log (1 / 4 + x ^ 2) = 2 * Real.log x + Real.log (1 + 1 / (4 * x ^ 2)) := by
   rw [h14, Real.log_mul hx2.ne' (by positivity), Real.log_pow]
   norm_num
 have hlog2 : Real.log (x / (2 * π)) = Real.log x - Real.log 2 - Real.log π := by
   rw [Real.log_div hxpos.ne' (by positivity), Real.log_mul (by norm_num) Real.pi_pos.ne']
   ring
 have hlog4 : Real.log 4 = 2 * Real.log 2 := by
   rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
   norm_num
 have hball : zFn x ∈ Metric.closedBall (zFn x) (x / 8) := Metric.mem_closedBall_self (by positivity)
 have hR : |(sRem1 (zFn x)).re| ≤ 20 / x ^ 2 := (abs_re_le_norm _).trans (stirlingRemainder_deriv_ball_bound hx hball)
 have hlog_err : 0 ≤ Real.log (1 + 1 / (4 * x ^ 2)) ∧ Real.log (1 + 1 / (4 * x ^ 2)) ≤ 1 / (4 * x ^ 2) := by
   refine ⟨Real.log_nonneg (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ 4 * x ^ 2)]), ?_⟩
   have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (4 * x ^ 2))
   linarith
 have hinv_err : 0 ≤ 1 / (4 * (1 / 4 + x ^ 2)) ∧ 1 / (4 * (1 / 4 + x ^ 2)) ≤ 1 / (4 * x ^ 2) := by
   refine ⟨by positivity, ?_⟩
   gcongr
   linarith
 rw [vFn_eq, hlog1, hlog2, hlog4]
 have hdiff :
     (2 * Real.log x + Real.log (1 + 1 / (4 * x ^ 2))) / 4 - 1 / (4 * (1 / 4 + x ^ 2)) + (sRem1 (zFn x)).re / 2 - (2 * Real.log 2 / 4 + Real.log π / 2) - (Real.log x - Real.log 2 - Real.log π) / 2 =
     Real.log (1 + 1 / (4 * x ^ 2)) / 4 - 1 / (4 * (1 / 4 + x ^ 2)) + (sRem1 (zFn x)).re / 2 := by
   ring
 rw [hdiff]
 have hR2 : |(sRem1 (zFn x)).re / 2| ≤ 10 / x ^ 2 := by
   rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
   calc
     |(sRem1 (zFn x)).re| / 2 ≤ (20 / x ^ 2) / 2 := by gcongr
     _ = 10 / x ^ 2 := by ring
 have h12 : |Real.log (1 + 1 / (4 * x ^ 2)) / 4 - 1 / (4 * (1 / 4 + x ^ 2))| ≤ 1 / (4 * x ^ 2) := by
   rw [abs_le]
   constructor <;> linarith
 have htri := abs_add_le
   (Real.log (1 + 1 / (4 * x ^ 2)) / 4 - 1 / (4 * (1 / 4 + x ^ 2)))
   ((sRem1 (zFn x)).re / 2)
 have hcomb : 1 / (4 * x ^ 2) + 10 / x ^ 2 ≤ 12 / x ^ 2 := by
   have : 1 / (4 * x ^ 2) + 10 / x ^ 2 = (1 / 4 + 10) / x ^ 2 := by ring
   rw [this]
   gcongr
   norm_num
 linarith
lemma vd1_approx {x : ℝ} (hx : 16 ≤ x) :
   |vd1 x - 1 / (2 * x)| ≤ 42 / x ^ 3 := by
 have hxpos : 0 < x := by linarith
 have hx3 : 0 < x ^ 3 := pow_pos hxpos 3
 have hden : (0 : ℝ) < 1 / 4 + x ^ 2 := by positivity
 have ht1 : x / (2 * (1 / 4 + x ^ 2)) - 1 / (2 * x) = -1 / (8 * x * (1 / 4 + x ^ 2)) := by
   field_simp [hxpos.ne', hden.ne']
   ring
 have ht1_abs : |-1 / (8 * x * (1 / 4 + x ^ 2))| ≤ 1 / (8 * x ^ 3) := by
   rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
   have : 8 * x ^ 3 ≤ 8 * x * (1 / 4 + x ^ 2) := by nlinarith
   exact one_div_le_one_div_of_le (by positivity) this
 have ht2_abs : |x / (2 * (1 / 4 + x ^ 2) ^ 2)| ≤ 1 / (2 * x ^ 3) := by
   rw [abs_of_nonneg (by positivity)]
   have hpow : x ^ 4 ≤ (1 / 4 + x ^ 2) ^ 2 := by nlinarith
   have : x / (2 * (1 / 4 + x ^ 2) ^ 2) ≤ x / (2 * x ^ 4) := by gcongr
   refine this.trans_eq ?_
   field_simp [hxpos.ne']
 have hR1 : |-(sRem2 (zFn x)).im / 4| ≤ 40 / x ^ 3 := by
   have h1 := (abs_im_le_norm _).trans (stirlingRemainder_higher_derivs hx).1
   rw [← sRem2_eq] at h1
   rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
   calc
     |(sRem2 (zFn x)).im| / 4 ≤ (160 / x ^ 3) / 4 := by gcongr
     _ = 40 / x ^ 3 := by ring
 unfold vd1
 have hsplit : x / (2 * (1 / 4 + x ^ 2)) + x / (2 * (1 / 4 + x ^ 2) ^ 2) - (sRem2 (zFn x)).im / 4 - 1 / (2 * x) = (x / (2 * (1 / 4 + x ^ 2)) - 1 / (2 * x)) + x / (2 * (1 / 4 + x ^ 2) ^ 2) +
     (-(sRem2 (zFn x)).im / 4) := by
   ring
 rw [hsplit, ht1]
 have htri1 := abs_add_le
   (-1 / (8 * x * (1 / 4 + x ^ 2)) + x / (2 * (1 / 4 + x ^ 2) ^ 2))
   (-(sRem2 (zFn x)).im / 4)
 have htri2 := abs_add_le (-1 / (8 * x * (1 / 4 + x ^ 2))) (x / (2 * (1 / 4 + x ^ 2) ^ 2))
 have hcomb : 1 / (8 * x ^ 3) + 1 / (2 * x ^ 3) + 40 / x ^ 3 ≤ 42 / x ^ 3 := by
   have : 1 / (8 * x ^ 3) + 1 / (2 * x ^ 3) + 40 / x ^ 3 = (1 / 8 + 1 / 2 + 40) / x ^ 3 := by ring
   rw [this]
   gcongr
   norm_num
 linarith
lemma vd2_approx {x : ℝ} (hx : 16 ≤ x) :
   |vd2 x + 1 / (2 * x ^ 2)| ≤ 330 / x ^ 4 := by
 have hxpos : 0 < x := by linarith
 have hx2 : 0 < x ^ 2 := sq_pos_of_pos hxpos
 have hx4 : 0 < x ^ 4 := pow_pos hxpos 4
 have hden : (0 : ℝ) < 1 / 4 + x ^ 2 := by positivity
 have ht1 : (1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + 1 / (2 * x ^ 2) = (3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2) := by
   field_simp [hx2.ne', hden.ne']
   ring
 have ht1_abs : |(3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2)| ≤ 1 / (2 * x ^ 4) := by
   rw [abs_of_nonneg (by positivity)]
   have hnum : 3 * x ^ 2 / 4 + 1 / 16 ≤ x ^ 2 := by nlinarith
   have hden_ge : 2 * x ^ 6 ≤ 2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2 := by
     have : x ^ 4 ≤ (1 / 4 + x ^ 2) ^ 2 := by nlinarith
     nlinarith
   have hstep : (3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2) ≤ x ^ 2 / (2 * x ^ 6) := div_le_div₀ (by positivity) hnum (by positivity) hden_ge
   refine hstep.trans_eq ?_
   field_simp [hxpos.ne']
 have ht2_abs : |(1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3)| ≤ 3 / (2 * x ^ 4) := by
   rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 / 4 + x ^ 2) ^ 3)]
   have hnum : |1 / 4 - 3 * x ^ 2| ≤ 3 * x ^ 2 := by
     rw [abs_le]
     constructor <;> nlinarith
   have hden_ge : 2 * x ^ 6 ≤ 2 * (1 / 4 + x ^ 2) ^ 3 := by
     have h1 : x ^ 2 ≤ 1 / 4 + x ^ 2 := by linarith
     have h2 : (x ^ 2) ^ 3 ≤ (1 / 4 + x ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
     linarith [show (x ^ 2) ^ 3 = x ^ 6 by ring]
   have hstep : |1 / 4 - 3 * x ^ 2| / (2 * (1 / 4 + x ^ 2) ^ 3) ≤ (3 * x ^ 2) / (2 * x ^ 6) := div_le_div₀ (by positivity) hnum (by positivity) hden_ge
   refine hstep.trans_eq ?_
   field_simp [hxpos.ne']
 have hR2 : |-(sRem3 (zFn x)).re / 8| ≤ 325 / x ^ 4 := by
   have h2 := (abs_re_le_norm _).trans (stirlingRemainder_higher_derivs hx).2
   rw [← sRem3_eq] at h2
   rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
   calc
     |(sRem3 (zFn x)).re| / 8 ≤ (2600 / x ^ 4) / 8 := by gcongr
     _ = 325 / x ^ 4 := by ring
 unfold vd2
 have hsplit : (1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3) - (sRem3 (zFn x)).re / 8 + 1 / (2 * x ^ 2) = ((1 / 4 - x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 2) + 1 / (2 * x ^ 2)) +
     (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3) + (-(sRem3 (zFn x)).re / 8) := by
   ring
 rw [hsplit, ht1]
 have htri1 := abs_add_le
   ((3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2) + (1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3))
   (-(sRem3 (zFn x)).re / 8)
 have htri2 := abs_add_le
   ((3 * x ^ 2 / 4 + 1 / 16) / (2 * x ^ 2 * (1 / 4 + x ^ 2) ^ 2))
   ((1 / 4 - 3 * x ^ 2) / (2 * (1 / 4 + x ^ 2) ^ 3))
 have hcomb : 1 / (2 * x ^ 4) + 3 / (2 * x ^ 4) + 325 / x ^ 4 ≤ 330 / x ^ 4 := by
   have : 1 / (2 * x ^ 4) + 3 / (2 * x ^ 4) + 325 / x ^ 4 = (1 / 2 + 3 / 2 + 325) / x ^ 4 := by ring
   rw [this]
   gcongr
   norm_num
 linarith
noncomputable def θFn (x : ℝ) : ℝ := ∫ r in (0 : ℝ)..x, vFn r
noncomputable def ΘFn (a x : ℝ) : ℝ := θFn x - θFn (x - a)
noncomputable def DFn (a x : ℝ) : ℝ := vFn x - vFn (x - a)
noncomputable def GFn (t b x : ℝ) : ℝ := smoothTransition (x - t) * smoothTransition (b - x)
lemma θFn_hasDerivAt (x : ℝ) : HasDerivAt θFn (vFn x) x := by
 have hint : IntervalIntegrable vFn volume 0 x := vFn_continuous.intervalIntegrable 0 x
 exact integral_hasDerivAt_right hint
   (vFn_continuous.stronglyMeasurableAtFilter _ _) vFn_continuous.continuousAt
lemma ΘFn_hasDerivAt (a x : ℝ) : HasDerivAt (ΘFn a) (DFn a x) x := by
 have h1 := θFn_hasDerivAt x
 have hsub : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id' x).sub_const a
 have h2 := (θFn_hasDerivAt (x - a)).comp (x := x) (h := fun y : ℝ => y - a) hsub
 have h3 := h1.sub h2
 refine h3.congr_deriv ?_
 unfold DFn
 ring
lemma DFn_hasDerivAt (a x : ℝ) :
   HasDerivAt (DFn a) (vd1 x - vd1 (x - a)) x := by
 have h1 := vFn_hasDerivAt x
 have hsub : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id' x).sub_const a
 have h2 := (vFn_hasDerivAt (x - a)).comp (x := x) (h := fun y : ℝ => y - a) hsub
 exact (h1.sub h2).congr_deriv (by ring)
lemma DFn_deriv_eq (a x : ℝ) : deriv (DFn a) x = vd1 x - vd1 (x - a) := (DFn_hasDerivAt a x).deriv
lemma DFn_deriv_hasDerivAt (a x : ℝ) :
   HasDerivAt (deriv (DFn a)) (vd2 x - vd2 (x - a)) x := by
 have hfn : deriv (DFn a) = fun y => vd1 y - vd1 (y - a) := funext (DFn_deriv_eq a)
 rw [hfn]
 have h1 := vd1_hasDerivAt x
 have hsub : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id' x).sub_const a
 have h2 := (vd1_hasDerivAt (x - a)).comp (x := x) (h := fun y : ℝ => y - a) hsub
 exact (h1.sub h2).congr_deriv (by ring)
lemma DFn_continuous (a : ℝ) : Continuous (DFn a) := continuous_iff_continuousAt.mpr fun x => (DFn_hasDerivAt a x).continuousAt
lemma smoothTransition_deriv_bound :
   ∃ Cw : ℝ, 1 ≤ Cw ∧ ∀ y : ℝ, |deriv smoothTransition y| ≤ Cw := by
 have hcont : Continuous (deriv smoothTransition) := (smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
 have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
 obtain ⟨x0, -, hx0⟩ := hcomp.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩
   (hcont.abs.continuousOn)
 refine ⟨max 1 |deriv smoothTransition x0|, le_max_left _ _, fun y => ?_⟩
 by_cases hy0 : y < 0
 · have hev : smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
     filter_upwards [eventually_lt_nhds hy0] with z hz
     exact smoothTransition.zero_of_nonpos hz.le
   rw [hev.deriv_eq, deriv_const]
   simp
 · by_cases hy1 : 1 < y
   · have hev : smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
       filter_upwards [eventually_gt_nhds hy1] with z hz
       exact smoothTransition.one_of_one_le hz.le
     rw [hev.deriv_eq, deriv_const]
     simp
   · exact (hx0 ⟨not_lt.mp hy0, not_lt.mp hy1⟩).trans (le_max_right _ _)
lemma GFn_hasDerivAt {t b x : ℝ} :
   HasDerivAt (GFn t b)
     (deriv smoothTransition (x - t) * smoothTransition (b - x) - smoothTransition (x - t) * deriv smoothTransition (b - x)) x := by
 have hd : Differentiable ℝ smoothTransition := (smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
 have hsub1 : HasDerivAt (fun y : ℝ => y - t) 1 x := (hasDerivAt_id' x).sub_const t
 have hsub2 : HasDerivAt (fun y : ℝ => b - y) (-1) x := ((hasDerivAt_const x b).sub (hasDerivAt_id' x)).congr_deriv (by ring)
 have h1 := (hd (x - t)).hasDerivAt.comp (x := x) (h := fun y : ℝ => y - t) hsub1
 have h2 := (hd (b - x)).hasDerivAt.comp (x := x) (h := fun y : ℝ => b - y) hsub2
 have hmul := h1.mul h2
 exact hmul.congr_deriv (by dsimp; ring)
lemma GFn_continuous (t b : ℝ) : Continuous (GFn t b) := continuous_iff_continuousAt.mpr fun _ => GFn_hasDerivAt.continuousAt
lemma GFn_eq_one {t b x : ℝ} (ht : t + 1 ≤ x) (hb : x ≤ b - 1) : GFn t b x = 1 := by
 unfold GFn
 rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith), mul_one]
lemma GFn_deriv_eq_zero {t b x : ℝ} (ht : t + 1 < x) (hb : x < b - 1) :
   deriv (GFn t b) x = 0 := by
 have hev : GFn t b =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
   filter_upwards [eventually_gt_nhds ht, eventually_lt_nhds hb] with y hy1 hy2
   exact GFn_eq_one hy1.le hy2.le
 rw [hev.deriv_eq, deriv_const]
lemma GFn_nonneg_le_one (t b x : ℝ) : 0 ≤ GFn t b x ∧ GFn t b x ≤ 1 := by
 unfold GFn
 refine ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), ?_⟩
 calc
   smoothTransition (x - t) * smoothTransition (b - x)
       ≤ 1 * smoothTransition (b - x) := by
         gcongr
         · exact smoothTransition.nonneg _
         · exact smoothTransition.le_one _
   _ ≤ 1 := by simpa using smoothTransition.le_one (b - x)
/-! ### Fresnel Integrals (Elementary FTC + IBP) -/
lemma eFn_sq_hasDerivAt (v : ℝ) :
   HasDerivAt (fun y : ℝ => eFn (y ^ 2)) (2 * I * (v : ℂ) * eFn (v ^ 2)) v := by
 have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * v) v := by
   have := hasDerivAt_pow 2 v
   refine this.congr_deriv ?_
   simp
 refine (eFn_hasDerivAt (fun y => y ^ 2) (2 * v) v hsq).congr_deriv ?_
 push_cast
 ring
lemma fresnel_sin_sub_pos {a b : ℝ} (_ha : 0 ≤ a) (hb : a ≤ b) (hb_pos : 0 < b)
   (hsin : ∀ v ∈ Icc a b, 0 ≤ Real.sin (v ^ 2)) :
   (Real.cos (a ^ 2) - Real.cos (b ^ 2)) / (2 * b) ≤ ∫ v in a..b, Real.sin (v ^ 2) := by
 have hderiv : ∀ v ∈ uIcc a b, HasDerivAt (fun y => -Real.cos (y ^ 2) / (2 * b)) (v / b * Real.sin (v ^ 2)) v := by
   intro v _
   have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * v) v := by
     have := hasDerivAt_pow 2 v
     refine this.congr_deriv ?_
     simp
   have hcos := (Real.hasDerivAt_cos (v ^ 2)).comp (x := v) (h := fun y : ℝ => y ^ 2) hsq
   have hdiv := hcos.neg.div_const (2 * b)
   exact hdiv.congr_deriv (by field_simp [hb_pos.ne'])
 have hint1 : IntervalIntegrable (fun v => v / b * Real.sin (v ^ 2)) volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
 have hint2 : IntervalIntegrable (fun v => Real.sin (v ^ 2)) volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
 have hftc := integral_eq_sub_of_hasDerivAt hderiv hint1
 have hmono : ∫ v in a..b, (v / b * Real.sin (v ^ 2)) ≤ ∫ v in a..b, Real.sin (v ^ 2) := by
   refine integral_mono_on hb hint1 hint2 fun v hv => ?_
   have hv_le : v / b ≤ 1 := (div_le_one hb_pos).mpr hv.2
   exact mul_le_of_le_one_left (hsin v hv) hv_le
 have hval : (-Real.cos (b ^ 2) / (2 * b)) - (-Real.cos (a ^ 2) / (2 * b)) = (Real.cos (a ^ 2) - Real.cos (b ^ 2)) / (2 * b) := by ring
 linarith [hftc, hval]
lemma fresnel_sin_sub_neg {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
   (hsin : ∀ v ∈ Icc a b, Real.sin (v ^ 2) ≤ 0) :
   (Real.cos (a ^ 2) - Real.cos (b ^ 2)) / (2 * a) ≤ ∫ v in a..b, Real.sin (v ^ 2) := by
 have hderiv : ∀ v ∈ uIcc a b, HasDerivAt (fun y => -Real.cos (y ^ 2) / (2 * a)) (v / a * Real.sin (v ^ 2)) v := by
   intro v _
   have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * v) v := by
     have := hasDerivAt_pow 2 v
     refine this.congr_deriv ?_
     simp
   have hcos := (Real.hasDerivAt_cos (v ^ 2)).comp (x := v) (h := fun y : ℝ => y ^ 2) hsq
   have hdiv := hcos.neg.div_const (2 * a)
   exact hdiv.congr_deriv (by field_simp [ha.ne'])
 have hint1 : IntervalIntegrable (fun v => v / a * Real.sin (v ^ 2)) volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
 have hint2 : IntervalIntegrable (fun v => Real.sin (v ^ 2)) volume a b := (Continuous.intervalIntegrable (by fun_prop) a b)
 have hftc := integral_eq_sub_of_hasDerivAt hderiv hint1
 have hmono : ∫ v in a..b, (v / a * Real.sin (v ^ 2)) ≤ ∫ v in a..b, Real.sin (v ^ 2) := by
   refine integral_mono_on hb hint1 hint2 fun v hv => ?_
   have ha_le : 1 ≤ v / a := (one_le_div ha).mpr hv.1
   have hneg : 0 ≤ -Real.sin (v ^ 2) := neg_nonneg.mpr (hsin v hv)
   have : -Real.sin (v ^ 2) ≤ v / a * (-Real.sin (v ^ 2)) := le_mul_of_one_le_left hneg ha_le
   linarith
 have hval : (-Real.cos (b ^ 2) / (2 * a)) - (-Real.cos (a ^ 2) / (2 * a)) = (Real.cos (a ^ 2) - Real.cos (b ^ 2)) / (2 * a) := by ring
 linarith [hftc, hval]
lemma fresnel_sin_pair_nonneg (j : ℕ) :
   0 ≤ ∫ v in √ (2 * (j : ℝ) * π)..√ (2 * ((j : ℝ) + 1) * π), Real.sin (v ^ 2) := by
 let a := √ (2 * (j : ℝ) * π)
 let m := √ ((2 * (j : ℝ) + 1) * π)
 let b := √ (2 * ((j : ℝ) + 1) * π)
 have h2j : 0 ≤ 2 * (j : ℝ) * π := by positivity
 have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
 have ham : a ≤ m := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
 have hmb : m ≤ b := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
 have ha_sq : a ^ 2 = 2 * (j : ℝ) * π := Real.sq_sqrt h2j
 have hm_sq : m ^ 2 = (2 * (j : ℝ) + 1) * π := Real.sq_sqrt (by positivity)
 have hb_sq : b ^ 2 = 2 * ((j : ℝ) + 1) * π := Real.sq_sqrt (by positivity)
 have hsin_pos : ∀ v ∈ Icc a m, 0 ≤ Real.sin (v ^ 2) := by
   intro v hv
   have hv_nn : 0 ≤ v := le_trans (Real.sqrt_nonneg _) hv.1
   have h1 : 2 * (j : ℝ) * π ≤ v ^ 2 := by
     rw [← ha_sq]
     exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hv.1 2
   have h2 : v ^ 2 ≤ (2 * (j : ℝ) + 1) * π := by
     rw [← hm_sq]
     exact pow_le_pow_left₀ hv_nn hv.2 2
   have hshift : Real.sin (v ^ 2) = Real.sin (v ^ 2 - (j : ℕ) * (2 * π)) := by
     symm
     exact Real.sin_sub_nat_mul_two_pi (v ^ 2) j
   rw [hshift]
   exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
 have hsin_neg : ∀ v ∈ Icc m b, Real.sin (v ^ 2) ≤ 0 := by
   intro v hv
   have hv_nn : 0 ≤ v := le_trans hm_pos.le hv.1
   have h1 : (2 * (j : ℝ) + 1) * π ≤ v ^ 2 := by
     rw [← hm_sq]
     exact pow_le_pow_left₀ hm_pos.le hv.1 2
   have h2 : v ^ 2 ≤ 2 * ((j : ℝ) + 1) * π := by
     rw [← hb_sq]
     exact pow_le_pow_left₀ hv_nn hv.2 2
   have hshift : Real.sin (v ^ 2) = -Real.sin (v ^ 2 - (2 * (j : ℝ) + 1) * π) := by
     have harg : v ^ 2 - (j : ℕ) * (2 * π) = (v ^ 2 - (2 * (j : ℝ) + 1) * π) + π := by ring
     rw [← Real.sin_sub_nat_mul_two_pi (v ^ 2) j, harg, Real.sin_add_pi]
   rw [hshift]
   exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
 have hl1 := fresnel_sin_sub_pos (Real.sqrt_nonneg _) ham hm_pos hsin_pos
 have hl2 := fresnel_sin_sub_neg hm_pos hmb hsin_neg
 have hca : Real.cos (a ^ 2) = 1 := by rw [ha_sq, show 2 * (j : ℝ) * π = (j : ℕ) * (2 * π) by ring, Real.cos_nat_mul_two_pi]
 have hcm : Real.cos (m ^ 2) = -1 := by rw [hm_sq, show (2 * (j : ℝ) + 1) * π = π + (j : ℕ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
 have hcb : Real.cos (b ^ 2) = 1 := by rw [hb_sq, show 2 * ((j : ℝ) + 1) * π = ((j + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring, Real.cos_nat_mul_two_pi]
 rw [hca, hcm] at hl1
 rw [hcm, hcb] at hl2
 have hint1 : IntervalIntegrable (fun v => Real.sin (v ^ 2)) volume a m := Continuous.intervalIntegrable (by fun_prop) a m
 have hint2 : IntervalIntegrable (fun v => Real.sin (v ^ 2)) volume m b := Continuous.intervalIntegrable (by fun_prop) m b
 have hadd := integral_add_adjacent_intervals hint1 hint2
 dsimp [a, b] at hadd
 have hsum : (1 - -1 : ℝ) / (2 * m) + (-1 - 1) / (2 * m) = 0 := by ring
 linarith
lemma fresnel_norm_upper {M : ℝ} (hM : 1 ≤ M) :
   ‖∫ v in (-M)..M, eFn (v ^ 2)‖ ≤ 5 := by
 have hint_c : Continuous (fun v : ℝ => eFn (v ^ 2)) := eFn_continuous.comp (continuous_pow 2)
 have heven : ∫ v in (-M)..0, eFn (v ^ 2) = ∫ v in (0 : ℝ)..M, eFn (v ^ 2) := by
   have hsub := integral_comp_neg (fun v => eFn (v ^ 2)) (a := -M) (b := 0)
   simpa [neg_sq] using hsub
 have htot : ∫ v in (-M)..M, eFn (v ^ 2) = 2 * ∫ v in (0 : ℝ)..M, eFn (v ^ 2) := by
   have hadd := integral_add_adjacent_intervals (μ := volume)
     (hint_c.intervalIntegrable (-M) 0)
     (hint_c.intervalIntegrable 0 M)
   rw [← hadd, heven]
   ring
 have h01 : ‖∫ v in (0 : ℝ)..1, eFn (v ^ 2)‖ ≤ 1 := by
   have hbd : ∀ v ∈ uIoc (0 : ℝ) 1, ‖eFn (v ^ 2)‖ ≤ 1 := fun v _ => (norm_eFn (v ^ 2)).le
   have h := norm_integral_le_of_norm_le_const hbd
   simpa using h
 have h1M : ‖∫ v in (1 : ℝ)..M, eFn (v ^ 2)‖ ≤ 1 := by
   have hu : ∀ v ∈ uIcc (1 : ℝ) M, HasDerivAt (fun y : ℝ => (2 * I * (y : ℂ))⁻¹)
         (-(2 * I * (v : ℂ))⁻¹ ^ 2 * (2 * I)) v := by
     intro v hv
     have hv_pos : 0 < v := by
       rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
     have hlin : HasDerivAt (fun y : ℝ => 2 * I * (y : ℂ)) (2 * I) v := by simpa using ((hasDerivAt_id' v).ofReal_comp).const_mul (2 * I)
     have hne : (2 * I * (v : ℂ)) ≠ 0 := by simp [hv_pos.ne', I_ne_zero]
     have hinv := hlin.inv hne
     refine hinv.congr_deriv ?_
     field_simp [hne]
   have hv : ∀ v ∈ uIcc (1 : ℝ) M, HasDerivAt (fun y => eFn (y ^ 2)) (2 * I * (v : ℂ) * eFn (v ^ 2)) v := fun v _ => eFn_sq_hasDerivAt v
   have hcu : ContinuousOn (fun y : ℝ => -(2 * I * (y : ℂ))⁻¹ ^ 2 * (2 * I))
       (uIcc 1 M) := by
     refine ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.pow (ContinuousOn.inv₀ ?_ ?_) 2))
       continuousOn_const
     · fun_prop
     · intro v hv
       have hv_pos : 0 < v := by
         rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
       simp [hv_pos.ne', I_ne_zero]
   have hcv : ContinuousOn (fun y : ℝ => 2 * I * (y : ℂ) * eFn (y ^ 2)) (uIcc 1 M) := by
     have : Continuous (fun y : ℝ => 2 * I * (y : ℂ) * eFn (y ^ 2)) := Continuous.mul (by fun_prop) hint_c
     exact this.continuousOn
   have hibp := integral_mul_deriv_eq_deriv_mul hu hv
     hcu.intervalIntegrable hcv.intervalIntegrable
   have hre : ∫ v in (1 : ℝ)..M, eFn (v ^ 2) = ∫ v in (1 : ℝ)..M, (2 * I * (v : ℂ))⁻¹ * (2 * I * (v : ℂ) * eFn (v ^ 2)) := by
     refine integral_congr fun v hv => ?_
     have hv_pos : 0 < v := by
       rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
     have hne : (2 * I * (v : ℂ)) ≠ 0 := by simp [hv_pos.ne', I_ne_zero]
     rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
   rw [hre, hibp]
   have hbd1 : ‖(2 * I * (M : ℂ))⁻¹ * eFn (M ^ 2) - (2 * I * ((1 : ℝ) : ℂ))⁻¹ * eFn ((1 : ℝ) ^ 2)‖ ≤ 1 / (2 * M) + 1 / 2 := by
     refine (norm_sub_le _ _).trans ?_
     rw [norm_mul, norm_mul, norm_eFn, norm_eFn, mul_one, mul_one, norm_inv, norm_inv]
     have hnM : ‖2 * I * (M : ℂ)‖ = 2 * M := by
       rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_I, norm_real, Real.norm_of_nonneg (by linarith)]
       ring
     have hn1 : ‖2 * I * ((1 : ℝ) : ℂ)‖ = 2 := by
       rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_I, norm_real]
       norm_num
     rw [hnM, hn1]
     ring_nf
     rfl
   have hbd2 : ‖∫ v in (1 : ℝ)..M, (-(2 * I * (v : ℂ))⁻¹ ^ 2 * (2 * I)) * eFn (v ^ 2)‖ ≤ 1 / 2 - 1 / (2 * M) := by
     have hint_bound : ∫ v in (1 : ℝ)..M, ‖(-(2 * I * (v : ℂ))⁻¹ ^ 2 * (2 * I)) * eFn (v ^ 2)‖ ≤ ∫ v in (1 : ℝ)..M, (1 / (2 * v ^ 2)) := by
       refine integral_mono_on hM ?_ ?_ fun v hv => ?_
       · exact (hcu.mul hint_c.continuousOn).norm.intervalIntegrable
       · refine ContinuousOn.intervalIntegrable ?_
         rw [uIcc_of_le hM]
         intro v hv
         refine ContinuousAt.continuousWithinAt ?_
         have hv0 : v ≠ 0 := by linarith [hv.1]
         fun_prop (disch := positivity)
       · rw [norm_mul, norm_eFn, mul_one, norm_mul, norm_neg, norm_pow, norm_inv]
         have hnv : ‖2 * I * (v : ℂ)‖ = 2 * v := by
           rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_I, norm_real, Real.norm_of_nonneg (by linarith [hv.1])]
           ring
         have hn2I : ‖2 * I‖ = 2 := by rw [norm_mul, Complex.norm_ofNat, norm_I, mul_one]
         rw [hnv, hn2I]
         apply le_of_eq
         have hv0 : v ≠ 0 := by linarith [hv.1]
         field_simp [hv0]
     have hval2 : ∫ v in (1 : ℝ)..M, (1 / (2 * v ^ 2)) = 1 / 2 - 1 / (2 * M) := by
       have hd : ∀ v ∈ uIcc (1 : ℝ) M, HasDerivAt (fun y : ℝ => -1 / (2 * y)) (1 / (2 * v ^ 2)) v := by
         intro v hv
         have hv_pos : 0 < v := by
           rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
         have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 v := ((hasDerivAt_id' v).const_mul 2).congr_deriv (by ring)
         have hdiv := (hasDerivAt_const v (-1 : ℝ)).div h2y (by positivity)
         refine hdiv.congr_deriv ?_
         field_simp [hv_pos.ne']
         ring
       have hc : ContinuousOn (fun y : ℝ => 1 / (2 * y ^ 2)) (uIcc 1 M) := by
         intro v hv
         refine ContinuousAt.continuousWithinAt ?_
         have hv_pos : 0 < v := by
           rcases mem_uIcc.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
         fun_prop (disch := positivity)
       rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
       ring
     calc
       ‖∫ v in (1 : ℝ)..M, (-(2 * I * (v : ℂ))⁻¹ ^ 2 * (2 * I)) * eFn (v ^ 2)‖
           ≤ ∫ v in (1 : ℝ)..M, ‖(-(2 * I * (v : ℂ))⁻¹ ^ 2 * (2 * I)) * eFn (v ^ 2)‖ := norm_integral_le_integral_norm hM
       _ ≤ ∫ v in (1 : ℝ)..M, (1 / (2 * v ^ 2)) := hint_bound
       _ = 1 / 2 - 1 / (2 * M) := hval2
   calc
     ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
     _ ≤ (1 / (2 * M) + 1 / 2) + (1 / 2 - 1 / (2 * M)) := add_le_add hbd1 hbd2
     _ = 1 := by ring
 have hadd0M := integral_add_adjacent_intervals (μ := volume)
   (hint_c.intervalIntegrable 0 1)
   (hint_c.intervalIntegrable 1 M)
 rw [htot, ← hadd0M, norm_mul, Complex.norm_ofNat]
 have h0M : ‖∫ v in (0 : ℝ)..1, eFn (v ^ 2)‖ + ‖∫ v in (1 : ℝ)..M, eFn (v ^ 2)‖ ≤ 2 := by linarith
 calc
   (2 : ℝ) * ‖(∫ v in (0 : ℝ)..1, eFn (v ^ 2)) + ∫ v in (1 : ℝ)..M, eFn (v ^ 2)‖
       ≤ 2 * (‖∫ v in (0 : ℝ)..1, eFn (v ^ 2)‖ + ‖∫ v in (1 : ℝ)..M, eFn (v ^ 2)‖) := by gcongr; exact norm_add_le _ _
   _ ≤ 2 * 2 := by linarith
   _ ≤ 5 := by norm_num
lemma fresnel_norm_lower {M : ℝ} (hM : 100 ≤ M) :
   (1 / 10 : ℝ) ≤ ‖∫ v in (-M)..M, eFn (v ^ 2)‖ := by
 have hint_c : Continuous (fun v : ℝ => eFn (v ^ 2)) := eFn_continuous.comp (continuous_pow 2)
 have hsin_c : Continuous (fun v : ℝ => Real.sin (v ^ 2)) := by fun_prop
 have heven : ∫ v in (-M)..0, eFn (v ^ 2) = ∫ v in (0 : ℝ)..M, eFn (v ^ 2) := by
   have hsub := integral_comp_neg (fun v => eFn (v ^ 2)) (a := -M) (b := 0)
   simpa [neg_sq] using hsub
 have htot : ∫ v in (-M)..M, eFn (v ^ 2) = 2 * ∫ v in (0 : ℝ)..M, eFn (v ^ 2) := by
   have hadd := integral_add_adjacent_intervals (μ := volume)
     (hint_c.intervalIntegrable (-M) 0)
     (hint_c.intervalIntegrable 0 M)
   rw [← hadd, heven]
   ring
 have him_eq : (∫ v in (0 : ℝ)..M, eFn (v ^ 2)).im = ∫ v in (0 : ℝ)..M, Real.sin (v ^ 2) := by
   have hre : ∀ v : ℝ, (eFn (v ^ 2)).im = Real.sin (v ^ 2) := by
     intro v
     unfold eFn
     rw [mul_comm, Complex.exp_ofReal_mul_I_im]
   have := Complex.imCLM.intervalIntegral_comp_comm
     (hint_c.intervalIntegrable (μ := volume) 0 M)
   simpa [Complex.imCLM_apply, hre] using this.symm
 let N : ℕ := ⌊M ^ 2 / (2 * π)⌋₊
 have hM2 : 10000 ≤ M ^ 2 := by nlinarith
 have hN_ge1 : 1000 ≤ N := by
   have hpi : 2 * π < 7 := by linarith [Real.pi_lt_d2]
   have hdiv : (1000 : ℝ) ≤ M ^ 2 / (2 * π) := by
     rw [le_div_iff₀ (by positivity)]
     linarith
   exact Nat.le_floor hdiv
 have hN_pos : 1 ≤ N := by omega
 have h2Npi_le : 2 * (N : ℝ) * π ≤ M ^ 2 := by
   have := Nat.floor_le (by positivity : 0 ≤ M ^ 2 / (2 * π))
   rw [le_div_iff₀ (by positivity)] at this
   linarith
 have hM2_lt : M ^ 2 < 2 * ((N : ℝ) + 1) * π := by
   have := Nat.lt_floor_add_one (M ^ 2 / (2 * π))
   rw [div_lt_iff₀ (by positivity)] at this
   linarith
 let A : ℝ := √ (2 * (N : ℝ) * π)
 have hA_le : A ≤ M := by
   rw [← Real.sqrt_sq (by linarith : 0 ≤ M)]
   exact Real.sqrt_le_sqrt h2Npi_le
 have hA_ge : 70 ≤ A := by
   have hpi : 3 < π := Real.pi_gt_three
   have h1 : (70 : ℝ) ^ 2 ≤ 2 * (N : ℝ) * π := by
     have hN_r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
     nlinarith
   rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 70)]
   exact Real.sqrt_le_sqrt h1
 let B0 : ℝ := √ (2 * π)
 have hB0_sq : B0 ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
 have hB0_le : B0 = √ (2 * ((1 : ℕ) : ℝ) * π) := by simp [B0]
 have h0_split : (11 / 100 : ℝ) ≤ ∫ v in (0 : ℝ)..B0, Real.sin (v ^ 2) := by
   let p1 := √ (π / 2)
   let p2 := √ π
   have hp1_pos : 0 < p1 := Real.sqrt_pos.mpr (by positivity)
   have hp2_pos : 0 < p2 := Real.sqrt_pos.mpr Real.pi_pos
   have h0p1 : 0 ≤ p1 := hp1_pos.le
   have hp1p2 : p1 ≤ p2 := Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
   have hp2B0 : p2 ≤ B0 := Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
   have hp1_sq : p1 ^ 2 = π / 2 := Real.sq_sqrt (by positivity)
   have hp2_sq : p2 ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
   have hs1 : ∀ v ∈ Icc (0 : ℝ) p1, 0 ≤ Real.sin (v ^ 2) := fun v hv =>
     Real.sin_nonneg_of_nonneg_of_le_pi (sq_nonneg v)
       (by nlinarith [pow_le_pow_left₀ hv.1 hv.2 2, Real.pi_pos])
   have hs2 : ∀ v ∈ Icc p1 p2, 0 ≤ Real.sin (v ^ 2) := fun v hv =>
     Real.sin_nonneg_of_nonneg_of_le_pi (sq_nonneg v)
       (by nlinarith [pow_le_pow_left₀ (le_trans hp1_pos.le hv.1) hv.2 2])
   have hs3 : ∀ v ∈ Icc p2 B0, Real.sin (v ^ 2) ≤ 0 := by
     intro v hv
     have h1 : π ≤ v ^ 2 := by nlinarith [pow_le_pow_left₀ hp2_pos.le hv.1 2]
     have h2 : v ^ 2 ≤ 2 * π := by nlinarith [pow_le_pow_left₀ (le_trans hp2_pos.le hv.1) hv.2 2]
     rw [show v ^ 2 = (v ^ 2 - π) + π by ring, Real.sin_add_pi]
     exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
   have hl1 := fresnel_sin_sub_pos le_rfl hp1_pos.le hp1_pos hs1
   have hl2 := fresnel_sin_sub_pos hp1_pos.le hp1p2 hp2_pos hs2
   have hl3 := fresnel_sin_sub_neg hp2_pos hp2B0 hs3
   have hc0 : Real.cos ((0 : ℝ) ^ 2) = 1 := by simp
   have hcp1 : Real.cos (p1 ^ 2) = 0 := by rw [hp1_sq, Real.cos_pi_div_two]
   have hcp2 : Real.cos (p2 ^ 2) = -1 := by rw [hp2_sq, Real.cos_pi]
   have hcB0 : Real.cos (B0 ^ 2) = 1 := by rw [hB0_sq, Real.cos_two_pi]
   rw [hc0, hcp1] at hl1
   rw [hcp1, hcp2] at hl2
   rw [hcp2, hcB0] at hl3
   have h_add := integral_add_adjacent_intervals (μ := volume)
     (hsin_c.intervalIntegrable 0 p1)
     (hsin_c.intervalIntegrable p1 p2)
   have h_add2 := integral_add_adjacent_intervals (μ := volume)
     (hsin_c.intervalIntegrable 0 p2)
     (hsin_c.intervalIntegrable p2 B0)
   have hp1_lt : p1 < 63 / 50 := by
     rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 63 / 50)]
     exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
   have hp2_lt : p2 < 9 / 5 := by
     rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
     exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_d2])
   have hp2_gt : 7 / 4 < p2 := by
     rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
     exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
   have h1_val : (1 - 0 : ℝ) / (2 * p1) ≥ 25 / 63 := by
     rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
     linarith
   have h2_val : (0 - (-1) : ℝ) / (2 * p2) + (-1 - 1) / (2 * p2) = -1 / (2 * p2) := by ring
   have h3_val : (-1 : ℝ) / (2 * p2) ≥ -(2 / 7) := by
     rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
     linarith
   linarith [h_add, h_add2, hl1, hl2, hl3, h1_val, h2_val, h3_val]
 have h_sum_eq :
     ∑ j ∈ Finset.Ico 1 N, ∫ v in √ (2 * (j : ℝ) * π)..√ (2 * ((j : ℝ) + 1) * π), Real.sin (v ^ 2) = ∫ v in B0..A, Real.sin (v ^ 2) := by
   have hteles := sum_integral_adjacent_intervals_Ico hN_pos
     (a := fun j => √ (2 * (j : ℝ) * π)) (f := fun v => Real.sin (v ^ 2))
     (fun k _ => hsin_c.intervalIntegrable (μ := volume) _ _)
   simpa [B0, A] using hteles
 have hBA_nonneg : 0 ≤ ∫ v in B0..A, Real.sin (v ^ 2) := by
   rw [← h_sum_eq]
   exact Finset.sum_nonneg fun j _ => fresnel_sin_pair_nonneg j
 have hAM_bound : |∫ v in A..M, Real.sin (v ^ 2)| ≤ 1 / 20 := by
   have hnorm : |∫ v in A..M, Real.sin (v ^ 2)| ≤ M - A := by
     have h1 := norm_integral_le_of_norm_le_const (a := A) (b := M)
       (f := fun v => Real.sin (v ^ 2)) (C := 1) fun v _ => by
         simpa using Real.abs_sin_le_one (v ^ 2)
     simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hA_le)] using h1
   have hdiff : M - A ≤ 1 / 20 := by
     have hsq_diff : M ^ 2 - A ^ 2 < 2 * π := by
       rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (N : ℝ) * π)]
       linarith
     have hMA_pos : 0 < M + A := by linarith
     have : (M - A) * (M + A) = M ^ 2 - A ^ 2 := by ring
     have hMA_ge : 140 ≤ M + A := by linarith
     have hpi : 2 * π < 7 := by linarith [Real.pi_lt_d2]
     nlinarith
   linarith
 have h0A := integral_add_adjacent_intervals (μ := volume)
   (hsin_c.intervalIntegrable 0 B0)
   (hsin_c.intervalIntegrable B0 A)
 have h0M := integral_add_adjacent_intervals (μ := volume)
   (hsin_c.intervalIntegrable 0 A)
   (hsin_c.intervalIntegrable A M)
 have hsin_ge : (1 / 20 : ℝ) ≤ ∫ v in (0 : ℝ)..M, Real.sin (v ^ 2) := by linarith [(abs_le.mp hAM_bound).1, h0_split, hBA_nonneg, h0A, h0M]
 rw [htot, norm_mul, Complex.norm_ofNat]
 have him_le : |(∫ v in (0 : ℝ)..M, eFn (v ^ 2)).im| ≤ ‖∫ v in (0 : ℝ)..M, eFn (v ^ 2)‖ := abs_im_le_norm _
 have him_pos : 1 / 20 ≤ |(∫ v in (0 : ℝ)..M, eFn (v ^ 2)).im| := (le_abs_self _).trans' (by linarith [him_eq, hsin_ge])
 linarith
/-! ### Parameter Bounds on [t, b] and Unique Root x_s -/
lemma params_basic {Cw t : ℝ} (hCw : 1 ≤ Cw)
   (ht0 : max (10 ^ 70 : ℝ) (10 ^ 20 * Cw ^ 4) ≤ t) :
   let b := t + 2 * √ t
   let K := (⌊√ (b / (2 * π))⌋₊ : ℝ)
   (10 ^ 34 : ℝ) ≤ K ∧ 10 ^ 9 * Cw ^ 2 ≤ K ∧ 70 ≤ Real.log K ∧ 10 ^ 17 ≤ √ K ∧ 30000 * Cw ≤ √ K ∧ 6.25 * K ^ 2 ≤ t ∧ t ≤ b ∧ b ≤ 6.32 * K ^ 2 ∧ 5 * K ≤ 2 * √ t ∧ 2 * √ t ≤ 51 / 10 * K := by
 intro b K
 have ht70 : (10 ^ 70 : ℝ) ≤ t := le_trans (le_max_left _ _) ht0
 have htCw : (10 ^ 20 : ℝ) * Cw ^ 4 ≤ t := le_trans (le_max_right _ _) ht0
 have ht_pos : 0 < t := by positivity
 have htb : t ≤ b := by
   dsimp [b]
   linarith [Real.sqrt_nonneg t]
 have hpi_gt : (3.14 : ℝ) < π := Real.pi_gt_d2
 have hpi_lt : π < (3.15 : ℝ) := Real.pi_lt_d2
 have hb_div_pos : 0 ≤ b / (2 * π) := by positivity
 have hK_lt : √ (b / (2 * π)) < K + 1 := Nat.lt_floor_add_one _
 have hK_le : K ≤ √ (b / (2 * π)) := Nat.floor_le (Real.sqrt_nonneg _)
 have hsq_lt : b / (2 * π) < (K + 1) ^ 2 := by
   have h1 := pow_lt_pow_left₀ hK_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
   rwa [Real.sq_sqrt hb_div_pos] at h1
 have hK_nonneg : 0 ≤ K := Nat.cast_nonneg _
 have hsq_le : K ^ 2 ≤ b / (2 * π) := by
   have h1 := pow_le_pow_left₀ hK_nonneg hK_le 2
   rwa [Real.sq_sqrt hb_div_pos] at h1
 have hb_lt7 : t / 7 < (K + 1) ^ 2 := by
   have h1 : t / 7 ≤ b / (2 * π) := div_le_div₀ (by positivity) htb (by positivity) (by linarith)
   linarith
 have hK34 : (10 ^ 34 : ℝ) ≤ K := by
   by_contra hlt
   push Not at hlt
   have hKp1 : K + 1 < 2 * 10 ^ 34 := by linarith
   have hsq : (K + 1) ^ 2 < (2 * 10 ^ 34 : ℝ) ^ 2 := pow_lt_pow_left₀ hKp1 (by linarith) (by norm_num)
   have : (2 * 10 ^ 34 : ℝ) ^ 2 ≤ t / 7 := by linarith
   linarith
 have hKCw : 10 ^ 9 * Cw ^ 2 ≤ K := by
   by_contra hlt
   push Not at hlt
   have hKp1 : K + 1 < 2 * 10 ^ 9 * Cw ^ 2 := by
     have : 1 ≤ 10 ^ 9 * Cw ^ 2 := by nlinarith
     linarith
   have hsq : (K + 1) ^ 2 < (2 * 10 ^ 9 * Cw ^ 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hKp1 (by linarith) (by norm_num)
   have : (2 * 10 ^ 9 * Cw ^ 2 : ℝ) ^ 2 = 4 * 10 ^ 18 * Cw ^ 4 := by ring
   linarith
 have hKpos : 0 < K := by linarith
 have hK1000 : 1000 ≤ K := le_trans (by norm_num) hK34
 have hb_ge : 6.28 * K ^ 2 ≤ b := by
   have h1 : K ^ 2 * (2 * π) ≤ b := (le_div_iff₀ (by positivity)).mp hsq_le
   have h2 : 6.28 * K ^ 2 ≤ (2 * π) * K ^ 2 := by gcongr; linarith
   linarith [mul_comm (K ^ 2) (2 * π)]
 have hb_le : b ≤ 6.32 * K ^ 2 := by
   have h1 : b < (K + 1) ^ 2 * (2 * π) := (div_lt_iff₀ (by positivity)).mp hsq_lt
   have h2 : (2 * π) * (K + 1) ^ 2 ≤ 6.3 * (K + 1) ^ 2 := by gcongr; linarith
   have hK2 : 1000 * K ≤ K ^ 2 := by
     calc
       1000 * K ≤ K * K := by gcongr
       _ = K ^ 2 := by ring
   have h3 : 6.3 * (K + 1) ^ 2 ≤ 6.32 * K ^ 2 := by
     have : (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 := by ring
     linarith
   linarith [mul_comm ((K + 1) ^ 2) (2 * π)]
 have ht_le : t ≤ 6.32 * K ^ 2 := htb.trans hb_le
 have h2sqrt_ub : 2 * √ t ≤ 51 / 10 * K := by
   have hsq : t ≤ (2.52 * K) ^ 2 := by
     have : (2.52 * K) ^ 2 = 6.3504 * K ^ 2 := by ring
     have : 0 ≤ K ^ 2 := sq_nonneg K
     linarith
   have hrt : √ t ≤ 2.52 * K := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
   linarith
 have ht_ge : 6.25 * K ^ 2 ≤ t := by
   have hdef : t = b - 2 * √ t := by dsimp [b]; ring
   have hK_sq : 51 / 10 * K ≤ 0.03 * K ^ 2 := by
     calc
       51 / 10 * K ≤ (3 / 100) * (1000 * K) := by linarith
       _ ≤ (3 / 100) * (K * K) := by gcongr
       _ = 0.03 * K ^ 2 := by ring
   linarith
 have h2sqrt_lb : 5 * K ≤ 2 * √ t := by
   have hsq : (2.5 * K) ^ 2 ≤ t := by linarith [show (2.5 * K) ^ 2 = 6.25 * K ^ 2 by ring]
   have hrt : 2.5 * K ≤ √ t := by
     rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2.5 * K)]
     exact Real.sqrt_le_sqrt hsq
   linarith
 have hlogK : 70 ≤ Real.log K := by
   have hexp : Real.exp 70 ≤ K := by
     have h70 : Real.exp 70 = (Real.exp 1) ^ 70 := by
       rw [← Real.exp_nat_mul]
       norm_num
     have hpow : (Real.exp 1) ^ 70 ≤ (3 : ℝ) ^ 70 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 70
     have hnum : (3 : ℝ) ^ 70 ≤ 10 ^ 34 := by norm_num
     linarith
   calc
     (70 : ℝ) = Real.log (Real.exp 70) := (Real.log_exp 70).symm
     _ ≤ Real.log K := Real.log_le_log (Real.exp_pos 70) hexp
 have hsqrtK17 : (10 ^ 17 : ℝ) ≤ √ K := by
   rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 ^ 17)]
   exact Real.sqrt_le_sqrt (by linarith [show (10 ^ 17 : ℝ) ^ 2 = 10 ^ 34 by norm_num])
 have hsqrtKCw : 30000 * Cw ≤ √ K := by
   rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 30000 * Cw)]
   exact Real.sqrt_le_sqrt (by nlinarith [hKCw])
 exact ⟨hK34, hKCw, hlogK, hsqrtK17, hsqrtKCw, ht_ge, htb, hb_le, h2sqrt_lb, h2sqrt_ub⟩
lemma vd1_x_bounds {K x : ℝ} (hK : 1000 ≤ K) (hx_lb : 6.25 * K ^ 2 ≤ x)
   (hx_ub : x ≤ 6.32 * K ^ 2) :
   1 / (14 * K ^ 2) ≤ vd1 x ∧ vd1 x ≤ 1 / (11 * K ^ 2) := by
 have hKpos : 0 < K := by linarith
 have hx16 : 16 ≤ x := by nlinarith
 have hd1 := vd1_approx hx16
 have hd1_err : 42 / x ^ 3 ≤ 1 / K ^ 4 := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hx3 : (6 * K ^ 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
   have hK5 : 1000 * K ^ 4 ≤ K ^ 5 := by
     have : K ^ 5 = K * K ^ 4 := by ring
     nlinarith [pow_pos hKpos 4]
   have hK6 : 1000 * K ^ 5 ≤ K ^ 6 := by
     have : K ^ 6 = K * K ^ 5 := by ring
     nlinarith [pow_pos hKpos 5]
   nlinarith [show (6 * K ^ 2) ^ 3 = 216 * K ^ 6 by ring]
 have hx_inv_lb : 1 / (13 * K ^ 2) ≤ 1 / (2 * x) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have hx_inv_ub : 1 / (2 * x) ≤ 1 / (12 * K ^ 2) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have he_lb : 1 / K ^ 4 ≤ 1 / (182 * K ^ 2) := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hsq : (1000 * K) ^ 2 ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
   linarith [show (1000 * K) ^ 2 = 1000 ^ 2 * K ^ 2 by ring, show (K ^ 2) ^ 2 = K ^ 4 by ring]
 have he_ub : 1 / K ^ 4 ≤ 1 / (132 * K ^ 2) := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hsq : (1000 * K) ^ 2 ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
   linarith [show (1000 * K) ^ 2 = 1000 ^ 2 * K ^ 2 by ring, show (K ^ 2) ^ 2 = K ^ 4 by ring]
 have h1 : 1 / (13 * K ^ 2) - 1 / (182 * K ^ 2) = 1 / (14 * K ^ 2) := by
   field_simp [hKpos.ne']
   ring
 have h2 : 1 / (12 * K ^ 2) + 1 / (132 * K ^ 2) = 1 / (11 * K ^ 2) := by
   field_simp [hKpos.ne']
   ring
 constructor
 · linarith [(abs_le.mp hd1).1]
 · linarith [(abs_le.mp hd1).2]
lemma D_val_bounds_aux {K a t b x : ℝ}
   (hK : 1000 ≤ K) (hlogK : 70 ≤ Real.log K)
   (ht_ge : 6.25 * K ^ 2 ≤ t) (hb_le : b ≤ 6.32 * K ^ 2)
   (h2sqrt_ub : b - t ≤ 51 / 10 * K) (ha_def : a = t - K / 2)
   (hx : x ∈ Icc t b) :
   K / 2 ≤ x - a ∧ x - a ≤ 6 * K ∧ Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 := by
 have hKpos : 0 < K := by linarith
 have hxa_lb : K / 2 ≤ x - a := by rw [ha_def]; linarith [hx.1]
 have hxa_ub_sharp : x - a ≤ 5.6 * K := by rw [ha_def]; linarith [hx.2]
 have hxa_ub : x - a ≤ 6 * K := by linarith
 have hx_lb : 6.25 * K ^ 2 ≤ x := le_trans ht_ge hx.1
 have hx_ub : x ≤ 6.32 * K ^ 2 := le_trans hx.2 hb_le
 have hx16 : 16 ≤ x := by nlinarith
 have hxa16 : 16 ≤ x - a := by linarith
 have hxpos : 0 < x := by linarith
 have hxapos : 0 < x - a := by linarith
 have hv1 := vFn_approx hx16
 have hv2 := vFn_approx hxa16
 have he1 : 12 / x ^ 2 ≤ 1 / K ^ 2 := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have : 1000 * K ≤ x := by nlinarith
   nlinarith
 have he2 : 12 / (x - a) ^ 2 ≤ 48 / K ^ 2 := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have : K ^ 2 / 4 ≤ (x - a) ^ 2 := by nlinarith
   linarith
 have hlog_sub : Real.log (x / (2 * π)) / 2 - Real.log ((x - a) / (2 * π)) / 2 = Real.log (x / (x - a)) / 2 := by
   have h2pi : (2 * π) ≠ 0 := by positivity
   rw [Real.log_div hxpos.ne' h2pi, Real.log_div hxapos.ne' h2pi, Real.log_div hxpos.ne' hxapos.ne']
   ring
 have hratio_lb : 21 / 20 * K ≤ x / (x - a) := by
   rw [le_div_iff₀ hxapos]
   have : 21 / 20 * K * (x - a) ≤ 5.88 * K ^ 2 := by nlinarith
   linarith
 have hratio_ub : x / (x - a) ≤ 13 * K := by
   rw [div_le_iff₀ hxapos]
   nlinarith
 have hlog_ratio_lb : Real.log K / 2 + 1 / 42 ≤ Real.log (x / (x - a)) / 2 := by
   have hlog_mul : Real.log (21 / 20 * K) = Real.log (21 / 20) + Real.log K := Real.log_mul (by norm_num) hKpos.ne'
   have hlog_2120 : (1 / 21 : ℝ) ≤ Real.log (21 / 20) := by
     have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 21)
     have h2 : Real.log (20 / 21 : ℝ) = -Real.log (21 / 20) := by
       rw [← Real.log_inv]
       norm_num
     linarith
   have hmono := Real.log_le_log (by positivity) hratio_lb
   linarith
 have hlog_ratio_ub : Real.log (x / (x - a)) / 2 ≤ Real.log K / 2 + 2 := by
   have hlog_mul : Real.log (13 * K) = Real.log 13 + Real.log K := Real.log_mul (by norm_num) hKpos.ne'
   have hlog_13 : Real.log 13 ≤ 4 := by
     have hexp : (13 : ℝ) ≤ Real.exp 4 := by
       have h4 : (2 ^ 4 : ℝ) ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
       have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
         rw [← Real.exp_nat_mul]
         norm_num
       linarith
     calc
       Real.log 13 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) hexp
       _ = 4 := Real.log_exp 4
   have hmono := Real.log_le_log (by positivity) hratio_ub
   linarith
 have hD_err : |DFn a x - Real.log (x / (x - a)) / 2| ≤ 49 / K ^ 2 := by
   unfold DFn
   have h1 := abs_sub_le_iff.mp hv1
   have h2 := abs_sub_le_iff.mp hv2
   have h49eq : 1 / K ^ 2 + 48 / K ^ 2 = 49 / K ^ 2 := by ring
   rw [abs_le]
   constructor <;> linarith
 have h49 : 49 / K ^ 2 ≤ 1 / 42 := by
   rw [div_le_div_iff₀ (by positivity) (by norm_num)]
   nlinarith
 have hD_lb : Real.log K / 2 ≤ DFn a x := by linarith [(abs_le.mp hD_err).1]
 have hD_ub : DFn a x ≤ Real.log K + 2 := by
   have hK70 : 49 / K ^ 2 ≤ Real.log K / 2 := by linarith
   linarith [(abs_le.mp hD_err).2]
 exact ⟨hxa_lb, hxa_ub, hD_lb, hD_ub⟩
lemma D_deriv_bounds_aux {K a t b x : ℝ}
   (hK : 1000 ≤ K) (hK5000 : 5000 ≤ K)
   (ht_ge : 6.25 * K ^ 2 ≤ t) (hb_le : b ≤ 6.32 * K ^ 2)
   (h2sqrt_ub : b - t ≤ 51 / 10 * K) (ha_def : a = t - K / 2)
   (hx : x ∈ Icc t b) :
   -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) := by
 have hKpos : 0 < K := by linarith
 have hxa_lb : K / 2 ≤ x - a := by rw [ha_def]; linarith [hx.1]
 have hxa_ub : x - a ≤ 6 * K := by rw [ha_def]; linarith [hx.2]
 have hx_lb : 6.25 * K ^ 2 ≤ x := le_trans ht_ge hx.1
 have hx_ub : x ≤ 6.32 * K ^ 2 := le_trans hx.2 hb_le
 have hxa16 : 16 ≤ x - a := by linarith
 obtain ⟨hv1_lb, hv1_ub⟩ := vd1_x_bounds hK hx_lb hx_ub
 have hd2 := vd1_approx hxa16
 have hd2_err : 42 / (x - a) ^ 3 ≤ 336 / K ^ 3 := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hpow : (K / 2) ^ 3 ≤ (x - a) ^ 3 := pow_le_pow_left₀ (by positivity) hxa_lb 3
   have hK3 : K ^ 3 ≤ 8 * (x - a) ^ 3 := by linarith [show (K / 2) ^ 3 = K ^ 3 / 8 by ring]
   linarith
 have hxa_inv_lb : 1 / (12 * K) ≤ 1 / (2 * (x - a)) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have hxa_inv_ub : 1 / (2 * (x - a)) ≤ 1 / K := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have hd_eq : deriv (DFn a) x = vd1 x - vd1 (x - a) := DFn_deriv_eq a x
 have hK_sq : 1000 * K ≤ K ^ 2 := (mul_le_mul_of_nonneg_right hK hKpos.le).trans_eq (by ring)
 have hK_cu : 1000 * K ^ 2 ≤ K ^ 3 := (mul_le_mul_of_nonneg_right hK (sq_nonneg K)).trans_eq (by ring)
 have hK_6 : 1000 ^ 2 * K ≤ K ^ 3 := le_trans ((mul_le_mul_of_nonneg_left hK_sq (by norm_num : (0 : ℝ) ≤ 1000)).trans_eq' (by ring)) hK_cu
 have hD'_lb : -(1 / K) ≤ deriv (DFn a) x := by
   have h1 : 336 / K ^ 3 ≤ 1 / (14 * K ^ 2) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have h5k : 5000 * K ^ 2 ≤ K ^ 3 := (mul_le_mul_of_nonneg_right hK5000 (sq_nonneg K)).trans_eq (by ring)
     have h4k : 336 * (14 * K ^ 2) ≤ 5000 * K ^ 2 := by
       calc
         336 * (14 * K ^ 2) = 4704 * K ^ 2 := by ring
         _ ≤ 5000 * K ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg K)
     linarith
   linarith [(abs_le.mp hd2).2]
 have hD'_ub : deriv (DFn a) x ≤ -(1 / (14 * K)) := by
   have hdiff : 1 / (12 * K) - 1 / (14 * K) = 1 / (84 * K) := by
     field_simp [hKpos.ne']
     ring
   have ha1 : 336 / K ^ 3 ≤ 1 / (200 * K) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have h1 := mul_le_mul_of_nonneg_right (by norm_num : (336 * 200 : ℝ) ≤ 1000 ^ 2) hKpos.le
     linarith
   have hb1 : 1 / (11 * K ^ 2) ≤ 1 / (200 * K) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have h1 := mul_le_mul_of_nonneg_right (by norm_num : (200 : ℝ) ≤ 11 * 1000) hKpos.le
     have h2 := mul_le_mul_of_nonneg_left hK_sq (by norm_num : (0 : ℝ) ≤ 11)
     linarith
   have hc1 : 1 / (200 * K) + 1 / (200 * K) ≤ 1 / (84 * K) := by
     rw [show 1 / (200 * K) + 1 / (200 * K) = 1 / (100 * K) by ring]
     exact div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
   linarith [(abs_le.mp hd2).1]
 exact ⟨hD'_lb, hD'_ub⟩
lemma D_deriv2_bounds_aux {K a t b x : ℝ}
   (hK : 1000 ≤ K) (ht_ge : 6.25 * K ^ 2 ≤ t)
   (_h2sqrt_ub : b - t ≤ 51 / 10 * K) (ha_def : a = t - K / 2)
   (hx : x ∈ Icc t b) :
   |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2 := by
 have hKpos : 0 < K := by linarith
 have hK_sq : 1000 * K ≤ K ^ 2 := (mul_le_mul_of_nonneg_right hK hKpos.le).trans_eq (by ring)
 have hK_cu : 1000 * K ^ 2 ≤ K ^ 3 := (mul_le_mul_of_nonneg_right hK (sq_nonneg K)).trans_eq (by ring)
 have hxa_lb : K / 2 ≤ x - a := by rw [ha_def]; linarith [hx.1]
 have hx_lb : 6.25 * K ^ 2 ≤ x := le_trans ht_ge hx.1
 have hx16 : 16 ≤ x := by nlinarith
 have hxa16 : 16 ≤ x - a := by linarith
 have hdd1 := vd2_approx hx16
 have hdd2 := vd2_approx hxa16
 have hv2_x : |vd2 x| ≤ 1 / K ^ 3 := by
   have hK4_x2 : 36 * K ^ 4 ≤ x ^ 2 := by
     calc
       36 * K ^ 4 = (6 * K ^ 2) ^ 2 := by ring
       _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
   have hK4 : K ^ 3 ≤ K ^ 4 := by
     have h := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ K) (pow_nonneg hKpos.le 3)
     linarith [show K * K ^ 3 = K ^ 4 by ring]
   have hx2_lb : K ^ 3 ≤ x ^ 2 := by linarith [sq_nonneg (K ^ 2)]
   have h1 : 1 / (2 * x ^ 2) ≤ 1 / (2 * K ^ 3) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
   have h2 : 330 / x ^ 4 ≤ 1 / (2 * K ^ 3) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hsq : K ^ 6 ≤ x ^ 4 := by
       have := pow_le_pow_left₀ (by positivity) hx2_lb 2
       linarith [show (K ^ 3) ^ 2 = K ^ 6 by ring, show (x ^ 2) ^ 2 = x ^ 4 by ring]
     have h1000_2 : (1000 : ℝ) ^ 2 ≤ 1000 * K := (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 1000)).trans_eq' (by ring)
     have hK3 : (1000 : ℝ) ^ 2 ≤ K ^ 3 := by linarith [sq_nonneg K]
     have hm := (mul_le_mul_of_nonneg_right (by linarith : (660 : ℝ) ≤ K ^ 3)
       (pow_nonneg hKpos.le 3)).trans_eq (by ring : K ^ 3 * K ^ 3 = K ^ 6)
     linarith
   have htri := abs_le.mp hdd1
   have hsum : 1 / (2 * K ^ 3) + 1 / (2 * K ^ 3) = 1 / K ^ 3 := by ring
   have hpos_x : 0 ≤ 1 / (2 * x ^ 2) := by positivity
   rw [abs_le]
   constructor <;> linarith
 have hv2_xa : |vd2 (x - a)| ≤ 5 / (2 * K ^ 2) := by
   have h1 : 1 / (2 * (x - a) ^ 2) ≤ 2 / K ^ 2 := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hsq : (K / 2) ^ 2 ≤ (x - a) ^ 2 := pow_le_pow_left₀ (by positivity) hxa_lb 2
     linarith [show (K / 2) ^ 2 = K ^ 2 / 4 by ring]
   have h2 : 330 / (x - a) ^ 4 ≤ 1 / (2 * K ^ 2) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hpow : (K / 2) ^ 4 ≤ (x - a) ^ 4 := pow_le_pow_left₀ (by positivity) hxa_lb 4
     have hK4 : 1000 ^ 2 * K ^ 2 ≤ K ^ 4 := by
       have := pow_le_pow_left₀ (by positivity) hK_sq 2
       linarith [show (1000 * K) ^ 2 = 1000 ^ 2 * K ^ 2 by ring, show (K ^ 2) ^ 2 = K ^ 4 by ring]
     have hnum := mul_le_mul_of_nonneg_right (by norm_num : (660 * 16 : ℝ) ≤ 1000 ^ 2) (sq_nonneg K)
     linarith [show (K / 2) ^ 4 = K ^ 4 / 16 by ring]
   have htri := abs_le.mp hdd2
   have hsum : 2 / K ^ 2 + 1 / (2 * K ^ 2) = 5 / (2 * K ^ 2) := by ring
   have hpos_xa : 0 ≤ 1 / (2 * (x - a) ^ 2) := by positivity
   rw [abs_le]
   constructor <;> linarith
 have h1 : 1 / K ^ 3 ≤ 1 / (2 * K ^ 2) := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   linarith [sq_nonneg K]
 have hsum : 1 / (2 * K ^ 2) + 5 / (2 * K ^ 2) = 3 / K ^ 2 := by ring
 have htri := abs_sub (vd2 x) (vd2 (x - a))
 linarith
lemma D_bounds_on_Icc {Cw t : ℝ} (hCw : 1 ≤ Cw)
   (ht0 : max (10 ^ 70 : ℝ) (10 ^ 20 * Cw ^ 4) ≤ t) :
   let b := t + 2 * √ t
   let K := (⌊√ (b / (2 * π))⌋₊ : ℝ)
   let a := t - K / 2
   ∀ x ∈ Icc t b, K / 2 ≤ x - a ∧ x - a ≤ 6 * K ∧ Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧ -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) ∧ |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2 := by
 intro b K a x hx
 obtain ⟨hK34, _, hlogK, _, _, ht_ge, _, hb_le, _, h2sqrt_ub⟩ := params_basic hCw ht0
 have hb_sub : b - t ≤ 51 / 10 * K := by
   dsimp [b]
   linarith
 obtain ⟨h1, h2, h3, h4⟩ := D_val_bounds_aux (le_trans (by norm_num) hK34) hlogK ht_ge hb_le hb_sub rfl hx
 obtain ⟨h5, h6⟩ := D_deriv_bounds_aux (le_trans (by norm_num) hK34) (le_trans (by norm_num) hK34)
   ht_ge hb_le hb_sub rfl hx
 have h7 := D_deriv2_bounds_aux (le_trans (by norm_num) hK34) ht_ge hb_sub rfl hx
 exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
lemma exists_unique_root_xs {Cw t s : ℝ} (hCw : 1 ≤ Cw)
   (ht0 : max (10 ^ 70 : ℝ) (10 ^ 20 * Cw ^ 4) ≤ t) (hs : |s| ≤ 1 / 2) :
   let b := t + 2 * √ t
   let K := (⌊√ (b / (2 * π))⌋₊ : ℝ)
   let a := t - K / 2
   let L := 4 * DFn a (a + 3 * K)
   (∃! x : ℝ, x ∈ Ioo t b ∧ 4 * DFn a x = L + s) ∧ ∃ xs ∈ Icc (a + 2 * K) (a + 9 * K / 2), 4 * DFn a xs = L + s ∧ 1 / (5 * K) ≤ -2 * deriv (DFn a) xs ∧ -2 * deriv (DFn a) xs ≤ 4 / (7 * K) := by
 intro b K a L
 obtain ⟨hK34, hCwK, hlogK_unused, h17, hCw2, ht_ge, _, hb_le, h2sqrt_lb, _⟩ := params_basic hCw ht0
 have hK : 1000 ≤ K := le_trans (by norm_num) hK34
 have hD_bounds := D_bounds_on_Icc hCw ht0
 clear ht0 hK34 hCwK hlogK_unused h17 hCw2
 have hKpos : 0 < K := by linarith
 let p1 := a + 2 * K
 let p2 := a + 3 * K
 let p3 := a + 9 * K / 2
 have htp1 : t < p1 := by dsimp [p1, a]; linarith
 have hp12 : p1 < p2 := by dsimp [p1, p2]; linarith
 have hp23 : p2 < p3 := by dsimp [p2, p3]; linarith
 have hp3b : p3 < b := by dsimp [p3, a, b]; linarith
 have hIcc_sub : Icc p1 p3 ⊆ Icc t b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
 have hderiv_neg : ∀ x ∈ Icc t b, deriv (DFn a) x < 0 := fun x hx => by
   have := (hD_bounds x hx).2.2.2.2.2.1
   linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < 14 * K)]
 have hstrict : StrictAntiOn (DFn a) (Icc t b) := by
   refine strictAntiOn_of_deriv_neg (convex_Icc t b) (DFn_continuous a).continuousOn ?_
   intro x hx
   exact hderiv_neg x (interior_subset hx)
 have hD'_on_p1p3 : ∀ x ∈ Icc p1 p3, deriv (DFn a) x ≤ -(1 / (10 * K)) := by
   intro x hx
   have hxIcc := hIcc_sub hx
   have hx_sub : x - a ≤ 9 * K / 2 := by dsimp [p3] at hx; linarith [hx.2]
   have hxa_lb : 2 * K ≤ x - a := by dsimp [p1] at hx; linarith [hx.1]
   have hxa16 : 16 ≤ x - a := by linarith
   have hd2 := vd1_approx hxa16
   have hv1_ub : vd1 x ≤ 1 / (11 * K ^ 2) := (vd1_x_bounds hK (le_trans ht_ge hxIcc.1) (le_trans hxIcc.2 hb_le)).2
   have hd2_err : 42 / (x - a) ^ 3 ≤ 6 / K ^ 3 := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hpow : (2 * K) ^ 3 ≤ (x - a) ^ 3 := pow_le_pow_left₀ (by positivity) hxa_lb 3
     linarith [show (2 * K) ^ 3 = 8 * K ^ 3 by ring, pow_nonneg hKpos.le 3]
   have hxa_inv_lb : 1 / (9 * K) ≤ 1 / (2 * (x - a)) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
   have hdiff : 1 / (9 * K) - 1 / (10 * K) = 1 / (90 * K) := by
     field_simp [hKpos.ne']
     ring
   have ha1 : 6 / K ^ 3 ≤ 1 / (200 * K) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith [sq_nonneg K]
   have hb1 : 1 / (11 * K ^ 2) ≤ 1 / (200 * K) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith
   have hc1 : 1 / (200 * K) + 1 / (200 * K) ≤ 1 / (90 * K) := by
     rw [show 1 / (200 * K) + 1 / (200 * K) = 1 / (100 * K) by ring]
     exact div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
   rw [DFn_deriv_eq a x]
   linarith [(abs_le.mp hd2).1]
 have hD'_on_p1p2 : ∀ x ∈ Icc p1 p2, deriv (DFn a) x ≤ -(1 / (7 * K)) := by
   intro x hx
   have hxIcc := hIcc_sub ⟨hx.1, le_trans hx.2 hp23.le⟩
   have hx_sub : x - a ≤ 3 * K := by dsimp [p2] at hx; linarith [hx.2]
   have hxa_lb : 2 * K ≤ x - a := by dsimp [p1] at hx; linarith [hx.1]
   have hxa16 : 16 ≤ x - a := by linarith
   have hd2 := vd1_approx hxa16
   have hv1_ub : vd1 x ≤ 1 / (11 * K ^ 2) := (vd1_x_bounds hK (le_trans ht_ge hxIcc.1) (le_trans hxIcc.2 hb_le)).2
   have hd2_err : 42 / (x - a) ^ 3 ≤ 6 / K ^ 3 := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hpow : (2 * K) ^ 3 ≤ (x - a) ^ 3 := pow_le_pow_left₀ (by positivity) hxa_lb 3
     linarith [show (2 * K) ^ 3 = 8 * K ^ 3 by ring, pow_nonneg hKpos.le 3]
   have hxa_inv_lb : 1 / (6 * K) ≤ 1 / (2 * (x - a)) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
   have hdiff : 1 / (6 * K) - 1 / (7 * K) = 1 / (42 * K) := by
     field_simp [hKpos.ne']
     ring
   have ha1 : 6 / K ^ 3 ≤ 1 / (100 * K) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith [sq_nonneg K]
   have hb1 : 1 / (11 * K ^ 2) ≤ 1 / (100 * K) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith
   have hc1 : 1 / (100 * K) + 1 / (100 * K) ≤ 1 / (42 * K) := by
     rw [show 1 / (100 * K) + 1 / (100 * K) = 1 / (50 * K) by ring]
     exact div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
   rw [DFn_deriv_eq a x]
   linarith [(abs_le.mp hd2).1]
 have hmvt1 : ∃ c ∈ Ioo p1 p2, DFn a p2 - DFn a p1 = deriv (DFn a) c * (p2 - p1) := by
   obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (DFn a) (deriv (DFn a)) hp12
     (DFn_continuous a).continuousOn
     (fun x _ => (DFn_hasDerivAt a x).congr_deriv (DFn_deriv_eq a x).symm)
   refine ⟨c, hc, ?_⟩
   rw [eq_div_iff (sub_ne_zero.mpr hp12.ne')] at hslope
   linarith
 obtain ⟨c1, hc1, hslope1⟩ := hmvt1
 have hp1_gt : L + s < 4 * DFn a p1 := by
   have h1 : deriv (DFn a) c1 ≤ -(1 / (7 * K)) := hD'_on_p1p2 c1 ⟨hc1.1.le, hc1.2.le⟩
   have hlen : p2 - p1 = K := by dsimp [p1, p2]; ring
   rw [hlen] at hslope1
   have hmul : deriv (DFn a) c1 * K ≤ -(1 / (7 * K)) * K := mul_le_mul_of_nonneg_right h1 hKpos.le
   have hmul2 : -(1 / (7 * K)) * K = -(1 / 7) := by field_simp [hKpos.ne']
   have hs_ub : s ≤ 1 / 2 := (abs_le.mp hs).2
   have hL : L = 4 * DFn a p2 := rfl
   linarith
 have hmvt2 : ∃ c ∈ Ioo p2 p3, DFn a p3 - DFn a p2 = deriv (DFn a) c * (p3 - p2) := by
   obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (DFn a) (deriv (DFn a)) hp23
     (DFn_continuous a).continuousOn
     (fun x _ => (DFn_hasDerivAt a x).congr_deriv (DFn_deriv_eq a x).symm)
   refine ⟨c, hc, ?_⟩
   rw [eq_div_iff (sub_ne_zero.mpr hp23.ne')] at hslope
   linarith
 obtain ⟨c2, hc2, hslope2⟩ := hmvt2
 have hp3_lt : 4 * DFn a p3 < L + s := by
   have h1 : deriv (DFn a) c2 ≤ -(1 / (10 * K)) := hD'_on_p1p3 c2 ⟨le_trans hp12.le hc2.1.le, hc2.2.le⟩
   have hlen : p3 - p2 = 3 * K / 2 := by dsimp [p2, p3]; ring
   rw [hlen] at hslope2
   have hmul : deriv (DFn a) c2 * (3 * K / 2) ≤ -(1 / (10 * K)) * (3 * K / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
   have hmul2 : -(1 / (10 * K)) * (3 * K / 2) = -(3 / 20) := by
     field_simp [hKpos.ne']
     ring
   have hs_lb : -(1 / 2 : ℝ) ≤ s := (abs_le.mp hs).1
   have hL : L = 4 * DFn a p2 := rfl
   linarith
 have hivt : ∃ xs ∈ Icc p1 p3, 4 * DFn a xs = L + s := by
   have hcont : ContinuousOn (fun x => 4 * DFn a x) (Icc p1 p3) := (continuous_const.mul (DFn_continuous a)).continuousOn
   exact intermediate_value_Icc' (le_trans hp12.le hp23.le) hcont ⟨hp3_lt.le, hp1_gt.le⟩
 obtain ⟨xs, hxs, hxs_eq⟩ := hivt
 have hxs_Ioo : xs ∈ Ioo t b := ⟨lt_of_lt_of_le htp1 hxs.1, lt_of_le_of_lt hxs.2 hp3b⟩
 have huniq : ∃! x : ℝ, x ∈ Ioo t b ∧ 4 * DFn a x = L + s := by
   refine ⟨xs, ⟨hxs_Ioo, hxs_eq⟩, fun y ⟨hyIoo, hy_eq⟩ => ?_⟩
   by_contra hne
   have hxs_Icc : xs ∈ Icc t b := ⟨hxs_Ioo.1.le, hxs_Ioo.2.le⟩
   have hy_Icc : y ∈ Icc t b := ⟨hyIoo.1.le, hyIoo.2.le⟩
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have := hstrict hy_Icc hxs_Icc hlt
     linarith
   · have := hstrict hxs_Icc hy_Icc hgt
     linarith
 have hxs_Icc := hIcc_sub hxs
 have hxa_lb : 2 * K ≤ xs - a := by dsimp [p1] at hxs; linarith [hxs.1]
 have hxa_ub : xs - a ≤ 9 * K / 2 := by dsimp [p3] at hxs; linarith [hxs.2]
 have hxa16 : 16 ≤ xs - a := by linarith
 have hd2 := vd1_approx hxa16
 have hv1_lb : 0 ≤ vd1 xs := le_trans (by positivity)
     (vd1_x_bounds hK (le_trans ht_ge hxs_Icc.1) (le_trans hxs_Icc.2 hb_le)).1
 have hd2_err : 42 / (xs - a) ^ 3 ≤ 6 / K ^ 3 := by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hpow : (2 * K) ^ 3 ≤ (xs - a) ^ 3 := pow_le_pow_left₀ (by positivity) hxa_lb 3
   have hK3_eq : (2 * K) ^ 3 = 8 * K ^ 3 := by ring
   linarith [hpow, hK3_eq, pow_nonneg hKpos.le 3]
 have hxa_inv_ub : 1 / (2 * (xs - a)) ≤ 1 / (4 * K) := div_le_div₀ (by norm_num) le_rfl (by positivity) (by linarith)
 have halpha_lb : 1 / (5 * K) ≤ -2 * deriv (DFn a) xs := by
   have h1 : deriv (DFn a) xs ≤ -(1 / (10 * K)) := hD'_on_p1p3 xs hxs
   have h2 : 2 * (1 / (10 * K)) = 1 / (5 * K) := by ring
   linarith
 have halpha_ub : -2 * deriv (DFn a) xs ≤ 4 / (7 * K) := by
   have hderiv_lb : -(1 / (2 * (xs - a))) - 6 / K ^ 3 ≤ deriv (DFn a) xs := by
     rw [DFn_deriv_eq a xs]
     linarith [(abs_le.mp hd2).2]
   have hdiff : 4 / (7 * K) - 1 / (2 * K) = 1 / (14 * K) := by
     field_simp [hKpos.ne']
     ring
   have h1 : 12 / K ^ 3 ≤ 1 / (14 * K) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     calc
       12 * (14 * K) = 168 * K := by ring
       _ ≤ (1000 : ℝ) ^ 2 * K := by gcongr; norm_num
       _ ≤ K ^ 2 * K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hK 2) hKpos.le
       _ = 1 * K ^ 3 := by ring
   have h_two : 2 * (1 / (4 * K)) = 1 / (2 * K) := by ring
   have h_12 : 2 * (6 / K ^ 3) = 12 / K ^ 3 := by ring
   linarith
 exact ⟨huniq, ⟨xs, hxs, hxs_eq, halpha_lb, halpha_ub⟩⟩
/-! ### Stationary Phase: Phase Taylor Bound, Center Integral, Tail IBP -/
noncomputable def φFn (a L s x : ℝ) : ℝ := (L + s) * x - 4 * ΘFn a x
noncomputable def φd1 (a L s x : ℝ) : ℝ := (L + s) - 4 * DFn a x
noncomputable def φd2 (a x : ℝ) : ℝ := -4 * deriv (DFn a) x
noncomputable def φd3 (a x : ℝ) : ℝ := -4 * (vd2 x - vd2 (x - a))
lemma φFn_hasDerivAt (a L s x : ℝ) : HasDerivAt (φFn a L s) (φd1 a L s x) x := by
 have h1 : HasDerivAt (fun y : ℝ => (L + s) * y) (L + s) x := by simpa using (hasDerivAt_id' x).const_mul (L + s)
 have h2 := (ΘFn_hasDerivAt a x).const_mul 4
 exact (h1.sub h2).congr_deriv (by unfold φd1; ring)
lemma φd1_hasDerivAt (a L s x : ℝ) :
   HasDerivAt (φd1 a L s) (φd2 a x) x := by
 have h1 := hasDerivAt_const x (L + s)
 have h2 := ((DFn_hasDerivAt a x).congr_deriv (DFn_deriv_eq a x).symm).const_mul 4
 exact (h1.sub h2).congr_deriv (by unfold φd2; ring)
lemma φd2_hasDerivAt (a x : ℝ) : HasDerivAt (φd2 a) (φd3 a x) x := by
 have h := (DFn_deriv_hasDerivAt a x).const_mul (-4)
 exact h.congr_deriv (by unfold φd3; ring)
lemma φFn_continuous (a L s : ℝ) : Continuous (φFn a L s) := continuous_iff_continuousAt.mpr fun x => (φFn_hasDerivAt a L s x).continuousAt
lemma φd1_continuous (a L s : ℝ) : Continuous (φd1 a L s) := continuous_iff_continuousAt.mpr fun x => (φd1_hasDerivAt a L s x).continuousAt
lemma φd2_continuous (a : ℝ) : Continuous (φd2 a) := continuous_iff_continuousAt.mpr fun x => (φd2_hasDerivAt a x).continuousAt
lemma φ_quad_approx {a L s t b K xs x : ℝ} (hK : 0 < K)
   (hxs : xs ∈ Icc t b) (hx : x ∈ Icc t b)
   (hxs_root : φd1 a L s xs = 0)
   (hD'' : ∀ y ∈ Icc t b, |vd2 y - vd2 (y - a)| ≤ 3 / K ^ 2) :
   let α := -2 * deriv (DFn a) xs
   |φFn a L s x - φFn a L s xs - α * (x - xs) ^ 2| ≤ (12 / K ^ 2) * |x - xs| ^ 3 := by
 intro α
 have hIcc_sub : uIcc xs x ⊆ Icc t b := uIcc_subset_Icc hxs hx
 let ψ2 : ℝ → ℝ := fun y => φd2 a y - 2 * α
 let ψ1 : ℝ → ℝ := fun y => φd1 a L s y - 2 * α * (y - xs)
 let ψ0 : ℝ → ℝ := fun y => φFn a L s y - φFn a L s xs - α * (y - xs) ^ 2
 have h2_deriv : ∀ y ∈ uIcc xs x, HasDerivWithinAt ψ2 (φd3 a y) (uIcc xs x) y := fun y _ => ((φd2_hasDerivAt a y).sub (hasDerivAt_const y (2 * α))).congr_deriv
     (by ring) |>.hasDerivWithinAt
 have h2_bd : ∀ y ∈ uIcc xs x, ‖φd3 a y‖ ≤ 12 / K ^ 2 := by
   intro y hy
   have := hD'' y (hIcc_sub hy)
   rw [Real.norm_eq_abs]
   unfold φd3
   rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
   have h4eq : 4 * (3 / K ^ 2) = 12 / K ^ 2 := by ring
   linarith
 have hψ2_xs : ψ2 xs = 0 := by dsimp [ψ2, α]; unfold φd2; ring
 have hψ2_bound : ∀ y ∈ uIcc xs x, |ψ2 y| ≤ (12 / K ^ 2) * |x - xs| := by
   intro y hy
   have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h2_deriv h2_bd
     (convex_uIcc xs x) left_mem_uIcc hy
   rw [hψ2_xs, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
   have hlen : |y - xs| ≤ |x - xs| := by
     rcases mem_uIcc.mp hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
     · rw [abs_of_nonneg (sub_nonneg.mpr hy1), abs_of_nonneg (sub_nonneg.mpr (le_trans hy1 hy2))]
       linarith
     · rw [abs_of_nonpos (sub_nonpos.mpr hy2), abs_of_nonpos (sub_nonpos.mpr (le_trans hy1 hy2))]
       linarith
   calc
     |ψ2 y| ≤ (12 / K ^ 2) * |y - xs| := h1
     _ ≤ (12 / K ^ 2) * |x - xs| := mul_le_mul_of_nonneg_left hlen (by positivity)
 have h1_deriv : ∀ y ∈ uIcc xs x, HasDerivWithinAt ψ1 (ψ2 y) (uIcc xs x) y := by
   intro y _
   have hsub : HasDerivAt (fun z : ℝ => z - xs) 1 y := (hasDerivAt_id' y).sub_const xs
   have hmul : HasDerivAt (fun z : ℝ => 2 * α * (z - xs)) (2 * α) y := by simpa using hsub.const_mul (2 * α)
   exact ((φd1_hasDerivAt a L s y).sub hmul).hasDerivWithinAt
 have hψ1_xs : ψ1 xs = 0 := by dsimp [ψ1]; linarith
 have hψ1_bound : ∀ y ∈ uIcc xs x, |ψ1 y| ≤ (12 / K ^ 2) * |x - xs| ^ 2 := by
   intro y hy
   have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1_deriv
     (fun z hz => by simpa [Real.norm_eq_abs] using hψ2_bound z hz)
     (convex_uIcc xs x) left_mem_uIcc hy
   rw [hψ1_xs, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
   have hlen : |y - xs| ≤ |x - xs| := by
     rcases mem_uIcc.mp hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
     · rw [abs_of_nonneg (sub_nonneg.mpr hy1), abs_of_nonneg (sub_nonneg.mpr (le_trans hy1 hy2))]
       linarith
     · rw [abs_of_nonpos (sub_nonpos.mpr hy2), abs_of_nonpos (sub_nonpos.mpr (le_trans hy1 hy2))]
       linarith
   calc
     |ψ1 y| ≤ ((12 / K ^ 2) * |x - xs|) * |y - xs| := h1
     _ ≤ ((12 / K ^ 2) * |x - xs|) * |x - xs| := mul_le_mul_of_nonneg_left hlen (by positivity)
     _ = (12 / K ^ 2) * |x - xs| ^ 2 := by ring
 have h0_deriv : ∀ y ∈ uIcc xs x, HasDerivWithinAt ψ0 (ψ1 y) (uIcc xs x) y := by
   intro y _
   have hsub : HasDerivAt (fun z : ℝ => z - xs) 1 y := (hasDerivAt_id' y).sub_const xs
   have hsq : HasDerivAt (fun z : ℝ => (z - xs) ^ 2) (2 * (y - xs)) y := by
     have := (hasDerivAt_pow 2 (y - xs)).comp (x := y) (h := fun z : ℝ => z - xs) hsub
     exact this.congr_deriv (by simp)
   have hmul := hsq.const_mul α
   have h0 := ((φFn_hasDerivAt a L s y).sub (hasDerivAt_const y (φFn a L s xs))).sub hmul
   exact (h0.congr_deriv (by dsimp [ψ1]; ring)).hasDerivWithinAt
 have hψ0_xs : ψ0 xs = 0 := by dsimp [ψ0]; ring
 have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h0_deriv
   (fun z hz => by simpa [Real.norm_eq_abs] using hψ1_bound z hz)
   (convex_uIcc xs x) left_mem_uIcc right_mem_uIcc
 rw [hψ0_xs, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
 rw [← sq_abs (x - xs)] at h1
 refine h1.trans_eq ?_
 ring
lemma center_main_bounds {K α φxs Dxs : ℝ} (hK : 10 ^ 34 ≤ K)
   (hlogK : 70 ≤ Real.log K) (hα_lb : 1 / (5 * K) ≤ α) (hα_ub : α ≤ 4 / (7 * K))
   (hD_lb : Real.log K / 2 ≤ Dxs) (hD_ub : Dxs ≤ Real.log K + 2) (xs : ℝ) :
   let δ := 2000 * √ K
   let main := (Dxs : ℂ) * eFn φxs * ∫ x in (xs - δ)..(xs + δ), eFn (α * (x - xs) ^ 2)
   0.065 * √ K * Real.log K ≤ ‖main‖ ∧ ‖main‖ ≤ 12 * √ K * Real.log K := by
 intro δ main
 have hKpos : 0 < K := by linarith
 have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
 have hsqrtα_pos : 0 < √ α := Real.sqrt_pos.mpr hα_pos
 have hsqrtα_ne : √ α ≠ 0 := hsqrtα_pos.ne'
 let M := δ * √ α
 have hM2 : 100 ^ 2 ≤ M ^ 2 := by
   have h1 : M ^ 2 = δ ^ 2 * α := by dsimp [M]; rw [mul_pow, Real.sq_sqrt hα_pos.le]
   have h2 : δ ^ 2 = 4 * 10 ^ 6 * K := by
     dsimp [δ]
     rw [mul_pow, Real.sq_sqrt hKpos.le]
     ring
   rw [h1, h2]
   have h3 : (4 * 10 ^ 6 * K) * (1 / (5 * K)) ≤ (4 * 10 ^ 6 * K) * α := mul_le_mul_of_nonneg_left hα_lb (by positivity)
   have h4 : (4 * 10 ^ 6 * K) * (1 / (5 * K)) = 8 * 10 ^ 5 := by field_simp [hKpos.ne']; ring
   linarith
 have hM : 100 ≤ M := by
   rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100), ← Real.sqrt_sq (by positivity : 0 ≤ M)]
   exact Real.sqrt_le_sqrt hM2
 have hM1 : 1 ≤ M := by linarith
 have hint_eq : ∫ x in (xs - δ)..(xs + δ), eFn (α * (x - xs) ^ 2) = (√ α)⁻¹ • ∫ v in (-M)..M, eFn (v ^ 2) := by
   have hsub := integral_comp_sub_right (fun y => eFn (α * y ^ 2)) xs
     (a := xs - δ) (b := xs + δ)
   have hbounds1 : (xs - δ) - xs = -δ := by ring
   have hbounds2 : (xs + δ) - xs = δ := by ring
   rw [hbounds1, hbounds2] at hsub
   have hfn : (fun y => eFn (α * y ^ 2)) = (fun y => eFn ((√ α * y) ^ 2)) := by
     ext y
     rw [mul_pow, Real.sq_sqrt hα_pos.le]
   have hmul := integral_comp_mul_left (fun v => eFn (v ^ 2)) hsqrtα_ne
     (a := -δ) (b := δ)
   have hm1 : √ α * (-δ) = -M := by dsimp [M]; ring
   have hm2 : √ α * δ = M := by dsimp [M]; ring
   rw [hm1, hm2] at hmul
   rw [hsub, hfn, hmul]
 have hnorm_main : ‖main‖ = Dxs * (√ α)⁻¹ * ‖∫ v in (-M)..M, eFn (v ^ 2)‖ := by
   dsimp [main]
   rw [hint_eq, norm_mul, norm_mul, norm_eFn, mul_one, norm_real, Real.norm_of_nonneg (le_trans (by positivity) hD_lb), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrtα_pos)]
   ring
 have hinv_lb : 13 / 10 * √ K ≤ (√ α)⁻¹ := by
   have h1 : √ α ≤ √ (4 / (7 * K)) := Real.sqrt_le_sqrt hα_ub
   have h2 : √ (4 / (7 * K)) = 2 / (√ 7 * √ K) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7) K, show √ 4 = 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
   have hinv : (2 / (√ 7 * √ K))⁻¹ ≤ (√ α)⁻¹ := (inv_le_inv₀ (by positivity) hsqrtα_pos).mpr (h1.trans_eq h2)
   have hsqrt7 : 13 / 5 ≤ √ 7 := by
     rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 5)]
     exact Real.sqrt_le_sqrt (by norm_num)
   have hinv_eq : (2 / (√ 7 * √ K))⁻¹ = (√ 7 / 2) * √ K := by field_simp
   rw [hinv_eq] at hinv
   have : 13 / 10 * √ K ≤ (√ 7 / 2) * √ K := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg K)
   linarith
 have hinv_ub : (√ α)⁻¹ ≤ 23 / 10 * √ K := by
   have h1 : √ (1 / (5 * K)) ≤ √ α := Real.sqrt_le_sqrt hα_lb
   have h2 : √ (1 / (5 * K)) = 1 / (√ 5 * √ K) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) K]
   have hinv : (√ α)⁻¹ ≤ (1 / (√ 5 * √ K))⁻¹ := (inv_le_inv₀ hsqrtα_pos (by positivity)).mpr (h2.symm.trans_le h1)
   have hsqrt5 : √ 5 ≤ 23 / 10 := by
     rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 10)]
     exact Real.sqrt_le_sqrt (by norm_num)
   have hinv_eq : (1 / (√ 5 * √ K))⁻¹ = √ 5 * √ K := by field_simp
   rw [hinv_eq] at hinv
   have : √ 5 * √ K ≤ 23 / 10 * √ K := mul_le_mul_of_nonneg_right hsqrt5 (Real.sqrt_nonneg K)
   linarith
 have hfl := fresnel_norm_lower hM
 have hfu := fresnel_norm_upper hM1
 have hD_pos : 0 ≤ Dxs := le_trans (by positivity) hD_lb
 constructor
 · rw [hnorm_main]
   have h1 : (Real.log K / 2) * (13 / 10 * √ K) * (1 / 10) ≤ Dxs * (√ α)⁻¹ * ‖∫ v in (-M)..M, eFn (v ^ 2)‖ := by
     refine mul_le_mul (mul_le_mul hD_lb hinv_lb (by positivity) hD_pos) hfl (by positivity)
       (mul_nonneg hD_pos (by positivity))
   linarith [show (Real.log K / 2) * (13 / 10 * √ K) * (1 / 10) = 0.065 * √ K * Real.log K by ring]
 · rw [hnorm_main]
   have hD_ub2 : Dxs ≤ 72 / 70 * Real.log K := by linarith
   have h1 : Dxs * (√ α)⁻¹ * ‖∫ v in (-M)..M, eFn (v ^ 2)‖ ≤ (72 / 70 * Real.log K) * (23 / 10 * √ K) * 5 := by
     refine mul_le_mul (mul_le_mul hD_ub2 hinv_ub (by positivity) (by positivity))
       hfu (norm_nonneg _) (by positivity)
   have hnum : (72 / 70 * Real.log K) * (23 / 10 * √ K) * 5 ≤ 12 * √ K * Real.log K := by
     have hprod : (72 / 70 : ℝ) * (23 / 10) * 5 ≤ 12 := by norm_num
     have hrl : 0 ≤ √ K * Real.log K := by positivity
     calc
       (72 / 70 * Real.log K) * (23 / 10 * √ K) * 5
           = ((72 / 70 : ℝ) * (23 / 10) * 5) * (√ K * Real.log K) := by ring
       _ ≤ 12 * (√ K * Real.log K) := mul_le_mul_of_nonneg_right hprod hrl
       _ = 12 * √ K * Real.log K := by ring
   exact h1.trans hnum
lemma center_integral_bounds {a t b K L s xs α : ℝ}
   (hK34 : 10 ^ 34 ≤ K) (hsqrtK17 : 10 ^ 17 ≤ √ K) (hlogK : 70 ≤ Real.log K)
   (htb : 5 * K ≤ b - t) (hxs_win : a + 2 * K ≤ xs ∧ xs ≤ a + 9 * K / 2)
   (ha_def : a = t - K / 2) (hxs_root : φd1 a L s xs = 0)
   (hα_def : α = -2 * deriv (DFn a) xs) (hα_lb : 1 / (5 * K) ≤ α) (hα_ub : α ≤ 4 / (7 * K))
   (hD_bounds : ∀ x ∈ Icc t b, Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧ -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) ∧ |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2) :
   let δ := 2000 * √ K
   let f : ℝ → ℂ := fun x => ((GFn t b x * DFn a x : ℝ) : ℂ) * eFn (φFn a L s x)
   t + 1 ≤ xs - δ ∧ xs + δ ≤ b - 1 ∧ 0.059 * √ K * Real.log K ≤ ‖∫ x in (xs - δ)..(xs + δ), f x‖ ∧ ‖∫ x in (xs - δ)..(xs + δ), f x‖ ≤ 12.01 * √ K * Real.log K := by
 intro δ f
 have hKpos : 0 < K := by linarith
 have hsqrtK_pos : 0 < √ K := by linarith
 have hδ_pos : 0 < δ := by positivity
 have hδ_le_K2 : δ ≤ K / 2 := by
   have hK_sq : (10 ^ 17 : ℝ) * √ K ≤ √ K * √ K := mul_le_mul_of_nonneg_right hsqrtK17 hsqrtK_pos.le
   rw [Real.mul_self_sqrt hKpos.le] at hK_sq
   dsimp [δ]
   linarith
 have ht_gap : t + 1 ≤ xs - δ := by linarith [hxs_win.1]
 have hb_gap : xs + δ ≤ b - 1 := by linarith [hxs_win.2]
 have hIcc_win : Icc (xs - δ) (xs + δ) ⊆ Icc t b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
 have hxs_Icc : xs ∈ Icc t b := hIcc_win ⟨by linarith, by linarith⟩
 let Dxs := DFn a xs
 let φxs := φFn a L s xs
 let main := (Dxs : ℂ) * eFn φxs * ∫ x in (xs - δ)..(xs + δ), eFn (α * (x - xs) ^ 2)
 let mainFn : ℝ → ℂ := fun x => (Dxs : ℂ) * eFn (φxs + α * (x - xs) ^ 2)
 have hmain_eq : main = ∫ x in (xs - δ)..(xs + δ), mainFn x := by
   have hc : Continuous (fun x : ℝ => eFn (α * (x - xs) ^ 2)) := eFn_continuous.comp (by fun_prop)
   have hmul : ∫ x in (xs - δ)..(xs + δ), (Dxs : ℂ) * eFn φxs * eFn (α * (x - xs) ^ 2) = ((Dxs : ℂ) * eFn φxs) * ∫ x in (xs - δ)..(xs + δ), eFn (α * (x - xs) ^ 2) := integral_const_mul ((Dxs : ℂ) * eFn φxs) _
   dsimp [main]
   rw [← hmul]
   refine integral_congr fun x _ => ?_
   dsimp [mainFn, eFn]
   rw [mul_assoc, ← Complex.exp_add]
   congr 2
   push_cast
   ring
 have hDxs_bd := hD_bounds xs hxs_Icc
 have hD_lip : ∀ x ∈ Icc (xs - δ) (xs + δ), |DFn a x - Dxs| ≤ δ / K := by
   intro x hx
   have hconv : Convex ℝ (uIcc xs x) := convex_uIcc xs x
   have hderiv : ∀ y ∈ uIcc xs x, HasDerivWithinAt (DFn a) (deriv (DFn a) y) (uIcc xs x) y := fun y _ => ((DFn_hasDerivAt a y).congr_deriv (DFn_deriv_eq a y).symm).hasDerivWithinAt
   have hbd : ∀ y ∈ uIcc xs x, ‖deriv (DFn a) y‖ ≤ 1 / K := by
     intro y hy
     have hy_tb : y ∈ Icc t b := hIcc_win (uIcc_subset_Icc ⟨by linarith [hδ_pos.le], by linarith [hδ_pos.le]⟩ hx hy)
     have := (hD_bounds y hy_tb).2.2
     rw [Real.norm_eq_abs, abs_le]
     have this_lt : -(1 / (14 * K)) ≤ 1 / K := by linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < 14 * K), div_pos (by norm_num : (0 : ℝ) < 1) hKpos]
     exact ⟨this.1, le_trans this.2.1 this_lt⟩
   have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hconv
     left_mem_uIcc right_mem_uIcc
   rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
   have hdist : |x - xs| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
   calc
     |DFn a x - Dxs| ≤ (1 / K) * |x - xs| := h1
     _ ≤ (1 / K) * δ := mul_le_mul_of_nonneg_left hdist (by positivity)
     _ = δ / K := by ring
 have herr_pt : ∀ x ∈ Icc (xs - δ) (xs + δ), ‖f x - mainFn x‖ ≤ δ / K + Dxs * (12 * δ ^ 3 / K ^ 2) := by
   intro x hx
   have hx_tb := hIcc_win hx
   have hG : GFn t b x = 1 := GFn_eq_one (by linarith [hx.1]) (by linarith [hx.2])
   have hsplit : f x - mainFn x = ((DFn a x - Dxs : ℝ) : ℂ) * eFn (φFn a L s x) + (Dxs : ℂ) * (eFn (φFn a L s x) - eFn (φxs + α * (x - xs) ^ 2)) := by
     dsimp [f, mainFn, Dxs]
     rw [hG, one_mul]
     push_cast
     ring
   have hquad := φ_quad_approx hKpos hxs_Icc hx_tb hxs_root (fun y hy => (hD_bounds y hy).2.2.2.2)
   rw [← hα_def] at hquad
   have hdist : |x - xs| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
   have hdist3 : |x - xs| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hdist 3
   have hph : ‖eFn (φFn a L s x) - eFn (φxs + α * (x - xs) ^ 2)‖ ≤ 12 * δ ^ 3 / K ^ 2 := by
     refine (norm_eFn_sub_eFn_le _ _).trans ?_
     have heq : φFn a L s x - (φxs + α * (x - xs) ^ 2) = φFn a L s x - φFn a L s xs - α * (x - xs) ^ 2 := by dsimp [φxs]; ring
     rw [heq]
     calc
       |φFn a L s x - φFn a L s xs - α * (x - xs) ^ 2| ≤ (12 / K ^ 2) * |x - xs| ^ 3 := hquad
       _ ≤ (12 / K ^ 2) * δ ^ 3 := mul_le_mul_of_nonneg_left hdist3 (by positivity)
       _ = 12 * δ ^ 3 / K ^ 2 := by ring
   have hDxs_nn : 0 ≤ Dxs := le_trans (by positivity) hDxs_bd.1
   rw [hsplit]
   calc
     ‖_ + _‖ ≤ ‖((DFn a x - Dxs : ℝ) : ℂ) * eFn (φFn a L s x)‖ + ‖(Dxs : ℂ) * (eFn (φFn a L s x) - eFn (φxs + α * (x - xs) ^ 2))‖ := norm_add_le _ _
     _ = |DFn a x - Dxs| * 1 + Dxs * ‖eFn (φFn a L s x) - eFn (φxs + α * (x - xs) ^ 2)‖ := by rw [norm_mul, norm_mul, norm_real, norm_real, norm_eFn, Real.norm_eq_abs, Real.norm_of_nonneg hDxs_nn]
     _ ≤ δ / K + Dxs * (12 * δ ^ 3 / K ^ 2) := by
         rw [mul_one]
         gcongr
         exact hD_lip x hx
 have hf_cont : Continuous f := (continuous_ofReal.comp ((GFn_continuous t b).mul (DFn_continuous a))).mul
     (eFn_continuous.comp (φFn_continuous a L s))
 have hm_cont : Continuous mainFn := continuous_const.mul (eFn_continuous.comp (by fun_prop))
 have herr_int : ‖(∫ x in (xs - δ)..(xs + δ), f x) - main‖ ≤ 0.006 * √ K * Real.log K := by
   rw [hmain_eq, ← integral_sub (hf_cont.intervalIntegrable _ _)
     (hm_cont.intervalIntegrable _ _)]
   have hnorm := norm_integral_le_of_norm_le_const (a := xs - δ) (b := xs + δ)
     (f := fun x => f x - mainFn x) (C := δ / K + Dxs * (12 * δ ^ 3 / K ^ 2)) fun x hx => by
       rw [uIoc_of_le (by linarith)] at hx
       exact herr_pt x ⟨hx.1.le, hx.2⟩
   have hlen : |(xs + δ) - (xs - δ)| = 2 * δ := by rw [show (xs + δ) - (xs - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
   rw [hlen] at hnorm
   have h1 : (δ / K) * (2 * δ) ≤ 0.001 * √ K * Real.log K := by
     have hsq : δ ^ 2 = 4 * 10 ^ 6 * K := by dsimp [δ]; rw [mul_pow, Real.sq_sqrt hKpos.le]; ring
     have h_eq : (δ / K) * (2 * δ) = 8 * 10 ^ 6 := by
       calc
         (δ / K) * (2 * δ) = 2 * δ ^ 2 / K := by ring
         _ = 2 * (4 * 10 ^ 6 * K) / K := by rw [hsq]
         _ = 8 * 10 ^ 6 := by field_simp [hKpos.ne']; ring
     rw [h_eq]
     have hrl : 10 ^ 17 * 70 ≤ √ K * Real.log K := mul_le_mul hsqrtK17 hlogK (by norm_num) hsqrtK_pos.le
     linarith
   have h2 : (Dxs * (12 * δ ^ 3 / K ^ 2)) * (2 * δ) ≤ 0.005 * √ K * Real.log K := by
     have h4 : δ ^ 4 = 16 * 10 ^ 12 * K ^ 2 := by
       have hsq : δ ^ 2 = 4 * 10 ^ 6 * K := by dsimp [δ]; rw [mul_pow, Real.sq_sqrt hKpos.le]; ring
       calc
         δ ^ 4 = (δ ^ 2) ^ 2 := by ring
         _ = (4 * 10 ^ 6 * K) ^ 2 := by rw [hsq]
         _ = 16 * 10 ^ 12 * K ^ 2 := by ring
     have h_eq : (Dxs * (12 * δ ^ 3 / K ^ 2)) * (2 * δ) = Dxs * (384 * 10 ^ 12) := by
       calc
         (Dxs * (12 * δ ^ 3 / K ^ 2)) * (2 * δ) = Dxs * (24 * δ ^ 4 / K ^ 2) := by ring
         _ = Dxs * (24 * (16 * 10 ^ 12 * K ^ 2) / K ^ 2) := by rw [h4]
         _ = Dxs * (384 * 10 ^ 12) := by field_simp [hKpos.ne']; ring
     rw [h_eq]
     have hD_ub2 : Dxs ≤ 72 / 70 * Real.log K := by linarith [hDxs_bd.2.1]
     have hmul := mul_le_mul_of_nonneg_right hD_ub2 (by norm_num : (0 : ℝ) ≤ 384 * 10 ^ 12)
     have hcoef : (72 / 70 : ℝ) * (384 * 10 ^ 12) ≤ 0.005 * 10 ^ 17 := by norm_num
     have h3 : (72 / 70 * Real.log K) * (384 * 10 ^ 12) ≤ (0.005 * 10 ^ 17) * Real.log K := by
       calc
         (72 / 70 * Real.log K) * (384 * 10 ^ 12) = ((72 / 70 : ℝ) * (384 * 10 ^ 12)) * Real.log K := by ring
         _ ≤ (0.005 * 10 ^ 17) * Real.log K := mul_le_mul_of_nonneg_right hcoef (by linarith)
     have h4' : (0.005 * 10 ^ 17) * Real.log K ≤ (0.005 * √ K) * Real.log K := by gcongr
     linarith
   have hdist_mul : (δ / K + Dxs * (12 * δ ^ 3 / K ^ 2)) * (2 * δ) = (δ / K) * (2 * δ) + (Dxs * (12 * δ ^ 3 / K ^ 2)) * (2 * δ) := by ring
   linarith
 obtain ⟨hm_lb, hm_ub⟩ := center_main_bounds hK34 hlogK hα_lb hα_ub hDxs_bd.1 hDxs_bd.2.1 xs
 have hmain_def : main = (DFn a xs : ℂ) * eFn φxs * ∫ x in (xs - 2000 * √ K)..(xs + 2000 * √ K), eFn (α * (x - xs) ^ 2) := rfl
 rw [← hmain_def] at hm_lb hm_ub
 have htri_lb : ‖main‖ - ‖(∫ x in (xs - δ)..(xs + δ), f x) - main‖ ≤ ‖∫ x in (xs - δ)..(xs + δ), f x‖ := by
   have := norm_sub_norm_le main (∫ x in (xs - δ)..(xs + δ), f x)
   rw [norm_sub_rev] at this
   linarith
 have htri_ub : ‖∫ x in (xs - δ)..(xs + δ), f x‖ ≤ ‖main‖ + ‖(∫ x in (xs - δ)..(xs + δ), f x) - main‖ := by
   have := norm_add_le main ((∫ x in (xs - δ)..(xs + δ), f x) - main)
   simpa using this
 have herr_sub : ‖(∫ x in (xs - δ)..(xs + δ), f x) - main‖ ≤ 0.006 * √ K * Real.log K := herr_int
 exact ⟨ht_gap, hb_gap, by linarith, by linarith⟩
lemma GFn_deriv_eq_fn (t b x : ℝ) :
   deriv (GFn t b) x = deriv smoothTransition (x - t) * smoothTransition (b - x) - smoothTransition (x - t) * deriv smoothTransition (b - x) := GFn_hasDerivAt.deriv
lemma GFn_deriv_continuous (t b : ℝ) : Continuous (deriv (GFn t b)) := by
 have hfn : deriv (GFn t b) = fun x =>
     deriv smoothTransition (x - t) * smoothTransition (b - x) - smoothTransition (x - t) * deriv smoothTransition (b - x) := funext (GFn_deriv_eq_fn t b)
 rw [hfn]
 have hcw : Continuous (deriv smoothTransition) := (smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
 have hw : Continuous smoothTransition := smoothTransition.continuous
 fun_prop
lemma GFn_deriv_abs_le {t b Cw : ℝ}
   (hCw : ∀ y : ℝ, |deriv smoothTransition y| ≤ Cw) (x : ℝ) :
   |deriv (GFn t b) x| ≤ 2 * Cw := by
 rw [GFn_deriv_eq_fn]
 have h1 : |deriv smoothTransition (x - t) * smoothTransition (b - x)| ≤ Cw := by
   rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
   calc
     |deriv smoothTransition (x - t)| * smoothTransition (b - x)
         ≤ Cw * 1 := mul_le_mul (hCw _) (smoothTransition.le_one _)
           (smoothTransition.nonneg _) (le_trans (abs_nonneg _) (hCw 0))
     _ = Cw := mul_one _
 have h2 : |smoothTransition (x - t) * deriv smoothTransition (b - x)| ≤ Cw := by
   rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
   calc
     smoothTransition (x - t) * |deriv smoothTransition (b - x)|
         ≤ 1 * Cw := mul_le_mul (smoothTransition.le_one _) (hCw _)
           (abs_nonneg _) (by positivity)
     _ = Cw := one_mul _
 have htri := abs_sub (deriv smoothTransition (x - t) * smoothTransition (b - x))
   (smoothTransition (x - t) * deriv smoothTransition (b - x))
 linarith
lemma GFn_deriv_eq_zero_Icc {t b x : ℝ} (htb : t + 1 < b - 1)
   (hx : x ∈ Icc (t + 1) (b - 1)) : deriv (GFn t b) x = 0 := by
 have hIoo : Set.EqOn (deriv (GFn t b)) (fun _ => (0 : ℝ)) (Ioo (t + 1) (b - 1)) := fun y hy => GFn_deriv_eq_zero hy.1 hy.2
 have hclos : Set.EqOn (deriv (GFn t b)) (fun _ => (0 : ℝ)) (closure (Ioo (t + 1) (b - 1))) := hIoo.closure (GFn_deriv_continuous t b) continuous_const
 rw [closure_Ioo htb.ne] at hclos
 exact hclos hx
lemma φd1_lower_bound {a L s t b K xs x : ℝ} (hK : 0 < K)
   (hxs : xs ∈ Icc t b) (hx : x ∈ Icc t b) (hxs_root : φd1 a L s xs = 0)
   (hD' : ∀ y ∈ Icc t b, deriv (DFn a) y ≤ -(1 / (14 * K))) :
   2 / (7 * K) * |x - xs| ≤ |φd1 a L s x| := by
 rcases eq_or_ne x xs with rfl | hne
 · simp [hxs_root]
 · have hslope : ∀ p q : ℝ, p < q → p ∈ Icc t b → q ∈ Icc t b → 2 / (7 * K) * (q - p) ≤ φd1 a L s q - φd1 a L s p := by
     intro p q hpq hp hq
     obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope (φd1 a L s) (φd2 a) hpq
       (φd1_continuous a L s).continuousOn (fun y _ => φd1_hasDerivAt a L s y)
     rw [eq_div_iff (sub_ne_zero.mpr hpq.ne')] at hval
     have hc_tb : c ∈ Icc t b := ⟨le_trans hp.1 hc.1.le, le_trans hc.2.le hq.2⟩
     have hφ2 : 2 / (7 * K) ≤ φd2 a c := by
       unfold φd2
       have := hD' c hc_tb
       have heq : -4 * -(1 / (14 * K)) = 2 / (7 * K) := by ring
       linarith
     have hmul := mul_le_mul_of_nonneg_right hφ2 (sub_nonneg.mpr hpq.le)
     linarith
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have h1 := hslope x xs hlt hx hxs
     rw [hxs_root, zero_sub] at h1
     rw [abs_of_neg (sub_neg.mpr hlt)]
     have hneg : φd1 a L s x ≤ -(2 / (7 * K) * (xs - x)) := by linarith
     have hpos : 0 ≤ 2 / (7 * K) * (xs - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le)
     rw [abs_of_nonpos (by linarith)]
     linarith
   · have h1 := hslope xs x hgt hxs hx
     rw [hxs_root, sub_zero] at h1
     rw [abs_of_pos (sub_pos.mpr hgt)]
     have hpos : 0 ≤ φd1 a L s x := le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hgt.le)) h1
     rw [abs_of_nonneg hpos]
     exact h1
lemma tail_ibp_bound {a L s t b K Cw p q m : ℝ}
   (hK : 10 ^ 34 ≤ K) (hlogK : 70 ≤ Real.log K) (hCw : 1 ≤ Cw) (hCwK : 30000 * Cw ≤ √ K)
   (hpq : p ≤ q) (hp_tb : p ∈ Icc t b) (hq_tb : q ∈ Icc t b)
   (hqp_len : q - p ≤ 51 / 10 * K)
   (hm_pos : 0 < m) (hm_inv : 1 / m ≤ 7 / 4000 * √ K)
   (hφ1_lb : ∀ x ∈ Icc p q, m ≤ |φd1 a L s x|)
   (hG_zero : GFn t b p = 0 ∨ GFn t b q = 0)
   (hG_int : ∫ x in p..q, |deriv (GFn t b) x| / |φd1 a L s x| ≤ 14 * Cw)
   (hD_bounds : ∀ x ∈ Icc t b, Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧ -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K))) :
   let f : ℝ → ℂ := fun x => ((GFn t b x * DFn a x : ℝ) : ℂ) * eFn (φFn a L s x)
   ‖∫ x in p..q, f x‖ ≤ 0.007 * √ K * Real.log K := by
 intro f
 have hKpos : 0 < K := by linarith
 have hIcc_sub : Icc p q ⊆ Icc t b := fun x hx =>
   ⟨le_trans hp_tb.1 hx.1, le_trans hx.2 hq_tb.2⟩
 have hφ1_ne : ∀ x ∈ uIcc p q, φd1 a L s x ≠ 0 := fun x hx => by
   rw [uIcc_of_le hpq] at hx
   exact abs_pos.mp (lt_of_lt_of_le hm_pos (hφ1_lb x hx))
 let uR : ℝ → ℝ := fun x => GFn t b x * DFn a x / φd1 a L s x
 let uR' : ℝ → ℝ := fun x =>
   ((deriv (GFn t b) x * DFn a x + GFn t b x * deriv (DFn a) x) * φd1 a L s x - GFn t b x * DFn a x * φd2 a x) / (φd1 a L s x) ^ 2
 let u : ℝ → ℂ := fun x => (-I) * (uR x : ℂ)
 let u' : ℝ → ℂ := fun x => (-I) * (uR' x : ℂ)
 let v : ℝ → ℂ := fun x => eFn (φFn a L s x)
 let v' : ℝ → ℂ := fun x => I * (φd1 a L s x : ℂ) * eFn (φFn a L s x)
 have hu : ∀ x ∈ uIcc p q, HasDerivAt u (u' x) x := by
   intro x hx
   have hne := hφ1_ne x hx
   have hG : HasDerivAt (GFn t b) (deriv (GFn t b) x) x := ((GFn_hasDerivAt (t := t) (b := b) (x := x)).congr_deriv
       (GFn_deriv_eq_fn t b x).symm)
   have hD : HasDerivAt (DFn a) (deriv (DFn a) x) x := (DFn_hasDerivAt a x).congr_deriv (DFn_deriv_eq a x).symm
   have hGD := hG.mul hD
   have huR : HasDerivAt uR (uR' x) x := hGD.div (φd1_hasDerivAt a L s x) hne
   have huC : HasDerivAt (fun y : ℝ => (uR y : ℂ)) (uR' x : ℂ) x := huR.ofReal_comp
   exact huC.const_mul (-I)
 have hv : ∀ x ∈ uIcc p q, HasDerivAt v (v' x) x := fun x _ =>
   eFn_hasDerivAt (φFn a L s) (φd1 a L s x) x (φFn_hasDerivAt a L s x)
 have hcuR' : ContinuousOn uR' (uIcc p q) := by
   intro x hx
   have hne := hφ1_ne x hx
   have h1 : Continuous (fun y => (deriv (GFn t b) y * DFn a y + GFn t b y * deriv (DFn a) y) * φd1 a L s y - GFn t b y * DFn a y * φd2 a y) := by
     have hDc : Continuous (deriv (DFn a)) := continuous_iff_continuousAt.mpr fun y => (DFn_deriv_hasDerivAt a y).continuousAt
     have := GFn_deriv_continuous t b
     have := DFn_continuous a
     have := GFn_continuous t b
     have := φd1_continuous a L s
     have := φd2_continuous a
     fun_prop
   refine ContinuousAt.continuousWithinAt ?_
   exact h1.continuousAt.div ((φd1_continuous a L s).continuousAt.pow 2) (pow_ne_zero 2 hne)
 have hcu' : ContinuousOn u' (uIcc p q) := continuousOn_const.mul (continuous_ofReal.continuousOn.comp hcuR' (Set.mapsTo_univ _ _))
 have hcv' : ContinuousOn v' (uIcc p q) := by
   have hv1 : Continuous v' := by
     have := φd1_continuous a L s
     have := φFn_continuous a L s
     have := eFn_continuous
     fun_prop
   exact hv1.continuousOn
 have hibp := integral_mul_deriv_eq_deriv_mul hu hv
   hcu'.intervalIntegrable hcv'.intervalIntegrable
 have hre : ∫ x in p..q, f x = ∫ x in p..q, u x * v' x := by
   refine integral_congr fun x hx => ?_
   have hne := hφ1_ne x hx
   dsimp [f, u, uR, v']
   push_cast
   have hI : (-I) * I = 1 := by simp
   field_simp [hne]
   rw [I_sq]
   ring
 rw [hre, hibp]
 have hbd_pt : ∀ x ∈ Icc p q, ‖u x * v x‖ ≤ (Real.log K + 2) / m := by
   intro x hx
   have hx_tb := hIcc_sub hx
   have hD := hD_bounds x hx_tb
   have hG := GFn_nonneg_le_one t b x
   have hφ := hφ1_lb x hx
   rw [norm_mul, show ‖v x‖ = 1 from norm_eFn _, mul_one]
   dsimp [u, uR]
   rw [norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg hG.1 (le_trans (by positivity) hD.1))]
   have hnum : GFn t b x * DFn a x ≤ 1 * (Real.log K + 2) := mul_le_mul hG.2 hD.2.1 (le_trans (by positivity) hD.1) (by positivity)
   exact div_le_div₀ (by positivity) (by linarith) hm_pos hφ
 have hbd_term : ‖u q * v q - u p * v p‖ ≤ (Real.log K + 2) / m := by
   rcases hG_zero with hp0 | hq0
   · have hup0 : u p * v p = 0 := by dsimp [u, uR]; rw [hp0]; simp
     rw [hup0, sub_zero]
     exact hbd_pt q ⟨hpq, le_rfl⟩
   · have huq0 : u q * v q = 0 := by dsimp [u, uR]; rw [hq0]; simp
     rw [huq0, zero_sub, norm_neg]
     exact hbd_pt p ⟨le_rfl, hpq⟩
 let g1 : ℝ → ℝ := fun x => (Real.log K + 2) * (|deriv (GFn t b) x| / |φd1 a L s x|)
 let g2 : ℝ → ℝ := fun _ => (1 / K) / m
 let g3 : ℝ → ℝ := fun x => (Real.log K + 2) * (φd2 a x / (φd1 a L s x) ^ 2)
 have hu'_pt : ∀ x ∈ Icc p q, ‖u' x * v x‖ ≤ g1 x + g2 x + g3 x := by
   intro x hx
   have hx_tb := hIcc_sub hx
   have hD := hD_bounds x hx_tb
   have hG := GFn_nonneg_le_one t b x
   have hφ := hφ1_lb x hx
   have hne : φd1 a L s x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos hφ)
   have hD_nn : 0 ≤ DFn a x := le_trans (by positivity) hD.1
   have hD'_abs : |deriv (DFn a) x| ≤ 1 / K := abs_le.mpr
     ⟨hD.2.2.1, le_trans hD.2.2.2 (by linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < 14 * K), div_pos (by norm_num : (0 : ℝ) < 1) hKpos])⟩
   have hφ2_pos : 0 ≤ φd2 a x := by
     unfold φd2
     linarith [hD.2.2.2, div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < 14 * K)]
   have hnorm_eq : ‖u' x * v x‖ = |uR' x| := by
     dsimp [u', v]
     rw [norm_mul, norm_eFn, mul_one, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs]
   rw [hnorm_eq]
   have huR'_split : uR' x = (deriv (GFn t b) x * DFn a x) / φd1 a L s x + (GFn t b x * deriv (DFn a) x) / φd1 a L s x - (GFn t b x * DFn a x * φd2 a x) / (φd1 a L s x) ^ 2 := by
     dsimp [uR']
     field_simp [hne]
   rw [huR'_split]
   have ht1 : |(deriv (GFn t b) x * DFn a x) / φd1 a L s x| ≤ g1 x := by
     rw [abs_div, abs_mul, abs_of_nonneg hD_nn]
     dsimp [g1]
     calc
       |deriv (GFn t b) x| * DFn a x / |φd1 a L s x|
           ≤ |deriv (GFn t b) x| * (Real.log K + 2) / |φd1 a L s x| := by gcongr; exact hD.2.1
       _ = (Real.log K + 2) * (|deriv (GFn t b) x| / |φd1 a L s x|) := by ring
   have ht2 : |(GFn t b x * deriv (DFn a) x) / φd1 a L s x| ≤ g2 x := by
     rw [abs_div, abs_mul, abs_of_nonneg hG.1]
     dsimp [g2]
     calc
       GFn t b x * |deriv (DFn a) x| / |φd1 a L s x|
           ≤ 1 * (1 / K) / m := div_le_div₀ (by positivity)
               (mul_le_mul hG.2 hD'_abs (abs_nonneg _) (by positivity)) hm_pos hφ
       _ = (1 / K) / m := by ring
   have ht3 : |(GFn t b x * DFn a x * φd2 a x) / (φd1 a L s x) ^ 2| ≤ g3 x := by
     rw [abs_div, abs_of_nonneg (mul_nonneg (mul_nonneg hG.1 hD_nn) hφ2_pos), abs_of_nonneg (sq_nonneg _)]
     dsimp [g3]
     calc
       GFn t b x * DFn a x * φd2 a x / (φd1 a L s x) ^ 2
           ≤ 1 * (Real.log K + 2) * φd2 a x / (φd1 a L s x) ^ 2 := by
             gcongr
             exact hG.2
             exact hD.2.1
       _ = (Real.log K + 2) * (φd2 a x / (φd1 a L s x) ^ 2) := by ring
   have htri1 := abs_sub ((deriv (GFn t b) x * DFn a x) / φd1 a L s x + (GFn t b x * deriv (DFn a) x) / φd1 a L s x)
     ((GFn t b x * DFn a x * φd2 a x) / (φd1 a L s x) ^ 2)
   have htri2 := abs_add_le ((deriv (GFn t b) x * DFn a x) / φd1 a L s x)
     ((GFn t b x * deriv (DFn a) x) / φd1 a L s x)
   linarith
 have hc_g1 : ContinuousOn g1 (uIcc p q) := by
   intro x hx
   exact (continuousAt_const.mul ((GFn_deriv_continuous t b).abs.continuousAt.div
     (φd1_continuous a L s).abs.continuousAt (abs_ne_zero.mpr (hφ1_ne x hx)))).continuousWithinAt
 have hc_g2 : ContinuousOn g2 (uIcc p q) := continuousOn_const
 have hc_g3 : ContinuousOn g3 (uIcc p q) := by
   intro x hx
   exact (continuousAt_const.mul ((φd2_continuous a).continuousAt.div
     ((φd1_continuous a L s).continuousAt.pow 2)
     (pow_ne_zero 2 (hφ1_ne x hx)))).continuousWithinAt
 have hc_uv : ContinuousOn (fun x => u' x * v x) (uIcc p q) := hcu'.mul ((eFn_continuous.comp (φFn_continuous a L s)).continuousOn)
 have hint_mono : ∫ x in p..q, ‖u' x * v x‖ ≤ ∫ x in p..q, (g1 x + g2 x + g3 x) := by
   refine integral_mono_on hpq hc_uv.norm.intervalIntegrable
     ((hc_g1.add hc_g2).add hc_g3).intervalIntegrable fun x hx => hu'_pt x hx
 have hint_split : ∫ x in p..q, (g1 x + g2 x + g3 x) = (∫ x in p..q, g1 x) + (∫ x in p..q, g2 x) + ∫ x in p..q, g3 x := by
   have hadd1 := integral_add (μ := volume)
     ((hc_g1.add hc_g2).intervalIntegrable)
     (hc_g3.intervalIntegrable)
   have hadd2 := integral_add (μ := volume)
     (hc_g1.intervalIntegrable)
     (hc_g2.intervalIntegrable)
   exact hadd1.trans (congrArg (· + ∫ x in p..q, g3 x) hadd2)
 have hg1_bd : ∫ x in p..q, g1 x ≤ (Real.log K + 2) * (14 * Cw) := by
   have heq : ∫ x in p..q, g1 x = (Real.log K + 2) * ∫ x in p..q, |deriv (GFn t b) x| / |φd1 a L s x| := integral_const_mul (Real.log K + 2) _
   rw [heq]
   exact mul_le_mul_of_nonneg_left hG_int (by linarith)
 have hg2_bd : ∫ x in p..q, g2 x ≤ 5.1 / m := by
   rw [intervalIntegral.integral_const, smul_eq_mul]
   have hlen : q - p ≤ 5.1 * K := by linarith
   have hmul : (q - p) * ((1 / K) / m) ≤ (5.1 * K) * ((1 / K) / m) := mul_le_mul_of_nonneg_right hlen (by positivity)
   have heq : (5.1 * K) * ((1 / K) / m) = 5.1 / m := by field_simp [hKpos.ne']
   linarith
 have hg3_bd : ∫ x in p..q, g3 x ≤ (Real.log K + 2) * (2 / m) := by
   have heq : ∫ x in p..q, g3 x = (Real.log K + 2) * ∫ x in p..q, φd2 a x / (φd1 a L s x) ^ 2 := integral_const_mul (Real.log K + 2) _
   have hftc : ∫ x in p..q, φd2 a x / (φd1 a L s x) ^ 2 = (φd1 a L s p)⁻¹ - (φd1 a L s q)⁻¹ := by
     have hd : ∀ x ∈ uIcc p q, HasDerivAt (fun y => -(φd1 a L s y)⁻¹) (φd2 a x / (φd1 a L s x) ^ 2) x := by
       intro x hx
       have hne := hφ1_ne x hx
       have hinv := (φd1_hasDerivAt a L s x).inv hne
       refine hinv.neg.congr_deriv ?_
       ring
     have hcon : ContinuousOn (fun y => φd2 a y / (φd1 a L s y) ^ 2) (uIcc p q) := by
       intro x hx
       exact ((φd2_continuous a).continuousAt.div
         ((φd1_continuous a L s).continuousAt.pow 2)
         (pow_ne_zero 2 (hφ1_ne x hx))).continuousWithinAt
     rw [integral_eq_sub_of_hasDerivAt hd hcon.intervalIntegrable]
     ring
   have hinv_bd : ∫ x in p..q, φd2 a x / (φd1 a L s x) ^ 2 ≤ 2 / m := by
     rw [hftc]
     have hp_inv : |(φd1 a L s p)⁻¹| ≤ 1 / m := by
       rw [abs_inv, inv_eq_one_div]
       exact one_div_le_one_div_of_le hm_pos (hφ1_lb p ⟨le_rfl, hpq⟩)
     have hq_inv : |(φd1 a L s q)⁻¹| ≤ 1 / m := by
       rw [abs_inv, inv_eq_one_div]
       exact one_div_le_one_div_of_le hm_pos (hφ1_lb q ⟨hpq, le_rfl⟩)
     have hsum : 1 / m + 1 / m = 2 / m := by ring
     linarith [(abs_le.mp hp_inv).2, (abs_le.mp hq_inv).1]
   rw [heq]
   exact mul_le_mul_of_nonneg_left hinv_bd (by linarith)
 have hint_norm : ‖∫ x in p..q, u' x * v x‖ ≤ (Real.log K + 2) * (14 * Cw + 2 / m) + 5.1 / m := by
   have h1 := norm_integral_le_integral_norm (μ := volume)
     hpq (f := fun x => u' x * v x)
   linarith
 have htot_bd : (Real.log K + 2) * (14 * Cw + 3 / m) + 5.1 / m ≤ 0.007 * √ K * Real.log K := by
   have hlog2 : Real.log K + 2 ≤ 72 / 70 * Real.log K := by linarith
   have hCw_bd : 14 * Cw ≤ 14 / 30000 * √ K := by linarith
   have hm3 : 3 / m ≤ 21 / 4000 * √ K := by
     have : 3 * (1 / m) ≤ 3 * (7 / 4000 * √ K) := by linarith
     linarith [show (3 : ℝ) / m = 3 * (1 / m) by ring]
   have hm51 : 5.1 / m ≤ (5.1 * 7 / 4000) * √ K := by
     have : 5.1 * (1 / m) ≤ 5.1 * (7 / 4000 * √ K) := by linarith
     linarith [show (5.1 : ℝ) / m = 5.1 * (1 / m) by ring]
   have hcomb1 : 14 * Cw + 3 / m ≤ (14 / 30000 + 21 / 4000) * √ K := by linarith
   have hprod1 : (Real.log K + 2) * (14 * Cw + 3 / m) ≤ ((72 / 70 : ℝ) * (14 / 30000 + 21 / 4000)) * (√ K * Real.log K) := by
     have h1 := mul_le_mul hlog2 hcomb1 (by positivity) (by positivity)
     refine h1.trans_eq ?_
     ring
   have hm51_log : 5.1 / m ≤ ((5.1 * 7 / 4000) / 70) * (√ K * Real.log K) := by
     have hsqrt_nn : 0 ≤ √ K := Real.sqrt_nonneg K
     have h70 : 70 * √ K ≤ √ K * Real.log K := by
       calc
         70 * √ K = √ K * 70 := by ring
         _ ≤ √ K * Real.log K := mul_le_mul_of_nonneg_left hlogK hsqrt_nn
     have h1 : (5.1 * 7 / 4000) * √ K = ((5.1 * 7 / 4000) / 70) * (70 * √ K) := by ring
     have h2 := mul_le_mul_of_nonneg_left h70 (by norm_num : (0 : ℝ) ≤ (5.1 * 7 / 4000) / 70)
     linarith
   have hcoef : (72 / 70 : ℝ) * (14 / 30000 + 21 / 4000) + (5.1 * 7 / 4000) / 70 ≤ 0.007 := by norm_num
   have hrl_nn : 0 ≤ √ K * Real.log K := by positivity
   have hfin := mul_le_mul_of_nonneg_right hcoef hrl_nn
   linarith
 have hnorm_sub := norm_sub_le (u q * v q - u p * v p) (∫ x in p..q, u' x * v x)
 linarith [show (Real.log K + 2) / m + ((Real.log K + 2) * (14 * Cw + 2 / m) + 5.1 / m) = (Real.log K + 2) * (14 * Cw + 3 / m) + 5.1 / m by ring]
lemma Gderiv_integral_left_tail {a L s t b K Cw xs δ : ℝ}
   (hK : 1000 ≤ K) (hCw : 1 ≤ Cw) (hCw_bd : ∀ y : ℝ, |deriv smoothTransition y| ≤ Cw)
   (htb : 5 * K ≤ b - t) (hxs_win : a + 2 * K ≤ xs ∧ xs ≤ a + 9 * K / 2)
   (ha_def : a = t - K / 2) (hδ_pos : 0 < δ) (hδ_le : δ ≤ K / 2)
   (hφ1_lb : ∀ x ∈ Icc t b, 2 / (7 * K) * |x - xs| ≤ |φd1 a L s x|) :
   ∫ x in t..(xs - δ), |deriv (GFn t b) x| / |φd1 a L s x| ≤ 14 * Cw := by
 have hKpos : 0 < K := by linarith
 have ht1_le : t + 1 ≤ xs - δ := by linarith [hxs_win.1]
 have hxs_sub_b1 : xs - δ ≤ b - 1 := by linarith [hxs_win.2]
 have htb1 : t + 1 < b - 1 := by linarith
 have hφ_ne : ∀ x ∈ Icc t (xs - δ), φd1 a L s x ≠ 0 := fun x hx => by
   have h1 := hφ1_lb x ⟨hx.1, by linarith [hx.2, hxs_win.2]⟩
   have hdist : δ ≤ |x - xs| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
   have hpos : 0 < 2 / (7 * K) * δ := by positivity
   have : 2 / (7 * K) * δ ≤ 2 / (7 * K) * |x - xs| := mul_le_mul_of_nonneg_left hdist (by positivity)
   exact abs_pos.mp (lt_of_lt_of_le hpos (this.trans h1))
 have hc1 : ContinuousOn (fun x => |deriv (GFn t b) x| / |φd1 a L s x|) (uIcc t (t + 1)) := by
   intro x hx
   rw [uIcc_of_le (by linarith)] at hx
   have hne : |φd1 a L s x| ≠ 0 := abs_ne_zero.mpr (hφ_ne x ⟨hx.1, le_trans hx.2 ht1_le⟩)
   exact ((GFn_deriv_continuous t b).abs.continuousAt.div
     (φd1_continuous a L s).abs.continuousAt hne).continuousWithinAt
 have hc2 : ContinuousOn (fun x => |deriv (GFn t b) x| / |φd1 a L s x|) (uIcc (t + 1) (xs - δ)) := by
   intro x hx
   rw [uIcc_of_le ht1_le] at hx
   have hne : |φd1 a L s x| ≠ 0 := abs_ne_zero.mpr (hφ_ne x ⟨by linarith [hx.1], hx.2⟩)
   exact ((GFn_deriv_continuous t b).abs.continuousAt.div
     (φd1_continuous a L s).abs.continuousAt hne).continuousWithinAt
 have hadd := integral_add_adjacent_intervals (μ := volume)
   (hc1.intervalIntegrable)
   (hc2.intervalIntegrable)
 have hzero : ∫ x in (t + 1)..(xs - δ), |deriv (GFn t b) x| / |φd1 a L s x| = 0 := by
   refine (integral_congr fun x hx => ?_).trans integral_zero
   rw [uIcc_of_le ht1_le] at hx
   have hgz := GFn_deriv_eq_zero_Icc htb1 ⟨hx.1, le_trans hx.2 hxs_sub_b1⟩
   simp [hgz]
 have hbd_on : ∀ x ∈ Icc t (t + 1), |deriv (GFn t b) x| / |φd1 a L s x| ≤ 14 * Cw := by
   intro x hx
   have hx_tb : x ∈ Icc t b := ⟨hx.1, by linarith [hx.2]⟩
   have h1 := hφ1_lb x hx_tb
   have hdist : K ≤ |x - xs| := by rw [abs_of_nonpos (by linarith [hx.2, hxs_win.1])]; linarith [hx.2, hxs_win.1]
   have hlow : 1 / 7 ≤ |φd1 a L s x| := by
     have : 2 / (7 * K) * K ≤ 2 / (7 * K) * |x - xs| := mul_le_mul_of_nonneg_left hdist (by positivity)
     have heq : 2 / (7 * K) * K = 2 / 7 := by field_simp [hKpos.ne']
     linarith
   have hnum := GFn_deriv_abs_le (t := t) (b := b) hCw_bd x
   calc
     |deriv (GFn t b) x| / |φd1 a L s x| ≤ (2 * Cw) / (1 / 7) := div_le_div₀ (by positivity) hnum (by positivity) hlow
     _ = 14 * Cw := by ring
 have h_le1 : ∫ x in t..(t + 1), |deriv (GFn t b) x| / |φd1 a L s x| ≤ 14 * Cw := by
   have hmono := integral_mono_on (by linarith : t ≤ t + 1)
     (hc1.intervalIntegrable (μ := volume))
     (continuousOn_const.intervalIntegrable (μ := volume)) hbd_on
   rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
   linarith
 linarith
lemma Gderiv_integral_right_tail {a L s t b K Cw xs δ : ℝ}
   (hK : 1000 ≤ K) (hCw : 1 ≤ Cw) (hCw_bd : ∀ y : ℝ, |deriv smoothTransition y| ≤ Cw)
   (htb : 5 * K ≤ b - t) (hxs_win : a + 2 * K ≤ xs ∧ xs ≤ a + 9 * K / 2)
   (ha_def : a = t - K / 2) (hδ_pos : 0 < δ) (hδ_le : δ ≤ K / 2)
   (hφ1_lb : ∀ x ∈ Icc t b, 2 / (7 * K) * |x - xs| ≤ |φd1 a L s x|) :
   ∫ x in (xs + δ)..b, |deriv (GFn t b) x| / |φd1 a L s x| ≤ 14 * Cw := by
 have hKpos : 0 < K := by linarith
 have hb1_ge : xs + δ ≤ b - 1 := by linarith [hxs_win.2]
 have ht1_le_xs : t + 1 ≤ xs + δ := by linarith [hxs_win.1]
 have htb1 : t + 1 < b - 1 := by linarith
 have hφ_ne : ∀ x ∈ Icc (xs + δ) b, φd1 a L s x ≠ 0 := fun x hx => by
   have h1 := hφ1_lb x ⟨by linarith [hx.1, hxs_win.1], hx.2⟩
   have hdist : δ ≤ |x - xs| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
   have hpos : 0 < 2 / (7 * K) * δ := by positivity
   have : 2 / (7 * K) * δ ≤ 2 / (7 * K) * |x - xs| := mul_le_mul_of_nonneg_left hdist (by positivity)
   exact abs_pos.mp (lt_of_lt_of_le hpos (this.trans h1))
 have hc1 : ContinuousOn (fun x => |deriv (GFn t b) x| / |φd1 a L s x|) (uIcc (xs + δ) (b - 1)) := by
   intro x hx
   rw [uIcc_of_le hb1_ge] at hx
   have hne : |φd1 a L s x| ≠ 0 := abs_ne_zero.mpr (hφ_ne x ⟨hx.1, by linarith [hx.2]⟩)
   exact ((GFn_deriv_continuous t b).abs.continuousAt.div
     (φd1_continuous a L s).abs.continuousAt hne).continuousWithinAt
 have hc2 : ContinuousOn (fun x => |deriv (GFn t b) x| / |φd1 a L s x|) (uIcc (b - 1) b) := by
   intro x hx
   rw [uIcc_of_le (by linarith)] at hx
   have hne : |φd1 a L s x| ≠ 0 := abs_ne_zero.mpr (hφ_ne x ⟨le_trans hb1_ge hx.1, hx.2⟩)
   exact ((GFn_deriv_continuous t b).abs.continuousAt.div
     (φd1_continuous a L s).abs.continuousAt hne).continuousWithinAt
 have hadd := integral_add_adjacent_intervals (μ := volume)
   (hc1.intervalIntegrable)
   (hc2.intervalIntegrable)
 have hzero : ∫ x in (xs + δ)..(b - 1), |deriv (GFn t b) x| / |φd1 a L s x| = 0 := by
   refine (integral_congr fun x hx => ?_).trans integral_zero
   rw [uIcc_of_le hb1_ge] at hx
   have hgz := GFn_deriv_eq_zero_Icc htb1 ⟨le_trans ht1_le_xs hx.1, hx.2⟩
   simp [hgz]
 have hbd_on : ∀ x ∈ Icc (b - 1) b, |deriv (GFn t b) x| / |φd1 a L s x| ≤ 14 * Cw := by
   intro x hx
   have hx_tb : x ∈ Icc t b := ⟨by linarith [hx.1], hx.2⟩
   have h1 := hφ1_lb x hx_tb
   have hdist : K / 2 ≤ |x - xs| := by rw [abs_of_nonneg (by linarith [hx.1, hxs_win.2])]; linarith [hx.1, hxs_win.2]
   have hlow : 1 / 7 ≤ |φd1 a L s x| := by
     have : 2 / (7 * K) * (K / 2) ≤ 2 / (7 * K) * |x - xs| := mul_le_mul_of_nonneg_left hdist (by positivity)
     have heq : 2 / (7 * K) * (K / 2) = 1 / 7 := by field_simp [hKpos.ne']
     linarith
   have hnum := GFn_deriv_abs_le (t := t) (b := b) hCw_bd x
   calc
     |deriv (GFn t b) x| / |φd1 a L s x| ≤ (2 * Cw) / (1 / 7) := div_le_div₀ (by positivity) hnum (by positivity) hlow
     _ = 14 * Cw := by ring
 have h_le1 : ∫ x in (b - 1)..b, |deriv (GFn t b) x| / |φd1 a L s x| ≤ 14 * Cw := by
   have hmono := integral_mono_on (by linarith : b - 1 ≤ b)
     (hc2.intervalIntegrable (μ := volume))
     (continuousOn_const.intervalIntegrable (μ := volume)) hbd_on
   rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
   linarith
 linarith
end R07bV2Proof
open R07bV2Proof Real MeasureTheory Filter Set intervalIntegral in

theorem Conjectures.TriangleLogSaving.R07bV2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let z : ℝ → ℂ := fun x => 1/4+Complex.I*(x:ℂ)/2
let v : ℝ → ℝ := fun x =>
 ((deriv Complex.Gamma (z x) / Complex.Gamma (z x)).re-Real.log Real.pi)/2
let θ : ℝ → ℝ := fun x => ∫ r in (0:ℝ)..x, v r
let w := Real.smoothTransition
∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ 100 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
let b := t+2*Real.sqrt t
let K := (⌊Real.sqrt (b/(2*Real.pi))⌋₊:ℝ)
let a := t-K/2
let Θ : ℝ → ℝ := fun x => θ x-θ (x-a)
let D : ℝ → ℝ := fun x => v x-v (x-a)
let L := 4*D (a+3*K)
let G : ℝ → ℝ := fun x => w (x-t)*w (b-x)
(∀ x ∈ Set.Icc t b, HasDerivAt Θ (D x) x ∧
  Real.log K/2 ≤ D x ∧ D x ≤ Real.log K+2 ∧
  DifferentiableAt ℝ D x ∧ |deriv D x| ≤ 1/K) ∧
∀ s : ℝ, |s| ≤ 1/2 →
(∃! x : ℝ, x ∈ Set.Ioo t b ∧ 4*D x = L+s) ∧
let f : ℝ → ℂ := fun x => ((G x*D x:ℝ):ℂ)*e ((L+s)*x-4*Θ x)
let A := ‖(∫ x in t..b, f x)/(Real.pi:ℂ)‖
IntervalIntegrable f MeasureTheory.volume t b ∧
 c*Real.sqrt K*Real.log K ≤ A ∧ A ≤ C*Real.sqrt K*Real.log K) := by
 dsimp only
 obtain ⟨Cw, hCw1, hCw_bd⟩ := smoothTransition_deriv_bound
 refine ⟨1 / 100, 10, max (10 ^ 70 : ℝ) (10 ^ 20 * Cw ^ 4), by norm_num, by norm_num, le_trans (by norm_num) (le_max_left _ _), fun t ht0 => ?_⟩
 set b := t + 2 * √ t
 set K := (⌊√ (b / (2 * π))⌋₊ : ℝ)
 set a := t - K / 2
 set L := 4 * DFn a (a + 3 * K)
 obtain ⟨hK34, _, hlogK, hsqrtK17, hsqrtKCw, ht_ge, htb_le, hb_le, h2sqrt_lb, h2sqrt_ub⟩ := params_basic hCw1 ht0
 have hKpos : 0 < K := by linarith
 have hK1000 : 1000 ≤ K := le_trans (by norm_num) hK34
 have hD_all := D_bounds_on_Icc hCw1 ht0
 constructor
 · intro x hx
   obtain ⟨_, _, hD_lb, hD_ub, hD'_lb, hD'_ub, _⟩ := hD_all x hx
   have hD_diff : DifferentiableAt ℝ (DFn a) x := (DFn_hasDerivAt a x).differentiableAt
   have h14K : (0 : ℝ) < 1 / (14 * K) := by positivity
   have h1K : (0 : ℝ) < 1 / K := by positivity
   have hD'_abs : |deriv (DFn a) x| ≤ 1 / K := abs_le.mpr ⟨hD'_lb, by linarith⟩
   exact ⟨ΘFn_hasDerivAt a x, hD_lb, hD_ub, hD_diff, hD'_abs⟩
 · intro s hs
   obtain ⟨huniq, ⟨xs, hxs_win, hxs_eq, hα_lb, hα_ub⟩⟩ := exists_unique_root_xs hCw1 ht0 hs
   refine ⟨huniq, ?_⟩
   set f : ℝ → ℂ := fun x =>
     ((GFn t b x * DFn a x : ℝ) : ℂ) * eFn (φFn a L s x)
   have hf_cont : Continuous f := (continuous_ofReal.comp ((GFn_continuous t b).mul
       (DFn_continuous a))).mul
       (eFn_continuous.comp (φFn_continuous a L s))
   have hint_tb : IntervalIntegrable f volume t b := hf_cont.intervalIntegrable t b
   refine ⟨hint_tb, ?_⟩
   set α := -2 * deriv (DFn a) xs
   set δ := 2000 * √ K
   have hxs_root : φd1 a L s xs = 0 := by
     unfold φd1
     linarith
   have htb_diff : 5 * K ≤ b - t := by dsimp [b]; linarith
   have hbt_ub : b - t ≤ 51 / 10 * K := by dsimp [b]; linarith
   have hD_bounds5 : ∀ x ∈ Icc t b, Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧ -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) ∧ |vd2 x - vd2 (x - a)| ≤ 3 / K ^ 2 := fun x hx =>
     (hD_all x hx).2.2
   obtain ⟨ht_gap, hb_gap, hc_lb, hc_ub⟩ := center_integral_bounds hK34 hsqrtK17 hlogK htb_diff hxs_win rfl hxs_root rfl
       hα_lb hα_ub hD_bounds5
   have hδ_pos : 0 < δ := by positivity
   have hδ_le : δ ≤ K / 2 := by
     have hK_sq : (10 ^ 17 : ℝ) * √ K ≤ √ K * √ K := mul_le_mul_of_nonneg_right hsqrtK17 (Real.sqrt_nonneg K)
     rw [Real.mul_self_sqrt hKpos.le] at hK_sq
     dsimp [δ]
     linarith
   have hxs_Icc : xs ∈ Icc t b := ⟨by linarith [hxs_win.1], by linarith [hxs_win.2]⟩
   have hφ1_low : ∀ x ∈ Icc t b, 2 / (7 * K) * |x - xs| ≤ |φd1 a L s x| := fun x hx =>
     φd1_lower_bound hKpos hxs_Icc hx hxs_root (fun y hy => (hD_all y hy).2.2.2.2.2.1)
   set m := 2 / (7 * K) * δ
   have hm_pos : 0 < m := by positivity
   have hm_inv : 1 / m ≤ 7 / 4000 * √ K := by
     have heq : 1 / m = 7 / 4000 * √ K := by
       dsimp [m, δ]
       field_simp [hKpos.ne', (Real.sqrt_pos.mpr hKpos).ne']
       rw [Real.sq_sqrt hKpos.le]
       ring
     exact heq.le
   have hG_t : GFn t b t = 0 := by
     unfold GFn
     rw [sub_self, smoothTransition.zero, zero_mul]
   have hG_b : GFn t b b = 0 := by
     unfold GFn
     rw [sub_self, smoothTransition.zero, mul_zero]
   have hD_bounds4 : ∀ x ∈ Icc t b, Real.log K / 2 ≤ DFn a x ∧ DFn a x ≤ Real.log K + 2 ∧ -(1 / K) ≤ deriv (DFn a) x ∧ deriv (DFn a) x ≤ -(1 / (14 * K)) :=
     fun x hx => ⟨(hD_all x hx).2.2.1, (hD_all x hx).2.2.2.1, (hD_all x hx).2.2.2.2.1, (hD_all x hx).2.2.2.2.2.1⟩
   have hL_tail : ‖∫ x in t..(xs - δ), f x‖ ≤ 0.007 * √ K * Real.log K := by
     have hGint := Gderiv_integral_left_tail hK1000 hCw1 hCw_bd htb_diff hxs_win
       rfl hδ_pos hδ_le hφ1_low
     exact tail_ibp_bound hK34 hlogK hCw1 hsqrtKCw (by linarith : t ≤ xs - δ)
       ⟨le_rfl, htb_le⟩ ⟨by linarith, by linarith⟩ (by linarith) hm_pos hm_inv
       (fun x hx => by
         have h1 := hφ1_low x ⟨hx.1, by linarith [hx.2]⟩
         have h2 : δ ≤ |x - xs| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
         exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1)
       (Or.inl hG_t) hGint hD_bounds4
   have hR_tail : ‖∫ x in (xs + δ)..b, f x‖ ≤ 0.007 * √ K * Real.log K := by
     have hGint := Gderiv_integral_right_tail hK1000 hCw1 hCw_bd htb_diff hxs_win
       rfl hδ_pos hδ_le hφ1_low
     exact tail_ibp_bound hK34 hlogK hCw1 hsqrtKCw (by linarith : xs + δ ≤ b)
       ⟨by linarith, by linarith⟩ ⟨htb_le, le_rfl⟩ (by linarith) hm_pos hm_inv
       (fun x hx => by
         have h1 := hφ1_low x ⟨by linarith [hx.1], hx.2⟩
         have h2 : δ ≤ |x - xs| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
         exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1)
       (Or.inr hG_b) hGint hD_bounds4
   have hsplit1 := integral_add_adjacent_intervals (μ := volume)
     (hf_cont.intervalIntegrable t (xs - δ))
     (hf_cont.intervalIntegrable (xs - δ) (xs + δ))
   have hsplit2 := integral_add_adjacent_intervals (μ := volume)
     (hf_cont.intervalIntegrable t (xs + δ))
     (hf_cont.intervalIntegrable (xs + δ) b)
   have hsum_eq : ∫ x in t..b, f x = ((∫ x in t..(xs - δ), f x) + ∫ x in (xs - δ)..(xs + δ), f x) + ∫ x in (xs + δ)..b, f x := by
     rw [← hsplit1] at hsplit2
     exact hsplit2.symm
   have htot_lb : 0.045 * √ K * Real.log K ≤ ‖∫ x in t..b, f x‖ := by
     rw [hsum_eq]
     have h1 : ‖∫ x in (xs - δ)..(xs + δ), f x‖ - ‖(∫ x in t..(xs - δ), f x) + ∫ x in (xs + δ)..b, f x‖ ≤ ‖((∫ x in t..(xs - δ), f x) + ∫ x in (xs - δ)..(xs + δ), f x) + ∫ x in (xs + δ)..b, f x‖ := by
       have heq : ((∫ x in t..(xs - δ), f x) + ∫ x in (xs - δ)..(xs + δ), f x) + ∫ x in (xs + δ)..b, f x = (∫ x in (xs - δ)..(xs + δ), f x) + ((∫ x in t..(xs - δ), f x) + ∫ x in (xs + δ)..b, f x) := by ring
       rw [heq]
       have htri := norm_add_le
         ((∫ x in (xs - δ)..(xs + δ), f x) + ((∫ x in t..(xs - δ), f x) + ∫ x in (xs + δ)..b, f x))
         (-((∫ x in t..(xs - δ), f x) + ∫ x in (xs + δ)..b, f x))
       rw [add_neg_cancel_right, norm_neg] at htri
       linarith
     have h2 := norm_add_le (∫ x in t..(xs - δ), f x) (∫ x in (xs + δ)..b, f x)
     linarith
   have htot_ub : ‖∫ x in t..b, f x‖ ≤ 12.024 * √ K * Real.log K := by
     rw [hsum_eq]
     have h1 := norm_add_le ((∫ x in t..(xs - δ), f x) + ∫ x in (xs - δ)..(xs + δ), f x)
       (∫ x in (xs + δ)..b, f x)
     have h2 := norm_add_le (∫ x in t..(xs - δ), f x) (∫ x in (xs - δ)..(xs + δ), f x)
     linarith
   have hA_eq : ‖(∫ x in t..b, f x) / (π : ℂ)‖ = ‖∫ x in t..b, f x‖ / π := by rw [norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
   have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
   have hpi_lt : π < (3.15 : ℝ) := Real.pi_lt_d2
   have hrl_nn : 0 ≤ √ K * Real.log K := mul_nonneg (Real.sqrt_nonneg K) (by linarith)
   change 1 / 100 * √ K * Real.log K ≤ ‖(∫ x in t..b, f x) / (π : ℂ)‖ ∧ ‖(∫ x in t..b, f x) / (π : ℂ)‖ ≤ 10 * √ K * Real.log K
   rw [hA_eq]
   constructor
   · have h1 : (0.045 * √ K * Real.log K) / 3.15 ≤ ‖∫ x in t..b, f x‖ / π := div_le_div₀ (by positivity) htot_lb Real.pi_pos hpi_lt.le
     have h2 : (1 / 100 : ℝ) * (√ K * Real.log K) ≤ (0.045 / 3.15) * (√ K * Real.log K) := mul_le_mul_of_nonneg_right (by norm_num) hrl_nn
     linarith [show (0.045 * √ K * Real.log K) / 3.15 = (0.045 / 3.15) * (√ K * Real.log K) by ring, show (1 / 100 : ℝ) * √ K * Real.log K = (1 / 100 : ℝ) * (√ K * Real.log K) by ring]
   · have h1 : ‖∫ x in t..b, f x‖ / π ≤ (12.024 * √ K * Real.log K) / 3 := div_le_div₀ (by positivity) htot_ub (by norm_num) hpi_gt.le
     have h2 : (12.024 / 3 : ℝ) * (√ K * Real.log K) ≤ 10 * (√ K * Real.log K) := mul_le_mul_of_nonneg_right (by norm_num) hrl_nn
     linarith [show (12.024 * √ K * Real.log K) / 3 = (12.024 / 3 : ℝ) * (√ K * Real.log K) by ring, show (10 : ℝ) * √ K * Real.log K = 10 * (√ K * Real.log K) by ring]
