import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part006
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part004
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part002

section
namespace DiAdditiveResearch.Arithmetic
open Set Complex Filter HeathBrown1979
open scoped ContDiff Topology
noncomputable section

def longitudinal (W : ℝ → ℂ) (h g a : ℕ) (x : ℝ) : ℂ :=
  W x * (w0 (Real.log (((g:ℝ)*a)^2/(x+h))):ℝ)

theorem longitudinal_derivative (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W)
    (h g a r : ℕ) (hg : 0 < g) (ha : 0 < a) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    deriv (weilAPKernel W 0 h g a r) x =
    deriv (longitudinal W h g a) x * (w0 (Real.log (((g:ℝ)*r)^2/x)):ℝ) -
    longitudinal W h g a x/(x:ℂ) * (deriv w0 (Real.log (((g:ℝ)*r)^2/x)):ℝ) := by
  have hg' : (0:ℝ)<g := by exact_mod_cast hg
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  let A : ℝ := ((g:ℝ)*r)^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hlog : HasDerivAt (fun t : ℝ => Real.log (A/t)) (-(1/x)) x := by
    have hd := (((hasDerivAt_const x A).div (hasDerivAt_id x) hx.ne').log (div_pos hA hx).ne')
    convert hd using 1 <;> simp [id_eq] <;> field_simp [hA.ne',hx.ne'] <;> ring
  have hw := (w0_contDiff.differentiable (by simp) (Real.log (A/x))).hasDerivAt.comp x hlog
  have hreg : DifferentiableAt ℝ (longitudinal W h g a) x := by
    have ht : DifferentiableAt ℝ (fun t : ℝ => ((g:ℝ)*a)^2/(t+h)) x := by fun_prop (disch := positivity)
    have hl := ht.log (show ((g:ℝ)*a)^2/(x+h) ≠ 0 by positivity)
    exact (hW.differentiable (by norm_num) x).mul
      (Complex.ofRealCLM.differentiableAt.comp x ((w0_contDiff.differentiable (by simp) _).comp x hl))
  have he : weilAPKernel W 0 h g a r = fun t => longitudinal W h g a t*(w0 (Real.log (A/t)):ℝ) := by
    funext t
    simp [weilAPKernel,longitudinal,weilDivisorWeight,A] <;> ring
  rw [he]
  have hd := (hreg.hasDerivAt.mul hw.ofReal_comp).deriv
  change deriv (fun t => longitudinal W h g a t*(w0 (Real.log (A/t)):ℝ)) x = _ at hd
  rw [hd]
  simp only [Function.comp_apply,A,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one]
  ring

/-- The transverse dyadic interval appears only in an additive translation of
the cutoff in log coordinates. All longitudinal dependence is in two scalars. -/
theorem dyadic_log_argument {g R t x : ℝ} (hg : 0 < g) (hR : 0 < R) (ht : 0 < t) (hx : 0 < x) :
    Real.log ((g*(R*t))^2/x) = Real.log ((g*R)^2/x)+2*Real.log t := by
  rw [show (g*(R*t))^2/x = ((g*R)^2/x)*t^2 by ring,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Stationary
open Set HeathBrown1979 Complex Filter
open scoped ContDiff Topology
noncomputable section

def logWindow (χ : ℝ → ℂ) (f : ℝ → ℝ) (L t : ℝ) : ℂ := χ t*(f (L+2*Real.log t):ℝ)
def clipShift (L : ℝ) : ℝ := max (-8) (min 8 L)

theorem logWindow_joint {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ) (hs : ∀ t ∉ Ioo (1/2:ℝ) 4, χ t = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Function.uncurry (logWindow χ f)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases h : p.2 = 0
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    have H : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < 1/2 := continuousAt_snd.eventually_lt continuousAt_const (by rw [h]; norm_num)
    filter_upwards [H] with q hq
    simp [Function.uncurry,logWindow,hs _ (fun hh => (not_lt_of_ge hq.le) hh.1)]
  · exact (hc.comp contDiff_snd).contDiffAt.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hf.contDiffAt.comp p
        (contDiffAt_fst.add (contDiffAt_const.mul (contDiffAt_snd.log h)))))

theorem clipShift_mem (L : ℝ) : clipShift L ∈ Icc (-8:ℝ) 8 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem logWindow_clip {χ : ℝ → ℂ} (hs : ∀ t ∉ Ioo (1/2:ℝ) 4, χ t = 0)
    {f : ℝ → ℝ} {cm cp : ℝ} (hm : ∀ x ≤ -1/2, f x = cm) (hp : ∀ x ≥ 1/2, f x = cp)
    (L : ℝ) : logWindow χ f L = logWindow χ f (clipShift L) := by
  funext t
  by_cases ht : t ∈ Ioo (1/2:ℝ) 4
  · have ht0 : 0 < t := by linarith [ht.1]
    have hu := Real.log_le_sub_one_of_pos ht0
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<1/2) ht.1.le
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hl
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hupper : 2*Real.log t ≤ 6 := by linarith [ht.2]
    have hlower : -2 ≤ 2*Real.log t := by linarith
    rcases le_total L (-8) with h | h
    · have e : clipShift L = -8 := by simp [clipShift,min_eq_right (show L ≤ 8 by linarith),max_eq_left h]
      simp only [logWindow,e,hm _ (show L+2*Real.log t ≤ -1/2 by linarith),
        hm _ (show -8+2*Real.log t ≤ -1/2 by linarith)]
    · rcases le_total L 8 with h' | h'
      · simp [clipShift,min_eq_right h',max_eq_right h]
      · have e : clipShift L = 8 := by simp [clipShift,min_eq_left h']
        simp only [logWindow,e,hp _ (show 1/2 ≤ L+2*Real.log t by linarith),
          hp _ (show 1/2 ≤ 8+2*Real.log t by linarith)]
  · simp [logWindow,hs _ ht]

def logChart (χ : ℝ → ℂ) (f : ℝ → ℝ) (p : ℝ × ℝ) := chartWeight (logWindow χ f p.1) p.2
theorem logChart_joint {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ) (hs : ∀ t ∉ Ioo (1/2:ℝ) 4, χ t = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Function.uncurry (logChart χ f)) := by
  have hroot : ContDiff ℝ ∞ root := (contDiff_id.add rad_smooth).div_const 2
  have hR : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => radius p.1.2 p.2) :=
    (contDiff_snd.comp contDiff_fst).mul ((hroot.comp contDiff_snd).pow 2)
  exact (contDiff_const.div (rad_smooth.comp contDiff_snd) (fun p => (rad_pos p.2).ne')).smul
    ((logWindow_joint hc hs hf).comp ((contDiff_fst.comp contDiff_fst).prodMk hR))

end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch
open MeasureTheory Complex Set
noncomputable section

/-- Fourier cancellation survives a Laplace damping factor. The constant
depends on the highest derivative of the weight and not on the damping.
Applied with λ = -τ cosh u + i v inside the K-Bessel integral. -/
theorem damped_oscillation {a b W : ℝ} (hab : a ≤ b) (z : ℂ) (hne : z ≠ 0)
    (hre : z.re ≤ 0) (N : ℕ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ j < N, ∀ t ∈ Icc a b, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc a b))
    (hv : ∀ j < N, w j a = 0 ∧ w j b = 0)
    (hb : ∀ t ∈ Icc a b, ‖w N t‖ ≤ W) :
    ‖∫ t in a..b, w 0 t * Complex.exp (z*(t:ℂ))‖ ≤
      (b-a)*W*Real.exp (z.re*a)/‖z‖^N := by
  let E (t : ℝ) := Complex.exp (z*(t:ℂ))
  let J (j : ℕ) := ∫ t in a..b, w j t * E t
  have he (t : ℝ) : HasDerivAt E (z*E t) t := by
    have hd : HasDerivAt (fun u : ℝ => z*(u:ℂ)) z t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul z)
    convert hd.cexp using 1 <;> dsimp [E] <;> ring
  have hcE : Continuous E := continuous_iff_continuousAt.mpr (fun t => (he t).continuousAt)
  have step (j : ℕ) (hj : j < N) : z*J j = -J (j+1) := by
    have hc1 : ContinuousOn (w (j+1)) (uIcc a b) := by rw [uIcc_of_le hab]; exact hc _ hj
    have hc2 : ContinuousOn (fun t => z*E t) (uIcc a b) := (continuous_const.mul hcE).continuousOn
    have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun t (ht : t ∈ uIcc a b) => (hw j hj t (by rwa [uIcc_of_le hab] at ht)).hasDerivWithinAt)
      (fun t (_ : t ∈ uIcc a b) => (he t).hasDerivWithinAt) hc1.intervalIntegrable hc2.intervalIntegrable
    calc _ = ∫ t in a..b, w j t * (z*E t) := by
              unfold J
              rw [← intervalIntegral.integral_const_mul]
              apply intervalIntegral.integral_congr
              intro t _
              change z*(w j t*E t) = w j t*(z*E t)
              ring
         _ = _ := by simpa only [(hv j hj).1,(hv j hj).2,zero_mul,sub_zero,zero_sub,J] using hi
  have hn (j : ℕ) (hj : j ≤ N) : ‖z‖^j * ‖J 0‖ = ‖J j‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := congrArg norm (step j (by omega))
      rw [norm_mul,norm_neg] at hstep
      calc _ = ‖z‖*(‖z‖^j*‖J 0‖) := by rw [pow_succ]; ring
           _ = _ := by rw [ih (by omega),hstep]
  have hW : 0 ≤ W := (norm_nonneg _).trans (hb a (left_mem_Icc.mpr hab))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (C:=W*Real.exp (z.re*a)) (f:=fun t => w N t*E t) (fun t ht => by
      rw [uIoc_of_le hab] at ht
      have heB : ‖E t‖ ≤ Real.exp (z.re*a) := by
        rw [show ‖E t‖ = Real.exp (z.re*t) by simp [E,Complex.norm_exp,Complex.mul_re]]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1.le hre)
      rw [norm_mul]
      exact mul_le_mul (hb t ⟨ht.1.le,ht.2⟩) heB (norm_nonneg _) hW)
  change ‖J 0‖ ≤ _
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hne) N)).2
  rw [mul_comm,hn N le_rfl]
  simpa only [J,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm,mul_assoc,mul_left_comm] using hi

end
end DiAdditiveResearch
end
