import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Contractible

/-
A finite Perron argument conditional only on the given Riemann hypothesis.

Write L for the branch of log zeta in the upper half-plane to the right
of the critical line, normalized by the absolutely convergent Dirichlet
series on the vertical line of real part 2. To bound that branch, first
compare x^(-s) on each unit interval with its value at the left endpoint.
After division by s the resulting series converges uniformly by the
p-series of exponent 3/2. This supplies polynomial growth for zeta itself.
Borel-Caratheodory on disks of radius 3/2 now bounds L on a slightly
smaller strip. We only use disks lying strictly above the real axis.

The smoothed Perron kernel is exp(u z)/z^2. Integrating on the vertical
segment Re z = 1, |Im z| <= T gives 2 pi times the positive part of u
with error at most 6 exp(u)/T, by closing on the appropriate side.
We prove the needed rectangle residue formula using divided differences
to remove the singularity, and logarithms to compute the simple pole.

Finally take T = K^2/2. Expand the right vertical integral for
exp(z log K) L(1 + i t + z)/z^2, then shift it left to Re z = -1/2 + delta/2.
The residue differentiates the numerator. Only the real part is needed.
-/

noncomputable section
namespace LogShift
open Complex MeasureTheory

def pt (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ)*I

@[simp] lemma pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] lemma pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]
@[simp] lemma pt_self (z : ℂ) : pt z.re z.im = z := Complex.re_add_im z

variable {a b T x y : ℝ} {H G : ℂ → ℂ}

lemma pt_x (hx : x ≠ 0) (y : ℝ) : pt x y ≠ 0 :=
  fun he => hx (by simpa using congrArg Complex.re he)
lemma pt_y (x : ℝ) (hy : y ≠ 0) : pt x y ≠ 0 :=
  fun he => hy (by simpa using congrArg Complex.im he)

lemma pt_dx (x y : ℝ) : HasDerivAt (fun u => pt u y) 1 x := by
  exact Complex.ofRealCLM.hasDerivAt.add_const _

lemma pt_dy (x y : ℝ) : HasDerivAt (pt x) I y := by
  simpa only [one_mul] using! (show HasDerivAt (fun u : ℝ => (u:ℂ)) 1 y from Complex.ofRealCLM.hasDerivAt).mul_const I |>.const_add (x:ℂ)

def rect (a b T : ℝ) := {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc (-T) T}

def hor (H : ℂ → ℂ) (a b y : ℝ) := ∫ x in a..b, H (pt x y)
def vert (H : ℂ → ℂ) (x T : ℝ) := ∫ y in -T..T, H (pt x y)
def rim (H : ℂ → ℂ) (a b T : ℝ) :=
  hor H a b (-T)-hor H a b T + I*vert H b T - I*vert H a T

lemma rim_zero (h : a ≤ b) (ht : 0 ≤ T) (hh : AnalyticOnNhd ℂ H (rect a b T)) :
    rim H a b T = 0 := by
  have hb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H (pt a (-T)) (pt b T)
  simp only [pt_re,pt_im,Set.uIcc_of_le h,Set.uIcc_of_le (neg_le_self ht),smul_eq_mul] at hb
  exact hb hh.differentiableOn

lemma rim_congr (ha : a ≠ 0) (hb : b ≠ 0) (ht : T ≠ 0)
    (he : ∀ z : ℂ, z ≠ 0 → H z = G z) : rim H a b T = rim G a b T := by
  have hx (x : ℝ) (h : x ≠ 0) : vert H x T = vert G x T :=
    intervalIntegral.integral_congr (fun y _ => he _ (pt_x h y))
  have hy (y : ℝ) (h : y ≠ 0) : hor H a b y = hor G a b y :=
    intervalIntegral.integral_congr (fun x _ => he _ (pt_y x h))
  rw [rim,rim,hx a ha,hx b hb,hy _ ht,hy _ (neg_ne_zero.mpr ht)]

lemma rim_mul (c : ℂ) (H : ℂ → ℂ) (a b T : ℝ) :
    rim (fun z => c*H z) a b T = c*rim H a b T := by
  simp only [rim,hor,vert,intervalIntegral.integral_const_mul]
  ring

def Nice (H : ℂ → ℂ) (a b T : ℝ) := ∀ z ∈ rect a b T, z ≠ 0 → ContinuousAt H z

lemma Nice.add (hf : Nice H a b T) (hg : Nice G a b T) :
    Nice (fun z => H z+G z) a b T :=
  fun z hz h0 => (hf z hz h0).add (hg z hz h0)

lemma Nice.hori (hf : Nice H a b T) (h : a ≤ b) (yh : y ∈ Set.Icc (-T) T) (hy : y ≠ 0) :
    IntervalIntegrable (fun x => H (pt x y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le h]
  intro x hx
  have hp : pt x y ∈ rect a b T := by simpa [rect] using And.intro hx yh
  exact ((hf _ hp (pt_y x hy)).comp (f:=fun u => pt u y) (pt_dx x y).continuousAt).continuousWithinAt

lemma Nice.verti (hf : Nice H a b T) (ht : 0 ≤ T) (xh : x ∈ Set.Icc a b) (hx : x ≠ 0) :
    IntervalIntegrable (fun y => H (pt x y)) volume (-T) T := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (neg_le_self ht)]
  intro y hy
  have hp : pt x y ∈ rect a b T := by simpa [rect] using And.intro xh hy
  exact ((hf _ hp (pt_x hx y)).comp (pt_dy x y).continuousAt).continuousWithinAt

lemma rim_add (ha : a < 0) (hb : 0 < b) (ht : 0 < T)
    (hf : Nice H a b T) (hg : Nice G a b T) :
    rim (fun z => H z+G z) a b T = rim H a b T + rim G a b T := by
  have h := (ha.trans hb).le
  have ht' := neg_le_self ht.le
  have hy (y : ℝ) (hy : y ∈ Set.Icc (-T) T) (hn : y ≠ 0) :
      hor (fun z => H z+G z) a b y = hor H a b y + hor G a b y :=
    intervalIntegral.integral_add (hf.hori h hy hn) (hg.hori h hy hn)
  have hx (x : ℝ) (hx : x ∈ Set.Icc a b) (hn : x ≠ 0) :
      vert (fun z => H z+G z) x T = vert H x T + vert G x T :=
    intervalIntegral.integral_add (hf.verti ht.le hx hn) (hg.verti ht.le hx hn)
  rw [rim,rim,rim,hy _ ⟨le_rfl,ht'⟩ (neg_ne_zero.mpr ht.ne'),
    hy _ ⟨ht',le_rfl⟩ ht.ne',hx _ ⟨le_rfl,h⟩ ha.ne,hx _ ⟨h,le_rfl⟩ hb.ne']
  ring

end LogShift
end

noncomputable section
namespace LogShift
open Complex MeasureTheory

variable {a b T x y : ℝ} {H : ℂ → ℂ}

lemma hor_primitive (f : ℝ → ℂ) (hd : ∀ x, HasDerivAt f (H (pt x y)) x)
    (hc : ∀ z : ℂ, z ≠ 0 → ContinuousAt H z) (hy : y ≠ 0) :
    hor H a b y = f b-f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
  apply ContinuousOn.intervalIntegrable
  exact fun x _ => ((hc _ (pt_y x hy)).comp (f:=fun u => pt u y)
    (pt_dx x y).continuousAt).continuousWithinAt

lemma vert_primitive (f : ℝ → ℂ) (hd : ∀ y, HasDerivAt f (I*H (pt x y)) y)
    (hc : ∀ z : ℂ, z ≠ 0 → ContinuousAt H z) (hx : x ≠ 0) :
    I*vert H x T = f T-f (-T) := by
  rw [vert,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
  apply ContinuousOn.intervalIntegrable
  intro y _
  exact (continuousAt_const.mul
    ((hc _ (pt_x hx y)).comp (pt_dy x y).continuousAt)).continuousWithinAt

lemma rim_inv2 (ha : a ≠ 0) (hb : b ≠ 0) (ht : T ≠ 0) :
    rim (fun z => 1/z^2) a b T = 0 := by
  have hc : ∀ z : ℂ, z ≠ 0 → ContinuousAt (fun w => 1/w^2) z :=
    fun z hz => by fun_prop (disch:=exact pow_ne_zero _ hz)
  have h1 (y : ℝ) (hy : y ≠ 0) :
      hor (fun z => 1/z^2) a b y = -(pt b y)⁻¹ - -(pt a y)⁻¹ := by
    apply hor_primitive (fun t => -(pt t y)⁻¹) _ hc hy
    intro x
    simpa only [neg_div,neg_neg,Pi.inv_apply] using!
      ((pt_dx x y).inv (pt_y x hy)).neg
  have h2 (x : ℝ) (hx : x ≠ 0) :
      I*vert (fun z => 1/z^2) x T = -(pt x T)⁻¹ - -(pt x (-T))⁻¹ := by
    apply vert_primitive (fun t => -(pt x t)⁻¹) _ hc hx
    intro y
    simpa only [neg_div,neg_neg,Pi.inv_apply,← mul_div_assoc,mul_one] using!
      ((pt_dy x y).inv (pt_x hx y)).neg
  rw [rim,h1 _ (neg_ne_zero.mpr ht),h1 _ ht,h2 _ hb,h2 _ ha]
  ring

lemma rim_inv (ha : a < 0) (hb : 0 < b) (ht : 0 < T) :
    rim (fun z => z⁻¹) a b T = 2*Real.pi*I := by
  have hc : ∀ z : ℂ, z ≠ 0 → ContinuousAt (fun w => w⁻¹) z :=
    fun z hz => continuousAt_id.inv₀ hz
  have h1 (y : ℝ) (hy : y ≠ 0) :
      hor (fun z => z⁻¹) a b y = log (pt b y)-log (pt a y) := by
    apply hor_primitive (fun t => log (pt t y)) _ hc hy
    intro x
    simpa only [one_div] using! (pt_dx x y).clog_real
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hy)))
  have h2 : I*vert (fun z => z⁻¹) b T = log (pt b T)-log (pt b (-T)) := by
    apply vert_primitive (fun t => log (pt b t)) _ hc hb.ne'
    intro y
    simpa only [div_eq_mul_inv] using! (pt_dy b y).clog_real
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hb)))
  have h3 : I*vert (fun z => z⁻¹) a T = log (-pt a T)-log (-pt a (-T)) := by
    apply vert_primitive (fun t => log (-pt a t)) _ hc ha.ne
    intro y
    simpa only [Pi.neg_apply,div_eq_mul_inv,inv_neg,neg_mul_neg] using!
      (pt_dy a y).neg.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha)))
  rw [rim,h1 _ (neg_ne_zero.mpr ht.ne'),h1 _ ht.ne',h2,h3]
  simp only [Complex.log,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos
    (show 0 < (pt a T).im by simpa using ht),
    Complex.arg_neg_eq_arg_add_pi_of_im_neg (show (pt a (-T)).im < 0 by simpa using ht),
    Complex.ofReal_add,Complex.ofReal_sub]
  ring

def kernel (H : ℂ → ℂ) (z : ℂ) := H z/z^2

lemma rim_residue (ha : a < 0) (hb : 0 < b) (ht : 0 < T)
    (hf : AnalyticOnNhd ℂ H (rect a b T)) :
    rim (kernel H) a b T = 2*Real.pi*I*deriv H 0 := by
  let J := dslope (dslope H 0) 0
  let A := fun z : ℂ => H 0*(1/z^2)
  let B := fun z : ℂ => deriv H 0*z⁻¹
  have he (z : ℂ) (hz : z ≠ 0) : kernel H z = J z+A z+B z := by
    unfold kernel J A B
    rw [dslope_of_ne _ hz,slope_def_field,dslope_same,dslope_of_ne _ hz,slope_def_field]
    field_simp
    ring
  have hj : AnalyticOnNhd ℂ J (rect a b T) := (hf.dslope 0).dslope 0
  have hj' : Nice J a b T := fun z hz _ => (hj z hz).continuousAt
  have h1 : Nice A a b T := by
    intro z _ hz
    unfold A
    fun_prop (disch:=exact pow_ne_zero _ hz)
  have h2 : Nice B a b T := by
    intro z _ hz
    unfold B
    fun_prop (disch:=exact hz)
  rw [rim_congr ha.ne hb.ne' ht.ne' he,rim_add ha hb ht (hj'.add h1) h2,
    rim_add ha hb ht hj' h1,rim_zero (ha.trans hb).le ht.le hj]
  unfold A B
  rw [rim_mul,rim_mul,rim_inv ha hb ht,rim_inv2 ha.ne hb.ne' ht.ne']
  ring

end LogShift
end

noncomputable section
namespace LogShift
open Complex MeasureTheory
variable {a b T x y M : ℝ} {H : ℂ → ℂ}

lemma norm_pt (x y : ℝ) : ‖pt x y‖^2 = x^2+y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,pt_re,pt_im]
  ring

lemma norm_ker (x y : ℝ) (H : ℂ → ℂ) :
    ‖kernel H (pt x y)‖ = ‖H (pt x y)‖/(x^2+y^2) := by
  rw [kernel,norm_div,norm_pow,norm_pt]

lemma hor_bound (hab : a ≤ b) (ht : 0 < T) (hy : |y| = T)
    (hm : ∀ u ∈ Set.Icc a b, ‖H (pt u y)‖ ≤ M) :
    ‖hor (kernel H) a b y‖ ≤ M/T^2*(b-a) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  rw [norm_ker]
  have h := hm x ⟨hx.1.le,hx.2⟩
  have hp := (norm_nonneg _).trans h
  have h2 : y^2 = T^2 := by rw [← hy,sq_abs]
  rw [h2]
  gcongr
  linarith [sq_nonneg x]

lemma vert_far (ht : 0 < T) (hx : T ≤ |x|)
    (hm : ∀ v ∈ Set.Icc (-T) T, ‖H (pt x v)‖ ≤ M) :
    ‖vert (kernel H) x T‖ ≤ 2*M/T := by
  have hb : ‖vert (kernel H) x T‖ ≤ M/T^2*|T- -T| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le (neg_le_self ht.le)] at hy
    rw [norm_ker]
    have h := hm y ⟨hy.1.le,hy.2⟩
    have hp := (norm_nonneg _).trans h
    have h2 := pow_le_pow_left₀ ht.le hx 2
    rw [sq_abs] at h2
    gcongr
    linarith [sq_nonneg y]
  rw [abs_of_pos (by linarith : 0 < T- -T)] at hb
  exact hb.trans (le_of_eq (by field_simp; ring))

lemma vert_close (ht : 0 < T) (hx : 1/4 ≤ |x|) (hp : 0 ≤ M)
    (hm : ∀ v ∈ Set.Icc (-T) T, ‖H (pt x v)‖ ≤ M) :
    ‖vert (kernel H) x T‖ ≤ 16*M*Real.pi := by
  have hc : Continuous (fun v : ℝ => 16*M*(1/(1+v^2))) := by
    fun_prop (disch:=intro v; positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le (neg_le_self ht.le) ?_
    (hc.intervalIntegrable _ _)).trans ?_
  · apply Filter.Eventually.of_forall
    intro y hy
    have h := hm y ⟨hy.1.le,hy.2⟩
    have h2 := pow_le_pow_left₀ (by norm_num) hx 2
    rw [sq_abs] at h2
    rw [norm_ker,← mul_div_assoc,mul_one,div_le_div_iff₀
      (by nlinarith [sq_nonneg y]) (by positivity)]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (by
      rw [mul_comm 16,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg y]) hp)
  · rw [intervalIntegral.integral_const_mul,integral_one_div_one_add_sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.arctan_lt_pi_div_two T,Real.neg_pi_div_two_lt_arctan (-T)]

lemma side_bound (h : a ≤ b) (ht : 0 < T)
    (hm : ∀ z ∈ rect a b T, ‖H z‖ ≤ M) :
    ‖hor (kernel H) a b (-T)-hor (kernel H) a b T‖ ≤ 2*(M/T^2*(b-a)) := by
  rw [two_mul]
  apply (norm_sub_le _ _).trans
  have hd (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc (-T) T) :
      ‖H (pt x y)‖ ≤ M := hm _ (by simpa [rect] using And.intro hx hy)
  exact add_le_add (hor_bound h ht (by rw [abs_neg,abs_of_pos ht])
    (fun x hx => hd x _ hx ⟨le_rfl,neg_le_self ht.le⟩))
    (hor_bound h ht (abs_of_pos ht) (fun x hx => hd x _ hx ⟨neg_le_self ht.le,le_rfl⟩))

lemma shift_left (ha : a < 0) (hb : 0 < b) (ht : 0 < T)
    (hf : AnalyticOnNhd ℂ H (rect a b T)) (hm : ∀ z ∈ rect a b T, ‖H z‖ ≤ M) :
    ‖vert (kernel H) b T-2*Real.pi*deriv H 0‖ ≤
      ‖vert (kernel H) a T‖+2*(M/T^2*(b-a)) := by
  have hh := rim_residue ha hb ht hf
  unfold rim at hh
  have he : I*(vert (kernel H) b T-2*Real.pi*deriv H 0) =
      I*vert (kernel H) a T-(hor (kernel H) a b (-T)-hor (kernel H) a b T) := by
    linear_combination hh
  rw [← one_mul ‖_ - _‖,← Complex.norm_I,← norm_mul,he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add le_rfl (side_bound (ha.trans hb).le ht hm)

lemma shift_right (ha : 0 < a) (h : a ≤ b) (ht : 0 < T)
    (hf : AnalyticOnNhd ℂ H (rect a b T)) (hm : ∀ z ∈ rect a b T, ‖H z‖ ≤ M) :
    ‖vert (kernel H) a T‖ ≤ ‖vert (kernel H) b T‖ + 2*(M/T^2*(b-a)) := by
  have hc : AnalyticOnNhd ℂ (kernel H) (rect a b T) := by
    apply hf.div (fun _ _ => analyticAt_id.pow 2)
    intro z hz
    have h0 : z ≠ 0 := fun he => (ha.trans_le hz.1.1).ne' (by rw [he,Complex.zero_re])
    exact pow_ne_zero _ h0
  have hh := rim_zero h ht.le hc
  unfold rim at hh
  have he : I*vert (kernel H) a T =
      I*vert (kernel H) b T + (hor (kernel H) a b (-T)-hor (kernel H) a b T) := by
    linear_combination -hh
  rw [← one_mul ‖vert (kernel H) a T‖,← Complex.norm_I,← norm_mul,he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add le_rfl (side_bound h ht hm)

end LogShift
end

noncomputable section
namespace LogShift
open Complex

def ex (u : ℝ) (z : ℂ) := exp ((u:ℂ)*z)

lemma norm_ex (u : ℝ) (z : ℂ) : ‖ex u z‖ = Real.exp (u*z.re) := by
  simp [ex,Complex.norm_exp]

lemma ex_an (u : ℝ) (s : Set ℂ) : AnalyticOnNhd ℂ (ex u) s :=
  fun _ _ => (analyticAt_const.mul analyticAt_id).cexp

lemma ex_deriv (u : ℝ) : HasDerivAt (ex u) (u:ℂ) 0 := by
  simpa [ex] using! ((hasDerivAt_id' (0:ℂ)).const_mul (u:ℂ)).cexp

lemma trunc (u T : ℝ) (ht : 2 ≤ T) :
    ‖vert (kernel (ex u)) 1 T-2*Real.pi*(↑(max 0 u):ℂ)‖ ≤ 6*Real.exp u/T := by
  have hp : 0 < T := by linarith
  have he := Real.exp_pos u
  rcases le_total 0 u with hu|hu
  · have hm : ∀ z ∈ rect (-T) 1 T, ‖ex u z‖ ≤ Real.exp u := by
      intro z hz
      rw [norm_ex,Real.exp_le_exp]
      exact mul_le_of_le_one_right hu hz.1.2
    have hv : ‖vert (kernel (ex u)) (-T) T‖ ≤ 2*Real.exp u/T := by
      apply vert_far hp (by rw [abs_neg,abs_of_pos hp])
      intro v _
      rw [norm_ex,pt_re,Real.exp_le_exp]
      exact mul_le_of_le_one_right hu (by linarith)
    rw [max_eq_right hu,← (ex_deriv u).deriv]
    apply (shift_left (neg_lt_zero.mpr hp) zero_lt_one hp (ex_an u _) hm).trans
    apply (add_le_add hv le_rfl).trans
    field_simp
    nlinarith
  · have hm : ∀ z ∈ rect 1 (1+T) T, ‖ex u z‖ ≤ Real.exp u := by
      intro z hz
      rw [norm_ex,Real.exp_le_exp]
      nlinarith [hz.1.1]
    have hv : ‖vert (kernel (ex u)) (1+T) T‖ ≤ 2*Real.exp u/T := by
      apply vert_far hp (by rw [abs_of_pos (by positivity)]; linarith)
      intro v _
      rw [norm_ex,pt_re,Real.exp_le_exp]
      nlinarith
    rw [max_eq_left hu,Complex.ofReal_zero,mul_zero,sub_zero]
    apply (shift_right zero_lt_one (by linarith) hp (ex_an u _) hm).trans
    apply (add_le_add hv le_rfl).trans
    field_simp
    nlinarith

end LogShift
end

noncomputable section
namespace LogShift
open Complex MeasureTheory Set Filter
open scoped Topology

def half (r : ℝ) := {z : ℂ | r < z.re ∧ 0 < z.im}
def U := half (1/2)

lemma half_open (r : ℝ) : IsOpen (half r) :=
  (Complex.isOpen_re_gt r).inter (isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_im)

lemma half_conv (r : ℝ) : Convex ℝ (half r) :=
  (convex_halfSpace_gt Complex.reCLM.isLinear r).inter
    (convex_halfSpace_gt Complex.imCLM.isLinear 0)

lemma half_nonempty (r : ℝ) : pt (r+1) 1 ∈ half r := by
  simp [half]

lemma U_open : IsOpen U := half_open _

lemma U_conn : IsPreconnected U := (half_conv _).isPreconnected

lemma U_sc : IsSimplyConnected U := by
  have : ContractibleSpace U := (half_conv _).contractibleSpace ⟨_,half_nonempty _⟩
  exact inferInstanceAs (SimplyConnectedSpace U)

variable {z : ℂ}

lemma U_ne_zero (hz : z ∈ U) : z ≠ 0 := by
  rintro rfl
  simp [U,half] at hz

lemma U_ne_one (hz : z ∈ U) : z ≠ 1 := by
  rintro rfl
  simp [U,half] at hz

lemma zeta_an : AnalyticOnNhd ℂ riemannZeta U := by
  apply DifferentiableOn.analyticOnNhd _ U_open
  exact fun _ hz => (differentiableAt_riemannZeta (U_ne_one hz)).differentiableWithinAt

lemma zeta_nz (h : RiemannHypothesis) (hz : z ∈ U) : riemannZeta z ≠ 0 := by
  intro h0
  apply hz.1.ne'
  apply h z h0 _ (U_ne_one hz)
  rintro ⟨n,rfl⟩
  have hi : 0 < (-2*((n:ℂ)+1)).im := hz.2
  simp at hi

def bnd (n : ℕ) := ((n:ℝ)+1)^(-(3/2):ℝ)
def Z := ∑' n : ℕ, bnd n

lemma bnd_pos (n : ℕ) : 0 < bnd n := by unfold bnd; positivity
lemma bnd_sum : Summable bnd := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1))
  simpa [bnd] using! h

lemma Z_nn : 0 ≤ Z := tsum_nonneg (fun n => (bnd_pos n).le)

def pwr (s : ℂ) (x : ℝ) := (x:ℂ) ^ (-s)
def ant (s : ℂ) (x : ℝ) := (x:ℂ)^(-s+1) / (-s+1)

def step (n : ℕ) (s : ℂ) :=
  (pwr s (n+1) - (ant s (n+1+1)-ant s (n+1))) / s

lemma ant_sub {x : ℝ} (hx : 0 < x) (hz : z ∈ U) :
    ant z (x+1)-ant z x = ∫ y in x..x+1, pwr z y := by
  have h1 : -z ≠ -1 := fun h => U_ne_one hz (neg_injective h)
  have h2 : (0:ℝ) ∉ Set.uIcc x (x+1) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun h => hx.not_ge h.1
  unfold pwr
  rw [ant,ant,← sub_div,integral_cpow (Or.inr ⟨h1,h2⟩)]

lemma pwr_diff {x y : ℝ} (hx : 1 ≤ x) (hy : y ∈ Set.Icc x (x+1)) (hz : z ∈ U) :
    ‖pwr z x - pwr z y‖ ≤ ‖z‖*x^(-(3/2):ℝ) := by
  have hx0 : 0 < x := by linarith
  let d := fun t : ℝ => -z*(t:ℂ)^(-z-1)
  have hd : ∀ t ∈ Set.Icc x (x+1), HasDerivWithinAt (pwr z) (d t) (Set.Icc x (x+1)) t :=
    fun t ht => (hasDerivAt_ofReal_cpow_const (hx0.trans_le ht.1).ne'
      (neg_ne_zero.mpr (U_ne_zero hz))).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Set.Icc x (x+1)) : ‖d t‖ ≤ ‖z‖*x^(-(3/2):ℝ) := by
    rw [show d t = -z*(t:ℂ)^(-z-1) from rfl,norm_mul,norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos (hx0.trans_le ht.1),sub_re,neg_re,one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    exact (Real.rpow_le_rpow_of_exponent_le (hx.trans ht.1)
      (by linarith [hz.1] : -z.re-1 ≤ -(3/2))).trans
        (Real.rpow_le_rpow_of_nonpos hx0 ht.1 (by norm_num))
  have hs := (convex_Icc x (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (Set.left_mem_Icc.mpr (lt_add_one x).le) hy
  rw [norm_sub_rev]
  apply hs.trans
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy.1)]
  exact mul_le_of_le_one_right (by positivity) (by linarith [hy.2])

lemma step_norm (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖step n z‖ ≤ bnd n := by
  let x := (n:ℝ)+1
  have hx : 1 ≤ x := by unfold x; simp
  have hx0 : 0 < x := by linarith
  have h1 : IntervalIntegrable (pwr z) volume x (x+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (lt_add_one x).le]
    exact fun t ht => (hasDerivAt_ofReal_cpow_const (hx0.trans_le ht.1).ne'
      (neg_ne_zero.mpr (U_ne_zero hz))).continuousAt.continuousWithinAt
  have he : pwr z x-(ant z (x+1)-ant z x) =
      ∫ y in x..x+1, pwr z x-pwr z y := by
    rw [ant_sub hx0 hz,intervalIntegral.integral_sub intervalIntegrable_const h1,
      intervalIntegral.integral_const,add_sub_cancel_left,one_smul]
  change ‖(pwr z x-(ant z (x+1)-ant z x))/z‖ ≤ bnd n
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (U_ne_zero hz)),he,mul_comm]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=x) (b:=x+1) (f:=fun y => pwr z x-pwr z y)
    (C:=‖z‖*x^(-(3/2):ℝ)) (by
      rw [Set.uIoc_of_le (lt_add_one x).le]
      exact fun y hy => pwr_diff hx ⟨hy.1.le,hy.2⟩ hz)
  rw [add_sub_cancel_left,abs_one,mul_one] at h
  exact h

end LogShift
end

noncomputable section
namespace LogShift
open Complex MeasureTheory Set Filter Finset
open scoped Topology

variable {z : ℂ}

lemma step_sum (hz : z ∈ U) : Summable fun n => step n z :=
  .of_norm_bounded bnd_sum (fun n => step_norm n z hz)

lemma step_diff (n : ℕ) : DifferentiableOn ℂ (step n) U := by
  intro z hz
  have h0 := U_ne_zero hz
  have h1 : -z+1 ≠ 0 := fun h => U_ne_one hz (by linear_combination -h)
  have hp (x : ℝ) (hx : 0 < x) :
      DifferentiableAt ℂ (fun s : ℂ => pwr s x) z :=
    differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  have ha (x : ℝ) (hx : 0 < x) :
      DifferentiableAt ℂ (fun s : ℂ => ant s x) z :=
    ((differentiableAt_id.neg.add_const (1:ℂ)).const_cpow (Or.inl
      (by exact_mod_cast hx.ne'))).div (differentiableAt_id.neg.add_const _) h1
  exact (((hp _ (by positivity)).sub
    ((ha _ (by positivity)).sub (ha _ (by positivity)))).div
      differentiableAt_id h0).differentiableWithinAt

def alt (z : ℂ) := z*(∑' n : ℕ, step n z) - ant z 1

lemma alt_an : AnalyticOnNhd ℂ alt U := by
  have hd : DifferentiableOn ℂ (fun z => ∑' n : ℕ, step n z) U :=
    Complex.differentiableOn_tsum_of_summable_norm bnd_sum step_diff U_open step_norm
  apply DifferentiableOn.analyticOnNhd _ U_open
  refine (differentiableOn_id.mul hd).sub ?_
  simp only [ant,Complex.ofReal_one,one_cpow]
  intro z hz
  have h1 : -z+1 ≠ 0 := fun h => U_ne_one hz (by linear_combination -h)
  exact (differentiableAt_const (1:ℂ) |>.div (differentiableAt_id.neg.add_const _) h1).differentiableWithinAt

lemma partial_step (hz : z ∈ U) (N : ℕ) :
    z*(∑ n ∈ range N, step n z) - ant z 1 =
      (∑ n ∈ range N, pwr z (n+1)) - ant z (N+1) := by
  have h (n : ℕ) : z*step n z = pwr z (n+1) -
      (ant z ((↑(n+1:ℕ):ℝ)+1)-ant z (n+1)) := by
    rw [step,mul_div_cancel₀ _ (U_ne_zero hz),Nat.cast_succ]
  rw [mul_sum]
  simp_rw [h]
  rw [sum_sub_distrib,sum_range_sub (fun n => ant z (n+1))]
  simp
  ring

lemma ant_limit (hz : 1 < z.re) :
    Tendsto (fun n : ℕ => ant z (n+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (((n:ℝ)+1:ℝ):ℂ)^(-z+1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh := (tendsto_rpow_neg_atTop (show 0 < z.re-1 by linarith)).comp
      (tendsto_atTop_add_const_right (atTop (α:=ℕ)) (1:ℝ) tendsto_natCast_atTop_atTop)
    refine Tendsto.congr ?_ hh
    intro n
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),add_re,neg_re,one_re]
    dsimp
    ring_nf
  simpa only [zero_div] using! h.div_const (-z+1)

lemma alt_eq (hz : z ∈ U) (h : 1 < z.re) : alt z = riemannZeta z := by
  have h1 : HasSum (fun n : ℕ => pwr z (n+1)) (riemannZeta z) := by
    have hu := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr h)
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h]
    simpa only [pwr,Complex.cpow_neg,one_div,Nat.cast_add,Nat.cast_one,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] using! hu.hasSum
  have h2 := ((step_sum hz).hasSum.tendsto_sum_nat.const_mul z).sub
    (tendsto_const_nhds (x:=ant z 1))
  have h3 := h1.tendsto_sum_nat.sub (ant_limit h)
  rw [sub_zero] at h3
  exact tendsto_nhds_unique (Tendsto.congr (partial_step hz) h2) h3

lemma zeta_eq_alt (hz : z ∈ U) : riemannZeta z = alt z := by
  have hb : pt 2 1 ∈ U := by norm_num [U,half]
  apply zeta_an.eqOn_of_preconnected_of_eventuallyEq alt_an U_conn hb _ hz
  filter_upwards [U_open.mem_nhds hb,(Complex.isOpen_re_gt 1).mem_nhds
    (show pt 2 1 ∈ {w : ℂ | 1 < w.re} by norm_num)] with w hw hw'
  exact (alt_eq hw hw').symm

lemma zeta_bound (hz : z ∈ U) (hi : 1/2 ≤ z.im) : ‖riemannZeta z‖ ≤ ‖z‖*Z+2 := by
  have hs : ‖∑' n : ℕ, step n z‖ ≤ Z :=
    (step_sum hz).hasSum.norm_le_of_bounded bnd_sum.hasSum (fun n => step_norm n z hz)
  have hv : ‖ant z 1‖ ≤ 2 := by
    have h0 : 1/2 ≤ ‖-z+1‖ := by
      apply le_trans _ (Complex.abs_im_le_norm _)
      simpa only [add_im,neg_im,one_im,add_zero,abs_neg] using hi.trans (le_abs_self _)
    rw [ant,Complex.ofReal_one,one_cpow,norm_div,norm_one,div_le_iff₀ (by linarith)]
    linarith
  rw [zeta_eq_alt hz,alt]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) hv

end LogShift
end

noncomputable section
namespace LogShift
open Complex MeasureTheory Filter
open scoped Topology

def c (n : ℕ) := ArithmeticFunction.vonMangoldt n / Real.log n

def phase (t : ℝ) (n : ℕ) := exp (↑(-t*Real.log n)*I)
def coeff (t : ℝ) (n : ℕ) : ℂ := (c n:ℂ)*phase t n/n
def lineTerm (t : ℝ) (n : ℕ) : ℂ := coeff t n/n
def line (t : ℝ) := ∑' n : ℕ, lineTerm t n
def sqB (n : ℕ) := 1/(n:ℝ)^2
def Z2 := ∑' n : ℕ, sqB n

lemma c_zero : c 0 = 0 := by simp [c]
lemma c_one : c 1 = 0 := by simp [c]

lemma c_bdd (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 := by
  by_cases h : n ≤ 1
  · interval_cases n <;> simp [c_zero,c_one]
  have hn : 1 < (n:ℝ) := by exact_mod_cast lt_of_not_ge h
  have hp := Real.log_pos hn
  exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hp.le,
    (div_le_one hp).mpr ArithmeticFunction.vonMangoldt_le_log⟩

lemma phase_norm (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_real (t : ℝ) (n : ℕ) : (phase t n).re = Real.cos (t*Real.log n) := by
  rw [phase,Complex.exp_ofReal_mul_I_re,neg_mul,Real.cos_neg]

lemma coeff_norm (t : ℝ) (n : ℕ) : ‖coeff t n‖ ≤ 1/(n:ℝ) := by
  rw [coeff,norm_div,norm_mul,phase_norm,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_bdd n).1,mul_one]
  exact div_le_div_of_nonneg_right (c_bdd n).2 (by positivity)

lemma term_bound (t : ℝ) (n : ℕ) : ‖lineTerm t n‖ ≤ sqB n := by
  rw [lineTerm,norm_div,Complex.norm_natCast,sqB,sq,← div_div]
  exact div_le_div_of_nonneg_right (coeff_norm _ _) (by positivity)

lemma sqB_sum : Summable sqB := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))

lemma Z2_nn : 0 ≤ Z2 := tsum_nonneg (fun _ => by unfold sqB; positivity)

lemma line_sum (t : ℝ) : HasSum (lineTerm t) (line t) :=
  (Summable.of_norm_bounded sqB_sum (term_bound t)).hasSum

lemma line_norm (t : ℝ) : ‖line t‖ ≤ Z2 :=
  (line_sum t).norm_le_of_bounded sqB_sum.hasSum (term_bound t)

lemma line_cts : Continuous line := by
  refine continuous_tsum (f:=fun n t => lineTerm t n) ?_ sqB_sum (fun n t => term_bound t n)
  intro n
  unfold lineTerm coeff phase
  fun_prop

lemma exp_log_nat {n : ℕ} (hn : 0 < n) : exp (Real.log n) = (n:ℂ) := by
  rw [← Complex.ofReal_exp,Real.exp_log (by positivity),Complex.ofReal_natCast]

lemma line_L (y : ℝ) : exp (line y) = riemannZeta (pt 2 y) := by
  have hs := riemannZeta_eq_exp_LSeries (s:=pt 2 y) (by norm_num)
  rw [← hs,LSeries_def₀ (by simp),line]
  congr 1
  apply tsum_congr
  intro n
  rcases n.eq_zero_or_pos with h|h
  · simp [h,lineTerm,coeff,c_zero]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have he : (n:ℂ)^(pt 2 y) * phase y n = (n:ℂ)^2 := by
    rw [Complex.cpow_def_of_ne_zero hn,phase,← Complex.exp_add,
      show log (n:ℂ) = ↑(Real.log n) by rw [Complex.ofReal_log (by positivity),
        Complex.ofReal_natCast],pt]
    rw [show ↑(Real.log n)*((2:ℝ) + (y:ℂ)*I)+↑(-y*Real.log n)*I =
      ↑(Real.log n) + (↑(Real.log n):ℂ) by push_cast; ring,
      Complex.exp_add,exp_log_nat h,sq]
  rw [lineTerm,coeff,c,Complex.ofReal_div,div_div]
  have ht : (n:ℂ)^(pt 2 y) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
  field_simp
  linear_combination ((↑(ArithmeticFunction.vonMangoldt n):ℂ)/↑(Real.log n)) * he

end LogShift
end

noncomputable section
namespace LogShift
open Complex Filter
open scoped Topology

structure Branch (L : ℂ → ℂ) : Prop where
  cont : ContinuousOn L U
  image : ∀ z ∈ U, exp (L z) = riemannZeta z
  normal : ∀ y : ℝ, 0 < y → L (pt 2 y) = line y

lemma exists_branch (rh : RiemannHypothesis) : ∃ L, Branch L := by
  have hn : 0 ∉ riemannZeta '' U := by
    rintro ⟨z,hz,he⟩
    exact zeta_nz rh hz he
  obtain ⟨g,hc,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp U_sc U_open
    zeta_an.continuousOn hn
  have h0 (y : ℝ) (hy : 0 < y) : pt 2 y ∈ U := by norm_num [U,half,hy]
  have he' (z : ℂ) (hz : z ∈ U) : exp (g z) = riemannZeta z := he hz
  refine ⟨fun z => g z-g (pt 2 z.im) + line z.im,?_,?_,?_⟩
  · have hm : Set.MapsTo (fun z : ℂ => pt 2 z.im) U U := fun _ hz => h0 _ hz.2
    have hh : Continuous (fun z : ℂ => pt 2 z.im) := by unfold pt; fun_prop
    exact (hc.sub (hc.comp hh.continuousOn hm)).add (line_cts.comp Complex.continuous_im).continuousOn
  · intro z hz
    rw [exp_add,exp_sub,he' z hz,he' _ (h0 _ hz.2),line_L,div_mul_cancel₀ _
      (zeta_nz rh (h0 _ hz.2))]
  · intro y _
    rw [pt_im,sub_self,zero_add]

variable {L : ℂ → ℂ} {z : ℂ}

lemma Branch.nz (h : Branch L) (hz : z ∈ U) : riemannZeta z ≠ 0 := by
  rw [← h.image z hz]
  exact exp_ne_zero _

lemma Branch.real (h : Branch L) (hz : z ∈ U) : (L z).re = Real.log ‖riemannZeta z‖ := by
  rw [← h.image z hz,Complex.norm_exp,Real.log_exp]

lemma Branch.der (h : Branch L) (hz : z ∈ U) :
    HasDerivAt L (deriv riemannZeta z/riemannZeta z) z := by
  have hc : ContinuousAt (fun w => (L w-L z).im) z :=
    Complex.continuous_im.continuousAt.comp
      ((h.cont.continuousAt (U_open.mem_nhds hz)).sub continuousAt_const)
  have h1 : ∀ᶠ w in 𝓝 z, -Real.pi < (L w-L z).im :=
    continuousAt_const.eventually_lt hc (by simpa using Real.pi_pos)
  have h2 : ∀ᶠ w in 𝓝 z, (L w-L z).im < Real.pi :=
    hc.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  have he : L =ᶠ[𝓝 z] (fun w => log (riemannZeta w/riemannZeta z)+L z) := by
    filter_upwards [h1,h2,U_open.mem_nhds hz] with w hw1 hw2 hw
    rw [← h.image w hw,← h.image z hz,← exp_sub,Complex.log_exp hw1 hw2.le,sub_add_cancel]
  have hm : riemannZeta z/riemannZeta z ∈ slitPlane := by
    rw [div_self (h.nz hz)]
    exact one_mem_slitPlane
  apply he.hasDerivAt_iff.mpr
  have hd := (((zeta_an z hz).differentiableAt.hasDerivAt.div_const
    (riemannZeta z)).clog hm).add_const (L z)
  simpa only [div_self (h.nz hz),div_one] using! hd

lemma Branch.an (h : Branch L) : AnalyticOnNhd ℂ L U := by
  apply DifferentiableOn.analyticOnNhd _ U_open
  exact fun _ hz => (h.der hz).differentiableAt.differentiableWithinAt

end LogShift
end

noncomputable section
namespace LogShift
open Complex

def fac (r : ℝ) := 16*Z+2+2/r
def cost (r : ℝ) := (3*fac r + 3*Z2)/r

variable {r X t y : ℝ} {L : ℂ → ℂ} {w z : ℂ}

lemma fac_pos (hr : 0 < r) : 0 < fac r := by
  have := Z_nn
  unfold fac
  positivity

lemma cost_pos (hr : 0 < r) : 0 < cost r := by
  have := fac_pos hr
  have := Z2_nn
  unfold cost
  positivity

lemma disc_in (hy : 2 ≤ y) (hw : ‖w‖ < 3/2) :
    pt 2 y + w ∈ U ∧ 1/2 ≤ (pt 2 y+w).im := by
  have h1 := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw)).1
  have h2 := (abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw)).1
  simp only [U,half,Set.mem_ofPred_eq,add_re,add_im,pt_re,pt_im]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

lemma log_disc (hX : 2 ≤ X) (hr : 0 < r) (hy : 2 ≤ y) (hy' : y ≤ 11*X^2)
    (hw : ‖w‖ < 3/2) (hn : riemannZeta (pt 2 y+w) ≠ 0) :
    Real.log ‖riemannZeta (pt 2 y+w)‖ ≤ fac r*X^r := by
  obtain ⟨hz,hz'⟩ := disc_in hy hw
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hz1 := Z_nn
  have hp : ‖pt 2 y+w‖ ≤ 16*X^2 := by
    apply (norm_add_le _ _).trans
    have h0 : ‖pt 2 y‖ ≤ 2+y := by
      apply (norm_add_le _ _).trans
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos
        (show 0 < y by linarith)]
    nlinarith
  have hb := (zeta_bound hz hz').trans
    (add_le_add (mul_le_mul_of_nonneg_right hp hz1) le_rfl)
  have hc : ‖riemannZeta (pt 2 y+w)‖ ≤ (16*Z+2)*X^2 := by
    refine hb.trans ?_
    nlinarith
  refine (Real.log_le_log (norm_pos_iff.mpr hn) hc).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat,fac,add_mul,div_mul_eq_mul_div]
  have ha : Real.log (16*Z+2) ≤ (16*Z+2)*X^r :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans
      ((sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right
        (by positivity) (Real.one_le_rpow hx1 hr.le)))
  rw [mul_div_assoc]
  exact add_le_add ha (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx.le hr) (by norm_num))

lemma borel_calc (hX : 2 ≤ X) (hr : 0 < r) {u A : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 3/2-r) (_ha : 0 ≤ A) (ha' : A ≤ Z2) :
    2*(fac r*X^r)*u/(3/2-u)+A*(3/2+u)/(3/2-u) ≤ cost r*X^r := by
  have hf := fac_pos hr
  have hx : 0 < X := by linarith
  have hx1 := Real.one_le_rpow (show 1 ≤ X by linarith) hr.le
  have hz := Z2_nn
  have hd : r ≤ 3/2-u := by linarith
  calc
    _ ≤ 2*(fac r*X^r)*(3/2)/r + (Z2*X^r)*3/r := by
      have h1 := ha'.trans (le_mul_of_one_le_right hz hx1)
      have h2 : u ≤ 3/2 := by linarith
      have h3 : 3/2+u ≤ 3 := by linarith
      gcongr
    _ = _ := by unfold cost; ring

lemma Branch.bound (h : Branch L) (hX : 2 ≤ X) (hr : 0 < r)
    (hx : 1/2+r ≤ z.re) (hx' : z.re ≤ 2) (hy : 2 ≤ z.im) (hy' : z.im ≤ 11*X^2) :
    ‖L z‖ ≤ cost r*X^r := by
  let F (w : ℂ) := L (pt 2 z.im+w)
  have hp := fac_pos hr
  have hX0 : 0 < X := by linarith
  have hd : DifferentiableOn ℂ F (Metric.ball 0 (3/2)) := by
    intro w hw
    exact ((h.an _ (disc_in hy (mem_ball_zero_iff.mp hw)).1).differentiableAt.comp w
      (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
  have hb : Set.MapsTo F (Metric.ball 0 (3/2)) {v : ℂ | v.re ≤ fac r*X^r} := by
    intro w hw
    have hh := mem_ball_zero_iff.mp hw
    have hz := (disc_in hy hh).1
    change (L (pt 2 z.im+w)).re ≤ _
    rw [h.real hz]
    exact log_disc hX hr hy hy' hh (h.nz hz)
  let w := z-pt 2 z.im
  have hw : ‖w‖ ≤ 3/2-r := by
    have he : w = ((z.re-2:ℝ):ℂ) := by
      apply Complex.ext <;> simp [w]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  have h0 : ‖F 0‖ ≤ Z2 := by
    unfold F
    rw [add_zero,h.normal _ (by linarith)]
    exact line_norm _
  have h1 := Complex.borelCaratheodory (by positivity) hd hb (by norm_num)
    (mem_ball_zero_iff.mpr (by linarith : ‖w‖ < 3/2))
  rw [show F w = L z by unfold F w; rw [add_sub_cancel]] at h1
  exact h1.trans (borel_calc hX hr (norm_nonneg _) hw (norm_nonneg _) h0)

end LogShift
end

noncomputable section
namespace LogShift
open Complex

def far (X : ℝ) := X^2/2
def cut (r : ℝ) := -(1/2 : ℝ)+r
def power (r : ℝ) := -(1/2 : ℝ)+2*r
def flow (L : ℂ → ℂ) (X t : ℝ) (z : ℂ) := ex (Real.log X) z*L (pt 1 t+z)

structure Data (X t r : ℝ) : Prop where
  X2 : 2 ≤ X
  tl : X^2 ≤ t
  th : t ≤ 10*X^2
  rp : 0 < r
  rs : r < 1/4

variable {X t r : ℝ} {L : ℂ → ℂ} {z : ℂ}

lemma Data.xp (d : Data X t r) : 0 < X := by linarith [d.X2]
lemma Data.x1 (d : Data X t r) : 1 ≤ X := by linarith [d.X2]
lemma Data.tp (d : Data X t r) : 0 < t := by nlinarith [d.X2,d.tl]
lemma Data.fp (d : Data X t r) : 2 ≤ far X := by unfold far; nlinarith [d.X2]
lemma Data.cp (d : Data X t r) : cut r < 0 := by unfold cut; linarith [d.rs]

lemma Data.inside (d : Data X t r) (hz : z ∈ rect (cut r) 1 (far X)) :
    1/2+r ≤ (pt 1 t+z).re ∧ (pt 1 t+z).re ≤ 2 ∧
    2 ≤ (pt 1 t+z).im ∧ (pt 1 t+z).im ≤ 11*X^2 := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hz
  unfold cut at h1
  unfold far at h3 h4
  simp only [add_re,add_im,pt_re,pt_im]
  exact ⟨by linarith,by linarith,by nlinarith [d.tl,d.X2],by nlinarith [d.th]⟩

lemma Data.mem (d : Data X t r) (hz : z ∈ rect (cut r) 1 (far X)) :
    pt 1 t+z ∈ U := by
  obtain ⟨h1,_,h2,_⟩ := d.inside hz
  exact ⟨by linarith [d.rp], by linarith⟩

lemma Data.ctr (d : Data X t r) : pt 1 t ∈ U := by
  simp only [U,half,Set.mem_ofPred_eq,pt_re,pt_im]
  exact ⟨by norm_num,d.tp⟩

lemma Data.flow_an (d : Data X t r) (h : Branch L) :
    AnalyticOnNhd ℂ (flow L X t) (rect (cut r) 1 (far X)) := by
  intro z hz
  exact ((ex_an (Real.log X) _ z hz).mul
    ((h.an _ (d.mem hz)).comp (analyticAt_const.add analyticAt_id)))

lemma Data.flow_bound (d : Data X t r) (h : Branch L)
    (hz : z ∈ rect (cut r) 1 (far X)) :
    ‖flow L X t z‖ ≤ X^z.re*(cost r*X^r) := by
  obtain ⟨hu,hv,hy,hy'⟩ := d.inside hz
  rw [flow,norm_mul,norm_ex,← Real.rpow_def_of_pos d.xp]
  exact mul_le_mul_of_nonneg_left (h.bound d.X2 d.rp hu hv hy hy')
    (Real.rpow_pos_of_pos d.xp _).le

lemma Data.flow_top (d : Data X t r) (h : Branch L)
    (z : ℂ) (hz : z ∈ rect (cut r) 1 (far X)) :
    ‖flow L X t z‖ ≤ X*(cost r*X^r) := by
  have hp := cost_pos d.rp
  have hx := d.xp
  refine (d.flow_bound h hz).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le d.x1 hz.1.2

lemma Data.flow_left (d : Data X t r) (h : Branch L) :
    ‖vert (kernel (flow L X t)) (cut r) (far X)‖ ≤ 16*(cost r*X^power r)*Real.pi := by
  have hp := cost_pos d.rp
  have hx := d.xp
  have ha : 1/4 ≤ |cut r| := by rw [abs_of_neg d.cp,cut]; linarith [d.rs]
  apply vert_close (by linarith [d.fp]) ha (by positivity)
  intro y hy
  have hz : pt (cut r) y ∈ rect (cut r) 1 (far X) := by
    rw [rect,Set.mem_ofPred_eq,pt_re,pt_im]
    exact ⟨⟨le_rfl,by linarith [d.cp]⟩,hy⟩
  apply (d.flow_bound h hz).trans
  rw [pt_re,show power r = cut r+r by unfold power cut; ring,Real.rpow_add hx]
  exact le_of_eq (by ring)

lemma Data.side (d : Data X t r) :
    2*(X*(cost r*X^r)/(far X)^2*(1-cut r)) ≤ 16*cost r*X^power r := by
  have hp := cost_pos d.rp
  have hx := d.xp
  have he : 1-cut r ≤ 2 := by unfold cut; linarith [d.rp]
  calc
    _ ≤ 2*(X*(cost r*X^r)/(far X)^2*2) := by gcongr
    _ = 16*cost r*X^(r-3) := by
      rw [far,Real.rpow_sub hx,show X^(3:ℝ) = X^3 by norm_cast]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le d.x1 (by unfold power; linarith [d.rp])

def costS (r : ℝ) := 16*cost r*(Real.pi+1)

lemma Data.shift (d : Data X t r) (h : Branch L) :
    ‖vert (kernel (flow L X t)) 1 (far X)-2*Real.pi*deriv (flow L X t) 0‖ ≤
      costS r*X^power r := by
  apply (shift_left d.cp zero_lt_one (by linarith [d.fp]) (d.flow_an h) (d.flow_top h)).trans
  exact (add_le_add (d.flow_left h) d.side).trans (le_of_eq (by unfold costS; ring))

lemma Data.flow_deriv (d : Data X t r) (h : Branch L) :
    deriv (flow L X t) 0 = Real.log X*L (pt 1 t) + deriv riemannZeta (pt 1 t)/riemannZeta (pt 1 t) := by
  have h2 : HasDerivAt (fun z => L (pt 1 t+z))
      (deriv riemannZeta (pt 1 t)/riemannZeta (pt 1 t)) 0 := by
    simpa only [add_zero,mul_one] using! (h.der (show pt 1 t+0 ∈ U by simpa using d.ctr)).comp
      (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add (pt 1 t))
  have hd := (ex_deriv (Real.log X)).mul h2
  simpa only [flow,add_zero,show ex (Real.log X) 0=1 by simp [ex],one_mul] using! hd.deriv

end LogShift
end

noncomputable section
namespace LogShift
open Complex MeasureTheory Filter

variable {X t r : ℝ} {L : ℂ → ℂ}

def freq (X : ℝ) (n : ℕ) := Real.log (X/n)
def vec (X t : ℝ) (n : ℕ) (y : ℝ) := coeff t n * kernel (ex (freq X n)) (pt 1 y)
def piece (X t : ℝ) (n : ℕ) := coeff t n * vert (kernel (ex (freq X n))) 1 (far X)

lemma phase_add (t y : ℝ) (n : ℕ) : phase (t+y) n = phase t n*phase y n := by
  rw [phase,phase,phase,← exp_add]
  congr 1
  push_cast
  ring

lemma freq_exp (hx : 0 < X) (y : ℝ) {n : ℕ} (hn : 0 < n) :
    ex (freq X n) (pt 1 y) = ex (Real.log X) (pt 1 y)*phase y n/n := by
  rw [ex,ex,freq,Real.log_div hx.ne' (by positivity),phase,
    ← exp_log_nat hn,← exp_add,← exp_sub]
  congr 1
  unfold pt
  push_cast
  ring

lemma vec_eq (hx : 0 < X) (t y : ℝ) (n : ℕ) :
    vec X t n y = ex (Real.log X) (pt 1 y) * lineTerm (t+y) n / pt 1 y^2 := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,vec,coeff,lineTerm]
  rw [vec,kernel,freq_exp hx y h,lineTerm,coeff,coeff,phase_add]
  ring

lemma vec_bound (hx : 0 < X) (t y : ℝ) (n : ℕ) :
    ‖vec X t n y‖ ≤ X*sqB n := by
  rw [vec_eq hx,norm_div,norm_mul,norm_ex,pt_re,mul_one,Real.exp_log hx,
    norm_pow,norm_pt]
  apply (div_le_self (by positivity) (by nlinarith [sq_nonneg y])).trans
  exact mul_le_mul_of_nonneg_left (term_bound _ _) hx.le

lemma vec_cts (X t : ℝ) (n : ℕ) : Continuous (vec X t n) := by
  have he : Continuous (pt 1) := by unfold pt; fun_prop
  unfold vec kernel ex
  exact continuous_const.mul
    ((continuous_const.mul he).cexp.div (he.pow _) (fun y => pow_ne_zero _ (pt_x one_ne_zero y)))

lemma Data.vec_sum (d : Data X t r) (h : Branch L)
    {y : ℝ} (hy : y ∈ Set.Ioc (-far X) (far X)) :
    HasSum (fun n => vec X t n y) (kernel (flow L X t) (pt 1 y)) := by
  have hp : 0 < t+y := by
    have hh := hy.1
    unfold far at hh
    nlinarith [d.tl,d.X2]
  have he : pt 1 t + pt 1 y = pt 2 (t+y) := by unfold pt; push_cast; ring
  rw [kernel,flow,he,h.normal _ hp]
  exact (((line_sum (t+y)).mul_left (ex (Real.log X) (pt 1 y))).div_const
    (pt 1 y^2)).congr_fun (vec_eq d.xp t y)

lemma Data.vert_sum (d : Data X t r) (h : Branch L) :
    HasSum (piece X t) (vert (kernel (flow L X t)) 1 (far X)) := by
  let W := Set.Ioc (-far X) (far X)
  have hv : volume W ≠ ⊤ := by unfold W; rw [Real.volume_Ioc]; finiteness
  have hh : HasSum (fun n => ∫ y in W, vec X t n y)
      (∫ y in W, kernel (flow L X t) (pt 1 y)) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ:=volume.restrict W) (F:=vec X t) (fun n _ => X*sqB n)
    · exact fun n => (vec_cts X t n).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun y => vec_bound d.xp _ _ n
    · exact Eventually.of_forall fun _ => sqB_sum.mul_left X
    · exact integrableOn_const hv
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun _ hy => d.vec_sum h hy
  have hs : -far X ≤ far X := by linarith [d.fp]
  rw [vert,intervalIntegral.integral_of_le hs]
  apply hh.congr_fun
  intro n
  rw [piece,vert,← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hs]
  rfl

end LogShift
end

noncomputable section
namespace LogShift
open Complex Finset

variable {X t r : ℝ} {L : ℂ → ℂ} {K n : ℕ}

def wedge (X t : ℝ) (n : ℕ) :=
  coeff t n*(2*Real.pi*(↑(max 0 (freq X n)):ℂ))

def main (K : ℕ) (t : ℝ) := ∑ n ∈ Icc 2 K, wedge K t n

lemma wedge_sum (K : ℕ) (t : ℝ) :
    HasSum (wedge K t) (main K t) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [mem_Icc] at hn
  by_cases h : n ≤ 1
  · interval_cases n <;> simp [wedge,coeff,c_zero,c_one]
  have h1 : (K:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : freq K n ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one h0).mpr h1)
  rw [wedge,max_eq_left hs,Complex.ofReal_zero,mul_zero,mul_zero]

lemma wedge_re (t : ℝ) (hn : n ∈ Icc 2 K) :
    (wedge K t n).re = 2*Real.pi*(ArithmeticFunction.vonMangoldt n *
      Real.log ((K:ℝ)/n)*Real.cos (t*Real.log n)/(n*Real.log n)) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 ≤ freq K n := Real.log_nonneg ((one_le_div hn0).mpr (Nat.cast_le.mpr h2))
  rw [wedge,max_eq_right hh,coeff,show (n:ℂ) = ↑(n:ℝ) by norm_cast,
    Complex.mul_re,Complex.div_ofReal_re]
  simp [Complex.mul_re,Complex.mul_im,phase_real]
  rw [c,freq]
  ring

lemma main_re (K : ℕ) (t : ℝ) :
    (main K t).re = 2*Real.pi*(∑ n ∈ Icc 2 K, ArithmeticFunction.vonMangoldt n *
      Real.log ((K:ℝ)/n)*Real.cos (t*Real.log n)/(n*Real.log n)) := by
  rw [main,Complex.re_sum,mul_sum]
  exact sum_congr rfl (fun _ hn => wedge_re t hn)

lemma Data.term_err (d : Data X t r) (n : ℕ) :
    ‖piece X t n - wedge X t n‖ ≤ (12/X)*sqB n := by
  rcases n.eq_zero_or_pos with hn|hn
  · simp [hn,piece,wedge,coeff,sqB]
  have hx := d.xp
  have ht : 0 < far X := by linarith [d.fp]
  rw [piece,wedge,← mul_sub,norm_mul]
  apply (mul_le_mul (coeff_norm t n) (trunc (freq X n) (far X) d.fp) (norm_nonneg _)
    (by positivity)).trans
  rw [freq,Real.exp_log (by positivity),sqB,far]
  apply le_of_eq
  field_simp
  ring

lemma Data.wedge_err (d : Data K t r) (h : Branch L) :
    ‖vert (kernel (flow L K t)) 1 (far K) - main K t‖ ≤
      12*Z2*(K:ℝ)^power r := by
  have ht := ((d.vert_sum h).sub (wedge_sum K t)).norm_le_of_bounded
    (sqB_sum.hasSum.mul_left (12/(K:ℝ))) d.term_err
  apply ht.trans
  have hp := d.xp
  have he : (K:ℝ)^(-(1:ℝ)) ≤ (K:ℝ)^power r :=
    Real.rpow_le_rpow_of_exponent_le d.x1 (by unfold power; linarith [d.rp])
  rw [Real.rpow_neg hp.le,Real.rpow_one] at he
  refine le_trans (b:=12*Z2*(K:ℝ)⁻¹) (le_of_eq (by unfold Z2; ring)) ?_
  exact mul_le_mul_of_nonneg_left he (by have := Z2_nn; positivity)

def finalCost (r : ℝ) := (12*Z2+costS r)/(2*Real.pi)

lemma final_pos (hr : 0 < r) : 0 < finalCost r := by
  have := Z2_nn
  have := cost_pos hr
  unfold finalCost costS
  positivity

lemma Data.complex_bound (d : Data K t r) (h : Branch L) :
    ‖main K t-2*Real.pi*deriv (flow L K t) 0‖ ≤
      (12*Z2+costS r)*(K:ℝ)^power r := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (vert (kernel (flow L K t)) 1 (far K)) _).trans
  rw [norm_sub_rev (main K t),add_mul]
  exact add_le_add (d.wedge_err h) (d.shift h)

end LogShift
end

noncomputable section
namespace LogShift
open Complex Finset

lemma Data.real_bound {K : ℕ} {t r : ℝ} {L : ℂ → ℂ} (d : Data K t r) (h : Branch L) :
    |(∑ n ∈ Icc 2 K, ArithmeticFunction.vonMangoldt n *
      Real.log ((K:ℝ)/n)*Real.cos (t*Real.log n)/(n*Real.log n)) -
      Real.log K*Real.log ‖riemannZeta (pt 1 t)‖ -
      (deriv riemannZeta (pt 1 t)/riemannZeta (pt 1 t)).re| ≤
      finalCost r*(K:ℝ)^power r := by
  have hp := (Complex.abs_re_le_norm _).trans (d.complex_bound h)
  rw [Complex.sub_re,main_re,d.flow_deriv h] at hp
  simp [Complex.mul_re,Complex.mul_im,h.real d.ctr] at hp
  rw [show log (K:ℂ) = (↑(Real.log K):ℂ) by rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast],
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hp
  rw [finalCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    ← abs_of_pos (show 0 < 2*Real.pi by positivity),← abs_mul]
  apply le_trans _ hp
  exact le_of_eq (congrArg abs (by ring))

end LogShift

theorem Conjectures.TriangleLogSaving.Am48 : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
∀ δ : ℝ, 0 < δ → δ < 1/2 →
∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K → ∀ t : ℝ, (K:ℝ)^2 ≤ t → t ≤ 10*(K:ℝ)^2 →
let s := (1:ℂ)+Complex.I*t
let A := ∑ n ∈ Finset.Icc 2 K,
  ArithmeticFunction.vonMangoldt n * Real.log ((K:ℝ)/n) *
    Real.cos (t*Real.log n) / (n*Real.log n)
riemannZeta s ≠ 0 ∧
|A-Real.log K*Real.log ‖riemannZeta s‖-(deriv riemannZeta s / riemannZeta s).re| ≤
 C*(K:ℝ)^(-(1/2:ℝ)+δ)
) := by
  intro rh δ hδ hδ'
  obtain ⟨L,hL⟩ := LogShift.exists_branch rh
  refine ⟨LogShift.finalCost (δ/2), LogShift.final_pos (by linarith),?_⟩
  intro K hK t ht ht'
  have d : LogShift.Data K t (δ/2) := ⟨by exact_mod_cast hK,ht,ht',by linarith,by linarith⟩
  have hs : (1:ℂ)+Complex.I*t = LogShift.pt 1 t := by
    rw [LogShift.pt,Complex.ofReal_one,mul_comm]
  dsimp only
  rw [hs,show -(1/2:ℝ)+δ = LogShift.power (δ/2) by unfold LogShift.power; ring]
  exact ⟨hL.nz d.ctr,d.real_bound hL⟩

