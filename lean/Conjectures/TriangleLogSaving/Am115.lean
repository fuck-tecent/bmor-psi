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
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.MulChar.Lemmas

/-
Weighted mismatch for primitive characters, conditional on the zero
restriction in the statement. The argument is uniform in the conductor.

First construct a logarithm of the L-function on the part of the upper
half-plane to the right of the critical line. Normalize it by its series
on the line of real part 2. For nonprincipal characters, bounded finite
sums and analytic continuation give a polynomial growth bound with one
factor of the modulus. For a primitive principal character the modulus
is one; use the integral comparison for zeta. Apply Borel-Caratheodory
on disks centered on the normalizing line to control the logarithm.

For each scale Z, expand the truncated vertical integral with kernel
exp(z log Z) / z^2 and shift from real part 1 to -1/4. This yields a sum
with weight max(0, log(Z/n)), with main term affine in log Z. Use scales
K, Y and Y/2, where Y = K^v, to cancel this main term exactly. The
transition region costs O(1/log K) by Chebyshev's bound. Absolute
summability controls prime powers, while the product of the distinct
conductor primes divides q, bounding the cost of arbitrary replacements.

Finally compare the untwisted prime sum to the sum of a decreasing
weight over all integers by Abel summation and the prime number
theorem. The antiderivative is log(log x) - log x / log K. The endpoint
and discretization errors are uniform for v in the prescribed interval.
-/

noncomputable section
namespace PrimeShift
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

end PrimeShift

end

noncomputable section
namespace PrimeShift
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

end PrimeShift

end

noncomputable section
namespace PrimeShift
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

end PrimeShift

end

noncomputable section
namespace PrimeShift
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

end PrimeShift

end

noncomputable section
namespace PrimeShift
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

end PrimeShift

end

noncomputable section
namespace PrimeShift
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

end PrimeShift

end

noncomputable section
namespace PrimeShift
open Complex Finset DirichletCharacter Filter
open scoped Topology

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

def acc (χ : DirichletCharacter ℂ q) (N : ℕ) :=
  ∑ i ∈ range N, χ ((i+1:ℕ):ZMod q)

omit [NeZero q] in
lemma acc_zero (χ : DirichletCharacter ℂ q) : acc χ 0 = 0 := by simp [acc]

omit [NeZero q] in
lemma acc_succ (χ : DirichletCharacter ℂ q) (n : ℕ) :
    acc χ (n+1) = acc χ n + χ ((n+1:ℕ):ZMod q) := sum_range_succ _ _

lemma acc_period (hχ : χ ≠ 1) : acc χ q = 0 := by
  have hh : ∑ i ∈ range q, χ (i:ZMod q) = ∑ a : ZMod q, χ a := by
    apply sum_bij' (fun (i:ℕ) _ => (i:ZMod q)) (fun (a:ZMod q) _ => a.val)
    · exact fun _ _ => mem_univ _
    · exact fun a _ => mem_range.mpr a.val_lt
    · exact fun _ hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
    · exact fun a _ => ZMod.natCast_zmod_val a
    · exact fun _ _ => rfl
  have h := sum_range_succ' (fun i : ℕ => χ (i:ZMod q)) q
  rw [sum_range_succ,hh,MulChar.sum_eq_zero_of_ne_one hχ,ZMod.natCast_self,Nat.cast_zero] at h
  exact (add_right_cancel h).symm

lemma acc_le (hχ : χ ≠ 1) (N : ℕ) : ‖acc χ N‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases le_or_gt N q with h|h
    · apply (norm_sum_le _ _).trans
      apply (sum_le_card_nsmul _ _ 1 (fun i _ => χ.norm_le_one _)).trans
      rw [card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast h
    · have hq := NeZero.pos q
      have he : acc χ N = acc χ (N-q) := by
        conv_lhs => rw [show N = q+(N-q) by omega,acc,sum_range_add]
        rw [show (∑ i ∈ range q, χ ((i+1:ℕ):ZMod q)) = 0 from acc_period hχ,zero_add]
        simp [acc]
      rw [he]
      exact ih _ (by omega)

def gap (χ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) :=
  acc χ (n+1)*(pwr s (n+1)-pwr s (n+1+1))/s

lemma gap_bound (hχ : χ ≠ 1) (n : ℕ) (z : ℂ) (hz : z ∈ U) :
    ‖gap χ n z‖ ≤ q*bnd n := by
  have hh := pwr_diff (x:=(n:ℝ)+1) (y:=(n:ℝ)+1+1) (by simp)
    ⟨(lt_add_one _).le,le_rfl⟩ hz
  rw [gap,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr (U_ne_zero hz))]
  exact (mul_le_mul (acc_le hχ _) hh (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by unfold bnd; ring))

lemma gap_sum (hχ : χ ≠ 1) (hz : z ∈ U) : Summable fun n => gap χ n z :=
  .of_norm_bounded (bnd_sum.mul_left (q:ℝ)) (fun n => gap_bound hχ n z hz)

omit [NeZero q] in
lemma gap_diff (χ : DirichletCharacter ℂ q) (n : ℕ) :
    DifferentiableOn ℂ (gap χ n) U := by
  intro z hz
  have hp (x : ℝ) (hx : 0 < x) :
      DifferentiableAt ℂ (fun s : ℂ => pwr s x) z :=
    differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  exact (((hp _ (by positivity) |>.sub (hp _ (by positivity))).const_mul
    (acc χ (n+1))).div differentiableAt_id (U_ne_zero hz)).differentiableWithinAt

def twist (χ : DirichletCharacter ℂ q) (z : ℂ) := z*∑' n : ℕ, gap χ n z

lemma twist_an (hχ : χ ≠ 1) : AnalyticOnNhd ℂ (twist χ) U := by
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (bnd_sum.mul_left (q:ℝ)) (gap_diff χ) U_open (gap_bound hχ)
  exact (differentiableOn_id.mul hd).analyticOnNhd U_open

omit [NeZero q] in
lemma gap_partial (χ : DirichletCharacter ℂ q) (hz : z ∈ U) (N : ℕ) :
    z*(∑ n ∈ range N, gap χ n z) =
      (∑ n ∈ range N, χ ((n+1:ℕ):ZMod q)*pwr z (n+1)) - acc χ N*pwr z (N+1) := by
  induction N with
  | zero => simp [acc_zero]
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,gap,mul_div_cancel₀ _ (U_ne_zero hz),
      acc_succ,Nat.cast_succ]
    simp only [Nat.cast_succ]
    ring

lemma acc_limit (hχ : χ ≠ 1) (hz : z ∈ U) :
    Tendsto (fun n : ℕ => acc χ n*pwr z (n+1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 := (tendsto_rpow_neg_atTop (show 0 < z.re by linarith [hz.1])).comp
    (tendsto_atTop_add_const_right (atTop (α:=ℕ)) (1:ℝ) tendsto_natCast_atTop_atTop)
  have h2 := h1.const_mul (q:ℝ)
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => norm_nonneg _) ?_ h2
  intro n
  rw [norm_mul,pwr,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re]
  exact mul_le_mul_of_nonneg_right (acc_le hχ n) (by positivity)

lemma twist_eq (hχ : χ ≠ 1) (hz : z ∈ U) (h : 1 < z.re) :
    twist χ z = χ.LFunction z := by
  have h0 : HasSum (LSeries.term (fun n => χ (n:ZMod q)) z)
      (LSeries (fun n => χ (n:ZMod q)) z) :=
    (show Summable _ from χ.LSeriesSummable_of_one_lt_re h).hasSum
  have h1 : HasSum (fun n : ℕ => χ ((n+1:ℕ):ZMod q)*pwr z (n+1)) (χ.LFunction z) := by
    rw [χ.LFunction_eq_LSeries h]
    simpa only [LSeries.term,Finset.sum_range_one,↓reduceIte,Nat.succ_ne_zero,
      sub_zero,pwr,Complex.cpow_neg,div_eq_mul_inv,Nat.cast_add,Nat.cast_one,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] using!
        (hasSum_nat_add_iff' 1).mpr h0
  have h2 := (gap_sum hχ hz).hasSum.tendsto_sum_nat.const_mul z
  have h3 := h1.tendsto_sum_nat.sub (acc_limit hχ hz)
  rw [sub_zero] at h3
  exact tendsto_nhds_unique (Tendsto.congr (gap_partial χ hz) h2) h3

lemma L_an (χ : DirichletCharacter ℂ q) : AnalyticOnNhd ℂ χ.LFunction U :=
  DifferentiableOn.analyticOnNhd (fun z hz =>
    (χ.differentiableAt_LFunction z (.inl (U_ne_one hz))).differentiableWithinAt) U_open

lemma L_eq_twist (hχ : χ ≠ 1) (hz : z ∈ U) : χ.LFunction z = twist χ z := by
  have hb : pt 2 1 ∈ U := by norm_num [U,half]
  apply (L_an χ).eqOn_of_preconnected_of_eventuallyEq (twist_an hχ) U_conn hb _ hz
  filter_upwards [U_open.mem_nhds hb,(Complex.isOpen_re_gt 1).mem_nhds
    (show pt 2 1 ∈ {w : ℂ | 1 < w.re} by norm_num)] with w hw hw'
  exact (twist_eq hχ hw hw').symm

lemma L_growth (hp : χ.IsPrimitive) (hz : z ∈ U) (hi : 1/2 ≤ z.im) :
    ‖χ.LFunction z‖ ≤ ‖z‖*((q:ℝ)*Z)+2 := by
  by_cases hχ : χ = 1
  · have he : q = 1 := by rw [← hp, hχ,conductor_one]
    subst q
    rw [LFunction_modOne_eq,Nat.cast_one,one_mul]
    exact zeta_bound hz hi
  have hs : ‖∑' n : ℕ, gap χ n z‖ ≤ q*Z :=
    (gap_sum hχ hz).hasSum.norm_le_of_bounded (bnd_sum.hasSum.mul_left (q:ℝ))
      (fun n => gap_bound hχ n z hz)
  rw [L_eq_twist hχ hz,twist,norm_mul]
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
    (le_add_of_nonneg_right (by norm_num))

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Complex MeasureTheory Filter
open scoped Topology

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def c (n : ℕ) := ArithmeticFunction.vonMangoldt n / Real.log n

def phase (t : ℝ) (n : ℕ) := exp (↑(-t*Real.log n)*I)
def coeff (t : ℝ) (n : ℕ) : ℂ := χ n * (c n:ℂ)*phase t n/n
def lineTerm (t : ℝ) (n : ℕ) : ℂ := coeff χ t n/n
def line (t : ℝ) := ∑' n : ℕ, lineTerm χ t n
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

lemma coeff_c (t : ℝ) (n : ℕ) : ‖coeff χ t n‖ ≤ c n/(n:ℝ) := by
  rw [coeff,norm_div,norm_mul,norm_mul,phase_norm,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_bdd n).1,mul_one]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (c_bdd n).1 (χ.norm_le_one _)) (by positivity)

lemma coeff_norm (t : ℝ) (n : ℕ) : ‖coeff χ t n‖ ≤ 1/(n:ℝ) := by
  exact (coeff_c χ t n).trans (div_le_div_of_nonneg_right (c_bdd n).2 (by positivity))

lemma term_bound (t : ℝ) (n : ℕ) : ‖lineTerm χ t n‖ ≤ sqB n := by
  rw [lineTerm,norm_div,Complex.norm_natCast,sqB,sq,← div_div]
  exact div_le_div_of_nonneg_right (coeff_norm χ _ _) (by positivity)

lemma sqB_sum : Summable sqB := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))

lemma Z2_nn : 0 ≤ Z2 := tsum_nonneg (fun _ => by unfold sqB; positivity)

lemma line_sum (t : ℝ) : HasSum (lineTerm χ t) (line χ t) :=
  (Summable.of_norm_bounded sqB_sum (term_bound χ t)).hasSum

lemma line_norm (t : ℝ) : ‖line χ t‖ ≤ Z2 :=
  (line_sum χ t).norm_le_of_bounded sqB_sum.hasSum (term_bound χ t)

lemma line_cts : Continuous (line χ) := by
  refine continuous_tsum (f:=fun n t => lineTerm χ t n) ?_ sqB_sum (fun n t => term_bound χ t n)
  intro n
  unfold lineTerm coeff phase
  fun_prop

lemma exp_log_nat {n : ℕ} (hn : 0 < n) : exp (Real.log n) = (n:ℂ) := by
  rw [← Complex.ofReal_exp,Real.exp_log (by positivity),Complex.ofReal_natCast]

variable [NeZero q]
lemma line_L (y : ℝ) : exp (line χ y) = χ.LFunction (pt 2 y) := by
  have hs := χ.LSeries_eq_exp_LSeries (s:=pt 2 y) (by norm_num)
  rw [χ.LFunction_eq_LSeries (by norm_num),← hs,LSeries_def₀ (by simp),line]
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
  linear_combination (χ n*(↑(ArithmeticFunction.vonMangoldt n):ℂ)/↑(Real.log n)) * he

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Complex Filter
open scoped Topology

def Hyp :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ), χ.IsPrimitive →
    0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma L_nz (rh : Hyp) (hp : χ.IsPrimitive) {z : ℂ} (hz : z ∈ U) :
    χ.LFunction z ≠ 0 := by
  rcases lt_or_ge z.re 1 with h|h
  · exact fun he => hz.1.ne' (rh q χ z hp (by linarith [hz.1]) h he)
  · exact χ.LFunction_ne_zero_of_one_le_re (.inr (U_ne_one hz)) h

structure Branch (χ : DirichletCharacter ℂ q) (L : ℂ → ℂ) : Prop where
  cont : ContinuousOn L U
  image : ∀ z ∈ U, exp (L z) = χ.LFunction z
  normal : ∀ y : ℝ, 0 < y → L (pt 2 y) = line χ y

lemma exists_branch (rh : Hyp) (hp : χ.IsPrimitive) : ∃ L, Branch χ L := by
  have hn : 0 ∉ χ.LFunction '' U := by
    rintro ⟨z,hz,he⟩
    exact L_nz rh hp hz he
  obtain ⟨g,hc,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp U_sc U_open
    (L_an χ).continuousOn hn
  have h0 (y : ℝ) (hy : 0 < y) : pt 2 y ∈ U := by norm_num [U,half,hy]
  have he' (z : ℂ) (hz : z ∈ U) : exp (g z) = χ.LFunction z := he hz
  refine ⟨fun z => g z-g (pt 2 z.im) + line χ z.im,?_,?_,?_⟩
  · have hm : Set.MapsTo (fun z : ℂ => pt 2 z.im) U U := fun _ hz => h0 _ hz.2
    have hh : Continuous (fun z : ℂ => pt 2 z.im) := by unfold pt; fun_prop
    exact (hc.sub (hc.comp hh.continuousOn hm)).add ((line_cts χ).comp Complex.continuous_im).continuousOn
  · intro z hz
    rw [exp_add,exp_sub,he' z hz,he' _ (h0 _ hz.2),line_L,div_mul_cancel₀ _
      (L_nz rh hp (h0 _ hz.2))]
  · intro y _
    rw [pt_im,sub_self,zero_add]

variable {L : ℂ → ℂ} {z : ℂ}

lemma Branch.nz (h : Branch χ L) (hz : z ∈ U) : χ.LFunction z ≠ 0 := by
  rw [← h.image z hz]
  exact exp_ne_zero _

lemma Branch.real (h : Branch χ L) (hz : z ∈ U) : (L z).re = Real.log ‖χ.LFunction z‖ := by
  rw [← h.image z hz,Complex.norm_exp,Real.log_exp]

lemma Branch.der (h : Branch χ L) (hz : z ∈ U) :
    HasDerivAt L (deriv χ.LFunction z/χ.LFunction z) z := by
  have hc : ContinuousAt (fun w => (L w-L z).im) z :=
    Complex.continuous_im.continuousAt.comp
      ((h.cont.continuousAt (U_open.mem_nhds hz)).sub continuousAt_const)
  have h1 : ∀ᶠ w in 𝓝 z, -Real.pi < (L w-L z).im :=
    continuousAt_const.eventually_lt hc (by simpa using Real.pi_pos)
  have h2 : ∀ᶠ w in 𝓝 z, (L w-L z).im < Real.pi :=
    hc.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  have he : L =ᶠ[𝓝 z] (fun w => log (χ.LFunction w/χ.LFunction z)+L z) := by
    filter_upwards [h1,h2,U_open.mem_nhds hz] with w hw1 hw2 hw
    rw [← h.image w hw,← h.image z hz,← exp_sub,Complex.log_exp hw1 hw2.le,sub_add_cancel]
  have hm : χ.LFunction z/χ.LFunction z ∈ slitPlane := by
    rw [div_self (h.nz hz)]
    exact one_mem_slitPlane
  apply he.hasDerivAt_iff.mpr
  have hd := ((((L_an χ) z hz).differentiableAt.hasDerivAt.div_const
    (χ.LFunction z)).clog hm).add_const (L z)
  simpa only [div_self (h.nz hz),div_one] using! hd

lemma Branch.an (h : Branch χ L) : AnalyticOnNhd ℂ L U := by
  apply DifferentiableOn.analyticOnNhd _ U_open
  exact fun _ hz => (h.der hz).differentiableAt.differentiableWithinAt

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Complex

def fac (r : ℝ) := 16*Z+2+3/r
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

lemma log_disc {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : (q:ℝ) ≤ X) (hX : 2 ≤ X) (hr : 0 < r) (hy : 2 ≤ y) (hy' : y ≤ 11*X^2)
    (hw : ‖w‖ < 3/2) (hn : χ.LFunction (pt 2 y+w) ≠ 0) :
    Real.log ‖χ.LFunction (pt 2 y+w)‖ ≤ fac r*X^r := by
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
  have hb := (L_growth hχ hz hz').trans
    (add_le_add (mul_le_mul hp (mul_le_mul_of_nonneg_right hq hz1) (by positivity) (by positivity)) le_rfl)
  have hc : ‖χ.LFunction (pt 2 y+w)‖ ≤ (16*Z+2)*X^3 := by
    refine hb.trans ?_
    nlinarith [show 1 ≤ X^3 by exact one_le_pow₀ hx1]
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

lemma Branch.bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (h : Branch χ L) (hχ : χ.IsPrimitive) (hq : (q:ℝ) ≤ X) (hX : 2 ≤ X) (hr : 0 < r)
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
    exact log_disc hχ hq hX hr hy hy' hh (h.nz hz)
  let w := z-pt 2 z.im
  have hw : ‖w‖ ≤ 3/2-r := by
    have he : w = ((z.re-2:ℝ):ℂ) := by
      apply Complex.ext <;> simp [w]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  have h0 : ‖F 0‖ ≤ Z2 := by
    unfold F
    rw [add_zero,h.normal _ (by linarith)]
    exact line_norm χ _
  have h1 := Complex.borelCaratheodory (by positivity) hd hb (by norm_num)
    (mem_ball_zero_iff.mpr (by linarith : ‖w‖ < 3/2))
  rw [show F w = L z by unfold F w; rw [add_sub_cancel]] at h1
  exact h1.trans (borel_calc hX hr (norm_nonneg _) hw (norm_nonneg _) h0)

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Complex

def far (X : ℝ) := X^2/2
def flow (L : ℂ → ℂ) (Y t : ℝ) (z : ℂ) := ex (Real.log Y) z*L (pt 1 t+z)

structure Data (X t r : ℝ) : Prop where
  X2 : 2 ≤ X
  tl : X^2 ≤ t
  th : t ≤ 10*X^2
  rp : 0 < r
  rs : r < 1/8

structure Scale (X Y r : ℝ) : Prop where
  y1 : 1 ≤ Y
  low : X^(8*r) ≤ 2*Y
  high : Y ≤ X

variable {X Y t r : ℝ} {L : ℂ → ℂ} {z : ℂ}

lemma Data.xp (d : Data X t r) : 0 < X := by linarith [d.X2]
lemma Data.x1 (d : Data X t r) : 1 ≤ X := by linarith [d.X2]
lemma Data.tp (d : Data X t r) : 0 < t := by nlinarith [d.X2,d.tl]
lemma Data.fp (d : Data X t r) : 2 ≤ far X := by unfold far; nlinarith [d.X2]
lemma Scale.yp (e : Scale X Y r) : 0 < Y := one_pos.trans_le e.y1

lemma Scale.small (e : Scale X Y r) : Y^(-(1/4):ℝ) ≤ 2*X^(-(2*r)) := by
  have hx := e.yp.trans_le e.high
  have he : X^(8*r)/2 ≤ Y := by linarith [e.low]
  have h1 := Real.rpow_le_rpow_of_nonpos
    (show 0 < X^(8*r)/2 by positivity) he (by norm_num : -(1/4:ℝ) ≤ 0)
  apply h1.trans
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hx.le,
    show 8*r * -(1/4) = -(2*r) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/4:ℝ) ≤ 1)

lemma Data.inside (d : Data X t r) (hz : z ∈ rect (-1/4) 1 (far X)) :
    1/2+r ≤ (pt 1 t+z).re ∧ (pt 1 t+z).re ≤ 2 ∧
    2 ≤ (pt 1 t+z).im ∧ (pt 1 t+z).im ≤ 11*X^2 := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hz
  unfold far at h3 h4
  simp only [add_re,add_im,pt_re,pt_im]
  exact ⟨by linarith [d.rs],by linarith,by nlinarith [d.tl,d.X2],by nlinarith [d.th]⟩

lemma Data.mem (d : Data X t r) (hz : z ∈ rect (-1/4) 1 (far X)) :
    pt 1 t+z ∈ U := by
  obtain ⟨h1,_,h2,_⟩ := d.inside hz
  exact ⟨by linarith [d.rp], by linarith⟩

lemma Data.ctr (d : Data X t r) : pt 1 t ∈ U := by
  simp only [U,half,Set.mem_ofPred_eq,pt_re,pt_im]
  exact ⟨by norm_num,d.tp⟩

lemma Data.side (d : Data X t r) :
    2*(X*(cost r*X^r)/(far X)^2*(1- -1/4)) ≤ 16*cost r*X^(-r) := by
  have hp := cost_pos d.rp
  have hx := d.xp
  calc
    _ ≤ 2*(X*(cost r*X^r)/(far X)^2*2) := by gcongr; norm_num
    _ = 16*cost r*X^(r-3) := by
      rw [far,Real.rpow_sub hx,show X^(3:ℝ) = X^3 by norm_cast]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le d.x1 (by linarith [d.rs])

def costS (r : ℝ) := 16*cost r*(2*Real.pi+1)

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma Data.flow_an (d : Data X t r) (h : Branch χ L) (Y : ℝ) :
    AnalyticOnNhd ℂ (flow L Y t) (rect (-1/4) 1 (far X)) := by
  intro z hz
  exact ((ex_an (Real.log Y) _ z hz).mul
    ((h.an _ (d.mem hz)).comp (analyticAt_const.add analyticAt_id)))

lemma Data.flow_bound (d : Data X t r) (e : Scale X Y r) (h : Branch χ L)
    (hχ : χ.IsPrimitive) (hq : (q:ℝ) ≤ X) (hz : z ∈ rect (-1/4) 1 (far X)) :
    ‖flow L Y t z‖ ≤ Y^z.re*(cost r*X^r) := by
  obtain ⟨hu,hv,hy,hy'⟩ := d.inside hz
  rw [flow,norm_mul,norm_ex,← Real.rpow_def_of_pos e.yp]
  exact mul_le_mul_of_nonneg_left (h.bound hχ hq d.X2 d.rp hu hv hy hy')
    (Real.rpow_pos_of_pos e.yp _).le

lemma Data.flow_top (d : Data X t r) (e : Scale X Y r) (h : Branch χ L)
    (hχ : χ.IsPrimitive) (hq : (q:ℝ) ≤ X) (z : ℂ) (hz : z ∈ rect (-1/4) 1 (far X)) :
    ‖flow L Y t z‖ ≤ X*(cost r*X^r) := by
  have hp := cost_pos d.rp
  have hx := d.xp
  refine (d.flow_bound e h hχ hq hz).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ e.high
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le e.y1 hz.1.2

lemma Data.flow_left (d : Data X t r) (e : Scale X Y r) (h : Branch χ L)
    (hχ : χ.IsPrimitive) (hq : (q:ℝ) ≤ X) :
    ‖vert (kernel (flow L Y t)) (-1/4) (far X)‖ ≤ 16*(2*cost r*X^(-r))*Real.pi := by
  have hp := cost_pos d.rp
  have hx := d.xp
  apply vert_close (by linarith [d.fp]) (by norm_num) (by positivity)
  intro y hy
  have hz : pt (-1/4) y ∈ rect (-1/4) 1 (far X) := by
    rw [rect,Set.mem_ofPred_eq,pt_re,pt_im]
    exact ⟨⟨le_rfl,by norm_num⟩,hy⟩
  apply (d.flow_bound e h hχ hq hz).trans
  rw [pt_re,neg_div]
  apply (mul_le_mul_of_nonneg_right e.small (by positivity)).trans
  rw [show X^(-r)=X^(-(2*r))*X^r by rw [← Real.rpow_add hx]; congr 1; ring]
  exact le_of_eq (by ring)

lemma Data.shift (d : Data X t r) (e : Scale X Y r) (h : Branch χ L)
    (hχ : χ.IsPrimitive) (hq : (q:ℝ) ≤ X) :
    ‖vert (kernel (flow L Y t)) 1 (far X)-2*Real.pi*deriv (flow L Y t) 0‖ ≤
      costS r*X^(-r) := by
  apply (shift_left (by norm_num) zero_lt_one (by linarith [d.fp])
    (d.flow_an h Y) (d.flow_top e h hχ hq)).trans
  exact (add_le_add (d.flow_left e h hχ hq) d.side).trans (le_of_eq (by unfold costS; ring))

lemma Data.flow_deriv (d : Data X t r) (h : Branch χ L) (Y : ℝ) :
    deriv (flow L Y t) 0 = Real.log Y*L (pt 1 t) +
      deriv χ.LFunction (pt 1 t)/χ.LFunction (pt 1 t) := by
  have h2 : HasDerivAt (fun z => L (pt 1 t+z))
      (deriv χ.LFunction (pt 1 t)/χ.LFunction (pt 1 t)) 0 := by
    simpa only [add_zero,mul_one] using! (h.der (show pt 1 t+0 ∈ U by simpa using d.ctr)).comp
      (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add (pt 1 t))
  have hd := (ex_deriv (Real.log Y)).mul h2
  simpa only [flow,add_zero,show ex (Real.log Y) 0=1 by simp [ex],one_mul] using! hd.deriv

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Complex MeasureTheory Filter

variable {X Y t r : ℝ} {L : ℂ → ℂ}

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def freq (X : ℝ) (n : ℕ) := Real.log (X/n)
def vec (X t : ℝ) (n : ℕ) (y : ℝ) := coeff χ t n * kernel (ex (freq X n)) (pt 1 y)
def piece (X Y t : ℝ) (n : ℕ) := coeff χ t n * vert (kernel (ex (freq Y n))) 1 (far X)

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
    vec χ X t n y = ex (Real.log X) (pt 1 y) * lineTerm χ (t+y) n / pt 1 y^2 := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,vec,coeff,lineTerm]
  rw [vec,kernel,freq_exp hx y h,lineTerm,coeff,coeff,phase_add]
  ring

lemma vec_bound (hx : 0 < X) (t y : ℝ) (n : ℕ) :
    ‖vec χ X t n y‖ ≤ X*sqB n := by
  rw [vec_eq χ hx,norm_div,norm_mul,norm_ex,pt_re,mul_one,Real.exp_log hx,
    norm_pow,norm_pt]
  apply (div_le_self (by positivity) (by nlinarith [sq_nonneg y])).trans
  exact mul_le_mul_of_nonneg_left (term_bound χ _ _) hx.le

lemma vec_cts (X t : ℝ) (n : ℕ) : Continuous (vec χ X t n) := by
  have he : Continuous (pt 1) := by unfold pt; fun_prop
  unfold vec kernel ex
  exact continuous_const.mul
    ((continuous_const.mul he).cexp.div (he.pow _) (fun y => pow_ne_zero _ (pt_x one_ne_zero y)))

variable [NeZero q] {χ : DirichletCharacter ℂ q}

lemma Data.vec_sum (d : Data X t r) (h : Branch χ L) (hy0 : 0 < Y)
    {y : ℝ} (hy : y ∈ Set.Ioc (-far X) (far X)) :
    HasSum (fun n => vec χ Y t n y) (kernel (flow L Y t) (pt 1 y)) := by
  have hp : 0 < t+y := by
    have hh := hy.1
    unfold far at hh
    nlinarith [d.tl,d.X2]
  have he : pt 1 t + pt 1 y = pt 2 (t+y) := by unfold pt; push_cast; ring
  rw [kernel,flow,he,h.normal _ hp]
  exact (((line_sum χ (t+y)).mul_left (ex (Real.log Y) (pt 1 y))).div_const
    (pt 1 y^2)).congr_fun (vec_eq χ hy0 t y)

lemma Data.vert_sum (d : Data X t r) (h : Branch χ L) (hy0 : 0 < Y) :
    HasSum (piece χ X Y t) (vert (kernel (flow L Y t)) 1 (far X)) := by
  let W := Set.Ioc (-far X) (far X)
  have hv : volume W ≠ ⊤ := by unfold W; rw [Real.volume_Ioc]; finiteness
  have hh : HasSum (fun n => ∫ y in W, vec χ Y t n y)
      (∫ y in W, kernel (flow L Y t) (pt 1 y)) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ:=volume.restrict W) (F:=vec χ Y t) (fun n _ => Y*sqB n)
    · exact fun n => (vec_cts χ Y t n).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun y => vec_bound χ hy0 _ _ n
    · exact Eventually.of_forall fun _ => sqB_sum.mul_left Y
    · exact integrableOn_const hv
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun _ hy => d.vec_sum h hy0 hy
  have hs : -far X ≤ far X := by linarith [d.fp]
  rw [vert,intervalIntegral.integral_of_le hs]
  apply hh.congr_fun
  intro n
  rw [piece,vert,← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hs]
  rfl

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Complex Finset

variable {X Y t r : ℝ} {L : ℂ → ℂ} {K n q : ℕ} (χ : DirichletCharacter ℂ q)

def tap (Y : ℝ) (n : ℕ) := max 0 (Real.log (Y/n))

def P (K : ℕ) (t Y : ℝ) := ∑ n ∈ Icc 2 K, coeff χ t n * (tap Y n:ℂ)

lemma tap_lo {n : ℕ} (hn : 0 < (n:ℝ)) (he : (n:ℝ) ≤ Y) :
    tap Y n = Real.log Y-Real.log n := by
  rw [tap,max_eq_right (Real.log_nonneg ((one_le_div hn).mpr he)),
    Real.log_div (hn.trans_le he).ne' hn.ne']

lemma tap_hi {n : ℕ} (hn : 0 < (n:ℝ)) (hy : 0 ≤ Y) (he : Y ≤ (n:ℝ)) :
    tap Y n = 0 := max_eq_left (Real.log_nonpos (by positivity) ((div_le_one hn).mpr he))

lemma P_sum (K : ℕ) (t : ℝ) (hy : 0 ≤ Y) (he : Y ≤ (K:ℝ)) :
    HasSum (fun n => coeff χ t n*(tap Y n:ℂ)) (P χ K t Y) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [mem_Icc] at hn
  by_cases h : n ≤ 1
  · interval_cases n <;> simp [coeff,c_zero,c_one]
  have h1 : (K:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [tap_hi h0 hy (he.trans h1),Complex.ofReal_zero,mul_zero]

lemma Data.term_err (d : Data X t r) (e : Scale X Y r) (n : ℕ) :
    ‖piece χ X Y t n - 2*Real.pi*(coeff χ t n*(tap Y n:ℂ))‖ ≤ (12/X)*sqB n := by
  rcases n.eq_zero_or_pos with hn|hn
  · simp [hn,piece,coeff,sqB]
  have hx := d.xp
  have hy := e.yp
  rw [piece,mul_left_comm (2*(Real.pi:ℂ)),← mul_sub,norm_mul]
  apply (mul_le_mul (coeff_norm χ t n) (trunc (freq Y n) (far X) d.fp) (norm_nonneg _)
    (by positivity)).trans
  rw [freq,Real.exp_log (by positivity),sqB,far]
  calc
    _ ≤ 1/(n:ℝ)*(6*(X/n)/(X^2/2)) := by gcongr; exact e.high
    _ = _ := by field_simp; ring

def finalCost (r : ℝ) := (12*Z2+costS r)/(2*Real.pi)

lemma final_pos (hr : 0 < r) : 0 < finalCost r := by
  have := Z2_nn
  have := cost_pos hr
  unfold finalCost costS
  positivity

variable [NeZero q] {χ : DirichletCharacter ℂ q}

lemma Data.P_err (d : Data K t r) (e : Scale K Y r) (h : Branch χ L) :
    ‖vert (kernel (flow L Y t)) 1 (far K) - 2*Real.pi*P χ K t Y‖ ≤
      12*Z2*(K:ℝ)^(-r) := by
  have ht := ((d.vert_sum h e.yp).sub ((P_sum χ K t e.yp.le e.high).mul_left
    (2*(Real.pi:ℂ)))).norm_le_of_bounded
    (sqB_sum.hasSum.mul_left (12/(K:ℝ))) (Data.term_err χ d e)
  apply ht.trans
  have hp := d.xp
  have he : (K:ℝ)^(-(1:ℝ)) ≤ (K:ℝ)^(-r) :=
    Real.rpow_le_rpow_of_exponent_le d.x1 (by linarith [d.rs])
  rw [Real.rpow_neg hp.le,Real.rpow_one] at he
  refine le_trans (b:=12*Z2*(K:ℝ)⁻¹) (le_of_eq (by unfold Z2; ring)) ?_
  exact mul_le_mul_of_nonneg_left he (by have := Z2_nn; positivity)

lemma Data.complex_bound (d : Data K t r) (e : Scale K Y r) (h : Branch χ L)
    (hχ : χ.IsPrimitive) (hq : (q:ℝ) ≤ K) :
    ‖P χ K t Y - ((Real.log Y:ℂ)*L (pt 1 t) +
      deriv χ.LFunction (pt 1 t)/χ.LFunction (pt 1 t))‖ ≤ finalCost r*(K:ℝ)^(-r) := by
  rw [← d.flow_deriv h,finalCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  rw [show 2*Real.pi = ‖2*(Real.pi:ℂ)‖ by norm_num [abs_of_pos Real.pi_pos],← norm_mul,mul_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (vert (kernel (flow L Y t)) 1 (far K)) _).trans
  rw [norm_sub_rev (2*(Real.pi:ℂ)*P χ K t Y),add_mul]
  exact add_le_add (d.P_err e h) (d.shift e h hχ hq)

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset

structure Band (X Y δ v : ℝ) : Prop where
  X2 : 2 ≤ X
  δp : 0 < δ
  δs : δ < 1
  vl : δ ≤ v
  vh : v ≤ 1
  large : 4 ≤ X^δ
  eq : Y = X^v

variable {X Y δ v x : ℝ} {n K : ℕ}

lemma log2p : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma Band.xp (b : Band X Y δ v) : 0 < X := by linarith [b.X2]
lemma Band.vp (b : Band X Y δ v) : 0 < v := b.δp.trans_le b.vl
lemma Band.lx (b : Band X Y δ v) : 0 < Real.log X := Real.log_pos (by linarith [b.X2])
lemma Band.l2 (b : Band X Y δ v) : Real.log 2 ≤ Real.log X :=
  Real.log_le_log (by norm_num) b.X2
lemma Band.low (b : Band X Y δ v) : X^δ ≤ Y := by
  rw [b.eq]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.X2]) b.vl
lemma Band.high (b : Band X Y δ v) : Y ≤ X := by
  rw [b.eq]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by linarith [b.X2] : 1 ≤ X) b.vh
lemma Band.y4 (b : Band X Y δ v) : 4 ≤ Y := b.large.trans b.low
lemma Band.yp (b : Band X Y δ v) : 0 < Y := by linarith [b.y4]
lemma Band.ly (b : Band X Y δ v) : Real.log Y = v*Real.log X := by
  rw [b.eq,Real.log_rpow b.xp]
lemma Band.level (b : Band X Y δ v) : Scale X X (δ/8) := by
  exact ⟨by linarith [b.X2],by rw [show 8*(δ/8) = δ by ring]; linarith [b.low,b.high,b.xp],le_rfl⟩
lemma Band.mid (b : Band X Y δ v) : Scale X Y (δ/8) := by
  exact ⟨by linarith [b.y4],by rw [show 8*(δ/8) = δ by ring]; linarith [b.low,b.yp],b.high⟩
lemma Band.small (b : Band X Y δ v) : Scale X (Y/2) (δ/8) := by
  exact ⟨by linarith [b.y4],by rw [show 8*(δ/8) = δ by ring]; linarith [b.low],
    by linarith [b.high,b.yp]⟩

lemma Band.loglevel (b : Band X Y δ v) : 2*Real.log 2 ≤ δ*Real.log X := by
  have h := Real.log_le_log (by norm_num) b.large
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Real.log_rpow b.xp] at h
  exact_mod_cast h

lemma Band.loglower (b : Band X Y δ v) (hn : Y/2 ≤ x) : δ*Real.log X/2 ≤ Real.log x := by
  have hy := b.yp
  have h := Real.log_le_log (by positivity) hn
  rw [Real.log_div hy.ne' (by norm_num),b.ly] at h
  linarith [b.loglevel,mul_le_mul_of_nonneg_right b.vl b.lx.le]

def w (X : ℝ) (n : ℕ) := Real.log (X/n)/Real.log X

def sharp (X Y : ℝ) (n : ℕ) := if Y < (n:ℝ) then w X n else 0

def smooth (X Y v : ℝ) (n : ℕ) := (tap X n-tap Y n)/Real.log X -
  (1-v)/Real.log 2*(tap Y n-tap (Y/2) n)

lemma w_eq (hx : 0 < X) (hn : 0 < (n:ℝ)) : w X n = (Real.log X-Real.log n)/Real.log X :=
  by rw [w,Real.log_div hx.ne' hn.ne']

lemma Band.w_range (b : Band X Y δ v) (hn : 1 ≤ (n:ℝ)) (hle : (n:ℝ) ≤ X) :
    0 ≤ w X n ∧ w X n ≤ 1 := by
  have hp := zero_lt_one.trans_le hn
  rw [w_eq b.xp hp]
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hp hle)) b.lx.le,
    (div_le_one b.lx).mpr (sub_le_self _ (Real.log_nonneg hn))⟩

lemma Band.sm_hi (b : Band X Y δ v) (hl : Y < (n:ℝ)) (hh : (n:ℝ) ≤ X) :
    smooth X Y v n = w X n := by
  have hp := b.yp.trans hl
  rw [smooth,tap_lo hp hh,tap_hi hp b.yp.le hl.le,
    tap_hi hp (by linarith [b.yp]) (by linarith [b.yp]), w_eq b.xp hp]
  ring

lemma Band.sm_le (b : Band X Y δ v) (hp : 0 < (n:ℝ)) (hh : (n:ℝ) ≤ Y) :
    smooth X Y v n = 1-v-(1-v)/Real.log 2*(Real.log Y-Real.log n-tap (Y/2) n) := by
  rw [smooth,tap_lo hp (hh.trans b.high),tap_lo hp hh]
  congr 1
  rw [b.ly]
  field_simp [b.lx.ne']
  ring

lemma Band.sm_lo (b : Band X Y δ v) (hp : 0 < (n:ℝ)) (hh : (n:ℝ) ≤ Y/2) :
    smooth X Y v n = 0 := by
  rw [b.sm_le hp (by linarith [b.yp]),tap_lo hp hh,Real.log_div b.yp.ne' (by norm_num)]
  field_simp [log2p.ne']
  ring

lemma Band.sm_mid (b : Band X Y δ v) (hl : Y/2 < (n:ℝ)) (hh : (n:ℝ) ≤ Y) :
    |smooth X Y v n| ≤ 1 := by
  have hy := b.yp
  have hp : 0 < (n:ℝ) := by linarith
  rw [b.sm_le hp hh,tap_hi hp (by positivity) hl.le,sub_zero]
  have hc := Real.log_le_log (by positivity) hl.le
  rw [Real.log_div hy.ne' (by norm_num)] at hc
  have hp1 := div_nonneg (sub_nonneg.mpr b.vh) log2p.le
  have hb := mul_le_mul_of_nonneg_left (show Real.log Y-Real.log n ≤ Real.log 2 by linarith) hp1
  rw [div_mul_cancel₀ _ log2p.ne'] at hb
  have ha := mul_nonneg hp1 (sub_nonneg.mpr (Real.log_le_log hp hh))
  exact abs_le.mpr ⟨by linarith,by linarith [b.vp]⟩

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset

variable {X Y δ t v D : ℝ} {q K : ℕ} (χ : DirichletCharacter ℂ q)

def smoothSum (K : ℕ) (t Y v : ℝ) :=
  ∑ n ∈ Icc 2 K, coeff χ t n * (smooth K Y v n:ℂ)

lemma smoothSum_eq (K : ℕ) (t Y v : ℝ) :
    smoothSum χ K t Y v = (P χ K t K-P χ K t Y)/(Real.log K:ℂ) -
      (1-v)/(Real.log 2:ℂ)*(P χ K t Y-P χ K t (Y/2)) := by
  rw [smoothSum,P,P,P,← sum_sub_distrib,sum_div,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold smooth
  push_cast
  ring

lemma Band.cancel (b : Band X Y δ v) (A B C U V : ℂ) :
    (A-B)/(Real.log X:ℂ)-(1-v)/(Real.log 2:ℂ)*(B-C) =
    ((A-((Real.log X:ℂ)*U+V))-(B-((Real.log Y:ℂ)*U+V)))/(Real.log X:ℂ) -
      (1-v)/(Real.log 2:ℂ)*((B-((Real.log Y:ℂ)*U+V))-
      (C-((Real.log (Y/2):ℂ)*U+V))) := by
  rw [Real.log_div b.yp.ne' (by norm_num),b.ly]
  push_cast
  have h2 : (Real.log 2:ℂ) ≠ 0 := by exact_mod_cast log2p.ne'
  have hx : (Real.log X:ℂ) ≠ 0 := by exact_mod_cast b.lx.ne'
  field_simp
  ring

lemma Band.combo (b : Band X Y δ v) {A B C : ℂ} (ha : ‖A‖ ≤ D)
    (hb : ‖B‖ ≤ D) (hc : ‖C‖ ≤ D) :
    ‖(A-B)/(Real.log X:ℂ)-(1-v)/(Real.log 2:ℂ)*(B-C)‖ ≤ 4*D/Real.log 2 := by
  have hp := (norm_nonneg A).trans ha
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_mul,norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos b.lx,abs_of_pos log2p,abs_of_nonneg (sub_nonneg.mpr b.vh)]
  have hab := (norm_sub_le A B).trans (add_le_add ha hb)
  have hbc := (norm_sub_le B C).trans (add_le_add hb hc)
  calc
    _ ≤ (D+D)/Real.log 2+1/Real.log 2*(D+D) := by
      have := log2p
      gcongr
      · exact b.X2
      · linarith [b.vp]
    _ = _ := by ring

def cc (δ : ℝ) := 4*finalCost (δ/8)/Real.log 2

variable [NeZero q] {χ : DirichletCharacter ℂ q}

lemma Band.smooth_bound (b : Band K Y δ v) (rh : Hyp) (d : Data K t (δ/8))
    (hχ : χ.IsPrimitive) (hq : q ≤ K) :
    ‖smoothSum χ K t Y v‖ ≤ cc δ*(K:ℝ)^(-(δ/8)) := by
  obtain ⟨L,h⟩ := exists_branch rh hχ
  have hq' : (q:ℝ) ≤ K := by exact_mod_cast hq
  rw [smoothSum_eq,b.cancel _ _ _ (L (pt 1 t)) (deriv χ.LFunction (pt 1 t)/χ.LFunction (pt 1 t))]
  exact (b.combo (d.complex_bound b.level h hχ hq')
    (d.complex_bound b.mid h hχ hq') (d.complex_bound b.small h hχ hq')).trans
    (le_of_eq (by unfold cc; ring))

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset ArithmeticFunction

variable {X Y δ t v : ℝ} {n K q : ℕ} (χ : DirichletCharacter ℂ q)

def sharpSum (K : ℕ) (t Y : ℝ) := ∑ n ∈ Icc 2 K, coeff χ t n*(sharp K Y n:ℂ)

def edge (Y : ℝ) (n : ℕ) := if (n:ℝ) ≤ Y then vonMangoldt n else 0

lemma edge_sum (K : ℕ) (hy : 0 < Y) : ∑ n ∈ Icc 2 K, edge Y n ≤ (Real.log 4+4)*Y := by
  unfold edge
  rw [← sum_filter]
  apply le_trans _ (Chebyshev.psi_le_const_mul_self hy.le)
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn,hy'⟩ := mem_filter.mp hn
    obtain ⟨h1,_⟩ := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨by omega,Nat.le_floor hy'⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

lemma two_mem {n K : ℕ} (hn : n ∈ Icc 2 K) : 1 < (n:ℝ) ∧ (n:ℝ) ≤ K := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  exact ⟨by exact_mod_cast (show 1 < n by omega),Nat.cast_le.mpr hb⟩

lemma Band.point_bound (b : Band K Y δ v) (t : ℝ) (hn : n ∈ Icc 2 K) :
    ‖coeff χ t n*(sharp K Y n:ℂ) - coeff χ t n*(smooth K Y v n:ℂ)‖ ≤
      4*edge Y n/(δ*Real.log K*Y) := by
  obtain ⟨h1,h2⟩ := two_mem hn
  have hp := zero_lt_one.trans h1
  have hl := b.lx
  have hy := b.yp
  have hd := b.δp
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,sharp,edge]
  by_cases ht : Y < (n:ℝ)
  · rw [ite_eq_left ht,ite_eq_right ht.not_ge,b.sm_hi ht h2,sub_self]
    simp
  · have h := le_of_not_gt ht
    rw [ite_eq_right ht,ite_eq_left h,zero_sub,abs_neg]
    by_cases hs : (n:ℝ) ≤ Y/2
    · rw [b.sm_lo hp hs,abs_zero,mul_zero]
      have : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      positivity
    have h3 := lt_of_not_ge hs
    apply (mul_le_of_le_one_right (norm_nonneg _) (b.sm_mid h3 h)).trans
    apply (coeff_c χ t n).trans
    rw [c,div_div]
    have hnlog := Real.log_pos h1
    have hb := mul_le_mul (b.loglower h3.le) h3.le (by positivity) hnlog.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    nlinarith only [mul_le_mul_of_nonneg_left hb hΛ]

def edgeCost (δ : ℝ) := 4*(Real.log 4+4)/δ

lemma Band.sharpSum_error (b : Band K Y δ v) (t : ℝ) :
    ‖sharpSum χ K t Y - smoothSum χ K t Y v‖ ≤ edgeCost δ/Real.log K := by
  rw [sharpSum,smoothSum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n hn => Band.point_bound χ b t hn)).trans
  rw [← sum_div,← mul_sum]
  have hd := b.δp
  have hl := b.lx
  have hy := b.yp
  calc
    _ ≤ 4*((Real.log 4+4)*Y)/(δ*Real.log K*Y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (edge_sum K hy) (by norm_num))
        (by positivity)
    _ = _ := by unfold edgeCost; field_simp

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset ArithmeticFunction

variable {Y δ t v : ℝ} {n K q : ℕ} (χ : DirichletCharacter ℂ q)

def np (n : ℕ) := (if n.Prime then 0 else vonMangoldt n)/(n:ℝ)

def npTotal := ∑' n : ℕ, np n

lemma np_nn (n : ℕ) : 0 ≤ np n := by
  have : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  unfold np
  split_ifs <;> positivity

lemma np_sum : Summable np := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)).congr ?_
  intro n
  have h : (n:ZMod 1) = 0 := Subsingleton.elim _ _
  simp [np,vonMangoldt.residueClass,h]

def primes (K : ℕ) (Y : ℝ) := (Icc 2 K).filter fun (n : ℕ) => n.Prime ∧ Y < (n:ℝ)

def primeSum (K : ℕ) (t Y : ℝ) :=
  ∑ n ∈ primes K Y, coeff χ t n*(w K n:ℂ)

lemma Band.nonprime (b : Band K Y δ v) (t : ℝ) (hn : n ∈ Icc 2 K) :
    ‖coeff χ t n*(sharp K Y n:ℂ) -
       (if n.Prime ∧ Y < (n:ℝ) then coeff χ t n*(w K n:ℂ) else 0)‖ ≤
      np n/(δ*Real.log K) := by
  obtain ⟨h1,h2⟩ := two_mem hn
  have hn0 := zero_lt_one.trans h1
  have hd := b.δp
  have hl := b.lx
  have hnp := np_nn n
  by_cases hy : Y < (n:ℝ)
  · by_cases hp : n.Prime
    · rw [ite_eq_left ⟨hp,hy⟩,sharp,ite_eq_left hy,sub_self,norm_zero]
      positivity
    rw [ite_eq_right (by tauto),sharp,ite_eq_left hy,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨hw,hw'⟩ := b.w_range h1.le h2
    rw [abs_of_nonneg hw]
    apply (mul_le_of_le_one_right (norm_nonneg _) hw').trans
    apply (coeff_c χ _ _).trans
    rw [c,np,ite_eq_right hp,div_div,div_div,mul_comm (Real.log n)]
    apply div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
    apply mul_le_mul_of_nonneg_left _ hn0.le
    have h := Real.log_le_log b.yp hy.le
    rw [b.ly] at h
    exact (mul_le_mul_of_nonneg_right b.vl hl.le).trans h
  rw [ite_eq_right (by tauto),sharp,ite_eq_right hy,Complex.ofReal_zero,mul_zero,sub_self,norm_zero]
  positivity

lemma Band.np_error (b : Band K Y δ v) (t : ℝ) :
    ‖sharpSum χ K t Y - primeSum χ K t Y‖ ≤ (npTotal/δ)/Real.log K := by
  rw [sharpSum,primeSum,primes,sum_filter,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n hn => Band.nonprime χ b t hn)).trans
  rw [← sum_div,div_div]
  exact div_le_div_of_nonneg_right (np_sum.sum_le_tsum _ (fun n _ => np_nn n))
    (mul_nonneg b.δp.le b.lx.le)

def primeCost (δ : ℝ) := npTotal/δ+edgeCost δ

variable [NeZero q] {χ : DirichletCharacter ℂ q}

lemma Band.prime_bound (b : Band K Y δ v) (rh : Hyp) (d : Data K t (δ/8))
    (hχ : χ.IsPrimitive) (hq : q ≤ K) :
    ‖primeSum χ K t Y‖ ≤ primeCost δ/Real.log K + cc δ*(K:ℝ)^(-(δ/8)) := by
  have h := norm_le_norm_sub_add (primeSum χ K t Y) (sharpSum χ K t Y)
  rw [norm_sub_rev] at h
  rw [primeCost,add_div,add_assoc]
  exact h.trans (add_le_add (Band.np_error χ b t)
    ((norm_le_norm_sub_add _ _).trans (add_le_add (Band.sharpSum_error χ b t)
       (b.smooth_bound rh d hχ hq))))

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset Complex
open scoped ComplexConjugate

variable {K n q : ℕ} {δ v Y : ℝ}

lemma prime_info (hn : n ∈ primes K Y) :
    1 < (n:ℝ) ∧ (n:ℝ) ≤ K ∧ n.Prime ∧ Y < (n:ℝ) := by
  obtain ⟨h,hp⟩ := mem_filter.mp hn
  exact ⟨(two_mem h).1,(two_mem h).2,hp⟩

def badPrimes (K q : ℕ) (Y : ℝ) := (primes K Y).filter fun p => p ∣ q

lemma Band.badCount (b : Band K Y δ v) [NeZero q] (hq : q ≤ K) :
    ((badPrimes K q Y).card:ℝ) ≤ 1/δ := by
  let S := badPrimes K q Y
  have hsub : S ⊆ q.primeFactors := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    exact Nat.mem_primeFactors.mpr ⟨(prime_info h).2.2.1,h',NeZero.ne q⟩
  have hp (n : ℕ) (hn : n ∈ S) : 0 < n :=
    (Nat.mem_primeFactors.mp (hsub hn)).1.pos
  have hpr : 0 < ∏ n ∈ S, n := prod_pos hp
  have hprod := (prod_dvd_prod_of_subset S q.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd q)
  have hmax : ∏ n ∈ S, n ≤ K := (Nat.le_of_dvd (NeZero.pos q) hprod).trans hq
  have hmax' : ∏ n ∈ S, (n:ℝ) ≤ K := by rw [← Nat.cast_prod]; exact_mod_cast hmax
  have hpr' : 0 < ∏ n ∈ S, (n:ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hpr
  have hlog := Real.log_le_log hpr' hmax'
  rw [Real.log_prod (fun n hn => by exact_mod_cast (hp n hn).ne')] at hlog
  have hsum : ∑ _ ∈ S, δ*Real.log K ≤ Real.log K := by
    apply le_trans _ hlog
    refine sum_le_sum fun n hn => ?_
    have hm := (prime_info (mem_filter.mp hn).1).2.2.2
    have hn' := Real.log_le_log b.yp hm.le
    rw [b.ly] at hn'
    exact (mul_le_mul_of_nonneg_right b.vl b.lx.le).trans hn'
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hsum
  apply (le_div_iff₀ b.δp).mpr
  exact (mul_le_mul_iff_left₀ b.lx).mp (by simpa only [one_mul] using hsum)

variable (χ : DirichletCharacter ℂ q)

def osc (t : ℝ) (n : ℕ) := exp (I*(↑(t*Real.log n):ℂ))

lemma osc_norm (t : ℝ) (n : ℕ) : ‖osc t n‖ = 1 := by
  rw [osc,mul_comm,Complex.norm_exp_ofReal_mul_I]

lemma osc_phase (t : ℝ) (n : ℕ) : conj (osc t n) = phase t n := by
  rw [osc,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,phase]
  congr 1
  push_cast
  ring

lemma primeRe [NeZero q] (K : ℕ) (t : ℝ) (hp : n.Prime) :
    (coeff χ⁻¹ t n*(w K n:ℂ)).re =
      (w K n/(n:ℝ))*(χ n*osc t n).re := by
  have hn : 1 < (n:ℝ) := by exact_mod_cast hp.one_lt
  have hc : c n = 1 := by
    rw [c,ArithmeticFunction.vonMangoldt_apply_prime hp,div_self (Real.log_pos hn).ne']
  have hχ : χ⁻¹ n = conj (χ n) := (MulChar.star_apply' χ _).symm
  rw [coeff,hχ,hc,Complex.ofReal_one,mul_one,← osc_phase,← map_mul,
    show (n:ℂ)=↑(n:ℝ) by norm_cast,Complex.mul_re,Complex.div_ofReal_re,
    Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

def patched (u : ℕ → ℂ) (n : ℕ) := if n ∣ q then u n else χ n

lemma patched_norm (u : ℕ → ℂ) (hu : ∀ p : ℕ, p.Prime → ‖u p‖ = 1)
    (hp : n.Prime) : ‖patched χ u n‖ = 1 := by
  unfold patched
  split_ifs with hd
  · exact hu _ hp
  · have h := (ZMod.isUnit_iff_coprime n q).mpr (hp.coprime_iff_not_dvd.mpr hd)
    exact χ.unit_norm_eq_one h.unit

lemma dist_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖1-z‖^2 = 2-2*z.re := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hz,norm_one,one_mul,Complex.conj_re]
  ring

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset

variable {K n q : ℕ} {δ v t Y : ℝ} [NeZero q] (χ : DirichletCharacter ℂ q)

def distTerm (K : ℕ) (u : ℕ → ℂ) (t : ℝ) (n : ℕ) :=
  Real.log ((K:ℝ)/n) * ‖1-patched χ u n*osc t n‖^2 / (n*Real.log K)

def distance (K : ℕ) (u : ℕ → ℂ) (t Y : ℝ) :=
  ∑ n ∈ primes K Y, distTerm χ K u t n

def mass (K : ℕ) (Y : ℝ) := ∑ n ∈ primes K Y, w K n/(n:ℝ)

lemma Band.dist_term (b : Band K Y δ v) {u : ℕ → ℂ} (hu : ∀ p : ℕ, p.Prime → ‖u p‖ = 1)
    (t : ℝ) (hn : n ∈ primes K Y) :
    |distTerm χ K u t n-2*(w K n/(n:ℝ) - (coeff χ⁻¹ t n*(w K n:ℂ)).re)| ≤
      if n ∣ q then 2/Y else 0 := by
  obtain ⟨h1,h2,hp,h3⟩ := prime_info hn
  have hv : ‖patched χ u n*osc t n‖ = 1 := by
    rw [norm_mul,patched_norm χ u hu hp,osc_norm,mul_one]
  have he : distTerm χ K u t n-2*(w K n/(n:ℝ)-(coeff χ⁻¹ t n*(w K n:ℂ)).re) =
      2*(w K n/(n:ℝ))*((χ n*osc t n).re-(patched χ u n*osc t n).re) := by
    rw [distTerm,dist_sq hv,primeRe χ K t hp,w]
    ring
  rw [he]
  by_cases hd : n ∣ q
  · have hχ : χ n = 0 := χ.map_nonunit (by rw [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd]; tauto)
    obtain ⟨hw,hw'⟩ := b.w_range h1.le h2
    have hy := b.yp
    rw [ite_eq_left hd,hχ,zero_mul,Complex.zero_re,zero_sub,abs_mul,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2*(w K n/(n:ℝ)))]
    apply (mul_le_of_le_one_right (by positivity) ((Complex.abs_re_le_norm _).trans hv.le)).trans
    rw [← mul_div_assoc]
    exact div_le_div₀ (by norm_num) (mul_le_of_le_one_right (by norm_num) hw') hy h3.le
  rw [ite_eq_right hd,patched,ite_eq_right hd,sub_self,mul_zero,abs_zero]

lemma Band.dist_err (b : Band K Y δ v) (hq : q ≤ K) {u : ℕ → ℂ}
    (hu : ∀ p : ℕ, p.Prime → ‖u p‖ = 1) (t : ℝ) :
    |distance χ K u t Y-2*(mass K Y-(primeSum χ⁻¹ K t Y).re)| ≤ (2/δ)/(K:ℝ)^δ := by
  rw [distance,mass,primeSum,Complex.re_sum,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun n hn => Band.dist_term χ b hu t hn)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hd := b.δp
  have hy := b.yp
  have hx := b.xp
  calc
    _ ≤ (1/δ)*(2/Y) := mul_le_mul_of_nonneg_right (b.badCount hq) (by positivity)
    _ = (2/δ)/Y := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) b.low

def distCost (X δ : ℝ) := (2/δ)/X^δ + 2*(primeCost δ/Real.log X+cc δ*X^(-(δ/8)))

variable {χ : DirichletCharacter ℂ q}

lemma Band.dist_bound (b : Band K Y δ v) (rh : Hyp) (d : Data K t (δ/8))
    (hχ : χ.IsPrimitive) (hq : q ≤ K) {u : ℕ → ℂ} (hu : ∀ p : ℕ, p.Prime → ‖u p‖ = 1) :
    |distance χ K u t Y-2*mass K Y| ≤ distCost K δ := by
  have h := (Complex.abs_re_le_norm _).trans (b.prime_bound rh d hχ.inv hq)
  have he := Band.dist_err χ b hq hu t
  unfold distCost
  rw [abs_le] at he h ⊢
  constructor <;> linarith

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset

variable {K n m j : ℕ} {X Y x y δ v : ℝ}

def W (X x : ℝ) := (1/Real.log x-1/Real.log X)/x

def G (X x : ℝ) := Real.log (Real.log x)-Real.log x/Real.log X

def mainVal (v : ℝ) := -Real.log v-(1-v)

def unweighted (X : ℝ) (m j : ℕ) := ∑ n ∈ Ioc m j, W X n

lemma W_zero (X : ℝ) : W X X = 0 := by simp [W]

lemma W_nn (hx : 1 < x) (h : x ≤ X) : 0 ≤ W X x := by
  exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (Real.log_pos hx)
    (Real.log_le_log (zero_lt_one.trans hx) h))) (zero_le_one.trans hx.le)

lemma W_mono (hx : 1 < x) (hxy : x ≤ y) (h : y ≤ X) : W X y ≤ W X x := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  exact div_le_div₀ (sub_nonneg.mpr (one_div_le_one_div_of_le hl (Real.log_le_log hp (hxy.trans h))))
    (sub_le_sub (one_div_le_one_div_of_le hl (Real.log_le_log hp hxy)) le_rfl) hp hxy

lemma G_deriv (X : ℝ) (hx : 1 < x) : HasDerivAt (G X) (W X x) x := by
  have h := Real.hasDerivAt_log (zero_lt_one.trans hx).ne'
  convert (h.log (Real.log_pos hx).ne').sub (h.div_const (Real.log X)) using 1
  · rfl
  unfold W
  ring

lemma G_interval (hx : 1 < x) (hxy : x ≤ y) (h : y ≤ X) :
    W X y*(y-x) ≤ G X y-G X x ∧ G X y-G X x ≤ W X x*(y-x) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have hc : ContinuousOn (G X) (Set.Icc x y) :=
    fun z hz => (G_deriv X (hx.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (G X) (W X) hlt hc
    (fun z hz => G_deriv X (hx.trans hz.1))
  rw [← (eq_div_iff (sub_pos.mpr hlt).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (W_mono (hx.trans hz.1) hz.2.le h) (sub_nonneg.mpr hlt.le),
    mul_le_mul_of_nonneg_right (W_mono hx hz.1.le (hz.2.le.trans h)) (sub_nonneg.mpr hlt.le)⟩

lemma rectangle_rule (hm : 1 < (m:ℝ)) (hmj : m ≤ j) (hj : (j:ℝ) ≤ X) :
    G X j-G X m-W X m+W X j ≤ unweighted X m j ∧ unweighted X m j ≤ G X j-G X m := by
  induction j,hmj using Nat.le_induction with
  | base => simp [unweighted]
  | succ j hmj ih =>
    have hmj' : (m:ℝ) ≤ j := Nat.cast_le.mpr hmj
    have hj' : (j:ℝ) ≤ (↑(j+1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
    obtain ⟨ha,hb⟩ := ih (hj'.trans hj)
    obtain ⟨hc,hd⟩ := G_interval (hm.trans_le hmj') hj' hj
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one] at hc hd
    have he : unweighted X m (j+1) = unweighted X m j + W X (j+1:ℕ) :=
      sum_Ioc_succ_top hmj _
    rw [he]
    push_cast
    constructor <;> linarith

lemma Band.Gdiff (b : Band X Y δ v) : G X X-G X Y = mainVal v := by
  rw [G,G,b.ly,Real.log_mul b.vp.ne' b.lx.ne',div_self b.lx.ne',
    mul_div_cancel_right₀ _ b.lx.ne',mainVal]
  ring

lemma Band.val_max (b : Band X Y δ v) : mainVal v ≤ -Real.log δ := by
  unfold mainVal
  linarith [Real.log_le_log b.δp b.vl,b.vh]

lemma Band.floor_lower (b : Band X Y δ v) : Y/2 ≤ (⌊Y⌋₊:ℝ) :=
  by linarith [b.y4,Nat.lt_floor_add_one Y]
lemma Band.floor_big (b : Band X Y δ v) : 1 < (⌊Y⌋₊:ℝ) := by linarith [b.floor_lower,b.y4]
lemma Band.floor_le (b : Band K Y δ v) : ⌊Y⌋₊ ≤ K :=
  Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le b.yp.le).trans b.high)

lemma Band.bound_weight (b : Band X Y δ v) : (⌊Y⌋₊:ℝ)*W X ⌊Y⌋₊ ≤ 2/δ/Real.log X := by
  have hd := b.δp
  have hl := b.lx
  have hn := zero_lt_one.trans b.floor_big
  rw [W,mul_div_cancel₀ _ hn.ne']
  apply (sub_le_self _ (by positivity : 0 ≤ 1/Real.log X)).trans
  apply (one_div_le_one_div_of_le (by positivity) (b.loglower b.floor_lower)).trans
  exact le_of_eq (by ring)

lemma Band.unweighted_err (b : Band K Y δ v) :
    |unweighted K ⌊Y⌋₊ K-mainVal v| ≤ 2/δ/Real.log K := by
  have h := Nat.floor_le b.yp.le
  obtain ⟨ha,hb⟩ := rectangle_rule b.floor_big b.floor_le (le_refl (K:ℝ))
  obtain ⟨hc,hd⟩ := G_interval b.floor_big h b.high
  have hn := W_nn b.floor_big (h.trans b.high)
  have hz := mul_nonneg (W_nn (b.floor_big.trans_le h) b.high) (sub_nonneg.mpr h)
  have hm : W K ⌊Y⌋₊ ≤ 2/δ/Real.log K :=
    (le_mul_of_one_le_left hn b.floor_big.le).trans b.bound_weight
  have h1 := mul_le_of_le_one_right hn (show Y-(⌊Y⌋₊:ℝ) ≤ 1 by linarith [Nat.lt_floor_add_one Y])
  rw [W_zero] at ha
  rw [← b.Gdiff,abs_le]
  constructor <;> linarith

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Finset

variable {K m j : ℕ} {X Y η δ v : ℝ}

def primeLog (n : ℕ) := if n.Prime then Real.log n else 0
def thetaErr (n : ℕ) := Chebyshev.theta n - (n:ℝ)
def weightSum (X : ℝ) (m j : ℕ) := ∑ n ∈ Ioc m j, primeLog n*W X n

lemma theta_step (j : ℕ) : thetaErr (j+1)-thetaErr j = primeLog (j+1)-1 := by
  rw [thetaErr,thetaErr,Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast,
    sum_filter,sum_filter,sum_Ioc_succ_top (Nat.zero_le j),primeLog]
  push_cast
  ring

lemma Band.mass_eq (b : Band K Y δ v) :
    mass K Y = weightSum K ⌊Y⌋₊ K := by
  have hi : primes K Y = (Ioc ⌊Y⌋₊ K).filter fun n => n.Prime := by
    ext n
    simp only [primes,mem_filter,mem_Icc,mem_Ioc,Nat.floor_lt b.yp.le]
    exact ⟨fun h => ⟨⟨h.2.2,h.1.2⟩,h.2.1⟩,fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2,h.1.1⟩⟩
  rw [mass,weightSum,hi,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [primeLog]
  by_cases hp : n.Prime
  · have hn1 : 1 < (n:ℝ) := by exact_mod_cast hp.one_lt
    have hnp := zero_lt_one.trans hn1
    have hl := Real.log_pos hn1
    have hx := b.lx
    rw [ite_eq_left hp,ite_eq_left hp,w_eq b.xp hnp,W]
    field_simp
  rw [ite_eq_right hp,ite_eq_right hp,zero_mul]

lemma abel (hm : 1 < (m:ℝ)) (hmj : m ≤ j) (hj : (j:ℝ) ≤ X)
    (he : ∀ n : ℕ, m ≤ n → |thetaErr n| ≤ η*n) :
    |weightSum X m j-unweighted X m j-thetaErr j*W X j| ≤
      η*(2*m*W X m+unweighted X m j-j*W X j) := by
  induction j,hmj using Nat.le_induction with
  | base =>
    have hw := W_nn hm hj
    simp only [weightSum,unweighted,Ioc_self,sum_empty,sub_self,zero_sub,abs_neg,abs_mul,
      abs_of_nonneg hw,add_zero]
    exact (mul_le_mul_of_nonneg_right (he m le_rfl) hw).trans (le_of_eq (by ring))
  | succ j hmj ih =>
    have hmj' : (m:ℝ) ≤ j := Nat.cast_le.mpr hmj
    have hj' : (j:ℝ) ≤ (↑(j+1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
    have hw := sub_nonneg.mpr (W_mono (hm.trans_le hmj') hj' hj)
    have hb : |thetaErr j*(W X j-W X (j+1:ℕ))| ≤ η*j*(W X j-W X (j+1:ℕ)) := by
      rw [abs_mul,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right (he j hmj) hw
    have hs : weightSum X m (j+1) = weightSum X m j + primeLog (j+1)*W X (j+1:ℕ) :=
      sum_Ioc_succ_top hmj _
    have hu : unweighted X m (j+1) = unweighted X m j+W X (j+1:ℕ) :=
      sum_Ioc_succ_top hmj _
    have step : weightSum X m (j+1)-unweighted X m (j+1)-thetaErr (j+1)*W X (j+1:ℕ) =
        (weightSum X m j-unweighted X m j-thetaErr j*W X j)+
         thetaErr j*(W X j-W X (j+1:ℕ)) := by
      rw [hs,hu]
      linear_combination -W X (j+1:ℕ) * theta_step j
    rw [step,hu]
    apply (abs_add_le _ _).trans
    exact (add_le_add (ih (hj'.trans hj)) hb).trans (le_of_eq (by push_cast; ring))

def massCost (X δ η : ℝ) := 2/δ/Real.log X+η*(10/δ/Real.log X-Real.log δ)

lemma Band.mass_bound (b : Band K Y δ v) (hη : 0 ≤ η)
    (he : ∀ n : ℕ, ⌊Y⌋₊ ≤ n → |thetaErr n| ≤ η*n) :
    |mass K Y-mainVal v| ≤ massCost K δ η := by
  have h := abel b.floor_big b.floor_le (le_refl (K:ℝ)) he
  rw [W_zero,mul_zero,sub_zero,mul_zero,sub_zero] at h
  have ha := b.unweighted_err
  have hb := (abs_le.mp ha).2
  have hc : 2*(⌊Y⌋₊:ℝ)*W K ⌊Y⌋₊ + unweighted K ⌊Y⌋₊ K ≤
      10/δ/Real.log K-Real.log δ := by
    have hl := b.lx
    have hd := b.δp
    have ht : 0 ≤ 2/δ/Real.log K := by positivity
    linarith [b.bound_weight,b.val_max,
      show 10/δ/Real.log K = 5*(2/δ/Real.log K) by ring]
  rw [b.mass_eq,massCost,add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left hc hη)) ha)

end PrimeShift
end

noncomputable section
namespace PrimeShift
open Filter
open scoped Topology

variable {δ v η Y ε : ℝ} {K : ℕ}

lemma distCost_zero (hd : 0 < δ) :
    Tendsto (fun X : ℝ => distCost X δ) atTop (𝓝 0) := by
  have ha := (tendsto_const_nhds (x:=2/δ)).div_atTop (tendsto_rpow_atTop hd)
  have hb := (tendsto_const_nhds (x:=primeCost δ)).div_atTop Real.tendsto_log_atTop
  have hc := (tendsto_rpow_neg_atTop (show 0 < δ/8 by positivity)).const_mul (cc δ)
  simpa only [distCost,mul_zero,add_zero] using! ha.add ((hb.add hc).const_mul 2)

lemma massCost_lim (δ η : ℝ) :
    Tendsto (fun X : ℝ => massCost X δ η) atTop (𝓝 (η*(-Real.log δ))) := by
  have ha := (tendsto_const_nhds (x:=2/δ)).div_atTop Real.tendsto_log_atTop
  have hb := (tendsto_const_nhds (x:=10/δ)).div_atTop Real.tendsto_log_atTop
  simpa only [massCost,zero_sub,zero_add] using! ha.add ((hb.sub_const (Real.log δ)).const_mul η)

lemma theta_err_large (hη : 0 < η) :
    ∃ N : ℝ, ∀ n : ℕ, N ≤ n → |thetaErr n| ≤ η*n := by
  have he := (Metric.tendsto_nhds.mp Chebyshev.tendsto_theta_div_atTop) η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨max 1 N,fun n hn => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have hp := zero_lt_one.trans_le h1
  have hh := hN n h2
  rw [Real.dist_eq,← div_self hp.ne',← sub_div,abs_div,abs_of_pos hp] at hh
  exact ((div_lt_iff₀ hp).mp hh).le

lemma uniform (hd : 0 < δ) (hs : δ < 1) (hp : 0 < ε) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ K : ℕ, M ≤ K → ∀ v : ℝ, δ ≤ v → v ≤ 1 →
      Band K ((K:ℝ)^v) δ v ∧
      distCost K δ + 2*|mass K ((K:ℝ)^v)-mainVal v| ≤ ε := by
  have hl := Real.log_neg hd hs
  let η := ε/(4*(1-Real.log δ))
  have hη : 0 < η := div_pos hp (by linarith)
  have hlim : 0+2*(η*(-Real.log δ)) < ε := by
    have he : η*(4*(1-Real.log δ)) = ε := div_mul_cancel₀ _ (by linarith)
    nlinarith
  obtain ⟨N,hN⟩ := theta_err_large hη
  have hcost := (distCost_zero hd).add ((massCost_lim δ η).const_mul 2)
  have hev : ∀ᶠ K : ℕ in atTop, 2 ≤ K ∧ 4 ≤ (K:ℝ)^δ ∧ 2*N ≤ (K:ℝ)^δ ∧
      distCost K δ+2*massCost K δ η < ε := by
    have hpow := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact (eventually_ge_atTop 2).and ((hpow.eventually (eventually_ge_atTop 4)).and
      ((hpow.eventually (eventually_ge_atTop (2*N))).and
        ((hcost.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hlim))))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hev
  refine ⟨M,(hM M le_rfl).1,?_⟩
  intro K hK v hv hv'
  obtain ⟨h2,h4,hnt,hc⟩ := hM K hK
  have b : Band K ((K:ℝ)^v) δ v := ⟨by exact_mod_cast h2,hd,hs,hv,hv',h4,rfl⟩
  refine ⟨b,?_⟩
  apply le_trans _ hc.le
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply b.mass_bound hη.le
  intro n hn
  exact hN n (by linarith [b.floor_lower,b.low, (Nat.cast_le (α:=ℝ)).mpr hn])

end PrimeShift
end

theorem Conjectures.TriangleLogSaving.Am115 : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

(∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ), χ.IsPrimitive →
 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
∀ δ ε : ℝ, 0 < δ → δ < 1 → 0 < ε →
 ∃ M : ℕ, 2 ≤ M ∧ ∀ (K q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
 (u : ℕ → ℂ) (t v : ℝ), M ≤ K → q ≤ K → χ.IsPrimitive →
 (∀ p : ℕ, p.Prime → ‖u p‖ = 1) →
 (K:ℝ)^2 ≤ t → t ≤ 10*(K:ℝ)^2 → δ ≤ v → v ≤ 1 →
 let I : Finset ℕ := (Finset.Icc (2:ℕ) K).filter fun (p : ℕ) => p.Prime ∧ (K:ℝ)^v < p
 let f := fun p : ℕ => if p ∣ q then u p else χ (p:ZMod q)
 let D := ∑ p ∈ I, Real.log ((K:ℝ)/p) * ‖1-f p*e (t*Real.log p)‖^2 / (p*Real.log K)
 |D-2*(-Real.log v-(1-v))| ≤ ε
) := by
  dsimp only
  intro rh δ ε hd hs hp
  obtain ⟨M,h2,hM⟩ := PrimeShift.uniform hd hs hp
  refine ⟨M,h2,?_⟩
  intro K q _ χ u t v hK hq hχ hu ht ht' hv hv'
  obtain ⟨b,hb⟩ := hM K hK v hv hv'
  have d : PrimeShift.Data K t (δ/8) := ⟨b.X2,ht,ht',by linarith,by linarith⟩
  have he := b.dist_bound rh d hχ hq hu
  change |PrimeShift.distance χ K u t ((K:ℝ)^v)-2*PrimeShift.mainVal v| ≤ ε
  apply le_trans _ hb
  apply (abs_sub_le _ (2*PrimeShift.mass K ((K:ℝ)^v)) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add he le_rfl

