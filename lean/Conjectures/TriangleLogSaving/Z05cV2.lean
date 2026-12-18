import Mathlib
import Conjectures.TriangleLogSaving.SD3
import Conjectures.TriangleLogSaving.Z05bV2
import Conjectures.TriangleLogSaving.Z084V2

/- A spectral square partition with weighted removal of the high cut.
   Low frequencies use the verified Z05bV2 error budget and Z084V2
   unit-window bounds. High frequencies are compared to the complete
   exponentially smoothed explicit formula from the verified SD3. The
   6th-order Fourier decay permits a gap of sqrt T after trimming both
   edges; a positive quadratic completion then removes the damping. -/
section
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Patch5

def atten (U y : ℝ) := Real.exp (-|y|/U)

lemma pickU (T : ℝ) (hT : 1 ≤ T) :
    ∃ X : ℕ, 3 ≤ X ∧ 2*T ≤ (X:ℝ)^4 ∧ (X:ℝ)^4 ≤ 256*T := by
  let r := T^(1/4:ℝ)
  have hT0 : 0 ≤ T := by linarith
  have hr : 1 ≤ r := Real.one_le_rpow hT (by norm_num)
  have hr4 : r^4 = T := by
    unfold r
    rw [← Real.rpow_mul_natCast hT0]
    norm_num
  have h1 : 2*r ≤ (⌈2*r⌉₊:ℝ) := Nat.le_ceil _
  have h2 : (⌈2*r⌉₊:ℝ) < 2*r+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨⌈2*r⌉₊+1, ?_, ?_, ?_⟩
  · have h3 : (2:ℝ) ≤ (⌈2*r⌉₊:ℝ) := by linarith
    have : 2 ≤ ⌈2*r⌉₊ := by exact_mod_cast h3
    omega
  · push_cast
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2*r) (by linarith : 2*r ≤ (⌈2*r⌉₊:ℝ)+1) 4
    nlinarith
  · push_cast
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (⌈2*r⌉₊:ℝ)+1)
        (by linarith : (⌈2*r⌉₊:ℝ)+1 ≤ 4*r) 4
    nlinarith

lemma atten_half {U T y : ℝ} (hU : 0 < U) (hT : 2*T ≤ U) (hy : |y| ≤ T) :
    1/2 ≤ atten U y := by
  apply le_trans _ (Real.add_one_le_exp _)
  have h : -(1/2:ℝ) ≤ -|y|/U := (le_div_iff₀ hU).2 (by linarith)
  linarith

lemma atten_one {U : ℝ} (hU : 0 < U) (y : ℝ) : atten U y ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (abs_nonneg y)) hU.le)

lemma atten_sub_aux {U y z : ℝ} (hU : 0 < U) :
    atten U y - atten U z ≤ |y-z|/U := by
  have hh : -(|y-z|/U) ≤ -|z|/U - -|y|/U := by
    rw [← sub_div, ← neg_div]
    apply (div_le_div_iff_of_pos_right hU).2
    have h := abs_add_le (z-y) y
    rw [sub_add_cancel, abs_sub_comm z y] at h
    linarith
  have ht : 1 - |y-z|/U ≤ Real.exp (-|z|/U - -|y|/U) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  rw [Real.exp_sub] at ht
  change 1 - |y-z|/U ≤ atten U z / atten U y at ht
  have hy : 0 < atten U y := Real.exp_pos _
  have hmul := (le_div_iff₀ hy).1 ht
  nlinarith [mul_le_mul_of_nonneg_left (atten_one hU y) (show 0 ≤ |y-z|/U by positivity)]

lemma atten_sq {U : ℝ} (hU : 0 < U) (y z : ℝ) :
    (atten U y - atten U z)^2 ≤ (y-z)^2/U^2 := by
  have hr := atten_sub_aux (y:=z) (z:=y) hU
  rw [abs_sub_comm z y] at hr
  have h : |atten U y - atten U z| ≤ |y-z|/U :=
    abs_le.mpr ⟨by linarith, atten_sub_aux hU⟩
  simpa only [sq_abs, div_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

def remainder (a : ℝ) := Real.sqrt (a^2-1/16)

lemma split_sq {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    0 ≤ a*b-remainder a*remainder b-1/16 ∧
    a*b-remainder a*remainder b-1/16 ≤ (a-b)^2 := by
  have h1 : (remainder a)^2 = a^2-1/16 := Real.sq_sqrt (by nlinarith)
  have h2 : (remainder b)^2 = b^2-1/16 := Real.sq_sqrt (by nlinarith)
  have hr : 0 ≤ remainder a*remainder b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpos : 1/16 ≤ a*b-1/16 + remainder a*remainder b := by nlinarith
  have he : (a*b-remainder a*remainder b-1/16) * (a*b-1/16 + remainder a*remainder b) =
      (a-b)^2*(1/16) := by
    calc
      _ = (a*b-1/16)^2 - (remainder a)^2*(remainder b)^2 := by ring
      _ = _ := by rw [h1,h2]; ring
  have hh : 0 < a*b-1/16 + remainder a*remainder b := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ hh
    rw [zero_mul,he]
    positivity
  · apply le_of_mul_le_mul_right _ hh
    rw [he]
    exact mul_le_mul_of_nonneg_left hpos (sq_nonneg _)

end Patch5
end

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Patch5

def wave (L : ℝ) (S : Finset ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  ∑ y ∈ S, (a y:ℂ) * Complex.exp (Complex.I * (((L+t)*y:ℝ):ℂ))

def kernel (k : ℝ → ℝ) (L d : ℝ) :=
  ∫ t : ℝ, k t * Real.cos ((L+t)*d)

def Q (K : ℝ → ℝ) (S : Finset ℝ) (a : ℝ → ℝ) :=
  ∑ y ∈ S, ∑ z ∈ S, a y * a z * K (y-z)

structure Window (k : ℝ → ℝ) : Prop where
  cont : Continuous k
  supp : HasCompactSupport k
  nonneg : ∀ u : ℝ, 0 ≤ k u

structure Decay (K : ℝ → ℝ) (A : ℝ) : Prop where
  pos : 0 < A
  nonneg : ∀ (S : Finset ℝ) (a : ℝ → ℝ), 0 ≤ Q K S a
  bound : ∀ d : ℝ, |K d| ≤ A/(1+d^2)^3

lemma Decay.bound1 {K : ℝ → ℝ} {A : ℝ} (hk : Decay K A) (d : ℝ) : |K d| ≤ A/(1+d^2) := by
  apply (hk.bound d).trans
  apply div_le_div_of_nonneg_left hk.pos.le (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1 + d^2 by nlinarith) (show 1 ≤ 3 by decide)

lemma wave_cont (L : ℝ) (S : Finset ℝ) (a : ℝ → ℝ) : Continuous (wave L S a) := by
  unfold wave
  fun_prop

lemma wave_prod (v y z b c : ℝ) :
    (((b:ℂ) * Complex.exp (Complex.I * ((v*y:ℝ):ℂ))) *
       conj ((c:ℂ) * Complex.exp (Complex.I * ((v*z:ℝ):ℂ)))).re =
     b*c*Real.cos (v*(y-z)) := by
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul]
  have h : Complex.I * ((v*y:ℝ):ℂ) + -Complex.I * ((v*z:ℝ):ℂ) =
      ((v*(y-z):ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]

lemma wave_sq (L t : ℝ) (S : Finset ℝ) (a : ℝ → ℝ) :
    ‖wave L S a t‖^2 = ∑ y ∈ S, ∑ z ∈ S, a y * a z * Real.cos ((L+t)*(y-z)) := by
  calc
    _ = (wave L S a t * conj (wave L S a t)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    _ = _ := by
      unfold wave
      rw [map_sum,Finset.sum_mul,Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum,Complex.re_sum]
      exact Finset.sum_congr rfl fun z _ => wave_prod _ _ _ _ _

lemma wave_int {k : ℝ → ℝ} (hk : Window k) (L : ℝ) (S : Finset ℝ) (a : ℝ → ℝ) :
    Integrable (fun t : ℝ => k t * ‖wave L S a t‖^2) := by
  exact (hk.cont.mul ((wave_cont L S a).norm.pow 2)).integrable_of_hasCompactSupport hk.supp.mul_right

lemma quad_eq {k : ℝ → ℝ} (hk : Window k) (L : ℝ) (S : Finset ℝ) (a : ℝ → ℝ) :
    (∫ t : ℝ, k t * ‖wave L S a t‖^2) = Q (kernel k L) S a := by
  have hi : ∀ y z : ℝ,
      Integrable (fun t : ℝ => k t * (a y * a z * Real.cos ((L+t)*(y-z)))) := by
    intro y z
    exact (hk.cont.mul (show Continuous (fun t => a y * a z * Real.cos ((L+t)*(y-z))) by
      fun_prop)).integrable_of_hasCompactSupport hk.supp.mul_right
  simp only [wave_sq, Finset.mul_sum]
  rw [integral_finsetSum S (fun y _ => integrable_finsetSum S (fun z _ => hi y z))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum S (fun z _ => hi y z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold kernel
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

lemma quad_nonneg {k : ℝ → ℝ} (hk : Window k) (L : ℝ) (S : Finset ℝ) (a : ℝ → ℝ) :
    0 ≤ Q (kernel k L) S a := by
  rw [← quad_eq hk]
  exact integral_nonneg fun t => mul_nonneg (hk.nonneg _) (sq_nonneg _)

lemma quad_join {k : ℝ → ℝ} (hk : Window k) (L : ℝ)
    (S R : Finset ℝ) (a : ℝ → ℝ) (h : Disjoint S R) :
    Q (kernel k L) (S ∪ R) a ≤ 2 * (Q (kernel k L) S a + Q (kernel k L) R a) := by
  rw [← quad_eq hk, ← quad_eq hk, ← quad_eq hk, ← integral_add
      (wave_int hk _ _ _) (wave_int hk _ _ _), ← integral_const_mul]
  apply integral_mono (wave_int hk _ _ _) (((wave_int hk _ _ _).add (wave_int hk _ _ _)).const_mul 2)
  intro t
  have he : wave L (S ∪ R) a t = wave L S a t + wave L R a t := Finset.sum_union h
  simp only [Pi.add_apply, he]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (wave L S a t) (wave L R a t)) 2
  have h2 : ‖wave L S a t + wave L R a t‖^2 ≤ 2 * (‖wave L S a t‖^2 + ‖wave L R a t‖^2) := by
    nlinarith [sq_nonneg (‖wave L S a t‖ - ‖wave L R a t‖)]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (hk.nonneg t)]

end Patch5
end

open MeasureTheory
noncomputable section
namespace Patch5

def smooth (f : ℝ → ℝ) := ∀ n : ℕ, ContDiff ℝ n f
def op (f : ℝ → ℝ) := f - deriv (deriv f)

lemma smooth.der {f : ℝ → ℝ} (h : smooth f) : smooth (deriv f) := by
  intro n
  apply ContDiff.deriv'
  simpa using h (n+1)

lemma smooth.cont {f : ℝ → ℝ} (h : smooth f) : Continuous f := (h 0).continuous
lemma smooth.atD {f : ℝ → ℝ} (h : smooth f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  ((h 1).differentiable (by simp) t).hasDerivAt
lemma smooth.op {f : ℝ → ℝ} (h : smooth f) : smooth (Patch5.op f) :=
  fun n => (h n).sub (h.der.der n)
lemma op_supp {f : ℝ → ℝ} (h : HasCompactSupport f) : HasCompactSupport (op f) :=
  h.sub h.deriv.deriv

lemma kint {f : ℝ → ℝ} (h : smooth f) (hs : HasCompactSupport f)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (f * g) :=
  (h.cont.mul hg).integrable_of_hasCompactSupport hs.mul_right

lemma op_ker {f : ℝ → ℝ} (h : smooth f) (hs : HasCompactSupport f) (L d : ℝ) :
    kernel (op f) L d = (1+d^2) * kernel f L d := by
  let c := fun t : ℝ => Real.cos ((L+t)*d)
  let s := fun t : ℝ => Real.sin ((L+t)*d)
  have hc : Continuous c := by unfold c; fun_prop
  have ht : Continuous s := by unfold s; fun_prop
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (L+t)*d) d x := fun x => by
    simpa using ((hasDerivAt_id' x).const_add L).mul_const d
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=f) (u':=deriv f) (v:=s) (v':=fun x => c x * d)
    (fun x _ => h.atD x) (fun x _ => (hd x).sin) (kint h hs (hc.mul continuous_const))
    (kint h.der hs.deriv ht) (kint h hs ht)
  have hj := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=deriv f) (u':=deriv (deriv f)) (v:=c) (v':=fun x => -s x * d)
    (fun x _ => h.der.atD x) (fun x _ => (hd x).cos)
    (kint h.der hs.deriv (ht.neg.mul continuous_const))
    (kint h.der.der hs.deriv.deriv hc) (kint h.der hs.deriv hc)
  simp only [← mul_assoc,integral_mul_const,mul_neg,integral_neg] at hi hj
  change (∫ t : ℝ, (f t - deriv (deriv f) t)*c t) = (1+d^2) * (∫ t : ℝ, f t * c t)
  simp only [sub_mul]
  rw [integral_sub (f:=fun t => f t*c t) (g:=fun t=>deriv (deriv f) t*c t) (kint h hs hc) (kint h.der.der hs.deriv.deriv hc)]
  linarith only [congrArg (fun a => a*d) hi,hj]

lemma kern_basic {f : ℝ → ℝ} (h : smooth f) (hs : HasCompactSupport f) (L d : ℝ) :
    |kernel f L d| ≤ ∫ t : ℝ, ‖f t‖ := by
  let c := fun t : ℝ => Real.cos ((L+t)*d)
  have hc : Continuous c := by unfold c; fun_prop
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (kint h hs hc).norm (h.cont.integrable_of_hasCompactSupport hs).norm
  intro t
  change ‖f t*c t‖ ≤ ‖f t‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

lemma decay {k : ℝ → ℝ} (hk : Window k) (h : smooth k) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, Decay (kernel k L) A := by
  let B := ∫ t : ℝ, ‖op (op (op k)) t‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨B+1, by linarith, fun L => ⟨by linarith, quad_nonneg hk L, fun d => ?_⟩⟩
  have hh : |kernel (op (op (op k))) L d| ≤ B :=
    kern_basic h.op.op.op (op_supp (op_supp (op_supp hk.supp))) L d
  have hn : 0 ≤ 1+d^2 := by positivity
  rw [op_ker h.op.op (op_supp (op_supp hk.supp)),op_ker h.op (op_supp hk.supp),
      op_ker h hk.supp] at hh
  simp only [abs_mul,abs_of_nonneg hn] at hh
  rw [le_div_iff₀ (by positivity : 0 < (1+d^2)^3)]
  linarith only [hh]

end Patch5
end

open MeasureTheory
noncomputable section
namespace Patch5

lemma unscale_cell {K : ℝ → ℝ} {U T A : ℝ} (hk : Decay K A)
    (hU : 0 < U) (hUT : 2*T ≤ U) {y z : ℝ} (hy : |y| ≤ T) (hz : |z| ≤ T) :
    |(atten U y*atten U z - remainder (atten U y)*remainder (atten U z)-1/16) *
      K (y-z)| ≤ A/U^2 := by
  obtain ⟨h1,h2⟩ := split_sq (atten_half hU hUT hy) (atten_half hU hUT hz)
  have hpos := hk.pos
  rw [abs_mul, abs_of_nonneg h1]
  refine (mul_le_mul (h2.trans (atten_sq hU y z)) (hk.bound1 (y-z)) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ (1+(y-z)^2)/U^2 * (A/(1+(y-z)^2)) := by
      gcongr
      linarith
    _ = _ := by
      have ht : 1+(y-z)^2 ≠ 0 := by positivity
      field_simp

lemma unscale {K : ℝ → ℝ} {U T A : ℝ} (hk : Decay K A)
    (hU : 0 < U) (hUT : 2*T ≤ U) (S : Finset ℝ) (hS : ∀ y ∈ S, |y| ≤ T)
    (m : ℝ → ℝ) (hm : ∀ y, 0 ≤ m y) :
    (1/16)*Q K S m ≤ Q K S (fun y => m y * atten U y) + A/U^2*(∑ y ∈ S, m y)^2 := by
  let r := fun y => m y * remainder (atten U y)
  apply le_trans (le_add_of_nonneg_right (hk.nonneg S r))
  rw [sq (∑ y ∈ S, m y)]
  unfold Q
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
  have h := unscale_cell hk hU hUT (hS y hy) (hS z hz)
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp h).1 (mul_nonneg (hm y) (hm z))
  unfold r
  linarith only [h']

def cross (K : ℝ → ℝ) (S R : Finset ℝ) (a : ℝ → ℝ) :=
  ∑ y ∈ S, ∑ z ∈ R, a y * a z * K (y-z)

lemma quad_split (K : ℝ → ℝ) (S R : Finset ℝ) (a : ℝ → ℝ) (h : Disjoint S R) :
    Q K (S ∪ R) a = Q K S a + Q K R a + cross K S R a + cross K R S a := by
  unfold Q cross
  simp only [Finset.sum_union h, Finset.sum_add_distrib]
  ring

lemma cross_far {K : ℝ → ℝ} {T A : ℝ} (hk : Decay K A) (hT : 0 < T)
    (S R : Finset ℝ) (hfar : ∀ y ∈ S, ∀ z ∈ R, T ≤ (y-z)^2)
    (a : ℝ → ℝ) (ha : ∀ y, 0 ≤ a y) :
    |cross K S R a| ≤ (∑ y ∈ S, a y)*(∑ z ∈ R, a z)*(A/T^3) := by
  unfold cross
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s:=R) (t:=S)]
  apply (Finset.abs_sum_le_sum_abs _ S).trans
  refine Finset.sum_le_sum fun y hy => (Finset.abs_sum_le_sum_abs (fun z => a y * a z * K (y-z)) R).trans ?_
  refine Finset.sum_le_sum fun z hz => ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (ha y) (ha z))]
  refine mul_le_mul_of_nonneg_left ((hk.bound _).trans ?_) (mul_nonneg (ha y) (ha z))
  apply div_le_div_of_nonneg_left hk.pos.le (by positivity)
  exact pow_le_pow_left₀ hT.le (by linarith [hfar y hy z hz]) _

lemma remove_far {K : ℝ → ℝ} {T A : ℝ} (hk : Decay K A) (hT : 0 < T)
    (S R : Finset ℝ) (h : Disjoint S R) (hfar : ∀ y ∈ S, ∀ z ∈ R, T ≤ (y-z)^2)
    (a : ℝ → ℝ) (ha : ∀ y, 0 ≤ a y) :
    Q K S a ≤ Q K (S ∪ R) a + 2*((∑ y ∈ S, a y)*(∑ z ∈ R, a z)*(A/T^3)) := by
  have hr : ∀ y ∈ R, ∀ z ∈ S, T ≤ (y-z)^2 := fun y hy z hz => by
    rw [sub_sq_comm]
    exact hfar z hz y hy
  have h1 := (abs_le.mp (cross_far hk hT S R hfar a ha)).1
  have h2 := (abs_le.mp (cross_far hk hT R S hr a ha)).1
  rw [quad_split K S R a h]
  linarith only [h1,h2,hk.nonneg R a]

end Patch5
end

open MeasureTheory
noncomputable section
namespace Patch5

lemma damped {U : ℝ} (hU : 1 ≤ U) (y : ℝ) :
    atten U y * (1+|y|)^(3/2:ℝ) ≤ 4*(U*Real.sqrt U) := by
  have hU0 : 0 < U := by linarith
  let s := |y|/U
  have hs : 0 ≤ s := by unfold s; positivity
  have he := Real.pow_div_factorial_le_exp s hs 2
  norm_num [Nat.factorial] at he
  have h1 := Real.add_one_le_exp s
  have h2 : (1+s)^2 ≤ 4 * Real.exp s := by linarith
  have h3 : (1+|y|)^(3/2:ℝ) ≤ U^(3/2:ℝ) * (1+s)^2 := by
    have ha : 1+|y| ≤ U*(1+s) := by
      unfold s
      rw [mul_add,mul_one,mul_div_cancel₀ _ hU0.ne']
      linarith
    apply (Real.rpow_le_rpow (by positivity) ha (by norm_num : (0:ℝ) ≤ 3/2)).trans
    rw [Real.mul_rpow hU0.le (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+s)
      (by norm_num : (3/2:ℝ) ≤ (2:ℕ))
  have h4 : U^(3/2:ℝ) = U*Real.sqrt U := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hU0,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [h4] at h3
  unfold atten
  rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  apply h3.trans
  change U*Real.sqrt U*(1+s)^2 ≤ Real.exp s*(4*(U*Real.sqrt U))
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ U*Real.sqrt U by positivity)]

def LMass (m : ℝ → ℝ) (C : ℝ) := ∀ U : ℝ, 1 ≤ U → ∀ S : Finset ℝ,
  (∑ y ∈ S, m y * atten U y) ≤ C*(U*Real.sqrt U)

lemma lMass (m : ℝ → ℝ) (hm : ∀ y, 0 ≤ m y)
    (hs : Summable (fun y : ℝ => m y/(1+|y|)^(3/2:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ LMass m C := by
  let p := fun y : ℝ => m y/(1+|y|)^(3/2:ℝ)
  have hp : ∀ y, 0 ≤ p y := by
    intro y
    exact div_nonneg (hm y) (by positivity)
  have hsum : 0 ≤ ∑' y, p y := tsum_nonneg hp
  refine ⟨4*(∑' y, p y)+1,by linarith, ?_⟩
  intro U hU S
  have hU0 : 0 < U := by linarith
  calc
    _ ≤ ∑ y ∈ S, p y * (4*(U*Real.sqrt U)) := by
      apply Finset.sum_le_sum
      intro y _
      unfold p
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (damped hU y) (hm y)
    _ = (∑ y ∈ S, p y)*(4*(U*Real.sqrt U)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' y, p y)*(4*(U*Real.sqrt U)) :=
      mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun y _ => hp y)) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ U*Real.sqrt U by positivity]

lemma LMass.sharp {m : ℝ → ℝ} {C : ℝ} (h : LMass m C) (hm : ∀ y, 0 ≤ m y)
    {U T : ℝ} (hU : 1 ≤ U) (hUT : 2*T ≤ U) (S : Finset ℝ)
    (hS : ∀ y ∈ S, |y| ≤ T) :
    (∑ y ∈ S, m y) ≤ 2*C*(U*Real.sqrt U) := by
  have hs : (∑ y ∈ S, m y*(1/2)) ≤ ∑ y ∈ S, m y * atten U y := by
    apply Finset.sum_le_sum
    intro y hy
    exact mul_le_mul_of_nonneg_left (atten_half (by linarith) hUT (hS y hy)) (hm y)
  rw [← Finset.sum_mul] at hs
  linarith only [hs, h U hU S]

lemma logedge {T : ℝ} (hT : 2 ≤ T) :
    1 + Real.sqrt T * Real.log (2+T)^3 ≤ 100*T := by
  have hT0 : 0 < T := by linarith
  have hc : 0 < 2+T := by linarith
  have hl : 0 ≤ Real.log (2+T) := Real.log_nonneg (by linarith)
  have hs : Real.log (2+T)^3 ≤ 48 * Real.sqrt (2+T) := by
    have he := Real.pow_div_factorial_le_exp (Real.log (2+T)/2) (by positivity) 3
    have hh : Real.exp (Real.log (2+T)/2) = Real.sqrt (2+T) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc]
      congr 1
      ring
    rw [hh] at he
    norm_num [Nat.factorial] at he
    linarith
  have hh : Real.sqrt (2+T) ≤ 2*Real.sqrt T := by
    nlinarith [Real.sq_sqrt hc.le, Real.sq_sqrt hT0.le,Real.sqrt_nonneg (2+T),Real.sqrt_nonneg T]
  nlinarith [mul_le_mul_of_nonneg_left (show Real.log (2+T)^3 ≤ 96*Real.sqrt T by linarith)
    (Real.sqrt_nonneg T), Real.sq_sqrt hT0.le]

end Patch5
end

open MeasureTheory Filter
noncomputable section
namespace Patch5

def wall (L : ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  ∑' y : ℝ, (a y:ℂ) * Complex.exp (Complex.I * (((L+t)*y:ℝ):ℂ))

lemma finite_wall (L : ℝ) (a : ℝ → ℝ) (ha : ∀ y, 0 ≤ a y)
    (hs : Summable a) (Γ : Finset ℝ) :
    ∃ S : Finset ℝ, Γ ⊆ S ∧ (∀ y ∈ S, y ∈ Γ ∨ 0 < a y) ∧
    ∀ t, ‖wave L S a t‖ ≤ ‖wall L a t‖ + 1 := by
  classical
  have hlim : Tendsto (fun S : Finset ℝ => ∑ y ∈ S, a y) atTop (nhds (∑' y, a y)) := hs.hasSum
  obtain ⟨R,hR,hΓ⟩ := ((Metric.tendsto_nhds.mp hlim 1 (by norm_num)).and
    (eventually_ge_atTop Γ)).exists
  let S := R.filter (fun y => y ∈ Γ ∨ 0 < a y)
  have hsub : Γ ⊆ S := fun y hy => Finset.mem_filter.mpr ⟨hΓ hy,Or.inl hy⟩
  have he : (∑ y ∈ S, a y) = ∑ y ∈ R, a y := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy hn
    exact le_antisymm (not_lt.mp fun h => hn (Finset.mem_filter.mpr ⟨hy,Or.inr h⟩)) (ha _)
  rw [Real.dist_eq] at hR
  have htail : ∑' y, a y - ∑ y ∈ S, a y ≤ 1 := by
    rw [he]; linarith [(abs_lt.mp hR).1]
  refine ⟨S,hsub,fun _ h => (Finset.mem_filter.mp h).2,fun t => ?_⟩
  let f := fun y : ℝ => (a y:ℂ) * Complex.exp (Complex.I * (((L+t)*y:ℝ):ℂ))
  have hnorm : ∀ y, ‖f y‖ = a y := by
    intro y
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha y),mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I,mul_one]
  have hfs : Summable f := Summable.of_norm (by simpa only [hnorm] using hs)
  have hf : Tendsto (fun H : Finset ℝ => ∑ y ∈ H, f y) atTop (nhds (wall L a t)) := hfs.hasSum
  have hdiff : ‖wall L a t - wave L S a t‖ ≤ ∑' y, a y - ∑ y ∈ S, a y := by
    apply le_of_tendsto_of_tendsto (hf.sub_const (wave L S a t)).norm (hlim.sub_const _)
    filter_upwards [eventually_ge_atTop S] with H hH
    change ‖(∑ y ∈ H, f y) - ∑ y ∈ S, f y‖ ≤ (∑ y ∈ H, a y) - ∑ y ∈ S, a y
    rw [← eq_sub_of_add_eq (Finset.sum_sdiff hH (f:=f)), ← eq_sub_of_add_eq (Finset.sum_sdiff hH (f:=a))]
    simpa only [hnorm] using norm_sum_le (H \ S) f
  have hgt := norm_sub_le (wall L a t) (wall L a t - wave L S a t)
  rw [sub_sub_cancel] at hgt
  linarith

lemma whole_finite {k : ℝ → ℝ} (hk : Window k) (L : ℝ) (a : ℝ → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hs : Summable a) (Γ : Finset ℝ)
    (hi : Integrable (fun t => k t * ‖wall L a t‖^2)) :
    ∃ S : Finset ℝ, Γ ⊆ S ∧ (∀ y ∈ S, y ∈ Γ ∨ 0 < a y) ∧
      Q (kernel k L) S a ≤ 2 * ((∫ t : ℝ, k t * ‖wall L a t‖^2) + ∫ t : ℝ, k t) := by
  obtain ⟨S,h1,h2,h3⟩ := finite_wall L a ha hs Γ
  refine ⟨S,h1,h2,?_⟩
  have hki : Integrable k := hk.cont.integrable_of_hasCompactSupport hk.supp
  rw [← quad_eq hk,← integral_add hi hki,← integral_const_mul]
  apply integral_mono (wave_int hk L S a) ((hi.add hki).const_mul 2)
  intro t
  simp only [Pi.add_apply]
  have hb : ‖wave L S a t‖^2 ≤ 2*(‖wall L a t‖^2+1) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h3 t) 2,sq_nonneg (‖wall L a t‖ - 1)]
  linarith only [mul_le_mul_of_nonneg_left hb (hk.nonneg t)]

end Patch5
end

open MeasureTheory
noncomputable section
namespace Patch5

def edgeDist (a T y : ℝ) := min (y-a) (T-y)
def defect (a T y z : ℝ) :=
  min (1:ℝ) ((y-z)^2/min y z) +
    (if min (edgeDist a T y) (edgeDist a T z) ≤ 4*Real.sqrt T then 1 else 0)
def cost (m : ℝ → ℝ) (a T y z : ℝ) := m y * m z * defect a T y z / (1+(y-z)^2)
def total (m : ℝ → ℝ) (a T : ℝ) (Γ : Finset ℝ) := ∑ y ∈ Γ, ∑ z ∈ Γ, cost m a T y z
def thin (a T : ℝ) (Γ : Finset ℝ) := Γ.filter (fun y => Real.sqrt T < edgeDist a T y)

structure Band (m : ℝ → ℝ) (a T : ℝ) (Γ : Finset ℝ) : Prop where
  nonneg : 0 ≤ a
  full : ∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Ioc a T ∧ 0 < m y

variable {m : ℝ → ℝ} {a T : ℝ} {Γ : Finset ℝ}

lemma Band.pos (h : Band m a T Γ) {y : ℝ} (hy : y ∈ Γ) : 0 < y :=
  lt_of_le_of_lt h.nonneg ((h.full _).1 hy).1.1

lemma Band.abs (h : Band m a T Γ) {y : ℝ} (hy : y ∈ Γ) : |y| ≤ T := by
  rw [abs_of_pos (h.pos hy)]
  exact ((h.full _).1 hy).1.2

lemma Band.cost_nonneg (h : Band m a T Γ) {y z : ℝ} (hy : y ∈ Γ) (hz : z ∈ Γ) :
    0 ≤ cost m a T y z := by
  have hm := ((h.full _).1 hy).2
  have hn := ((h.full _).1 hz).2
  have hp := h.pos hy
  have hq := h.pos hz
  unfold cost defect
  split <;> positivity

lemma Band.edge (h : Band m a T Γ) {y z : ℝ}
    (hy : y ∈ Γ \ thin a T Γ) (hz : z ∈ Γ) : 1 ≤ defect a T y z := by
  obtain ⟨hy',hn⟩ := Finset.mem_sdiff.mp hy
  have hny : edgeDist a T y ≤ Real.sqrt T := by
    exact le_of_not_gt fun h1 => hn (Finset.mem_filter.mpr ⟨hy',h1⟩)
  have hgate : min (edgeDist a T y) (edgeDist a T z) ≤ 4*Real.sqrt T :=
    (min_le_left _ _).trans (by linarith [Real.sqrt_nonneg T])
  have hp := h.pos hy'
  have hq := h.pos hz
  unfold defect
  simp only [hgate, ↓reduceIte]
  exact le_add_of_nonneg_left (by positivity)

lemma Band.edge_q (h : Band m a T Γ) {K : ℝ → ℝ} {A : ℝ} (hk : Decay K A)
    (b : ℝ → ℝ) (hb : ∀ y, 0 ≤ b y) (hb' : ∀ y, b y ≤ m y) :
    Q K (Γ \ thin a T Γ) b ≤ A * total m a T Γ := by
  have ha := hk.pos
  have hsub := Finset.sdiff_subset (s:=Γ) (t:=thin a T Γ)
  calc
    _ ≤ A * ∑ y ∈ Γ \ thin a T Γ, ∑ z ∈ Γ \ thin a T Γ, cost m a T y z := by
      unfold Q
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
      have hp := hb y
      have hq := hb z
      have hmy := hp.trans (hb' y)
      have hmz := hq.trans (hb' z)
      calc
        _ ≤ m y * m z * (A/(1+(y-z)^2)) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hk.bound1 _))
              (mul_nonneg hp hq) |>.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul (hb' _) (hb' _) hq hmy) (by positivity))
        _ = A * (m y * m z * 1 / (1+(y-z)^2)) := by ring
        _ ≤ _ := by
          unfold cost
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h.edge hy (hsub hz)) (mul_nonneg hmy hmz))
              (by positivity)) ha.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y =>
        ∑ z ∈ Γ, cost m a T y z) hsub (fun _ hy _ => Finset.sum_nonneg fun _ hz =>
          h.cost_nonneg hy hz))
      apply Finset.sum_le_sum
      exact fun _ hy => Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ hz _ => h.cost_nonneg (hsub hy) hz

lemma Band.separated (h : Band m a T Γ) (hT : 0 ≤ T) (S : Finset ℝ)
    (hS : ∀ z ∈ S, z ∈ Γ ∨ 0 < m z) :
    ∀ y ∈ thin a T Γ, ∀ z ∈ S \ Γ, T ≤ (y-z)^2 := by
  intro y hy z hz
  have h1 := (Finset.mem_filter.mp hy).2
  obtain ⟨hz',hn⟩ := Finset.mem_sdiff.mp hz
  have hp := (hS z hz').resolve_left hn
  have hor : z ≤ a ∨ T < z := by
    by_cases hza : z ≤ a
    · exact Or.inl hza
    · exact Or.inr (lt_of_not_ge fun ht => hn ((h.full z).2 ⟨⟨lt_of_not_ge hza,ht⟩,hp⟩))
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h1
  have hgap : Real.sqrt T ≤ |y-z| := by
    rcases hor with hza|hzt
    · exact le_trans (by linarith : Real.sqrt T ≤ y-z) (le_abs_self _)
    · exact le_trans (by linarith : Real.sqrt T ≤ -(y-z)) (neg_le_abs _)
  simpa only [Real.sq_sqrt hT,sq_abs] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hgap 2

end Patch5
end

open MeasureTheory
noncomputable section
namespace Patch5

lemma quad_diff {k : ℝ → ℝ} (hk : Window k) (L : ℝ)
    (S R : Finset ℝ) (a : ℝ → ℝ) (h : R ⊆ S) :
    Q (kernel k L) (S \ R) a ≤ 2 * (Q (kernel k L) S a + Q (kernel k L) R a) := by
  rw [← quad_eq hk, ← quad_eq hk, ← quad_eq hk, ← integral_add
      (wave_int hk _ _ _) (wave_int hk _ _ _), ← integral_const_mul]
  apply integral_mono (wave_int hk _ _ _) (((wave_int hk _ _ _).add (wave_int hk _ _ _)).const_mul 2)
  intro t
  have he : wave L (S \ R) a t = wave L S a t - wave L R a t :=
    eq_sub_of_add_eq (Finset.sum_sdiff h)
  simp only [Pi.add_apply, he]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (wave L S a t) (wave L R a t)) 2
  have h2 : ‖wave L S a t - wave L R a t‖^2 ≤ 2 * (‖wave L S a t‖^2 + ‖wave L R a t‖^2) := by
    nlinarith [sq_nonneg (‖wave L S a t‖ - ‖wave L R a t‖)]
  linarith only [mul_le_mul_of_nonneg_left h2 (hk.nonneg t)]

lemma loss_outer {K : ℝ → ℝ} {T U A C : ℝ} (hk : Decay K A)
    (hT : 2 ≤ T) (hU : 1 ≤ U) (hUT : U ≤ 256*T)
    (S R : Finset ℝ) (h : Disjoint S R)
    (hfar : ∀ y ∈ S, ∀ z ∈ R, T ≤ (y-z)^2)
    (m : ℝ → ℝ) (hm : ∀ y, 0 ≤ m y) (hmass : LMass m C) :
    Q K S (fun y => m y * atten U y) ≤
      Q K (S ∪ R) (fun y => m y * atten U y) + 2*256^3*A*C^2 := by
  let b := fun y => m y * atten U y
  have ha := hk.pos
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < U := by linarith
  have hb : ∀ y, 0 ≤ b y := fun y => mul_nonneg (hm _) (Real.exp_pos _).le
  have hs := hmass U hU S
  have hr := hmass U hU R
  apply (remove_far hk hT0 S R h hfar b hb).trans
  apply add_le_add_right
  have hb1 := Finset.sum_nonneg (s:=S) (fun y _ => hb y)
  have hb2 := Finset.sum_nonneg (s:=R) (fun y _ => hb y)
  calc
    _ ≤ 2*((C*(U*Real.sqrt U))*(C*(U*Real.sqrt U))*(A/T^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hs hr hb2 (hb1.trans hs)) (by positivity)) (by positivity)
    _ = 2 * C^2 * U^3 * A / T^3 := by
      have h1 : (C*(U*Real.sqrt U))*(C*(U*Real.sqrt U)) = C^2*U^3 := by
        rw [← sq, mul_pow,mul_pow, Real.sq_sqrt hU0.le]; ring
      rw [h1]
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < T^3)]
      have hpow := pow_le_pow_left₀ hU0.le hUT 3
      linarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*C^2*A by positivity)]

lemma loss_inner {K : ℝ → ℝ} {T U A C : ℝ} (hk : Decay K A)
    (hU : 1 ≤ U) (hTU : 2*T ≤ U) (hUT : U ≤ 256*T)
    (S : Finset ℝ) (hS : ∀ y ∈ S, |y| ≤ T)
    (m : ℝ → ℝ) (hm : ∀ y, 0 ≤ m y) (hmass : LMass m C) :
    (1/16)*Q K S m ≤ Q K S (fun y => m y * atten U y) + 1024*A*C^2*T := by
  have ha := hk.pos
  have hU0 : 0 < U := by linarith
  apply (unscale hk hU0 hTU S hS m hm).trans
  apply add_le_add_right
  have hr := hmass.sharp hm hU hTU S hS
  calc
    _ ≤ A/U^2 * (2*C*(U*Real.sqrt U))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun y _ => hm y)) hr 2)
        (by positivity)
    _ = 4*A*C^2*U := by
      rw [mul_pow (2*C),mul_pow U,Real.sq_sqrt hU0.le]
      field_simp
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hUT (show 0 ≤ 4*A*C^2 by positivity)]

end Patch5
end

open MeasureTheory
noncomputable section
namespace Patch5

lemma transfer_high {k : ℝ → ℝ} (hk : Window k) {L A C a T U : ℝ}
    (hd : Decay (kernel k L) A) (hT : 2 ≤ T) (hTU : 2*T ≤ U) (hUT : U ≤ 256*T)
    {Γ : Finset ℝ} {m : ℝ → ℝ} (h : Band m a T Γ) (hm : ∀ y, 0 ≤ m y)
    (hmass : LMass m C)
    (hi : Integrable (fun t => k t * ‖wall L (fun y => m y * atten U y) t‖^2)) :
    Q (kernel k L) Γ m ≤
      128*((∫ t : ℝ, k t * ‖wall L (fun y => m y * atten U y) t‖^2) + (∫ t : ℝ, k t)) +
      66*A*total m a T Γ + 64*256^3*A*C^2 + 32768*A*C^2*T := by
  let b := fun y => m y * atten U y
  have hb : ∀ y, 0 ≤ b y := fun y => mul_nonneg (hm _) (Real.exp_pos _).le
  have hU : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hb' : ∀ y, b y ≤ m y := fun y => mul_le_of_le_one_right (hm y) (atten_one hU0 y)
  have hs : Summable b := summable_of_sum_le hb (hmass U hU)
  obtain ⟨S,hΓS,hS,he⟩ := whole_finite hk L b hb hs Γ hi
  let R := thin a T Γ
  have hR : R ⊆ Γ := Finset.filter_subset _ Γ
  have hR' : Γ \ R ⊆ S := Finset.sdiff_subset.trans hΓS
  have hR0 : Disjoint R (S \ Γ) := Finset.disjoint_left.mpr
    fun _ hy hz => (Finset.mem_sdiff.mp hz).2 (hR hy)
  have hsep := h.separated (by linarith) S (fun z hz =>
    (hS z hz).imp_right fun h0 => h0.trans_le (hb' z))
  have heq : R ∪ S \ Γ = S \ (Γ \ R) := by
    ext y
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hy|hy)
      · exact ⟨hΓS (hR hy),fun hn => hn.2 hy⟩
      · exact ⟨hy.1,fun hn => hy.2 hn.1⟩
    · intro hy
      by_cases h₁ : y ∈ Γ
      · exact Or.inl (Classical.byContradiction fun hn => hy.2 ⟨h₁,hn⟩)
      · exact Or.inr ⟨hy.1,h₁⟩
  have h1 := loss_outer hd hT hU hUT R (S \ Γ) hR0 hsep m hm hmass
  rw [heq] at h1
  have h2 := quad_diff hk L S (Γ \ R) b hR'
  have h3 := loss_inner hd hU hTU hUT R (fun _ hy => h.abs (hR hy)) m hm hmass
  have h4 := quad_join hk L R (Γ \ R) m Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hR] at h4
  have h5 := h.edge_q hd b hb hb'
  have h6 := h.edge_q hd m hm (fun _ => le_rfl)
  unfold b R at *
  linarith only [he,h1,h2,h3,h4,h5,h6]

lemma transfer_final {k : ℝ → ℝ} (hk : Window k) {L A B C D a T U : ℝ}
    (hd : Decay (kernel k L) A) (hT : 2 ≤ T) (hTU : 2*T ≤ U) (hUT : U ≤ 256*T)
    (hL : 1 ≤ L) (hD : 0 < D)
    {Γ : Finset ℝ} {m : ℝ → ℝ} (h : Band m a T Γ) (hm : ∀ y, 0 ≤ m y)
    (hmass : LMass m C)
    (htot : total m a T Γ ≤ D * (1 + Real.sqrt T * Real.log (2+T)^3))
    (hi : Integrable (fun t => k t * ‖wall L (fun y => m y * atten U y) t‖^2))
    (hw : (∫ t : ℝ, k t * ‖wall L (fun y => m y * atten U y) t‖^2) ≤ B*T*L) :
    Q (kernel k L) Γ m ≤
      (128*(B+(∫ t : ℝ, k t)) + 6600*A*D + 64*256^3*A*C^2 + 32768*A*C^2)*T*L := by
  have ha := hd.pos
  have hk0 : 0 ≤ ∫ t : ℝ, k t := integral_nonneg hk.nonneg
  have htl : T ≤ T*L := by nlinarith
  have h1 : 1 ≤ T*L := by linarith
  have h2 := htot.trans (mul_le_mul_of_nonneg_left (logedge hT) hD.le)
  have h3 := transfer_high hk hd hT hTU hUT h hm hmass hi
  linarith only [h3,hw,mul_le_mul_of_nonneg_left h1 hk0,
    mul_le_mul_of_nonneg_left h2 ha.le,
    mul_le_mul_of_nonneg_left htl (show 0 ≤ A*D by positivity),
    mul_le_mul_of_nonneg_left htl (show 0 ≤ A*C^2 by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ A*C^2 by positivity)]

end Patch5
end
end


section
open MeasureTheory
noncomputable section
namespace Patch5

def width (c : ℝ) (t : ℕ → ℝ) (j : ℕ) := c * Real.sqrt (t j)

structure Grid (c : ℝ) (t : ℕ → ℝ) : Prop where
  lo : 1 ≤ c
  hi : c ≤ 4
  init : 10 ≤ t 0
  step : ∀ j, t (j+1) = t j + width c t j/2

def free (Y a b : ℝ) := ∀ m : ℕ, 2 ≤ m → ∀ u ∈ Set.Icc a b,
  let d := Real.log (u/(2*Real.pi))/2
  Real.log Y ∉ Set.Icc (2*(m:ℝ)*(d-Real.log 16)-Real.log 2-3/10)
    (2*(m:ℝ)*d+(m:ℝ)/2+3/10)

def lo (Y : ℝ) (m : ℕ) :=
  2*Real.pi*Real.exp (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ))*Y^(1/(m:ℝ))
def hi (Y : ℝ) (m : ℕ) :=
  512*Real.pi*Real.exp ((Real.log 2+3/10)/(m:ℝ))*Y^(1/(m:ℝ))
def idx (Y : ℝ) := Finset.Ico 2 ⌈Real.sqrt (Real.log Y/6)⌉₊
def boxes (Y a T : ℝ) :=
  ∑ m ∈ idx Y, if lo Y m/4 ≤ T ∧ a < 2*hi Y m then
    min T (2*hi Y m)*(Real.log Y/(m:ℝ))^2 else 0
def topBox (Y a T : ℝ) :=
  if a < Y ∧ Y/Real.log Y^2 ≤ 2*T then min T Y*Real.log Y^2 else 0

structure Patch (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) : Prop extends Grid c t where
  reg : ∀ j, (∀ n : ℕ, ContDiff ℝ n (φ j)) ∧ ∀ u : ℝ,
    0 ≤ φ j u ∧ (u ∉ Set.Icc (t j) (t j+width c t j) → φ j u = 0) ∧
    |deriv (φ j) u| ≤ 8/width c t j
  part : ∀ u : ℝ, t 0+width c t 0 ≤ u → HasSum (fun j => φ j u ^ 2) 1

variable {c : ℝ} {t : ℕ → ℝ}

lemma Grid.mono (g : Grid c t) : Monotone t := by
  apply monotone_nat_of_le_succ
  intro i
  rw [g.step]
  have hc : 0 < c := by linarith [g.lo]
  unfold width
  exact le_add_of_nonneg_right (by positivity)

lemma Grid.ten (g : Grid c t) (j : ℕ) : 10 ≤ t j :=
  g.init.trans (g.mono (Nat.zero_le j))

lemma Grid.wpos (g : Grid c t) (j : ℕ) : 0 < width c t j := by
  have hc : 0 < c := by linarith [g.lo]
  have hj : 0 < t j := by linarith [g.ten j]
  unfold width
  positivity

lemma Grid.wide (g : Grid c t) (j : ℕ) : 2 ≤ width c t j := by
  have hs : 2 ≤ Real.sqrt (t j) := by
    nlinarith [g.ten j, Real.sq_sqrt (show 0 ≤ t j by linarith [g.ten j]), Real.sqrt_nonneg (t j)]
  exact hs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) g.lo)

lemma Grid.wmono (g : Grid c t) : Monotone (width c t) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (g.mono hij)) (by linarith [g.lo])

lemma Grid.step_le (g : Grid c t) {i j : ℕ} (h : i < j) : t i + width c t i/2 ≤ t j := by
  rw [← g.step]
  exact g.mono h

lemma Grid.wupper (g : Grid c t) (j : ℕ) : width c t j ≤ 2*t j := by
  have ht : 0 ≤ t j := by linarith [g.ten j]
  have hs : 2*Real.sqrt (t j) ≤ t j := by
    nlinarith [g.ten j,Real.sq_sqrt ht, Real.sqrt_nonneg (t j)]
  unfold width
  nlinarith [g.hi,Real.sqrt_nonneg (t j)]

end Patch5
end
end


section
noncomputable section
namespace Patch5
open Finset ArithmeticFunction TriSD3Proof
namespace PeakEst

private def kernel (j : ℤ) : ℝ := (if j = 0 then 1 else 0) + |(j:ℝ)|^(-(2:ℝ))

private lemma kernel_nn (j : ℤ) : 0 ≤ kernel j := by
  unfold kernel
  split <;> positivity

private lemma kernel_sum : Summable kernel := by
  have h : Summable (fun j : ℤ => if j = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    exact ite_eq_right (by simpa using hj : j ≠ 0)
  exact h.add (Real.summable_abs_int_rpow (show (1:ℝ) < 2 by norm_num))

private lemma kernel_le (x : ℝ) (n : ℕ) : 1 / (1+|x-n|)^2 ≤ kernel (⌊x⌋ - (n:ℤ)) := by
  have h1 : 1 ≤ 1 + |x-n| := le_add_of_nonneg_right (abs_nonneg _)
  have h : |((⌊x⌋-(n:ℤ):ℤ):ℝ)| ≤ 1 + |x-n| := by
    rw [Int.cast_sub, Int.cast_natCast, abs_le]
    constructor <;> linarith [le_abs_self (x-(n:ℝ)), neg_le_abs (x-(n:ℝ)),Int.floor_le x,Int.lt_floor_add_one x]
  by_cases hz : ⌊x⌋ - (n:ℤ) = 0
  · unfold kernel
    rw [ite_eq_left hz]
    exact (div_le_self zero_le_one (one_le_pow₀ h1)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hz' : ((⌊x⌋ - (n:ℤ):ℤ):ℝ) ≠ 0 := by exact_mod_cast hz
    unfold kernel
    rw [ite_eq_right hz,zero_add,Real.rpow_neg (abs_nonneg _),Real.rpow_two,← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h 2)

private lemma kernel_bound (s : Finset ℕ) (x : ℝ) :
    (∑ n ∈ s, 1/(1+|x-n|)^2) ≤ ∑' j, kernel j := by
  let f := fun n : ℕ => ⌊x⌋ - (n:ℤ)
  have hf : Function.Injective f := by
    intro a b hab
    unfold f at hab; omega
  apply (sum_le_sum (s:=s) (fun n _ => kernel_le x n)).trans
  change (∑ n ∈ s,kernel (f n)) ≤ _
  rw [← sum_image hf.injOn]
  exact kernel_sum.sum_le_tsum _ (fun _ _ => kernel_nn _)

private lemma off_kernel {U n x Y : ℝ} (hY : 4 ≤ Y) (hu : Y ≤ U)
    (hn : 0 < n) (hB : n ≤ 12 * Y) (hx : Y/2 ≤ x) :
    dens_cauchy U n x ≤ (3888 * (U/Y)) * (1 / (1+|x-n|)^2) := by
  have hy : 0 < Y := by linarith
  have hu' : 0 < U := by linarith
  have h1 : 1 ≤ U/Y := (le_div_iff₀ hy).mpr (by linarith)
  let y := U/(3*n)
  have h : 0 < y := by unfold y;positivity
  have h₁ : 1 ≤ 36*y := by
    unfold y
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  let R := |x-n|
  have hr : 0 ≤ R := abs_nonneg _
  change 27*(y/(1+(y*(x-n))^2)) ≤ (3888*(U/Y))*(1/(1+R)^2)
  rw [mul_pow,← sq_abs (x-n)]
  by_cases he : R ≤ 1
  · have h₂ : y ≤ 2 * (U/Y) := by
      have ha : x-n ≤ 1 := le_trans (le_abs_self _) he
      unfold y
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hy]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : Y ≤ 6*n) hu'.le]
    have h₃ : (1:ℝ)/4 ≤ 1/(1+R)^2 := by gcongr; nlinarith
    calc
      _ ≤ 27*y := by
        exact mul_le_mul_of_nonneg_left (div_le_self h.le
          (le_add_of_nonneg_right (by positivity))) (by norm_num)
      _ ≤ (3888*(U/Y))*(1/4) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  · have h₂ : (1+R)^2 ≤ 4*R^2 := by nlinarith
    have h₃ : y/(1+y^2*R^2) ≤ 144 / (1+R)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ h.le,
        mul_le_mul_of_nonneg_right h₁ (show 0 ≤ y*R^2 by positivity)]
    calc
      _ ≤ 27*(144/(1+R)^2) := mul_le_mul_of_nonneg_left h₃ (by norm_num)
      _ = (3888*1)*(1/(1+R)^2) := by ring
      _ ≤ _ := by gcongr


private lemma log_peak {Y : ℝ} {n : ℕ} (hY : 4 ≤ Y) (hn : 0 < (n:ℝ)) (hB : (n:ℝ) ≤ 12 * Y) :
    vonMangoldt n ≤ 3 * Real.log Y := by
  have hy : 0 < Y := by linarith
  have h₁ : 12 ≤ Y^2 := by nlinarith
  have h₂ : (n:ℝ) ≤ Y^3 := by
    rw [pow_succ];exact hB.trans (mul_le_mul_of_nonneg_right h₁ hy.le)
  apply vonMangoldt_le_log.trans
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hn h₂

end PeakEst

open PeakEst in
theorem peak : ∃ C : ℝ, 0 < C ∧ ∀ (U Y : ℝ) (N : ℕ) (x : ℝ), 4 ≤ Y → Y ≤ U →
    Y/2 ≤ x → x ≤ 4*Y → ‖densN U N x‖ ≤ C*(U/Y)*Real.log Y := by
  let A := ∑' j : ℤ, PeakEst.kernel j
  have hA : 0 ≤ A := tsum_nonneg fun _ => kernel_nn _
  refine ⟨11664 * (1+A),by positivity,?_⟩
  intro U Y N x hY hu hx hx'
  have hy : 0 < Y := by linarith
  have hu' : 0 < U := by linarith
  have hl : 0 < Real.log Y := Real.log_pos (by linarith)
  refine (dens_maj hu' N (by linarith : 0 < x) hx').trans ?_
  let s := Icc 1 ⌊3*(4*Y)⌋₊
  calc
    _ ≤ ∑ n ∈ s, (3*Real.log Y)*(3888*(U/Y))*(1/(1+|x-n|)^2) := by
      refine sum_le_sum fun n hn => ?_
      have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
      have hB : (n:ℝ) ≤ 12*Y := by
        have ht := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity : 0 ≤ 3*(4*Y)))
        linarith
      rw [mul_assoc (3*Real.log Y)]
      exact mul_le_mul (log_peak hY h0 hB) (off_kernel hY hu h0 hB hx)
        (dens_cauchy_nonneg hu' h0 x) (by positivity)
    _ ≤ (3*Real.log Y)*(3888*(U/Y))*(1+A) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((kernel_bound s x).trans (le_add_of_nonneg_left one_pos.le))
        (by positivity)
    _ = _ := by ring

end Patch5
end
end


section
open TriSD3Proof TriSD3Local MeasureTheory ArithmeticFunction
namespace Patch5

private lemma mass_control {U Y : ℝ} (hu : 0 < U) (hy : 0 < Y) (N : ℕ) :
    (∫ x in Set.Icc (Y/2) (4*Y), ‖densN U N x‖) ≤ 10368*Y := by
  rw [integral_Icc_eq_integral_Ioc]
  refine (dens_int_maj hu N (by positivity : 0 < Y / 2)).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊3*(4*Y)⌋₊, vonMangoldt n * 108 := by
      exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (dens_cauchy_int U n (by linarith)) vonMangoldt_nonneg
    _ ≤ 24*(4*Y)*108 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (dens_psi (by positivity)) (by norm_num)
    _ = _ := by ring

private lemma control_Z (hRH : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ (X N : ℕ) (Y x : ℝ), 3 ≤ X → 4 ≤ Y → Y ≤ (X:ℝ)^4 →
      8*Y ≤ N → x ∈ Set.Icc (Y/2) (4*Y) →
        ‖Z ((X:ℝ)^4) x‖ ≤ D + ‖densN ((X:ℝ)^4) N x‖ := by
  obtain ⟨A,hA,ha⟩ := point_approx hRH
  obtain ⟨B,hB,hb⟩ := bg_bound
  refine ⟨A*5+B,by positivity,?_⟩
  intro X N Y x hX hy hU hn hx
  let U := (X:ℝ)^4
  have hu : 1 ≤ U := by unfold U;linarith
  have hu' : 0 < U := by linarith
  have hx' : 2 ≤ x := by linarith [hx.1]
  have h₁ := ha X N x hX hx' (by linarith [hx.2])
  have h₂ : x/U ≤ 4 := by
    rw [div_le_iff₀ hu']; unfold U; linarith [hx.2]
  have h₃ : 1/x^2 ≤ 1 := div_le_self one_pos.le (by nlinarith)
  have h₄ : ‖(dens U N x:ℂ)+Z U x‖ ≤ A*5 :=
    h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hA.le)
  have hd : ‖(dens U N x:ℂ)‖ ≤ ‖densN U N x‖ + B := by
    rw [Complex.norm_real]
    unfold dens
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (by rw [Real.norm_eq_abs];exact hb U hu))
  calc
    ‖Z U x‖ = ‖(dens U N x:ℂ)+Z U x-(dens U N x:ℂ)‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

theorem density_energy (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (Y : ℝ), 3 ≤ X → 4 ≤ Y → Y ≤ (X:ℝ)^4 →
    (∫ x in Set.Icc (Y/2) (4*Y), ‖Z ((X:ℝ)^4) x‖^2) ≤ C*(X:ℝ)^4*Real.log Y := by
  obtain ⟨D,hD,hd⟩ := control_Z hRH
  obtain ⟨B,hB,hb⟩ := peak
  refine ⟨8*D^2 + 20736*B,by positivity,?_⟩
  intro X Y hX hy hU
  let U := (X:ℝ)^4
  let N := ⌈8*Y⌉₊
  let I := Set.Icc (Y/2) (4*Y)
  let f := fun x => ‖densN U N x‖
  let A := B*(U/Y)*Real.log Y
  have hy' : 0 < Y := by linarith
  have hu : 0 < U := hy'.trans_le hU
  have hl : 1 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hy']
    linarith [Real.exp_one_lt_d9]
  have ha : 0 < A := by unfold A; positivity
  have hf (x : ℝ) (hx : x ∈ I) : f x ≤ A := hb U Y N x hy hU hx.1 hx.2
  have hi : IntegrableOn f I := by
    have h : IntegrableOn (fun _ => A) I := continuous_const.integrableOn_Icc
    refine h.mono' (densN_meas _ _).norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with x hx
    rw [norm_norm]
    exact hf x hx
  have hj : IntegrableOn (fun _ => 2*D^2) I := continuous_const.integrableOn_Icc
  have hk := hi.const_mul (2*A)
  have hbnd (x : ℝ) (hx : x ∈ I) : ‖Z U x‖^2 ≤ 2*D^2+2*A*f x := by
    have hz : ‖Z U x‖ ≤ D + f x := hd X N Y x hX hy hU (Nat.le_ceil _) hx
    have hf' : 0 ≤ f x := norm_nonneg _
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2, sq_nonneg (D-f x),
      mul_le_mul_of_nonneg_right (hf x hx) hf']
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (hj.add hk) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hbnd x hx
  simp only [Pi.add_apply]
  rw [integral_add hj hk,integral_const_mul (2*A) f,setIntegral_const]
  unfold I
  rw [Real.volume_real_Icc,
    max_eq_left (by linarith),smul_eq_mul]
  have hs : Y ≤ U*Real.log Y := hU.trans (le_mul_of_one_le_right hu.le hl)
  calc
    _ ≤ (4*Y-Y/2)*(2*D^2)+2*A*(10368*Y) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass_control hu hy' N) (by positivity : 0 ≤ 2*A))
    _ = 7*D^2*Y+20736*B*U*Real.log Y := by unfold A; field_simp;ring
    _ ≤ (8*D^2+20736*B)*U*Real.log Y := by
      linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg D),mul_nonneg (sq_nonneg D) hy'.le]

end Patch5
end


section
open MeasureTheory TriSD3Local
noncomputable section
namespace Patch5

/- Shift the cell count of the verified Z084V2 (ZetaLocalPack.total_bound)
   to the actual left endpoint; unit_bound and row_bound are used as imported. -/
lemma span {Y u w : ℝ} (hY : 6 ≤ Real.log Y) {S : Finset ℝ}
    (hS : ZetaLocalPack.good Y S) (hw : 2 ≤ w)
    (hr : ∀ y ∈ S, u ≤ y ∧ y ≤ u+w) :
    ∑ y ∈ S, wt y ≤ 200*w*Real.log Y := by
  let N := ⌊w⌋₊+1
  have hm : ∀ y ∈ S, ⌊y-u⌋₊ ∈ Finset.range N := by
    intro y hy
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hr y hy).2])))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _i ∈ Finset.range N, 100 * Real.log Y := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply ZetaLocalPack.unit_bound hY (hS.subset (Finset.filter_subset _ _)) (u+(i:ℝ))
      intro y hy
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      rw [← he]
      constructor <;> linarith [Nat.floor_le (sub_nonneg.mpr (hr y hy).1),Nat.lt_floor_add_one (y-u)]
    _ = (N:ℝ) * (100 * Real.log Y) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := by
      have hN : (N:ℝ) ≤ 2*w := by
        unfold N
        push_cast
        linarith [Nat.floor_le (by linarith : 0 ≤ w)]
      linarith only [mul_le_mul_of_nonneg_right hN (show 0 ≤ Real.log Y by linarith)]

lemma rough {K : ℝ → ℝ} {A : ℝ} (hd : Decay K A) {u w : ℝ} {S : Finset ℝ}
    (b : ℝ → ℝ) (hu : 10 ≤ u) (hw : 2 ≤ w) (hw' : w ≤ 2*u)
    (hr : ∀ y ∈ S, u ≤ y ∧ y ≤ u+w)
    (hb : ∀ y ∈ S, 0 ≤ b y ∧ b y ≤ wt y)
    (hp : ∀ y ∈ S, 0 < wt y) :
    Q K S b ≤ (5760000*A)*w*Real.log (u+2)^2 := by
  let Y := (u+2)^6
  have h1 : 1 ≤ Real.log (u+2) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have he : Real.log Y = 6*Real.log (u+2) := by unfold Y; rw [Real.log_pow]; norm_num
  have hY : 6 ≤ Real.log Y := by linarith
  have hS : ZetaLocalPack.good Y S := by
    intro y hy
    obtain ⟨h2,h3⟩ := hr y hy
    have h4 : (u+2)^2 ≤ Y := pow_le_pow_right₀ (by linarith : 1 ≤ u+2) (by decide : 2 ≤ 6)
    refine ⟨by linarith,by nlinarith, ZetaLocalPack.zero_of_mult ?_⟩
    have h5 := hp y hy
    exact Nat.cast_pos.mp h5
  let κ := fun d => (K d:ℂ)
  have hk : ∀ d, ‖κ d‖ ≤ A / (1+d^2) := by
    intro d
    rw [show ‖κ d‖ = |K d| by simp [κ]]
    exact hd.bound1 d
  have ha := hd.pos
  calc
    _ ≤ ∑ y ∈ S, wt y * (800*A*Real.log Y) := by
      apply Finset.sum_le_sum
      intro y hy
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (ZetaLocalPack.row_bound hY hS ha κ hk y) (wt_nonneg y))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      rw [← mul_assoc,show ‖κ (y-z)‖ = |K (y-z)| by simp [κ]]
      apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hb _ hy).1 (hb _ hz).1))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hb _ hy).2 (hb _ hz).2 (hb _ hz).1 (wt_nonneg y)) (abs_nonneg _)
    _ ≤ (200*w*Real.log Y) * (800*A*Real.log Y) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (span hY hS hw hr)
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by rw [he];ring

end Patch5
end
end


section
noncomputable section
namespace Patch5
open Finset

def sel (c : ℝ) (t : ℕ → ℝ) (a T : ℝ) :=
  (Finset.range ⌈T⌉₊).filter (fun j =>
    a < t j ∧ t j + width c t j ≤ T ∧ t 0 + width c t 0 ≤ t j)

variable {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}

private lemma start_le (hp : Patch c t φ) (j : ℕ) : (j:ℝ) ≤ t j := by
  induction j with
  | zero => simp only [Nat.cast_zero];linarith [hp.init]
  | succ j ih =>
    rw [hp.step]
    push_cast
    linarith [hp.toGrid.wide j]

private lemma active (hp : Patch c t φ) (S : Finset ℕ) (x : ℝ) :
    (S.filter (fun j => φ j x ≠ 0)).card ≤ 3 := by
  let U := S.filter (fun j => φ j x ≠ 0)
  have hs (j : ℕ) (hj : j ∈ U) : x ∈ Set.Icc (t j) (t j+width c t j) := by
    by_contra hx
    exact (mem_filter.mp hj).2 (((hp.reg j).2 x).2.1 hx)
  by_cases h : U.Nonempty
  · let i := U.min' h
    have hi := hs i (min'_mem U h)
    have hu : U ⊆ Icc i (i+2) := by
      intro j hj
      refine mem_Icc.mpr ⟨min'_le U _ hj,?_⟩
      by_contra! hji
      have hj' := hs j hj
      have h3 := hp.toGrid.step_le hji
      rw [hp.step (i+1),hp.step i] at h3
      linarith [hi.2, hj'.1, hp.toGrid.wmono (show i ≤ i+1 by omega),
        hp.toGrid.wpos (i+2)]
    exact (card_le_card hu).trans (by rw [Nat.card_Icc];omega)
  · change U.card ≤ 3
    simp [not_nonempty_iff_eq_empty.mp h]

private lemma selected_square (hp : Patch c t φ) (a T x : ℝ) :
    (∑ j ∈ sel c t a T, φ j x ^ 2) ≤ 1 := by
  by_cases hx : t 0 + width c t 0 ≤ x
  · exact ((hp.part x hx).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq (hp.part x hx).tsum_eq
  have hzero : (∑ j ∈ sel c t a T, φ j x ^ 2) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hi := (mem_filter.mp hj).2.2.2
    have h0 := ((hp.reg j).2 x).2.1 (fun hs => hx (hi.trans hs.1))
    simp [h0]
  rw [hzero]
  norm_num

private lemma selected_full (hp : Patch c t φ) {a T x : ℝ}
    (ha : 0 ≤ a) (ht : (t 0 + width c t 0)^2 ≤ T)
    (hx : 4*Real.sqrt T < edgeDist a T x) :
    (∑ j ∈ sel c t a T, φ j x ^ 2) = 1 := by
  have hle := (Real.le_sqrt (by linarith [hp.init,hp.toGrid.wpos 0])
    (by linarith [sq_nonneg (t 0 + width c t 0)])).mpr ht
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hx
  have hn := Real.sqrt_nonneg T
  have hx' : t 0 + width c t 0 ≤ x := by linarith
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) (hp.part x hx')
  intro j hj
  by_contra! h0
  have hφ : φ j x ≠ 0 := by intro hz;simp [hz] at h0
  have hS : x ∈ Set.Icc (t j) (t j + width c t j) :=
    Classical.byContradiction fun hz => hφ (((hp.reg j).2 x).2.1 hz)
  have hw : width c t j ≤ 4*Real.sqrt T := by
    unfold width
    exact mul_le_mul hp.hi (Real.sqrt_le_sqrt (by linarith [hS.1]))
      (Real.sqrt_nonneg _) (by norm_num)
  apply hj
  refine mem_filter.mpr ⟨mem_range.mpr ?_,by linarith [hS.2],
    by linarith [hS.1],by linarith [hS.2,hp.toGrid.wupper j]⟩
  have hj' : (j:ℝ) < (⌈T⌉₊:ℝ) := by linarith [Nat.le_ceil T,start_le hp j,hS.1]
  exact_mod_cast hj'

private lemma diff_phi (hp : Patch c t φ) (j : ℕ) (x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (ha : φ j x ≠ 0 ∨ φ j z ≠ 0) :
    (φ j x - φ j z)^2 ≤ 192*((x-z)^2/min x z) := by
  have hactive (u : ℝ) (h : φ j u ≠ 0) : u ≤ 3*t j := by
    have hS : u ∈ Set.Icc (t j) (t j + width c t j) :=
      Classical.byContradiction fun hn => h (((hp.reg j).2 u).2.1 hn)
    linarith [hS.2,hp.toGrid.wupper j]
  have hm : min x z ≤ 3*t j := by
    rcases ha with h|h
    · exact (min_le_left _ _).trans (hactive x h)
    · exact (min_le_right _ _).trans (hactive z h)
  have hw := hp.toGrid.wpos j
  have hmp : 0 < min x z := lt_min hx hz
  have hw' : Real.sqrt (t j) ≤ width c t j :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hp.lo
  have hs : t j ≤ width c t j ^ 2 := by
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw' 2
    rwa [Real.sq_sqrt (show 0 ≤ t j by linarith [hp.toGrid.ten j])] at he
  have hdiff : ‖φ j x - φ j z‖ ≤ (8 / width c t j) * ‖x-z‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ z) (Set.mem_univ x)
    · intro u _
      exact ((hp.reg j).1 1).differentiable (by norm_num) u
    · intro u _
      exact ((hp.reg j).2 u).2.2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  simp only [Real.norm_eq_abs,mul_pow,div_pow,sq_abs] at hsq
  refine hsq.trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) hmp]
  nlinarith only [mul_le_mul_of_nonneg_left (show min x z ≤ 3*width c t j ^ 2 by linarith)
    (sq_nonneg (x-z))]

private lemma diff_total (hp : Patch c t φ) (S : Finset ℕ) (y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
    (∑ j ∈ S, (φ j y - φ j z)^2) ≤ 1152*((y-z)^2/min y z) := by
  let U := S.filter (fun j => φ j y ≠ 0) ∪ S.filter (fun j => φ j z ≠ 0)
  have hu : U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : U.card ≤ 6 := (card_union_le _ _).trans (Nat.add_le_add (active hp S y) (active hp S z))
  have hs : (∑ j ∈ U, (φ j y - φ j z)^2) = ∑ j ∈ S, (φ j y - φ j z)^2 := by
    refine sum_subset hu ?_
    intro j hj hn
    have h0 : φ j y = 0 := by
      by_contra h
      exact hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj,h⟩)))
    have h1 : φ j z = 0 := by
      by_contra h
      exact hn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,h⟩)))
    simp [h0,h1]
  rw [← hs]
  refine (sum_le_card_nsmul U _ (192*((y-z)^2/min y z)) ?_).trans ?_
  · intro j hj
    apply diff_phi hp j y z hy hz
    rcases mem_union.mp hj with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  · rw [nsmul_eq_mul]
    have hc' : (U.card:ℝ) ≤ 6 := by exact_mod_cast hc
    nlinarith only [mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ (y-z)^2/min y z by positivity)]


private lemma defect_bound (hp : Patch c t φ) {a T y z : ℝ}
    (ha : 0 ≤ a) (ht : (t 0 + width c t 0)^2 ≤ T) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ 1 - ∑ j ∈ sel c t a T, φ j y * φ j z ∧
    1 - (∑ j ∈ sel c t a T, φ j y * φ j z) ≤ 576 * defect a T y z := by
  let S := sel c t a T
  have he : (∑ j ∈ S, (φ j y - φ j z)^2) =
      (∑ j ∈ S, φ j y^2) + (∑ j ∈ S, φ j z^2) - 2*(∑ j ∈ S, φ j y * φ j z) := by
    rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  constructor
  · have hn : 0 ≤ (∑ j ∈ S, (φ j y - φ j z)^2) := sum_nonneg (fun _ _ => sq_nonneg _)
    linarith only [hn,he,selected_square hp a T y,selected_square hp a T z]
  have hs : 0 ≤ ∑ j ∈ S, φ j y * φ j z :=
    sum_nonneg (fun j _ => mul_nonneg (((hp.reg j).2 y).1) (((hp.reg j).2 z).1))
  unfold defect
  split
  · have hm : 0 ≤ min (1:ℝ) ((y-z)^2/min y z) := by positivity
    linarith only [hm,hs]
  · rename_i h
    obtain ⟨h1,h2⟩ := lt_min_iff.mp (lt_of_not_ge h)
    rw [add_zero]
    by_cases hl : (y-z)^2/min y z ≤ 1
    · rw [min_eq_right hl]
      have hfy := selected_full hp ha ht h1
      have hfz := selected_full hp ha ht h2
      linarith only [he,hfy,hfz,diff_total hp S y z hy hz]
    · rw [min_eq_left (le_of_not_ge hl)]
      linarith only [hs]

private lemma glue_cell {m K : ℝ → ℝ} {a T A : ℝ} {Γ : Finset ℝ}
    (hp : Patch c t φ) (hk : Decay K A) (hm : Band m a T Γ)
    (ht : (t 0 + width c t 0)^2 ≤ T) {y z : ℝ} (hy : y ∈ Γ) (hz : z ∈ Γ) :
    m y * m z * K (y-z) ≤
      (∑ j ∈ sel c t a T, (m y * φ j y)*(m z * φ j z)*K (y-z)) +
        576*A*cost m a T y z := by
  have hmy := ((hm.full y).mp hy).2
  have hmz := ((hm.full z).mp hz).2
  let B := ∑ j ∈ sel c t a T, φ j y * φ j z
  have he : (∑ j ∈ sel c t a T, (m y * φ j y)*(m z * φ j z)*K (y-z)) =
      m y * m z * K (y-z) * B := by
    unfold B
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  obtain ⟨hl,hr⟩ := defect_bound hp hm.nonneg ht (hm.pos hy) (hm.pos hz)
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hk.bound1 (y-z))) hl)
    (show 0 ≤ m y*m z by positivity)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
    (div_nonneg hk.pos.le (by positivity : (0:ℝ) ≤ 1+(y-z)^2)))
    (show 0 ≤ m y*m z by positivity)
  rw [he]
  apply sub_le_iff_le_add'.mp
  refine le_trans ?_ (le_trans (h1.trans h2) ?_)
  · unfold B
    exact le_of_eq (by ring)
  · unfold cost
    exact le_of_eq (by ring)


theorem glue {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} (hp : Patch c t φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → ℝ) (A : ℝ), Decay K A →
    ∀ (m : ℝ → ℝ) (a T : ℝ) (Γ : Finset ℝ), Band m a T Γ →
    (t 0 + width c t 0)^2 ≤ T →
    Q K Γ m ≤ (∑ j ∈ sel c t a T, Q K Γ (fun y => m y * φ j y)) + C*A*total m a T Γ := by
  refine ⟨576, by norm_num,?_⟩
  intro K A hk m a T Γ hm ht
  unfold Q total
  conv_rhs =>
    lhs
    rw [sum_comm]
    arg 2
    ext
    rw [sum_comm]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  apply sum_le_sum
  intro z hz
  exact glue_cell hp hk hm ht hy hz

end Patch5
end
end


section
open Finset
noncomputable section
namespace Patch5

variable {c : ℝ} {t : ℕ → ℝ}


lemma Grid.total_w (g : Grid c t) {B : ℝ} (hb : 0 ≤ B) (J : Finset ℕ)
    (hj : ∀ j ∈ J, t j + width c t j / 2 ≤ B) : ∑ j ∈ J, width c t j ≤ 2*B := by
  rcases J.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    positivity
  let n := J.max' h
  have hn := hj n (J.max'_mem h)
  have sub : J ⊆ range (n+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (J.le_max' _ hi))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (g.wpos i).le)).trans ?_
  calc
    _ = ∑ j ∈ range (n+1), 2*(t (j+1)-t j) := by
      apply sum_congr rfl
      intro i _
      rw [g.step]; ring
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub, g.step]
      linarith [g.init]

lemma log_hi5 (Y : ℝ) (m : ℕ) (hp : 0 < Y) :
    Real.log (hi Y m) =
      Real.log (2 * Real.pi) + 2*Real.log 16 +
        (Real.log 2+3/10)/(m:ℝ) + Real.log Y/m := by
  unfold hi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hp,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,
    show (512:ℝ)*Real.pi = 2 * Real.pi * 16^2 by ring,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring

lemma bad_interval5 {Y u : ℝ} {m : ℕ} (hp : 0 < Y) (hu : 0 < u) (hm : 2 ≤ m)
    (h : Real.log Y ∈ Set.Icc
      (2*(m:ℝ)*(Real.log (u/(2*Real.pi))/2-Real.log 16)-Real.log 2-3/10)
      (2*(m:ℝ)*(Real.log (u/(2*Real.pi))/2)+(m:ℝ)/2+3/10)) :
    lo Y m ≤ u ∧ u ≤ hi Y m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Set.mem_Icc,Real.log_div hu.ne' (by positivity)] at h
  constructor
  · apply (Real.log_le_log_iff (by unfold lo;positivity) hu).mp
    unfold lo
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hp,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    field_simp
    linarith [h.2]
  · apply (Real.log_le_log_iff hu (by unfold hi; positivity)).mp
    rw [log_hi5 _ _ hp]
    field_simp
    linarith [h.1]


lemma log_bad5 {Y z : ℝ} {m : ℕ} (hp : 0 < Y) (hz : 10 ≤ z) (hm : 2 ≤ m)
    (hh : z ≤ hi Y m) : Real.log (z + 2) ≤ 42 + Real.log Y/(m:ℝ) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hz' : 0 < z := by linarith
  have h₁ := Real.log_le_log (by positivity : 0 < z+2) (show z + 2 ≤ 2*z by linarith)
  rw [Real.log_mul (by positivity) hz'.ne'] at h₁
  have h₂ := Real.log_le_log hz' hh
  rw [log_hi5 _ _ hp] at h₂
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₃ : (Real.log 2+3/10)/(m:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
    linarith
  linarith [Real.pi_lt_four,Real.log_le_sub_one_of_pos (by positivity : 0 < 2*Real.pi),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

lemma classify_bad5 {Y z : ℝ} {m : ℕ} (hp : 0 < Y) (hY : 10 ≤ Real.log Y)
    (hz : 10 ≤ z) (hm : 2 ≤ m) (hh : z ≤ hi Y m) :
    Real.log (z + 2)^2 ≤ 10000*Real.log Y ∨
    m ∈ idx Y ∧ Real.log (z+2)^2 ≤ 10000*(Real.log Y/(m:ℝ))^2 := by
  have hu := log_bad5 hp hz hm hh
  have hz' : 0 ≤ Real.log (z+2) := Real.log_nonneg (by linarith)
  have hp' : 0 ≤ Real.log Y/6 := by linarith
  have hsq := Real.sq_sqrt hp'
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  by_cases h : m < ⌈Real.sqrt (Real.log Y/6)⌉₊
  · right
    refine ⟨mem_Ico.mpr ⟨hm,h⟩,?_⟩
    have ht := Nat.lt_ceil.mp h
    have h₁ : 1 ≤ Real.log Y/(m:ℝ) := by
      rw [le_div_iff₀ mp]
      nlinarith [sq_nonneg (Real.sqrt (Real.log Y/6)-1)]
    have hu' : Real.log (z+2) ≤ 43*(Real.log Y/(m:ℝ)) := by linarith
    nlinarith [sq_le_sq₀ hz' (show 0 ≤ 43*(Real.log Y/(m:ℝ)) by linarith) |>.mpr hu',
      sq_nonneg (Real.log Y/(m:ℝ))]
  · left
    have h₁ := (Nat.le_ceil (Real.sqrt (Real.log Y/6))).trans
      (show (⌈Real.sqrt (Real.log Y/6)⌉₊:ℝ) ≤ m by exact_mod_cast le_of_not_gt h)
    have h₂ : Real.log Y ≤ 6*(m:ℝ)^2 := by
      nlinarith [(sq_le_sq₀ (Real.sqrt_nonneg _) mp.le).mpr h₁]
    have h₃ : (Real.log Y/(m:ℝ))^2 ≤ 6 * Real.log Y := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Real.log Y by linarith)]
    have h₄ := (sq_le_sq₀ hz' (hz'.trans hu)).mpr hu
    nlinarith [sq_nonneg (Real.log Y/(m:ℝ)-42)]


def fee5 (Y T z : ℝ) (m : ℕ) : ℝ :=
  if lo Y m/4 ≤ T ∧ z ≤ hi Y m then (Real.log Y/(m:ℝ))^2 else 0
def top5 (Y T : ℝ) : ℝ := if T = Y then Real.log Y^2 else 0

lemma fee5_pos (Y T z : ℝ) (m : ℕ) : 0 ≤ fee5 Y T z m := by
  unfold fee5
  split <;> positivity

lemma top5_pos (Y T : ℝ) : 0 ≤ top5 Y T := by
  unfold top5
  split <;> positivity

lemma fee5_point (g : Grid c t) {Y T : ℝ} (hp : 0 < Y) (hY : 10 ≤ Real.log Y)
    (hT : T ≤ Y) (j : ℕ) (hj : t j + width c t j ≤ T) :
    (t j + width c t j < Y ∧ free Y (t j) (t j + width c t j)) ∨
    Real.log (t j+2)^2 ≤
      10000 * (Real.log Y + (∑ m ∈ idx Y, fee5 Y T (t j) m) + top5 Y T) := by
  have hs := sum_nonneg (s:=idx Y) (fun m _ => fee5_pos Y T (t j) m)
  have ht := top5_pos Y T
  have hz := g.ten j
  by_cases h : t j + width c t j < Y
  · by_cases h' : free Y (t j) (t j + width c t j)
    · exact Or.inl ⟨h,h'⟩
    right
    unfold free at h'
    push Not at h'
    obtain ⟨m,hm,u,hu,he⟩ := h'
    obtain ⟨hl,hh⟩ := bad_interval5 hp (by linarith [hu.1] : 0 < u) hm (not_not.mp he)
    have hh' := hu.1.trans hh
    rcases classify_bad5 hp hY hz hm hh' with h₁ | ⟨hm',h₁⟩
    · linarith
    have h₂ : lo Y m/4 ≤ T := by linarith [hu.1,hu.2]
    have h₃ := single_le_sum (f:=fee5 Y T (t j))
      (fun i _ => fee5_pos Y T (t j) i) hm'
    rw [show fee5 Y T (t j) m = (Real.log Y/(m:ℝ))^2 by
          exact ite_eq_left ⟨h₂,hh'⟩] at h₃
    linarith
  · right
    have h' : T = Y := by linarith
    rw [top5,ite_eq_left h']
    have hz' := Real.log_nonneg (show 1 ≤ t j + 2 by linarith)
    have hu := Real.log_le_log (show 0 < t j+2 by linarith)
      (show t j+2 ≤ 2*Y by linarith [g.wpos j])
    rw [Real.log_mul (by norm_num) hp.ne'] at hu
    have hu' : Real.log (t j+2) ≤ 2*Real.log Y := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [(sq_le_sq₀ hz' (hz'.trans hu')).mpr hu',sq_nonneg (Real.log Y)]


lemma total_fee5 (g : Grid c t) {Y a T : ℝ} (hp : 0 < Y) (ht : 0 < T)
    (J : Finset ℕ) (hj : ∀ j ∈ J, a < t j ∧ t j + width c t j ≤ T) (m : ℕ) :
    (∑ j ∈ J, width c t j * fee5 Y T (t j) m) ≤
      2 * (if lo Y m/4 ≤ T ∧ a < 2*hi Y m then
        min T (2*hi Y m)*(Real.log Y/(m:ℝ))^2 else 0) := by
  have hx : 0 < hi Y m := by unfold hi; positivity
  let P := fun j => lo Y m/4 ≤ T ∧ t j ≤ hi Y m
  have h₁ : (∑ j ∈ J, width c t j * fee5 Y T (t j) m) =
      (∑ j ∈ J.filter P, width c t j) * (Real.log Y/(m:ℝ))^2 := by
    rw [sum_mul,sum_filter]
    apply sum_congr rfl
    intro j _
    simp only [fee5,mul_ite,mul_zero]
  rw [h₁]
  split
  next =>
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply g.total_w (by positivity)
    intro j h
    obtain ⟨hj',_,hhi⟩ := mem_filter.mp h
    exact le_min (by linarith [(hj j hj').2,g.wpos j]) (by linarith [g.wupper j])
  next hn =>
    have hem : J.filter P = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j h
      obtain ⟨hj',hl,hhi⟩ := mem_filter.mp h
      exact hn ⟨hl,by linarith [(hj j hj').1]⟩
    rw [hem,sum_empty,zero_mul,mul_zero]

lemma total_top5 {Y a T : ℝ} (hp : 0 < Y) (hY : 10 ≤ Real.log Y)
    (haT : a < T) (ht : 0 < T) : T*top5 Y T ≤ topBox Y a T := by
  by_cases h : T = Y
  · subst T
    have h₁ : Y/Real.log Y^2 ≤ 2*Y := by
      have h₂ : 1 ≤ Real.log Y^2 := by nlinarith
      exact (div_le_self hp.le h₂).trans (by linarith)
    rw [top5,ite_eq_left rfl,topBox,ite_eq_left ⟨haT,h₁⟩,min_self]
  · rw [top5,ite_eq_right h,mul_zero]
    unfold topBox
    split <;> positivity


lemma avg_fee5 (g : Grid c t) {Y a T : ℝ} (hp : 0 < Y) (hY : 10 ≤ Real.log Y)
    (haT : a < T) (ht : 0 < T) (J : Finset ℕ)
    (hj : ∀ j ∈ J, a < t j ∧ t j + width c t j ≤ T) :
    (∑ j ∈ J, width c t j * (Real.log Y + (∑ m ∈ idx Y, fee5 Y T (t j) m) + top5 Y T))
      ≤ 2 * (T*Real.log Y + boxes Y a T + topBox Y a T) := by
  have hw : (∑ j ∈ J, width c t j) ≤ 2*T :=
    g.total_w ht.le J (fun j h => by linarith [(hj j h).2,g.wpos j])
  have h₁ := mul_le_mul_of_nonneg_right hw (show 0 ≤ Real.log Y by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hw (top5_pos Y T)
  have h₃ := total_top5 hp hY haT ht
  have h₄ : (∑ j ∈ J, width c t j * (∑ m ∈ idx Y, fee5 Y T (t j) m)) ≤ 2 * boxes Y a T := by
    simp only [mul_sum]
    rw [sum_comm,boxes,mul_sum]
    exact sum_le_sum (fun m _ => total_fee5 g hp ht J hj m)
  simp only [mul_add,sum_add_distrib,← sum_mul]
  linarith


theorem scalar (hg : Grid c t) (Y a T C : ℝ) (hY : 10 ≤ Real.log Y) (hp : 0 < Y)
    (ha : 0 ≤ a) (haT : a < T) (hT : T ≤ Y) (hC : 0 < C) (J : Finset ℕ)
    (hj : ∀ j ∈ J, a < t j ∧ t j + width c t j ≤ T) (G : ℕ → ℝ)
    (hrough : ∀ j ∈ J, G j ≤ C*width c t j*Real.log (t j+2)^2)
    (hgood : ∀ j ∈ J, t j + width c t j < Y → free Y (t j) (t j + width c t j) →
      G j ≤ C*width c t j*Real.log Y) :
    ∑ j ∈ J, G j ≤ 10000000*C*(T*Real.log Y + boxes Y a T + topBox Y a T) := by
  have ht := lt_of_le_of_lt ha haT
  refine le_trans ?_ (le_of_eq
    (show 5000000*C * (2*(T*Real.log Y + boxes Y a T + topBox Y a T)) =
      10000000*C*(T*Real.log Y + boxes Y a T + topBox Y a T) by ring))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_fee5 hg hp hY haT ht J hj) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j h
  have hw := hg.wpos j
  have hs := sum_nonneg (s:=idx Y) (fun m _ => fee5_pos Y T (t j) m)
  have ht' := top5_pos Y T
  rw [show 5000000*C * (width c t j * (Real.log Y + (∑ m ∈ idx Y, fee5 Y T (t j) m) + top5 Y T)) =
      C * width c t j * (5000000 * (Real.log Y + (∑ m ∈ idx Y, fee5 Y T (t j) m) + top5 Y T))
      by ring]
  rcases fee5_point hg hp hY hT j (hj j h).2 with ⟨hy,hf⟩|hr
  · exact (hgood j h hy hf).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · exact (hrough j h).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Patch5
end
end


section
open MeasureTheory TriSD3Local TriSD3Proof Filter
noncomputable section
namespace Patch5

lemma wall_cont (U L : ℝ) (hU : 1 ≤ U) :
    Continuous (wall L (fun y => wt y * atten U y)) := by
  unfold wall
  apply continuous_tsum _ (alpha_summable hU)
  · intro y x
    simp only [atten]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_of_nonneg (mul_nonneg (wt_nonneg _) (Real.exp_pos _).le)]
    exact (alpha_norm U y).symm.le
  · intro y
    fun_prop

lemma wall_eq (U L x : ℝ) (hx : 0 < x) :
    ‖wall L (fun y => wt y * atten U y) (Real.log x-L)‖^2 / x = ‖Z U x‖^2 := by
  have hh : Z U x = wall L (fun y => wt y * atten U y) (Real.log x-L) / (Real.sqrt x:ℂ) := by
    unfold Z wall
    rw [← tsum_div_const]
    refine tsum_congr fun y => ?_
    rw [cpow_rho hx]
    simp only [e,alpha,atten,Complex.ofReal_mul,add_sub_cancel,mul_div_assoc]
    rw [mul_comm (y:ℂ)]
  rw [hh,norm_div,Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,Real.sq_sqrt hx.le]

lemma log_move {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in Set.Icc (Real.log a-L) (Real.log b-L), f t) =
      ∫ x in Set.Icc a b, f (Real.log x-L)/x := by
  have hb := ha.trans_le hab
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0:ℝ) := by
    rw [Set.uIcc_of_le hab]
    exact fun _ hx => ha.trans_le hx.1
  have hg := intervalIntegral.integral_comp_mul_deriv (a:=a) (b:=b)
    (f:=fun x => Real.log x-L) (f':=fun x => x⁻¹)
    (fun x hx => (Real.hasDerivAt_log (show (0:ℝ) < x from hsub hx).ne').sub_const L)
    (continuousOn_id.inv₀ (fun x hx => (show (0:ℝ) < x from hsub hx).ne')) hf
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le
    (show Real.log a-L ≤ Real.log b-L by linarith [Real.log_le_log ha hab])] at hg
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  simpa only [Function.comp_apply,div_eq_mul_inv] using hg.symm

lemma weighted_wall {k : ℝ → ℝ} (hk : Window k)
    (hs : ∀ u : ℝ, u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10) → k u = 0)
    (U Y R : ℝ) (hU : 1 ≤ U) (hY : 4 ≤ Y)
    (hR : ∀ t, k t ≤ R) :
    Integrable (fun t => k t * ‖wall (Real.log Y) (fun y => wt y * atten U y) t‖^2) ∧
    (∫ t : ℝ, k t * ‖wall (Real.log Y) (fun y => wt y * atten U y) t‖^2) ≤
      R * (∫ x in Set.Icc (Y/2) (4*Y), ‖Z U x‖^2) := by
  let f := fun t => ‖wall (Real.log Y) (fun y => wt y * atten U y) t‖^2
  have hf : Continuous f := (wall_cont U _ hU).norm.pow _
  have hi : Integrable (fun t => k t * f t) :=
    (hk.cont.mul hf).integrable_of_hasCompactSupport hk.supp.mul_right
  refine ⟨hi,?_⟩
  let I := Set.Icc (Real.log (Y/2)-Real.log Y) (Real.log (4*Y)-Real.log Y)
  have hY' : 0 < Y := by linarith
  have hsub : Set.Icc (-3/10:ℝ) (Real.log 2+3/10) ⊆ I := by
    intro t ht
    unfold I
    rw [Real.log_div hY'.ne' (by norm_num), Real.log_mul (by norm_num) hY'.ne',
        show Real.log 4 = 2*Real.log 2 by
          rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring]
    exact ⟨by linarith [ht.1,Real.log_two_gt_d9],by linarith [ht.2,Real.log_two_gt_d9]⟩
  have he : (∫ t in I, f t) = ∫ x in Set.Icc (Y/2) (4*Y), ‖Z U x‖^2 := by
    unfold I
    rw [log_move (by positivity) (by linarith) _ f hf]
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun x hx => wall_eq U _ x (by linarith [hx.1])
  change (∫ t : ℝ, k t*f t) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=I)
    (f:=fun t => k t*f t) (fun t ht => by rw [hs t (mt (@hsub t) ht),zero_mul]),← he,
    ← integral_const_mul]
  refine integral_mono hi.integrableOn (hf.integrableOn_Icc.const_mul _) ?_
  exact fun t => mul_le_mul_of_nonneg_right (hR t) (sq_nonneg _)

end Patch5
end
end


section
open MeasureTheory TriSD3Local TriSD3Proof Filter
noncomputable section
namespace Patch5

lemma spectrum (hRH : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ a T : ℝ, 0 ≤ a → a < T → ∃ Γ : Finset ℝ,
    Band wt a T Γ ∧ (2 ≤ T → total wt a T Γ ≤ D*(1+Real.sqrt T*Real.log (2+T)^3)) := by
  obtain ⟨D,hD,h⟩ := Conjectures.TriangleLogSaving.Z05bV2 hRH
  refine ⟨D,hD,fun a T ha hat => ?_⟩
  by_cases ht : 2 ≤ T
  · obtain ⟨Γ,hΓ,hb⟩ := h a T ht ha hat
    refine ⟨Γ,⟨ha,fun y => ?_⟩,fun _ => ?_⟩
    · rw [hΓ]
      exact and_congr Iff.rfl Nat.cast_pos.symm
    · simp only [Nat.cast_mul] at hb
      exact hb
  · obtain ⟨Γ,hΓ,_⟩ := h a 2 le_rfl ha (by linarith)
    refine ⟨Γ.filter (fun y => y ≤ T),⟨ha,fun y => ?_⟩,fun h2 => (ht h2).elim⟩
    rw [Finset.mem_filter,hΓ]
    change (y ∈ Set.Ioc a 2 ∧ 0 < mult y) ∧ y ≤ T ↔ y ∈ Set.Ioc a T ∧ 0 < (mult y:ℝ)
    rw [Nat.cast_pos]
    exact ⟨fun h1 => ⟨⟨h1.1.1.1,h1.2⟩,h1.1.2⟩,fun h1 =>
      ⟨⟨⟨h1.1.1,h1.1.2.trans (le_of_not_ge ht)⟩,h1.2⟩,h1.1.2⟩⟩

def sharp (a T x : ℝ) := ∑ᶠ y : ℝ, if a < y ∧ y ≤ T then
    (mult y:ℂ)*e (y*Real.log x) else 0

lemma sharp_eq {a T : ℝ} {Γ : Finset ℝ} (h : Band wt a T Γ) (L x : ℝ) :
    sharp a T x = wave L Γ wt (Real.log x-L) := by
  unfold sharp wave
  rw [finsum_eq_sum_of_support_subset _ (s:=Γ)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : a < y ∧ y ≤ T := ((h.full _).1 hy).1
    simp only [hy',e,add_sub_cancel,wt,Complex.ofReal_natCast]
    rw [mul_comm y]
    rfl
  · intro y hy
    apply (h.full y).2
    change (if a < y ∧ y ≤ T then (mult y:ℂ)*e (y*Real.log x) else 0) ≠ 0 at hy
    split at hy
    · rename_i hI
      refine ⟨hI,?_⟩
      change 0 < (mult y:ℝ)
      rw [Nat.cast_pos]
      exact Nat.pos_of_ne_zero fun hn => hy (by simp [hn])
    · exact (hy rfl).elim

lemma globalize {a T Y : ℝ} {Γ : Finset ℝ} (h : Band wt a T Γ) (hY : 0 < Y)
    {k : ℝ → ℝ} (hk : Window k) (hm : ∀ t ∈ Set.Icc 0 (Real.log 2), 1 ≤ k t) :
    IntegrableOn (fun x => ‖sharp a T x‖^2/x) (Set.Icc Y (2*Y)) ∧
    (∫ x in Set.Icc Y (2*Y), ‖sharp a T x‖^2/x) ≤ Q (kernel k (Real.log Y)) Γ wt := by
  let f := fun u => ‖wave (Real.log Y) Γ wt u‖^2
  have hf : Continuous f := (wave_cont _ _ _).norm.pow _
  have hn : ∀ x ∈ Set.Icc Y (2*Y), x ≠ 0 := fun _ hx => (hY.trans_le hx.1).ne'
  have hl : ContinuousOn Real.log (Set.Icc Y (2*Y)) :=
    fun x hx => (Real.continuousAt_log (hn x hx)).continuousWithinAt
  have hmove := log_move hY (show Y ≤ 2*Y by linarith) (Real.log Y) f hf
  rw [sub_self,Real.log_mul (by norm_num) hY.ne',show Real.log 2 + Real.log Y - Real.log Y = Real.log 2 by ring] at hmove
  simp only [sharp_eq h (Real.log Y)]
  constructor
  · exact ((hf.comp_continuousOn (hl.sub continuousOn_const)).div continuousOn_id hn).integrableOn_Icc
  · rw [← hmove,← quad_eq hk]
    have hi := wave_int hk (Real.log Y) Γ wt
    apply le_trans _ (setIntegral_le_integral (s:=Set.Icc 0 (Real.log 2)) hi
      (Eventually.of_forall (fun _ => mul_nonneg (hk.nonneg _) (sq_nonneg _))))
    apply integral_mono_ae hf.integrableOn_Icc hi.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact le_mul_of_one_le_left (sq_nonneg _) (hm _ hu)

lemma boxes_nn {Y T : ℝ} (hY : 0 < Y) (hT : 0 ≤ T) (a : ℝ) : 0 ≤ boxes Y a T := by
  unfold boxes hi
  apply Finset.sum_nonneg
  intro m _
  split <;> positivity

lemma top_nn {Y T : ℝ} (hY : 0 < Y) (hT : 0 ≤ T) (a : ℝ) : 0 ≤ topBox Y a T := by
  unfold topBox
  split <;> positivity

end Patch5
end
end


section
open MeasureTheory TriSD3Local TriSD3Proof
noncomputable section
namespace Patch5

theorem high (hRH : RiemannHypothesis) {k : ℝ → ℝ} (hk : Window k)
    (hs : ∀ u : ℝ, u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10) → k u = 0)
    (A D : ℝ) (hA : 0 < A) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Y a T : ℝ) (Γ : Finset ℝ), 4 ≤ Y → Y ≤ T →
    Decay (kernel k (Real.log Y)) A → Band wt a T Γ →
    total wt a T Γ ≤ D * (1+Real.sqrt T*Real.log (2+T)^3) →
    Q (kernel k (Real.log Y)) Γ wt ≤ B*T*Real.log Y := by
  obtain ⟨C,hC,hmass⟩ := lMass wt wt_nonneg abs_sum
  obtain ⟨P,hP,hp⟩ := density_energy hRH
  obtain ⟨R,hr⟩ := hk.supp.exists_bound_of_continuous hk.cont
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr 0)
  have hR' : ∀ t, k t ≤ R := fun t => (le_abs_self _).trans (hr t)
  have hki : 0 ≤ ∫ t : ℝ, k t := integral_nonneg hk.nonneg
  let M := 256*R*P
  refine ⟨128*(M+(∫ t : ℝ, k t)) + 6600*A*D + 64*256^3*A*C^2 + 32768*A*C^2,?_,?_⟩
  · unfold M;positivity
  intro Y a T Γ hY hT hd hΓ ht
  obtain ⟨X,hX,h1,h2⟩ := pickU T (by linarith)
  have hl : 1 ≤ Real.log Y :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  obtain ⟨hi,hw⟩ := weighted_wall hk hs ((X:ℝ)^4) Y R (by linarith) hY hR'
  refine transfer_final hk hd (by linarith) h1 h2 hl hD hΓ wt_nonneg hmass ht hi ?_
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left (hp X Y hX hY (by linarith)) hR).trans
  unfold M
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ R*P*Real.log Y from
    mul_nonneg (by positivity) (by linarith))]

theorem modest (A r : ℝ) (hA : 0 < A) (hr : 1 ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : ℝ → ℝ) (Y a T : ℝ) (Γ : Finset ℝ), 2 ≤ Y → 1 ≤ T → T ≤ r →
    Decay K A → Band wt a T Γ → Q K Γ wt ≤ B*T*Real.log Y := by
  obtain ⟨C,hC,hmass⟩ := lMass wt wt_nonneg abs_sum
  let M := 2*C*(2*r*Real.sqrt (2*r))
  have hr0 : 0 < r := by linarith
  have hM : 0 < M := by unfold M; positivity
  refine ⟨2*A*M^2,by positivity,?_⟩
  intro K Y a T Γ hY hT ht hd hΓ
  have hm : (∑ y ∈ Γ, wt y) ≤ M :=
    hmass.sharp wt_nonneg (by linarith : 1 ≤ 2*r) (by linarith : 2*T ≤ 2*r) Γ
      (fun _ h => hΓ.abs h)
  have hl : 1/2 ≤ Real.log Y := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hY, Real.log_two_gt_d9]
  have h1 : 1/2 ≤ T*Real.log Y := by nlinarith
  calc
    _ ≤ ∑ y ∈ Γ, ∑ z ∈ Γ, wt y * wt z * A := by
      refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nonneg _) (wt_nonneg _))
      exact (le_abs_self _).trans ((hd.bound1 _).trans
        (div_le_self hA.le (le_add_of_nonneg_right (sq_nonneg _))))
    _ = (∑ y ∈ Γ, wt y)^2 * A := by
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ M^2*A := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => wt_nonneg _) hm _) hA.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ M^2*A by positivity)]

end Patch5
end
end


section
open TriSD3Local
noncomputable section
namespace Patch5

variable {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}

def Good (k : ℝ → ℝ) (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (Y C : ℝ) :=
  ∀ j : ℕ, t j + width c t j < Y → free Y (t j) (t j+width c t j) →
    ∀ Γ : Finset ℝ, (∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Icc (t j) (t j+width c t j) ∧ 0 < wt y) →
      Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y) ≤
      C * width c t j * Real.log (t j/(2*Real.pi)) / (2*Real.pi)


lemma patch5_block (hp : Patch c t φ) {K : ℝ → ℝ} {A a T : ℝ} {Γ : Finset ℝ}
    (hd : Decay K A) (h : Band wt a T Γ) {j : ℕ}
    (h₁ : a < t j) (h₂ : t j + width c t j ≤ T) (h₃ : t 0 + width c t 0 ≤ t j) :
    (∃ S : Finset ℝ, (∀ y, y ∈ S ↔ y ∈ Set.Icc (t j) (t j+width c t j) ∧ 0 < wt y) ∧
      Q K Γ (fun y => wt y * φ j y) = Q K S (fun y => wt y * φ j y)) ∧
    Q K Γ (fun y => wt y * φ j y) ≤ (5760000*A)*width c t j*Real.log (t j+2)^2 := by
  let S := Γ.filter (fun y => y ∈ Set.Icc (t j) (t j+width c t j))
  have hS (y : ℝ) : y ∈ S ↔ y ∈ Set.Icc (t j) (t j+width c t j) ∧ 0 < wt y := by
    unfold S
    rw [Finset.mem_filter,h.full]
    exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨⟨h₁.trans_le e.1.1,e.1.2.trans h₂⟩,e.2⟩,e.1⟩⟩
  have hs : S ⊆ Γ := Finset.filter_subset _ _
  have h0 (y : ℝ) (hy : y ∈ Γ) (hn : y ∉ S) : φ j y = 0 :=
    ((hp.reg j).2 y).2.1 (fun h' => hn (Finset.mem_filter.mpr ⟨hy,h'⟩))
  have he : Q K Γ (fun y => wt y * φ j y) = Q K S (fun y => wt y * φ j y) := by
    unfold Q
    refine (Finset.sum_subset hs ?_).symm.trans ?_
    · intro y hy hn
      simp [h0 y hy hn]
    · apply Finset.sum_congr rfl
      intro y _
      symm
      apply Finset.sum_subset hs
      intro z hz hn
      simp [h0 z hz hn]
  refine ⟨⟨S,hS,he⟩,?_⟩
  rw [he]
  refine rough hd _ (hp.toGrid.ten j) (hp.toGrid.wide j) (hp.toGrid.wupper j)
    (fun y hy => ((hS y).mp hy).1) ?_ (fun y hy => ((hS y).mp hy).2)
  intro y hy
  have hy' := h₃.trans ((hS y).mp hy).1.1
  have hpart := hp.part y hy'
  have hsq := (hpart.summable.le_tsum j (fun i _ => sq_nonneg _)).trans_eq hpart.tsum_eq
  have hm := (wt_nonneg y)
  exact ⟨mul_nonneg hm (((hp.reg j).2 y).1),mul_le_of_le_one_right hm (by nlinarith)⟩

lemma good_log {u Y v w : ℝ} (hu : 10 ≤ u) (hy : u < Y) (hY : 10 ≤ Real.log Y)
    (hv : 0 < v) (hw : 0 < w) :
    v*w*Real.log (u/(2*Real.pi))/(2*Real.pi) ≤ v*w*Real.log Y := by
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hu' : 0 < u := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < u/(2*Real.pi))
    ((div_le_self hu'.le hp).trans hy.le)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ v*w))
      (by positivity : 0 ≤ 2*Real.pi)).trans
      (div_le_self (mul_nonneg (by positivity) (by linarith)) hp)


lemma low_pieces (hp : Patch c t φ) (k : ℝ → ℝ) (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C)
    {Y a T : ℝ} {Γ : Finset ℝ} (hY : 10 ≤ Real.log Y) (hy : 0 < Y)
    (ht : T ≤ Y) (hd : Decay (kernel k (Real.log Y)) A) (h : Band wt a T Γ)
    (ha : a < T) (hg : Good k c t φ Y C) :
    (∑ j ∈ sel c t a T, Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y)) ≤
    10000000*(5760000*A+C)*(T*Real.log Y + boxes Y a T + topBox Y a T) := by
  have hj (j : ℕ) (e : j ∈ sel c t a T) :
      a < t j ∧ t j + width c t j ≤ T ∧ t 0 + width c t 0 ≤ t j :=
    (Finset.mem_filter.mp e).2
  refine scalar hp.toGrid Y a T _ hY hy h.nonneg ha ht (by positivity : 0 < 5760000*A+C)
    (sel c t a T) (fun j e => ⟨(hj j e).1,(hj j e).2.1⟩)
    (fun j => Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y)) ?_ ?_
  · intro j e
    obtain ⟨e₁,e₂,e₃⟩ := hj j e
    exact (patch5_block hp hd h e₁ e₂ e₃).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC.le) (hp.toGrid.wpos j).le) (sq_nonneg _))
  · intro j e hlt hfree
    obtain ⟨e₁,e₂,e₃⟩ := hj j e
    obtain ⟨S,hS,he⟩ := (patch5_block hp hd h e₁ e₂ e₃).1
    rw [he]
    have hw := hp.toGrid.wpos j
    exact (hg j hlt hfree S hS).trans ((good_log (hp.toGrid.ten j)
      (by linarith : t j < Y) hY hC hw).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hw.le)
        (by linarith)))


lemma budget5_ge {Y a T : ℝ} (hy : 0 < Y) (hY : 10 ≤ Real.log Y) (ht : 0 < T) :
    T ≤ T*Real.log Y + boxes Y a T + topBox Y a T := by
  have h₁ : 0 ≤ boxes Y a T := by
    unfold boxes
    apply Finset.sum_nonneg
    intro m _
    have hhi : 0 < hi Y m := by unfold hi; positivity
    split <;> positivity
  have h₂ : 0 ≤ topBox Y a T := by unfold topBox; split <;> positivity
  exact (le_mul_of_one_le_right ht.le (by linarith : 1 ≤ Real.log Y)).trans
    ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))


theorem low (hp : Patch c t φ) (k : ℝ → ℝ) (A C D : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Y a T : ℝ) (Γ : Finset ℝ), 10 ≤ Real.log Y → 0 < Y →
    (t 0 + width c t 0)^2 ≤ T → T ≤ Y → Decay (kernel k (Real.log Y)) A →
    Band wt a T Γ → a < T → total wt a T Γ ≤ D*(1+Real.sqrt T*Real.log (2+T)^3) →
    Good k c t φ Y C →
      Q (kernel k (Real.log Y)) Γ wt ≤ B*(T*Real.log Y + boxes Y a T + topBox Y a T) := by
  obtain ⟨E,hE,he⟩ := glue hp
  refine ⟨10000000*(5760000*A+C) + E*A*D*100,by positivity,?_⟩
  intro Y a T Γ hY hy hT ht hd h ha htot hg
  have ht' := h.nonneg.trans_lt ha
  have ht2 : 2 ≤ T := by nlinarith [hp.init,hp.toGrid.wpos 0]
  refine (he _ _ hd wt a T Γ h hT).trans ?_
  rw [add_mul]
  apply add_le_add (low_pieces hp k A C hA hC hY hy ht hd h ha hg)
  calc
    E*A*total wt a T Γ ≤ E*A*(D*(100*T)) := by
      exact mul_le_mul_of_nonneg_left (htot.trans
        (mul_le_mul_of_nonneg_left (logedge ht2) hD.le)) (by positivity)
    _ = E*A*D*100*T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (budget5_ge hy hY ht') (by positivity)

end Patch5
end
end


open MeasureTheory TriSD3Local
noncomputable section
namespace Patch5

theorem assemble (hRH : RiemannHypothesis) {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hp : Patch c t φ) {k : ℝ → ℝ} (hk : Window k) (hk' : smooth k)
    (hs : ∀ u : ℝ, u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10) → k u = 0)
    (hm : ∀ u ∈ Set.Icc 0 (Real.log 2), 1 ≤ k u)
    (C L₀ : ℝ) (hC : 0 < C) (hgood : ∀ Y, Real.exp L₀ ≤ Y → Good k c t φ Y C) :
    ∃ D : ℝ, 0 < D ∧ ∀ Y a T : ℝ, 2 ≤ Y → 0 ≤ a → a < T → 1 ≤ T → T ≤ Y^2 →
    IntegrableOn (fun x => ‖sharp a T x‖^2/x) (Set.Icc Y (2*Y)) ∧
    (∫ x in Set.Icc Y (2*Y), ‖sharp a T x‖^2/x) ≤ D*(T*Real.log Y+boxes Y a T+topBox Y a T) := by
  obtain ⟨A,hA,hK⟩ := decay hk hk'
  obtain ⟨D,hD,hband⟩ := spectrum hRH
  obtain ⟨R,hR,hhigh⟩ := high hRH hk hs A D hA hD
  obtain ⟨B,hB,hlow⟩ := low hp k A C D hA hC hD
  let M := Real.exp (max L₀ 10)
  let r := 2 + (t 0 + width c t 0)^2 + M^2
  have hr : 1 ≤ r := by unfold r; nlinarith [sq_nonneg (t 0 + width c t 0),sq_nonneg M]
  obtain ⟨P,hP,hsmall⟩ := modest A r hA hr
  refine ⟨P+R+B,by positivity,?_⟩
  intro Y a T hY ha hat ht htY
  obtain ⟨Γ,hΓ,hq⟩ := hband a T ha hat
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hd := hK (Real.log Y)
  obtain ⟨hi,he⟩ := globalize hΓ hY0 hk hm
  refine ⟨hi,he.trans ?_⟩
  have hnn : 0 ≤ T*Real.log Y := mul_nonneg hT0.le (Real.log_nonneg (by linarith))
  have hbr : T*Real.log Y ≤ T*Real.log Y+boxes Y a T+topBox Y a T := by
    linarith [boxes_nn hY0 hT0.le a,top_nn hY0 hT0.le a]
  by_cases hrt : T ≤ r
  · apply (hsmall _ _ _ _ _ hY ht hrt hd hΓ).trans
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hbr hnn (by positivity)
  have hT : 2 ≤ T := by unfold r at hrt;nlinarith [sq_nonneg (t 0+width c t 0),sq_nonneg M]
  have hh : (t 0+width c t 0)^2 ≤ T := by unfold r at hrt; nlinarith [sq_nonneg M]
  have hmY : M < Y := by unfold r at hrt; nlinarith [sq_nonneg (t 0+width c t 0)]
  have hML : max L₀ 10 < Real.log Y := (Real.lt_log_iff_exp_lt hY0).2 hmY
  have hL : 10 ≤ Real.log Y := (le_max_right _ _).trans hML.le
  rcases le_total T Y with hty|hyt
  · have hc : Real.exp L₀ ≤ Y := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hmY.le
    exact (hlow Y a T Γ hL hY0 hh hty hd hΓ hat (hq hT) (hgood Y hc)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hnn.trans hbr))
  · have h4 : 4 ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY0]
    apply (hhigh _ _ _ _ h4 hyt hd hΓ (hq hT)).trans
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hbr hnn (by positivity)

end Patch5
end

open Patch5
theorem Conjectures.TriangleLogSaving.Z05cV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (k : ℝ → ℝ),
 1 ≤ c → c ≤ 4 → 10 ≤ t 0 →
 let l : ℕ → ℝ := fun j => c*Real.sqrt (t j)
 (∀ j, t (j+1) = t j + l j/2) →
 (∀ n : ℕ, ContDiff ℝ n k) →
 (∀ u : ℝ, 0 ≤ k u ∧ (u ∈ Set.Icc 0 (Real.log 2) → 1 ≤ k u) ∧
   (u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10) → k u = 0)) →
 (∀ j, (∀ n : ℕ, ContDiff ℝ n (φ j)) ∧ ∀ u : ℝ,
   0 ≤ φ j u ∧ (u ∉ Set.Icc (t j) (t j+l j) → φ j u = 0) ∧
   |deriv (φ j) u| ≤ 8/l j) →
 (∀ u : ℝ, t 0+l 0 ≤ u → HasSum (fun j => φ j u ^ 2) 1) →
let lo : ℝ → ℕ → ℝ := fun Y m =>
  2*Real.pi*Real.exp (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ))*Y^(1/(m:ℝ))
let hi : ℝ → ℕ → ℝ := fun Y m =>
  512*Real.pi*Real.exp ((Real.log 2+3/10)/(m:ℝ))*Y^(1/(m:ℝ))
let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y/6)⌉₊
(∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (x : ℝ) (j : ℕ), Real.exp L₀ ≤ x →
 let a := t j
 let b := t j+l j
 b < x →
 (∀ m : ℕ, 2 ≤ m → ∀ u ∈ Set.Icc a b,
  let d := Real.log (u/(2*Real.pi))/2
  Real.log x ∉ Set.Icc (2*(m:ℝ)*(d-Real.log 16)-Real.log 2-3/10)
    (2*(m:ℝ)*d+(m:ℝ)/2+3/10)) →
 ∀ Γ : Finset ℝ, full (Set.Icc a b) Γ →
 let F : ℝ → ℝ := fun τ => k τ *
   ‖∑ y ∈ Γ, (((mult y:ℝ)*φ j y:ℝ):ℂ)*e ((Real.log x+τ)*y)‖^2
 MeasureTheory.Integrable F ∧ (∫ τ : ℝ, F τ) ≤ C*l j*Real.log (a/(2*Real.pi))/(2*Real.pi)) →
∃ D : ℝ, 0 < D ∧ ∀ Y a T : ℝ, 2 ≤ Y → 0 ≤ a → a < T → 1 ≤ T → T ≤ Y^2 →
 let F : ℝ → ℂ := fun x => ∑ᶠ y : ℝ, if a < y ∧ y ≤ T then (mult y:ℂ)*e (y*Real.log x) else 0
 let l := Real.log Y
 let B := ∑ m ∈ idx Y, if lo Y m/4 ≤ T ∧ a < 2*hi Y m then
   min T (2*hi Y m)*(l/(m:ℝ))^2 else 0
 let U := if a < Y ∧ Y/l^2 ≤ 2*T then min T Y*l^2 else 0
 MeasureTheory.IntegrableOn (fun x => ‖F x‖^2/x) (Set.Icc Y (2*Y)) ∧
 (∫ x in Set.Icc Y (2*Y), ‖F x‖^2/x) ≤ D*(T*l+B+U)) := by
  intro hRH ρ m full e c t φ k hc hc' ht l hstep hreg hkc hφ hu lower upper inds h
  obtain ⟨C,L₀,hC,_,hlocal⟩ := h
  have hp : Patch c t φ := ⟨⟨hc,hc',ht,hstep⟩,hφ,hu⟩
  have hs : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(-3/10:ℝ)) (b:=Real.log 2+3/10))
    (fun u hne => Classical.byContradiction fun hn => hne ((hkc _).2.2 hn))
  have hk : Window k := ⟨(hreg 0).continuous,hs,fun x => (hkc x).1⟩
  refine assemble hRH hp hk hreg (fun u => (hkc u).2.2) (fun u => (hkc u).2.1) C L₀ hC ?_
  intro Y hY j hj hf Γ hΓ
  rw [← quad_eq hk]
  have hfull : full (Set.Icc (t j) (t j+l j)) Γ := by
    intro y
    rw [hΓ]
    exact and_congr Iff.rfl Nat.cast_pos
  exact (hlocal Y j hY hj hf Γ hfull).2
