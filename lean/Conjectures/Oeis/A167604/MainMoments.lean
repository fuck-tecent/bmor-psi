import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Private. GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
namespace PolarMoments

open MeasureTheory intervalIntegral

noncomputable def G (z : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) ^ z - (t : ℂ)) / (1-z)^2 -
    (2 * (((-Real.log t) * t : ℝ) : ℂ)) / (1-z^2)

theorem shifted_re (m : ℕ) {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) :
    -1 < (((2*m : ℕ) : ℂ)+z).re := by
  rw [Complex.add_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) (2*m)]

theorem cpow_integrable (m : ℕ) {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ)^(2*m) * (t : ℂ)^z) volume 0 1 := by
  have he : -1 < z.re := by linarith
  exact (intervalIntegrable_cpow' he).continuousOn_mul
    (Complex.continuous_ofReal.pow (2*m)).continuousOn

theorem cpow_moment (m : ℕ) {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) :
    (∫ t in (0:ℝ)..1, (t : ℂ)^(2*m) * (t : ℂ)^z) =
      1 / (2*(m : ℂ)+1+z) := by
  have h := shifted_re m hz
  have hn : (((2*m : ℕ) : ℂ)+z)+1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  calc
    _ = ∫ t in (0:ℝ)..1, (t : ℂ) ^ (((2*m : ℕ) : ℂ)+z) := by
      apply intervalIntegral.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      rw [Complex.cpow_add _ _ ht0, Complex.cpow_natCast]
    _ = _ := by
      rw [integral_cpow (Or.inl h), Complex.ofReal_one, Complex.one_cpow,
        Complex.ofReal_zero, Complex.zero_cpow hn, sub_zero]
      push_cast
      ring

theorem linear_integrable (m : ℕ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ)^(2*m) * (t : ℂ)) volume 0 1 :=
  ((Complex.continuous_ofReal.pow (2*m)).mul Complex.continuous_ofReal).intervalIntegrable 0 1

theorem linear_moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, (t : ℂ)^(2*m) * (t : ℂ)) = 1 / (2*(m : ℂ)+2) := by
  have h := cpow_moment m (z := 1) (by norm_num)
  simp only [Complex.cpow_one] at h
  rw [h]
  ring

theorem log_integrable (m : ℕ) :
    IntervalIntegrable
      (fun t : ℝ => (t : ℂ)^(2*m) * (((-Real.log t)*t : ℝ) : ℂ)) volume 0 1 := by
  have hc : Continuous (fun t : ℝ => ((-Real.log t)*t : ℝ)) := by
    convert Real.continuous_mul_log.neg using 1
    funext t
    simp [mul_comm]
  exact ((Complex.continuous_ofReal.pow (2*m)).mul
    (Complex.continuous_ofReal.comp hc)).intervalIntegrable 0 1

theorem log_moment_real (m : ℕ) :
    (∫ t in (0:ℝ)..1, t^(2*m) * ((-Real.log t)*t)) = 1 / (2*(m:ℝ)+2)^2 := by
  let d := 2*m+2
  have hd : d ≠ 0 := by unfold d; omega
  have h : (∫ t in (0:ℝ)..1, Real.log (t^d) * ((d:ℝ) * t^(d-1))) = -1 := by
    have he := integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := 1) (f := fun t : ℝ => t^d)
      (f' := fun t : ℝ => (d:ℝ) * t^(d-1)) (g := Real.log)
      (continuous_id.pow d).continuousOn (fun t _ => hasDerivAt_pow d t)
      (fun t ht => by
        have ht0 : 0 < t := by simpa using ht.1
        positivity)
    simpa only [Function.comp_apply, zero_pow hd, one_pow, integral_log_from_zero,
      Real.log_one, mul_zero, zero_sub] using he
  apply (eq_div_iff (by positivity : (2*(m:ℝ)+2)^2 ≠ 0)).mpr
  rw [← intervalIntegral.integral_mul_const]
  calc
    _ = ∫ t in (0:ℝ)..1, -(Real.log (t^d) * ((d:ℝ) * t^(d-1))) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [Real.log_pow, show d - 1 = 2*m+1 by unfold d; omega, pow_succ]
      unfold d
      push_cast
      ring
    _ = 1 := by rw [intervalIntegral.integral_neg, h, neg_neg]

theorem log_moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, (t : ℂ)^(2*m) * (((-Real.log t)*t : ℝ) : ℂ)) =
       1 / (2*(m:ℂ)+2)^2 := by
  calc
    _ = (∫ t in (0:ℝ)..1, ((t^(2*m) * ((-Real.log t)*t) : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    _ = _ := by
      rw [intervalIntegral.integral_ofReal, log_moment_real]
      push_cast
      rfl

theorem G_expand (m : ℕ) (z : ℂ) (t : ℝ) :
    (t : ℂ)^(2*m) * G z t =
    ((t : ℂ)^(2*m) * (t : ℂ)^z - (t : ℂ)^(2*m) * (t : ℂ)) / (1-z)^2 -
    (2 * ((t : ℂ)^(2*m) * (((-Real.log t)*t : ℝ) : ℂ))) / (1-z^2) := by
  unfold G
  ring

theorem G_integrable (m : ℕ) {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ)^(2*m) * G z t) volume 0 1 := by
  simp only [G_expand]
  exact (((cpow_integrable m hz).sub (linear_integrable m)).div_const _).sub
    (((log_integrable m).const_mul 2).div_const _)

theorem scalar_identity {a z : ℂ} (ha : a+1 ≠ 0) (hb : a+z ≠ 0)
    (hc : 1+z ≠ 0) (hd : 1-z ≠ 0) :
    (1/(a+z)-1/(a+1))/(1-z)^2 - (2 * (1/(a+1)^2))/(1-z^2) =
    (1/(a+z)-1/(1+z))/(a+1)^2 := by
  rw [show (1:ℂ)-z^2 = (1-z)*(1+z) by ring]
  field_simp
  ring

theorem G_moment (m : ℕ) {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) (hz1 : z ≠ 1) :
    (∫ t in (0:ℝ)..1, (t : ℂ)^(2*m) * G z t) =
    (1/(2*(m:ℂ)+1+z) - 1/(1+z))/(2*(m:ℂ)+2)^2 := by
  simp only [G_expand]
  rw [intervalIntegral.integral_sub
      (((cpow_integrable m hz).sub (linear_integrable m)).div_const _)
      (((log_integrable m).const_mul 2).div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (cpow_integrable m hz) (linear_integrable m),
    intervalIntegral.integral_const_mul, cpow_moment m hz, linear_moment, log_moment]
  have h2 : (2:ℂ)*m+2 = 2*m+1+1 := by ring
  rw [h2]
  apply scalar_identity
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · exact sub_ne_zero.mpr hz1.symm

end PolarMoments


/- Private moment method. GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
namespace ChuaSeries
open MeasureTheory PolarMoments Set
noncomputable section

def H (z : ℂ) (t : ℝ) := (t:ℂ)^2 * G z t

def bound (z : ℂ) : ℝ := 2/‖1-z‖^2 + 2/‖1-z^2‖

theorem heq {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) (t : ℝ) :
    H z t = ((t:ℂ)^(2+z) - (t:ℂ)^3)/(1-z)^2 -
      2 * (t:ℂ)^2 * ↑((-Real.log t)*t)/(1-z^2) := by
  have he : (t:ℂ)^(2+z) = (t:ℂ)^2 * (t:ℂ)^z := by
    by_cases ht : t = 0
    · rw [ht,Complex.ofReal_zero,Complex.zero_cpow (by
        intro h
        have he := congrArg Complex.re h
        simp at he
        linarith), zero_pow (by decide : 2 ≠ 0),zero_mul]
    · rw [Complex.cpow_add _ _ (by exact_mod_cast ht : (t:ℂ) ≠ 0)]
      norm_num
  rw [he]
  unfold H G
  ring

theorem hc {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) : Continuous (H z) := by
  have hzz : 0 < (2+z).re := by simp; linarith
  have hh : Continuous (fun t : ℝ => -Real.log t * t) := by
    convert Real.continuous_mul_log.neg using 1
    ext t
    change -Real.log t * t = -(t * Real.log t)
    ring
  simp_rw [funext (heq hz)]
  exact (((Complex.continuous_ofReal_cpow_const hzz).sub
    (Complex.continuous_ofReal.pow 3)).div_const _).sub
    (((continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul
      (Complex.continuous_ofReal.comp hh)).div_const _)

theorem hbound {z : ℂ} (hz : -(1:ℝ)/2 ≤ z.re) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖H z t‖ ≤ bound z := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hzz : 0 < (2+z).re := by simp; linarith
  have hpow : ‖(t:ℂ)^(2+z)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_nonneg ht0 hzz.ne']
    exact Real.rpow_le_one ht0 ht1 hzz.le
  have hlog : |(-Real.log t)*t| ≤ 1 := by
    by_cases e : t = 0
    · simp [e]
    have hp := lt_of_le_of_ne ht0 (Ne.symm e)
    rw [abs_of_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos ht0 ht1)) ht0)]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    have hh := mul_le_mul_of_nonneg_right hl ht0
    rw [sub_mul,inv_mul_cancel₀ e] at hh
    linarith
  rw [heq hz]
  apply (norm_sub_le _ _).trans
  unfold bound
  rw [norm_div,norm_div,norm_pow]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply (norm_sub_le _ _).trans
    rw [norm_pow,Complex.norm_real, Real.norm_of_nonneg ht0]
    linarith [show t^3 ≤ 1 from pow_le_one₀ ht0 ht1]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ht0,Real.norm_eq_abs,Complex.norm_ofNat]
    exact le_trans (mul_le_mul_of_nonneg_left hlog (by positivity))
      (by linarith [show t^2 ≤ 1 from pow_le_one₀ ht0 ht1])

end
end ChuaSeries

namespace ChuaSeries
open MeasureTheory PolarMoments Set
noncomputable section

theorem Gseries {ι : Type*} [Countable ι] (z : ι → ℂ)
    (hr : ∀ i, -(1:ℝ)/2 ≤ (z i).re) (hne : ∀ i, z i ≠ 1)
    (hs : Summable fun i => bound (z i)) :
    ContinuousOn (fun t : ℝ => (t:ℂ)^2 * ∑' i, G (z i) t) (Icc 0 1) ∧
    ∀ m : ℕ, (∫ t in (0:ℝ)..1, (t:ℂ)^(2*m) * ((t:ℂ)^2 * ∑' i, G (z i) t)) =
    ∑' i, (1/(2*((m+1:ℕ):ℂ)+1+z i) - 1/(1+z i))/(2*((m+1:ℕ):ℂ)+2)^2 := by
  have he (t : ℝ) : (t:ℂ)^2 * ∑' i, G (z i) t = ∑' i, H (z i) t :=
    tsum_mul_left.symm
  simp_rw [he]
  refine ⟨continuousOn_tsum (fun i => (hc (hr i)).continuousOn) hs
    (fun i _ ht => hbound (hr i) ht), ?_⟩
  intro m
  let T (i : ι) (t : ℝ) := (t:ℂ)^(2*m) * H (z i) t
  have hti (i : ι) : IntervalIntegrable (T i) volume 0 1 :=
    ((Complex.continuous_ofReal.pow (2*m)).mul (hc (hr i))).intervalIntegrable 0 1
  have hnorm (i : ι) : (∫ t in (0:ℝ)..1, ‖T i t‖) ≤ bound (z i) := by
    have hcst : IntervalIntegrable (fun _ => bound (z i)) volume (0:ℝ) 1 :=
      intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      (hti i).norm hcst (by
        intro t ht
        change ‖(t:ℂ)^(2*m) * H (z i) t‖ ≤ _
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2))
          (hbound (hr i) ht))
    simpa using h
  have hsi : Summable (fun i => ∫ t in Ioc (0:ℝ) 1, ‖T i t‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => by rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hnorm i) hs
  have hsum := hasSum_integral_of_summable_integral_norm
    (F := T) (μ := volume.restrict (Ioc (0:ℝ) 1)) (fun i => (hti i).1) hsi
  have hpoint (t : ℝ) : (t:ℂ)^(2*m) * (∑' i, H (z i) t) = ∑' i, T i t :=
    tsum_mul_left.symm
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← hsum.tsum_eq]
  apply tsum_congr
  intro i
  have hT (t : ℝ) : T i t = (t:ℂ)^(2*(m+1)) * G (z i) t := by
    unfold T H
    rw [Nat.mul_add, Nat.mul_one, pow_add, mul_assoc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [hT]
  exact G_moment (m+1) (hr i) (hne i)

end
end ChuaSeries


open MeasureTheory Set Polynomial
open scoped Interval
namespace ChuaMoment

/- Private A167604. Even moments determine continuous maps on the unit interval.
   GPT-6 (OpenAI Codex), user seafire (@Ununi1). -/

theorem poly_vanish {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hm : ∀ m : ℕ, (∫ t in (0:ℝ)..1, t^(2*m) * f t) = 0) (p : ℝ[X]) :
    (∫ t in (0:ℝ)..1, p.eval (t^2) * f t) = 0 := by
  have hi : ∀ q : ℝ[X], IntervalIntegrable (fun t => q.eval (t^2) * f t) volume 0 1 := by
    intro q
    have hq : Continuous (fun t : ℝ => q.eval (t^2)) := q.continuous.comp (continuous_id.pow 2)
    exact (hq.continuousOn.mul hc).intervalIntegrable_of_Icc (by norm_num)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,add_mul]
    rw [intervalIntegral.integral_add (hi p) (hi q), hp, hq, add_zero]
  | monomial m a =>
    simp only [eval_monomial, ← pow_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, hm m, mul_zero]

theorem real_even_unique {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hm : ∀ m : ℕ, (∫ t in (0:ℝ)..1, t^(2*m) * f t) = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = 0 := by
  intro t ht
  by_contra hn
  let a := ∫ s in (0:ℝ)..1, (f s)^2
  let b := ∫ s in (0:ℝ)..1, |f s|
  have ha : 0 < a := intervalIntegral.integral_pos (by norm_num) (hc.pow 2)
    (fun s _ => sq_nonneg _) ⟨t,ht,sq_pos_of_ne_zero hn⟩
  have hb : 0 ≤ b := intervalIntegral.integral_nonneg (by norm_num)
    (fun s _ => abs_nonneg _)
  let ε := a / (b+1)
  have he : 0 < ε := by unfold ε; positivity
  have ha' : a = ε * (b+1) := (div_mul_cancel₀ _ (by linarith : b+1 ≠ 0)).symm
  have hcc : ContinuousOn (fun u : ℝ => f (Real.sqrt u)) (Icc 0 1) := by
    apply hc.comp Real.continuous_sqrt.continuousOn
    exact fun u hu => ⟨Real.sqrt_nonneg u, by simpa using Real.sqrt_le_sqrt hu.2⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hcc ε he
  have hpt : Continuous (fun u : ℝ => p.eval (u^2)) := p.continuous.comp (continuous_id.pow 2)
  have hfi := (hpt.continuousOn.mul hc).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  have hei := (continuousOn_const (c := ε) |>.mul hc.abs).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  have hbound : a ≤ ε*b := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      ((hc.pow 2).intervalIntegrable_of_Icc (by norm_num)) (hfi.add hei) (by
        intro x hx
        have hx0 : 0 ≤ x := hx.1
        have hx1 : x ≤ 1 := hx.2
        have hh := hp (x^2) ⟨sq_nonneg _,by nlinarith⟩
        rw [Real.sqrt_sq hx0] at hh
        have hh' := mul_le_mul_of_nonneg_right hh.le (abs_nonneg (f x))
        rw [← abs_mul] at hh'
        change (f x)^2 ≤ p.eval (x^2) * f x + ε * |f x|
        linarith only [(abs_le.mp hh').1])
    rw [intervalIntegral.integral_add hfi hei] at h
    simp only [Pi.mul_apply, Pi.pow_apply] at h
    rw [poly_vanish hc hm p,
      intervalIntegral.integral_const_mul, zero_add] at h
    exact h
  linarith

theorem even_unique {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 1))
    (hm : ∀ m : ℕ, (∫ t in (0:ℝ)..1, (t:ℂ)^(2*m) * f t) = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = 0 := by
  have hi (m : ℕ) : Integrable (fun t : ℝ => (t:ℂ)^(2*m) * f t)
      (volume.restrict (Ioc 0 1)) :=
    (((Complex.continuous_ofReal.pow (2*m)).continuousOn.mul hc).intervalIntegrable_of_Icc
      (by norm_num : (0:ℝ) ≤ 1)).1
  have hh (m : ℕ) : (∫ t in Ioc (0:ℝ) 1, (t:ℂ)^(2*m) * f t) = 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),hm]
  intro t ht
  apply Complex.ext
  · apply real_even_unique (Complex.continuous_re.comp_continuousOn hc) _ t ht
    intro m
    have hr := integral_re (hi m)
    rw [hh m] at hr
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simpa only [Function.comp_apply,RCLike.re_to_complex, ← Complex.ofReal_pow,Complex.re_ofReal_mul,
      Complex.zero_re] using hr
  · apply real_even_unique (Complex.continuous_im.comp_continuousOn hc) _ t ht
    intro m
    have hr := integral_im (hi m)
    rw [hh m] at hr
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simpa only [Function.comp_apply,RCLike.im_to_complex, ← Complex.ofReal_pow,Complex.im_ofReal_mul,
      Complex.zero_im] using hr

end ChuaMoment


/- Point estimates in the real-moment route. GPT-6 (OpenAI Codex),
   model user seafire (@Ununi1). Combine after PolarMoments. -/
namespace ChuaPoint
open PolarMoments Finset
noncomputable section

def lin (t : ℝ) := (-Real.log t)*t
def height (δ a j : ℕ) : ℝ := 1/2 + a + 2*δ + 2*j

def rhs {ι : Type} (δ a : ℕ) (B : ℂ) (g : ι → ℝ) (t : ℝ) : ℂ :=
  -B * (lin t : ℂ) - (∑' i, G (-(g i : ℂ) * Complex.I) t) -
    (∑' j : ℕ, G (height δ a j : ℂ) t) + (δ:ℂ)*G (-1/2) t

structure Small (t : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1/1000
  root : Real.sqrt t ≤ 1/1000
  yl : 0 ≤ lin t
  yu : lin t ≤ 1/500

theorem small_inv {x : ℝ} (hx : 1000000 ≤ x) : Small (1/x) := by
  have hx0 : 0 < x := by linarith
  have hy : 1000 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hpos := Real.sqrt_pos_of_pos hx0
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_sqrt hx0.le] at hlog
  have he : lin (1/x) = Real.log x/x := by
    rw [lin, one_div, Real.log_inv, neg_neg, div_eq_mul_inv]
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [one_div,Real.sqrt_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hy
  · rw [he]
    exact div_nonneg (Real.log_nonneg (by linarith)) hx0.le
  · rw [he,div_le_iff₀ hx0]
    linarith only [Real.sq_sqrt hx0.le,hlog,mul_le_mul_of_nonneg_right hy hpos.le]

private theorem general {z : ℂ} {t : ℝ} (ht : Small t) :
    ‖G z t‖ ≤ (‖(t:ℂ)^z‖ + t) / ‖(1-z)^2‖ + (2 * lin t) / ‖1-z^2‖ := by
  unfold G
  refine (norm_sub_le _ _).trans ?_
  change ‖((t:ℂ)^z - t)/(1-z)^2‖ + ‖(2*(lin t : ℂ))/(1-z^2)‖ ≤ _
  rw [norm_div, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg ht.yl]
  have h := norm_sub_le ((t:ℂ)^z) (t:ℂ)
  rw [Complex.norm_of_nonneg ht.pos.le] at h
  exact add_le_add (div_le_div_of_nonneg_right h (norm_nonneg _)) le_rfl

theorem zero_bound {t : ℝ} (ht : Small t) (g : ℝ) :
    ‖G (-(g:ℂ) * Complex.I) t‖ ≤ (201/200) * (1/(1+g^2)) := by
  let z := -(g:ℂ) * Complex.I
  have h1 : ‖(1-z)^2‖ = 1+g^2 := by
    rw [norm_pow,Complex.sq_norm,Complex.normSq_apply]
    simp [z]
    ring
  have h2 : ‖1-z^2‖ = 1+g^2 := by
    have heq : 1-z^2 = ((1+g^2 : ℝ):ℂ) := by
      unfold z
      rw [mul_pow,Complex.I_sq,neg_sq,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
      ring
    rw [heq, Complex.norm_of_nonneg (by positivity)]
  apply (general (z := z) ht).trans
  have h3 : z.re = 0 := by simp [z]
  rw [h1,h2,Complex.norm_cpow_eq_rpow_re_of_pos ht.pos,h3,Real.rpow_zero,
    ← add_div, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by linarith only [ht.small,ht.yu]) (by positivity)

theorem zero_sum {ι : Type} {t : ℝ} (ht : Small t) (g : ι → ℝ)
    (hs : Summable fun i => 1/(1+(g i)^2)) :
    ‖∑' i, G (-(g i:ℂ) * Complex.I) t‖ ≤
      201/200 * (∑' i, 1/(1+(g i)^2)) := by
  have hS := Summable.of_nonneg_of_le
    (fun i => norm_nonneg (G (-(g i:ℂ) * Complex.I) t))
    (fun i => zero_bound ht (g i)) (hs.mul_left (201/200))
  refine (norm_tsum_le_tsum_norm hS).trans ?_
  have h := hS.tsum_le_tsum (fun i => zero_bound ht (g i)) (hs.mul_left (201/200))
  rw [hs.tsum_mul_left] at h
  exact h

theorem denom (δ a j : ℕ) :
    (((j:ℝ)+1)/2)^2 ≤ ‖(1-(height δ a j:ℂ))^2‖ ∧
    (((j:ℝ)+1)/2)^2 ≤ ‖1-(height δ a j:ℂ)^2‖ := by
  let h := height δ a j
  have hp : (0:ℝ) ≤ h := by unfold h height; positivity
  have hm : ((j:ℝ)+1)/2 ≤ |1-h| := by
    by_cases he : a+2*δ+2*j = 0
    · obtain ⟨rfl,rfl,rfl⟩ : a = 0 ∧ δ = 0 ∧ j = 0 := by omega
      norm_num [h,height]
    · have hn : (1:ℝ) ≤ (a:ℝ)+2*δ+2*j := by exact_mod_cast
        (show (1:ℕ) ≤ a+2*δ+2*j by omega)
      have hj := Nat.cast_nonneg (α := ℝ) j
      have ha := Nat.cast_nonneg (α := ℝ) a
      have hd := Nat.cast_nonneg (α := ℝ) δ
      have hc : (1:ℝ)+(j:ℝ)/2 ≤ (a:ℝ)+2*δ+2*j := by
        by_cases hj0 : j = 0
        · simp only [hj0, Nat.cast_zero, mul_zero, add_zero] at hn ⊢
          linarith
        · have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
          linarith
      apply le_trans _ (neg_le_abs (1-h))
      unfold h height
      linarith only [hc]
  have hc : ((j:ℝ)+1)/2 ≤ ‖1-(h:ℂ)‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hm
  have hd : ((j:ℝ)+1)/2 ≤ ‖1+(h:ℂ)‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
    unfold h height
    linarith only [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) δ,Nat.cast_nonneg (α := ℝ) j]
  constructor
  · rw [norm_pow]
    exact pow_le_pow_left₀ (by positivity) hc 2
  · change _ ≤ ‖1-(h:ℂ)^2‖
    rw [show 1-(h:ℂ)^2 = (1-h)*(1+h) by ring, norm_mul, sq]
    exact mul_le_mul hc hd (by positivity) (norm_nonneg _)

private theorem tail_term {t : ℝ} (ht : Small t) (δ a j : ℕ) :
    ‖G (height δ a j : ℂ) t‖ ≤ 1/20 *
      (1/((j:ℝ)+1) - 1/((↑(j+1:ℕ):ℝ)+1)) := by
  have h0 := ht.pos
  have h1 : t ≤ 1 := by linarith only [ht.small]
  have hh : 1/2 ≤ height δ a j := by
    unfold height
    linarith only [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) δ,Nat.cast_nonneg (α := ℝ) j]
  have hb : ‖(t:ℂ)^(height δ a j:ℂ)‖ ≤ 1/1000 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h0,Complex.ofReal_re]
    have h := Real.rpow_le_rpow_of_exponent_ge h0 h1 hh
    rw [← Real.sqrt_eq_rpow] at h
    exact h.trans ht.root
  obtain ⟨hden1,hden2⟩ := denom δ a j
  apply (general ht).trans
  calc
    _ ≤ (2/1000) / (((j:ℝ)+1)/2)^2 + (4/1000)/(((j:ℝ)+1)/2)^2 := by
      apply add_le_add
      · exact div_le_div₀ (by norm_num) (by linarith only [hb,ht.small]) (by positivity) hden1
      · exact div_le_div₀ (by norm_num) (by linarith only [ht.yu]) (by positivity) hden2
    _ ≤ _ := by
      push_cast
      have hn := Nat.cast_nonneg (α := ℝ) j
      field_simp
      nlinarith

theorem tail_sum {t : ℝ} (ht : Small t) (δ a : ℕ) :
    ‖∑' j : ℕ, G (height δ a j : ℂ) t‖ ≤ 1/20 := by
  have hsum (n : ℕ) : ∑ j ∈ range n, ‖G (height δ a j : ℂ) t‖ ≤ 1/20 := by
    apply (sum_le_sum fun j _ => tail_term ht δ a j).trans
    rw [← mul_sum, sum_range_sub' (fun j => 1/((j:ℝ)+1)) n, Nat.cast_zero, zero_add, div_one]
    exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))
  have hs := summable_of_sum_range_le (fun j => norm_nonneg (G (height δ a j : ℂ) t)) hsum
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_range_le hsum)

theorem pole {x : ℝ} (hx : 0 < x) :
    G (-1/2) (1/x) = (4/9)*(Real.sqrt x : ℂ) -
      ((4/9 * (1/x) + 8/3 * lin (1/x) : ℝ) : ℂ) := by
  have hc : ((↑(1/x : ℝ):ℂ) ^ (-(1:ℂ)/2)) = ↑(Real.sqrt x) := by
    rw [show (-(1:ℂ)/2) = ((↑(-(1/2:ℝ))):ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ 1/x), Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]
  rw [G,hc]
  unfold lin
  push_cast
  ring

theorem bound {ι : Type} (x : ℝ) (f δ a : ℕ) (B W : ℂ) (g : ι → ℝ)
    (hx : 1000000 ≤ x) (hf : 0 < f) (hd : δ ≤ 1) (hB : ‖B‖ ≤ 3)
    (hs : Summable fun n => 1/(1+(g n)^2))
    (hZ : (∑' n, 1/(1+(g n)^2)) ≤ Real.log f/2 + 3)
    (he : (Real.sqrt x : ℂ)⁻¹ * W = rhs δ a B g (1/x)) :
    ‖W - (↑(4*(δ:ℝ)*x/9):ℂ)‖ ≤ (51/100 * Real.log f + 4) * Real.sqrt x := by
  let t := 1/x
  have ht : Small t := small_inv hx
  have hx0 : 0 < x := by linarith
  have hsq := Real.sqrt_pos_of_pos hx0
  have hn : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  let err := (4/9*t + 8/3*lin t : ℝ)
  let A : ℂ := -B * (lin t : ℂ)
  let Z : ℂ := ∑' i, G (-(g i:ℂ) * Complex.I) t
  let T : ℂ := ∑' j : ℕ, G (height δ a j : ℂ) t
  have hA : ‖A‖ ≤ 1/100 := by
    unfold A
    rw [norm_mul,norm_neg,Complex.norm_of_nonneg ht.yl]
    linarith only [mul_le_mul hB ht.yu ht.yl (by norm_num)]
  have hE : ‖(δ:ℂ)*(err:ℂ)‖ ≤ 1/100 := by
    have he0 : 0 ≤ err := by unfold err; linarith only [ht.pos,ht.yl]
    have he1 : err ≤ 1/100 := by unfold err; linarith only [ht.small,ht.yu]
    rw [norm_mul,Complex.norm_of_nonneg he0, Complex.norm_natCast]
    exact (mul_le_of_le_one_left he0 (by exact_mod_cast hd)).trans he1
  have hZ' : ‖Z‖ ≤ 201/200 * (Real.log f/2+3) :=
    (zero_sum ht g hs).trans (mul_le_mul_of_nonneg_left hZ (by norm_num))
  have hT : ‖T‖ ≤ 1/20 := tail_sum ht δ a
  have hL : 0 ≤ Real.log f := Real.log_nonneg (by exact_mod_cast hf)
  have hc : ‖A - Z - T - (δ:ℂ)*err‖ ≤ 51/100 * Real.log f + 4 := by
    linarith only [norm_sub_le A Z, norm_sub_le (A-Z) T, norm_sub_le (A-Z-T) ((δ:ℂ)*err),
      hZ',hA,hT,hE,hL]
  have hmain : W - (↑(4*(δ:ℝ)*x/9):ℂ) =
      (A - Z - T - (δ:ℂ)*err) * ↑(Real.sqrt x) := by
    have hw : W = (Real.sqrt x : ℂ) * rhs δ a B g (1/x) := by
      rw [← he,mul_inv_cancel_left₀ hn]
    rw [hw,rhs,pole hx0]
    change (Real.sqrt x:ℂ) * (A-Z-T + (δ:ℂ)*((4/9)*(Real.sqrt x:ℂ) - (err:ℂ))) -
      (↑(4*(δ:ℝ)*x/9):ℂ) = _
    have hs2 : (Real.sqrt x : ℂ)^2 = (x:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt hx0.le]
    push_cast
    have hs3 := congrArg (fun u : ℂ => (4/9)*(δ:ℂ)*u) hs2
    calc
      _ = (A - Z - T - (δ:ℂ)*err) * ↑(Real.sqrt x) +
            ((4/9)*(δ:ℂ)*(Real.sqrt x : ℂ)^2 - (4/9)*(δ:ℂ)*(x:ℂ)) := by ring
      _ = _ := by rw [hs2,sub_self,add_zero]
  rw [hmain,norm_mul,Complex.norm_of_nonneg hsq.le]
  exact mul_le_mul_of_nonneg_right hc hsq.le

end
end ChuaPoint

/- Private. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   Avoids Mellin contour shifting by using only even moments. -/
namespace ChuaTransfer
open Set MeasureTheory PolarMoments ChuaSeries
noncomputable section
def K (z : ℂ) (m : ℕ) : ℂ := (1/(2*(m:ℂ)+1+z) - 1/(1+z))
def U (f : ℝ → ℂ) (t : ℝ) := (t:ℂ)^2 * f t
def moment (f : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (t:ℂ)^(2*m) * U f t
def Represents (f : ℝ → ℂ) (d : ℕ → ℂ) : Prop :=
  ContinuousOn (U f) (Icc 0 1) ∧ ∀ m, moment f m = d (m+1)/(2*((m+1:ℕ):ℂ)+2)^2

variable {f g : ℝ → ℂ} {a b : ℕ → ℂ}

theorem Represents.integrable (hf : Represents f a) (m : ℕ) :
    IntervalIntegrable (fun t : ℝ => (t:ℂ)^(2*m)*U f t) volume 0 1 :=
  ((Complex.continuous_ofReal.pow _).continuousOn.mul hf.1).intervalIntegrable_of_Icc (by norm_num)

theorem Represents.sub (hf : Represents f a) (hg : Represents g b) :
    Represents (fun t => f t - g t) (fun n => a n - b n) := by
  have ht : U (fun t => f t - g t) = fun t => U f t - U g t := by
    funext t
    exact mul_sub _ _ _
  constructor
  · rw [ht]
    exact hf.1.sub hg.1
  · intro m
    unfold moment
    rw [ht]
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hf.integrable m) (hg.integrable m)]
    exact (congrArg₂ (· - ·) (hf.2 m) (hg.2 m)).trans (sub_div _ _ _).symm

theorem Represents.mul (hf : Represents f a) (c : ℂ) :
    Represents (fun t => c * f t) (fun n => c * a n) := by
  have he : U (fun t => c * f t) = fun t => c * U f t := by
    funext t
    unfold U
    ring
  constructor
  · rw [he]
    exact continuousOn_const.mul hf.1
  · intro m
    unfold moment
    rw [he]
    simp_rw [mul_left_comm _ c]
    rw [intervalIntegral.integral_const_mul]
    exact (congrArg (c * ·) (hf.2 m)).trans (mul_div_assoc c _ _).symm

theorem Represents.add (hf : Represents f a) (hg : Represents g b) :
    Represents (fun t => f t + g t) (fun n => a n + b n) := by
  simpa using hf.sub (hg.mul (-1))

theorem unique (hf : Represents f a) (hg : Represents g b)
    (he : ∀ n, a n = b n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : f t = g t := by
  have hd := hf.sub hg
  have hh : ∀ m : ℕ, (∫ s in (0:ℝ)..1, (s:ℂ)^(2*m) * U (fun u => f u - g u) s) = 0 := by
    intro m
    exact (hd.2 m).trans (by simp [he])
  have hh' := ChuaMoment.even_unique hd.1 hh t ⟨ht.le,ht'⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left
    (pow_ne_zero 2 (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0)))

theorem rep_series {ι : Type} [Countable ι] (z : ι → ℂ)
    (hr : ∀ i, -(1:ℝ)/2 ≤ (z i).re) (hne : ∀ i, z i ≠ 1)
    (hs : Summable fun i => ChuaSeries.bound (z i)) :
    Represents (fun t => ∑' i, G (z i) t) (fun n => ∑' i, K (z i) n) := by
  obtain ⟨hc,hm⟩ := Gseries z hr hne hs
  refine ⟨hc,fun m => (hm m).trans ?_⟩
  unfold K
  rw [tsum_div_const]

theorem rep_pole {z : ℂ} (hr : -(1:ℝ)/2 ≤ z.re) (hne : z ≠ 1) :
    Represents (G z) (K z) := by
  refine ⟨(hc hr).continuousOn, ?_⟩
  intro m
  have he (t : ℝ) : (t:ℂ)^(2*m) * U (G z) t = (t:ℂ)^(2*(m+1)) * G z t := by
    unfold U
    rw [Nat.mul_add, Nat.mul_one, pow_add, mul_assoc]
  unfold moment
  simp_rw [he]
  exact G_moment (m+1) hr hne

theorem rep_lin :
    Represents (fun t => (ChuaPoint.lin t : ℂ)) (fun _ => 1) := by
  have hl : Continuous ChuaPoint.lin := by
    convert Real.continuous_mul_log.neg using 1
    ext t
    change (-Real.log t)*t = -(t * Real.log t)
    ring
  refine ⟨((Complex.continuous_ofReal.pow 2).mul
    (Complex.continuous_ofReal.comp hl)).continuousOn,fun m => ?_⟩
  have he (t : ℝ) : (t:ℂ)^(2*m) * U (fun u => (ChuaPoint.lin u : ℂ)) t =
      (t:ℂ)^(2*(m+1)) * (ChuaPoint.lin t : ℂ) := by
    unfold U
    rw [Nat.mul_add, Nat.mul_one, pow_add, mul_assoc]
  unfold moment
  simp_rw [he]
  exact log_moment (m+1)
end
end ChuaTransfer


/- Private. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   Uses PolarMoments.log_moment_real from the preceding component. -/
namespace PrimeMoments
open MeasureTheory intervalIntegral

noncomputable def cut (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 1 / (n:ℝ) then t * Real.sqrt n * (-Real.log ((n:ℝ)*t)) else 0

theorem cut_zero (t : ℝ) : cut 0 t = 0 := by simp [cut]

theorem cut_continuous (n : ℕ) : Continuous (cut n) := by
  by_cases hn : n = 0
  · subst n
    simpa only [show cut 0 = fun _ => 0 from funext cut_zero] using
      (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : Continuous (fun t : ℝ => t * Real.sqrt n * (-Real.log ((n:ℝ)*t))) := by
    have h := (((Real.continuous_mul_log.comp
        (continuous_const.mul continuous_id : Continuous (fun t : ℝ => (n:ℝ)*t))).neg.mul
          (continuous_const (y := Real.sqrt n))).div_const (n:ℝ))
    convert h using 1
    funext t
    change t * Real.sqrt n * (-Real.log ((n:ℝ)*t)) =
      -((n:ℝ) * t * Real.log ((n:ℝ)*t)) * Real.sqrt n / (n:ℝ)
    field_simp
  unfold cut
  apply Continuous.if_le hc continuous_const continuous_id continuous_const
  intro t ht
  change t = 1 / (n:ℝ) at ht
  rw [ht, mul_one_div_cancel hn0, Real.log_one, neg_zero, mul_zero]

theorem cut_integrable (n m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t^(2*m) * cut n t) volume a b :=
  ((continuous_id.pow (2*m)).mul (cut_continuous n)).intervalIntegrable a b

theorem cut_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cut n t := by
  by_cases hn : n = 0
  · simp [hn, cut_zero]
  have hn0 : 0 < (n:ℝ) := by positivity
  unfold cut
  split
  · rename_i he
    have ht1 : (n:ℝ)*t ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hn0).mp he
    exact mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos (by positivity) ht1))
  · exact le_rfl

theorem scale_identity (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / x^(2*m+1) * x⁻¹ = (x^((3:ℝ)/2+2*m))⁻¹ := by
  have hx0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [show (3:ℝ)/2+2*m = 1+1/2+((2*m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.rpow_natCast, pow_succ]
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

theorem cut_moment (n m : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0:ℝ)..1, t^(2*m) * cut n t) =
    ((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ / (2*(m:ℝ)+2)^2 := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hR : 1/(n:ℝ) ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hn1
  have htail : (∫ t in (1/(n:ℝ))..1, t^(2*m) * cut n t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1/(n:ℝ)) (b := 1) (μ := volume)]
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t ht
    rw [Set.uIoc_of_le hR] at ht
    rw [cut, ite_eq_right (not_le.mpr ht.1), mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (cut_integrable n m 0 (1/(n:ℝ))) (cut_integrable n m _ 1), htail, add_zero]
  calc
    _ = Real.sqrt n / (n:ℝ)^(2*m+1) *
        (∫ t in (0:ℝ)..1/(n:ℝ), ((n:ℝ)*t)^(2*m) *
          ((-Real.log ((n:ℝ)*t))*((n:ℝ)*t))) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ 1/(n:ℝ))] at ht
      dsimp only
      rw [cut, ite_eq_left ht.2, mul_pow, pow_succ]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_comp_mul_left
        (fun t : ℝ => t^(2*m) * ((-Real.log t)*t)) hn0.ne',
        mul_zero, mul_one_div_cancel hn0.ne', smul_eq_mul, PolarMoments.log_moment_real,
        ← mul_assoc, scale_identity m hn0]
      ring

end PrimeMoments

/- Private. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   This component follows PrimeMoments. -/
namespace PrimeMoments
open MeasureTheory intervalIntegral

noncomputable def A (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, c n * (cut n t : ℂ)

theorem cut_le (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t^2 * cut n t ≤ ((n:ℝ)^((3:ℝ)/2))⁻¹ := by
  by_cases h : n = 0
  · rw [h, cut_zero, mul_zero]
    positivity
  have hn : 0 < (n:ℝ) := by positivity
  have ht₀ := ht.1
  by_cases ht' : t ≤ 1/(n:ℝ)
  · have hcut : cut n t ≤ Real.sqrt n / n := by
      calc
        _ = (Real.sqrt n / n) * Real.negMulLog ((n:ℝ)*t) := by
          rw [cut, ite_eq_left ht', Real.negMulLog_eq_neg]
          field_simp
        _ ≤ Real.sqrt n / n := by
          have h' : (n:ℝ)*t ≥ 0 := by positivity
          exact mul_le_of_le_one_right (by positivity)
            ((Real.negMulLog_le_one_sub_self h').trans (sub_le_self _ h'))
    have hs : t^2 ≤ 1/(n:ℝ) := (pow_le_of_le_one ht.1 ht.2 (by decide : 2 ≠ 0)).trans ht'
    have hid := scale_identity 0 hn
    simp only [zero_add, Nat.cast_zero, mul_zero, add_zero, pow_one] at hid
    rw [← hid, mul_comm _ ((n:ℝ)⁻¹), ← one_div]
    exact mul_le_mul hs hcut (cut_nonneg n ht.1) (by positivity)
  · rw [cut, ite_eq_right ht', mul_zero]
    positivity

theorem continuous_A {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ => ‖c n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹) :
    ContinuousOn (fun t : ℝ => (t:ℂ)^2 * A c t) (Set.Icc 0 1) := by
  let F := fun n : ℕ => fun t : ℝ => (t:ℂ)^2 * (c n * (cut n t : ℂ))
  have hf (n : ℕ) : ContinuousOn (F n) (Set.Icc 0 1) :=
    ((Complex.continuous_ofReal.pow 2).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp (cut_continuous n)))).continuousOn
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖F n t‖ ≤ ‖c n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹ := by
    unfold F
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (cut_nonneg n ht.1), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cut_le n ht) (norm_nonneg _)
  have ha := continuousOn_tsum hf hc hb
  simpa only [F, A, tsum_mul_left] using ha

noncomputable def term (c : ℕ → ℂ) (m n : ℕ) (t : ℝ) : ℂ :=
  c n * ((t^(2*m) * cut n t : ℝ) : ℂ)

theorem term_integrable (c : ℕ → ℂ) (m n : ℕ) :
    IntervalIntegrable (term c m n) volume 0 1 :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_id.pow (2*m)).mul (cut_continuous n)))).intervalIntegrable 0 1

theorem cut_coeff_moment (c : ℕ → ℂ) (m n : ℕ) :
    (∫ t in (0:ℝ)..1, term c m n t) =
    c n * ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ) / (2*(m:ℂ)+2)^2 := by
  by_cases hn : n = 0
  · subst n
    have he : (3:ℝ)/2+2*m ≠ 0 := by positivity
    simp [term, cut_zero, Real.zero_rpow he]
  unfold term
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      cut_moment n m (by omega)]
  push_cast
  ring

theorem term_bound (c : ℕ → ℂ) (m n : ℕ) :
    (∫ t in (0:ℝ)..1, ‖term c m n t‖) ≤ ‖c n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹ := by
  by_cases hn : n = 0
  · subst n
    simp [term, cut_zero]
  have h1 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖term c m n t‖ ≤ ‖c n‖ * cut n t := by
    unfold term
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1 _) (cut_nonneg n ht.1))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (cut_nonneg n ht.1) (pow_le_one₀ ht.1 ht.2)) (norm_nonneg _)
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖c n‖ * cut n t :=
      intervalIntegral.integral_mono_on (by norm_num)
        (term_integrable c m n).norm (((cut_continuous n).intervalIntegrable 0 1).const_mul _) h1
    _ ≤ _ := by
      have hm := cut_moment n 0 (by omega)
      simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero,
        zero_add] at hm
      rw [intervalIntegral.integral_const_mul, hm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact div_le_self (by positivity) (by norm_num)

theorem moment_summable (m : ℕ) {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ => ‖c n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹) :
    Summable fun n => ∫ t in Set.Ioc (0:ℝ) 1, ‖term c m n t‖ := by
  refine hc.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _)) ?_
  intro n
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact term_bound c m n

theorem A_moment (m : ℕ) {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ => ‖c n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹) :
    (∫ t in (0:ℝ)..1, (t:ℂ)^(2*m) * A c t) =
    (∑' n, c n * ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ)) / (2*(m:ℂ)+2)^2 := by
  have he (t : ℝ) : (t:ℂ)^(2*m) * A c t = ∑' n, term c m n t := by
    unfold A
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [term, Complex.ofReal_mul, Complex.ofReal_pow, mul_left_comm]
  simp only [he]
  rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      ← integral_tsum_of_summable_integral_norm
       (F := term c m) (fun n => (term_integrable c m n).1) (moment_summable m hc)]
  simp_rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1), cut_coeff_moment]
  rw [tsum_div_const]

end PrimeMoments

/- Private moment-method estimates, GPT-6 (OpenAI Codex), seafire (@Ununi1). -/
namespace ChuaPoint
open Finset
noncomputable section

theorem summable_zero {ι : Type} (g : ι → ℝ)
    (hs : Summable fun i => 1/(1+(g i)^2)) :
    Summable (fun i => ChuaSeries.bound (-(g i:ℂ)*Complex.I)) := by
  refine (hs.mul_left 4).congr ?_
  intro i
  let z := -(g i:ℂ) * Complex.I
  have h1 : ‖1-z‖^2 = 1+(g i)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z]
    ring
  have h2 : ‖1-z^2‖ = 1+(g i)^2 := by
    have heq : 1-z^2 = ((1+(g i)^2 : ℝ):ℂ) := by
      unfold z
      rw [mul_pow,Complex.I_sq,neg_sq,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
      ring
    rw [heq, Complex.norm_of_nonneg (by positivity)]
  change 4 * (1/(1+(g i)^2)) = ChuaSeries.bound z
  rw [ChuaSeries.bound, h1,h2]
  ring

theorem height_re (δ a j : ℕ) : -(1:ℝ)/2 ≤ (height δ a j : ℂ).re := by
  rw [Complex.ofReal_re]
  unfold height
  linarith only [Nat.cast_nonneg (α := ℝ) δ,Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) j]

theorem height_ne_one (δ a j : ℕ) : (height δ a j : ℂ) ≠ 1 := by
  intro h
  have he := (denom δ a j).1
  rw [h,sub_self,zero_pow (by decide : 2 ≠ 0),norm_zero] at he
  exact (not_lt_of_ge he) (by positivity)

theorem summable_height (δ a : ℕ) :
    Summable (fun j : ℕ => ChuaSeries.bound (height δ a j : ℂ)) := by
  have hs (j : ℕ) : ChuaSeries.bound (height δ a j : ℂ) ≤
      32 * (1/((j:ℝ)+1) - 1/((↑(j+1:ℕ):ℝ)+1)) := by
    obtain ⟨h1,h2⟩ := denom δ a j
    rw [norm_pow] at h1
    unfold ChuaSeries.bound
    calc
      _ ≤ 2 / (((j:ℝ)+1)/2)^2 + 2/(((j:ℝ)+1)/2)^2 := by
        apply add_le_add
        · exact div_le_div₀ (by norm_num) le_rfl (by positivity) h1
        · exact div_le_div₀ (by norm_num) le_rfl (by positivity) h2
      _ ≤ _ := by
        push_cast
        have hn := Nat.cast_nonneg (α := ℝ) j
        field_simp
        nlinarith
  apply summable_of_sum_range_le (c := 32)
  · intro j
    unfold ChuaSeries.bound
    positivity
  · intro n
    apply (sum_le_sum fun j _ => hs j).trans
    rw [← mul_sum, sum_range_sub' (fun j => 1/((j:ℝ)+1)) n, Nat.cast_zero, zero_add, div_one]
    exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))

end
end ChuaPoint

namespace ChuaTransfer
open ChuaPoint PolarMoments PrimeMoments
noncomputable section

def Dsum (c : ℕ → ℂ) (m : ℕ) :=
  ∑' n, c n * ((((n:ℝ)^((3:ℝ)/2+2*m))⁻¹ : ℝ) : ℂ)

theorem rep_prime {c : ℕ → ℂ}
    (hs : Summable fun n : ℕ => ‖c n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹) :
    Represents (A c) (Dsum c) := by
  refine ⟨continuous_A hs, fun m => ?_⟩
  have he (t : ℝ) : (t:ℂ)^(2*m) * U (A c) t = (t:ℂ)^(2*(m+1)) * A c t := by
    unfold U
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_assoc]
  unfold moment
  simp_rw [he]
  exact A_moment (m+1) hs

def axis {ι : Type} (δ a : ℕ) (B : ℂ) (g : ι → ℝ) (m : ℕ) :=
  -B - (∑' i, K (-(g i:ℂ)*Complex.I) m) -
    (∑' j : ℕ, K (height δ a j:ℂ) m) + (δ:ℂ)*K (-1/2) m

theorem rep_rhs {ι : Type} [Countable ι] (δ a : ℕ) (B : ℂ) (g : ι → ℝ)
    (hs : Summable fun i => 1/(1+(g i)^2)) :
    Represents (rhs δ a B g) (axis δ a B g) := by
  have hz := rep_series (fun i => -(g i:ℂ)*Complex.I)
    (by intro i; simp; norm_num) (by
      intro i h
      have e := congrArg Complex.re h
      simp at e)
    (summable_zero g hs)
  have ha := rep_series (fun j => (height δ a j:ℂ)) (height_re δ a)
    (height_ne_one δ a) (summable_height δ a)
  have hp := rep_pole (z := -1/2) (by norm_num) (by norm_num)
  have ht := (((rep_lin.mul (-B)).sub hz).sub ha).add (hp.mul (δ:ℂ))
  simp only [mul_one] at ht
  exact ht

theorem point_of_axis {ι : Type} [Countable ι] {c : ℕ → ℂ}
    (δ a : ℕ) (B : ℂ) (g : ι → ℝ)
    (hs : Summable fun i => 1/(1+(g i)^2))
    (hc : Summable fun n : ℕ => ‖c n‖ * ((n:ℝ)^((3:ℝ)/2))⁻¹)
    (he : ∀ m, Dsum c m = axis δ a B g m)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    A c t = rhs δ a B g t :=
  unique (rep_prime hc) (rep_rhs δ a B g hs) he ht ht'

end
end ChuaTransfer
