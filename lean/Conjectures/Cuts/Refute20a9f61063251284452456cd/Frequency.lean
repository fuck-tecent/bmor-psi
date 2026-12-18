import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Band

open MeasureTheory Set Real

noncomputable section
namespace Shift20
open Shift18

private theorem band_cos (t : ℝ) :
    t * (∫ x in (-a)..a, Real.cos (t*x)) = 2 * Real.sin (t*a) := by
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left Real.cos,
    integral_cos, mul_neg, Real.sin_neg]
  ring

private theorem band_parts (t : ℝ) :
    let r := π/a
    let C := fun s : ℝ => ∫ x in (-a)..a, Real.cos (s*x)
    4*(wave (fun _ => 1) 0 t).re = 2*C t + C (t+r) + C (t-r) := by
    intro r C
    rw [wave_int _ _ _ continuous_const]
    have he := e_cont
    have hi : IntervalIntegrable
        (fun x => (((Real.cos (π*(x/a)/2))^2 * 1 : ℝ) : ℂ) * e (t*x)) volume (-a) a :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hj (s : ℝ) : IntervalIntegrable (fun x => Real.cos (s*x)) volume (-a) a :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hu : (∫ x in (-a)..a,
          ((((Real.cos (π*(x/a)/2))^2 * 1 : ℝ) : ℂ) * e (t*x)).re) = (∫ x in (-a)..a, (((Real.cos (π*(x/a)/2))^2 * 1 : ℝ) : ℂ) * e (t*x)).re :=
      intervalIntegral.intervalIntegral_re hi
    unfold C
    rw [← hu, ← intervalIntegral.integral_const_mul (4:ℝ), ← intervalIntegral.integral_const_mul (2:ℝ),
      ← intervalIntegral.integral_add ((hj t).const_mul 2) (hj (t+r)),
      ← intervalIntegral.integral_add (((hj t).const_mul 2).add (hj (t+r))) (hj (t-r))]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, zero_mul, sub_zero,mul_one]
    rw [e, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, add_mul,sub_mul, Real.cos_add, Real.cos_sub]
    have h₂ : Real.cos (r*x) = 2*(Real.cos (π*(x/a)/2))^2-1 := by
      rw [show r*x = 2*(π*(x/a)/2) by unfold r; ring, Real.cos_two_mul]
    rw [h₂]
    ring

private theorem band_identity (t : ℝ) :
    (π/a)^2 * Real.sin (t*a) = ((π/a)^2 - t^2)*t*(wave (fun _ => 1) 0 t).re := by
  let r := π/a
  let C := fun s : ℝ => ∫ x in (-a)..a, Real.cos (s*x)
  have hC (s : ℝ) : s*C s = 2*Real.sin (s*a) := band_cos s
  have hm : (t-r)*C (t-r) = -2 * Real.sin (t*a) := by
    rw [hC, sub_mul, show r*a = π from div_mul_cancel₀ _ a_pos.ne', Real.sin_sub_pi]
    ring
  have hp : (t+r)*C (t+r) = -2 * Real.sin (t*a) := by
    rw [hC, add_mul, show r*a = π from div_mul_cancel₀ _ a_pos.ne', Real.sin_add_pi]
    ring
  have h := band_parts t
  change 4*(wave (fun _ => 1) 0 t).re = 2*C t + C (t+r) + C (t-r) at h
  change r^2 * _ = (r^2 - _) * _ * _
  linear_combination (t^2 - r^2)/2 * hC t +
    (t-r)*t/4 * hp + (r+t)*t/4 * hm - (r^2-t^2)*t/4 * h


theorem chosen_frequency :
    wave (fun _ => 1) 0 (-2*(Real.log ((2*Real.pi)/(31/5))-11/10)) ≠ 0 := by
  let r : ℝ := Real.log ((2*Real.pi)/(31/5))
  let t : ℝ := -2*(r-11/10)
  have hr : 0 ≤ r := by
    unfold r
    exact Real.log_nonneg ((one_le_div (by norm_num)).2 (by linarith [Real.pi_gt_d2]))
  have hr' : r ≤ 1/20 := by
    unfold r
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have h := Real.pi_lt_d2
    linarith
  have ht₁ : 21/10 ≤ t := by unfold t; linarith
  have ht₂ : t ≤ 11/5 := by unfold t; linarith
  have ha₆ : a ≤ 11/2 := by
    unfold a
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
    have hn := Real.sqrt_nonneg (2*Real.pi)
    nlinarith [Real.pi_lt_d2]
  have hp₁ : 3*π < t*a := by
    have hl := mul_le_mul ht₁ a_bounds.1 (by norm_num : (0:ℝ)≤5) (by linarith : 0≤t)
    linarith [Real.pi_lt_d2]
  have hp₂ : t*a < 4*π := by
    have hu := mul_le_mul ht₂ ha₆ a_pos.le (by norm_num : (0:ℝ)≤11/5)
    linarith [Real.pi_gt_d2]
  change wave (fun _ => 1) 0 t ≠ 0
  intro h
  have he := band_identity t
  rw [h, Complex.zero_re, mul_zero] at he
  have hs := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (div_ne_zero Real.pi_pos.ne' a_pos.ne'))
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hs
  have h₃ : (3:ℝ) < j := by
    rw [← hj] at hp₁
    exact lt_of_mul_lt_mul_right hp₁ Real.pi_pos.le
  have h₄ : (j:ℝ) < 4 := by
    rw [← hj] at hp₂
    exact lt_of_mul_lt_mul_right hp₂ Real.pi_pos.le
  have h₃' : (3:ℤ) < j := by exact_mod_cast h₃
  have h₄' : j < (4:ℤ) := by exact_mod_cast h₄
  omega

end Shift20
