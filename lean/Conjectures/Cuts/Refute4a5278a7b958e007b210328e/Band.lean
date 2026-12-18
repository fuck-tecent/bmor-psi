import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open MeasureTheory Set Real

noncomputable section

namespace Shift18

theorem wave_cont (μ : ℝ → ℝ) (c : ℝ) (h : Continuous μ) :
    Continuous (wave μ c) := by
  have he := e_cont
  rw [show wave μ c = fun ω => ∫ x in (-a)..a,
      (((Real.cos (Real.pi*(x/a)/2))^2 * μ (x+c):ℝ):ℂ)*e (ω*x)
    from funext fun ω => wave_int μ c ω h]
  fun_prop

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

theorem detuning : ∃ d : ℝ, 0 < d ∧ d ≤ 1/100 ∧
    ∀ k : ℕ, 0 < k → wave (fun _ => 1) 0 (-2*(k:ℝ)*d) ≠ 0 := by
  let d := π * Real.sqrt 2 / (200*a)
  have ha := a_pos
  refine ⟨d, by unfold d; positivity, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 200*a)).mpr
    have hs : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [a_bounds.1,Real.pi_lt_four,Real.pi_pos]
  intro k hk he
  have h := band_identity (-2*k*d)
  rw [he, Complex.zero_re, mul_zero] at h
  have hs := (mul_eq_zero.mp h).resolve_left (by positivity)
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hir := ((irrational_sqrt_two.natCast_mul hk.ne').div_natCast
    (by norm_num : (100:ℕ) ≠ 0)).neg
  apply hir.ne_int n
  apply mul_right_cancel₀ Real.pi_pos.ne'
  rw [hn]
  unfold d
  push_cast
  field_simp
  ring

end Shift18
