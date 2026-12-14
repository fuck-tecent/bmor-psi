import Mathlib

/-! A cubic majorant with a closed-form antiderivative for the switched mass. -/

noncomputable section
namespace ChenMass

open Real Set MeasureTheory

/-- Along the line from 1 to 1+x the derivative of the error is nonnegative. -/
private theorem log_cubic_upper (x : ℝ) (hx : 0 < 1+x) :
    log (1+x) ≤ x - x^2 / 2 + x^3 / 3 := by
  let F (t : ℝ) := x*t - (x*t)^2 / 2 + (x*t)^3 / 3 - log (1+x*t)
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1+x*t := by
    rcases le_or_gt 0 x with h | h
    · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h ht.1)
    · nlinarith only [hx, mul_nonneg (neg_nonneg.mpr h.le) (sub_nonneg.mpr ht.2)]
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (x^4 * t^3 / (1+x*t)) t := by
    have h := (hasDerivAt_id' t).const_mul x
    have hp' := hp t ht
    refine (((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
      ((h.const_add 1).log hp'.ne')).congr_deriv ?_
    norm_num
    field_simp
    ring
  have hm : MonotoneOn F (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := interior_subset ht
    exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg ht'.1 _)) (hp t ht').le
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [F, sub_nonneg] using h

private theorem log_4_3_le : log (4 / 3) ≤ 2877/10000 := by
  have h := log_div_le_sum_range_add (x := 1/7) (by norm_num) (by norm_num) 3
  rw [show ((1:ℝ)+1/7)/(1-1/7) = 4/3 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_10_3_le : log (10 / 3) ≤ 1204/1000 := by
  have h := log_div_le_sum_range_add (x := 7/13) (by norm_num) (by norm_num) 9
  rw [show ((1:ℝ)+7/13)/(1-7/13) = 10/3 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_27_20_ge : 3001/10000 ≤ log (27 / 20) := by
  have h := sum_range_le_log_div (x := 7/47) (by norm_num) (by norm_num) 3
  rw [show ((1:ℝ)+7/47)/(1-7/47) = 27/20 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private def switchedMajorant (t : ℝ) : ℝ :=
  (21131/30000) / t - (573601/120000) / (1-t) + (243/64)*(1+t)

private def switchedPrimitive (t : ℝ) : ℝ :=
  21131/30000 * log t + 573601/120000 * log (1-t) + 243/64 * (t+t^2/2)

private theorem switched_point (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (1/3)) :
    log (2-3*t) / (t * (1-t)) ≤ switchedMajorant t := by
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht₁ : 0 < 1-t := by linarith [ht.2]
  let x := (2-9*t)/4
  have hx : 0 < 1+x := by unfold x; linarith [ht.2]
  have h : log (2-3*t) ≤ 2877/10000 + (x-x^2/2+x^3/3) := by
    rw [show 2-3*t = (4/3)*(1+x) by unfold x; ring,
      log_mul (by norm_num) hx.ne']
    exact add_le_add log_4_3_le (log_cubic_upper x hx)
  refine (div_le_div_of_nonneg_right h (mul_pos ht₀ ht₁).le).trans_eq ?_
  unfold x switchedMajorant
  field_simp
  ring

private theorem switched_deriv (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (1/3)) :
    HasDerivAt switchedPrimitive (switchedMajorant t) t := by
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht₁ : 0 < 1-t := by linarith [ht.2]
  refine ((((hasDerivAt_log ht₀.ne').const_mul (21131/30000)).add
    ((((hasDerivAt_id' t).const_sub 1).log ht₁.ne').const_mul (573601/120000))).add
    (((hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 2)).const_mul (243/64))).congr_deriv ?_
  unfold switchedMajorant
  norm_num
  ring

private theorem switched_primitive_bound :
    switchedPrimitive (1/3) - switchedPrimitive (1/10) ≤ 4915/10000 := by
  have h₁ : log (1/3) - log (1/10) ≤ 1204/1000 := by
    rw [← log_div (by norm_num) (by norm_num),
      show ((1:ℝ)/3)/(1/10) = 10/3 by norm_num]
    exact log_10_3_le
  have h₂ : 3001/10000 ≤ log (1-1/10) - log (1-1/3) := by
    rw [← log_div (by norm_num) (by norm_num),
      show ((1:ℝ)-1/10)/(1-1/3) = 27/20 by norm_num]
    exact log_27_20_ge
  unfold switchedPrimitive
  linarith

theorem switched_integral_upper :
    (∫ t in (1/10 : ℝ)..(1/3), log (2-3*t)/(t*(1-t))) ≤ 4915/10000 := by
  have hab : (1/10:ℝ) ≤ 1/3 := by norm_num
  have hc : ContinuousOn (fun t => log (2-3*t)/(t*(1-t))) (Icc (1/10:ℝ) (1/3)) := by
    intro t ht
    have h₁ : 0 < 2-3*t := by linarith [ht.2]
    have h₂ : 0 < t := by linarith [ht.1]
    have h₃ : 0 < 1-t := by linarith [ht.2]
    fun_prop (disch := positivity)
  have hm : ContinuousOn switchedMajorant (Icc (1/10:ℝ) (1/3)) := by
    intro t ht
    have h₂ : 0 < t := by linarith [ht.1]
    have h₃ : 0 < 1-t := by linarith [ht.2]
    unfold switchedMajorant
    fun_prop (disch := positivity)
  have hi : IntervalIntegrable switchedMajorant volume (1/10) (1/3) :=
    hm.intervalIntegrable_of_Icc hab
  refine (intervalIntegral.integral_mono_on hab (hc.intervalIntegrable_of_Icc hab)
    hi switched_point).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := switchedPrimitive) (fun t ht => switched_deriv t (by rwa [uIcc_of_le hab] at ht)) hi]
  exact switched_primitive_bound

end ChenMass
end
