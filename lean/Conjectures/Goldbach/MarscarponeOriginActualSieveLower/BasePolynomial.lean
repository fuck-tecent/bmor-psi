import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseConditional

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section


def approx (u : ℝ) := 6932/10000 - (3/2*u^1 + 9/8*u^2 + 9/8*u^3 + 81/64*u^4 + 243/160*u^5 + 243/128*u^6 + 2187/896*u^7)
def outer (u : ℝ) := (Real.log (2-3*u) + 4/100000)/(1-u)

lemma approx_le (u : ℝ) (hu : u ∈ Set.Icc αg (1/3)) :
    outer u ≤ approx u / (1-u) := by
  unfold αg at hu
  obtain ⟨ha,hb⟩ := hu
  have hp : 0 < 3*u/2 := by linarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (x := 3*u/2) (by rw [abs_of_pos hp]; linarith)
  have hl := h.summable.sum_le_tsum (range 7) (fun i _ => by positivity)
  rw [h.tsum_eq] at hl
  norm_num [sum_range_succ] at hl
  unfold outer approx
  rw [show 2-3*u = 2*(1-3*u/2) by ring, Real.log_mul (by norm_num) (by linarith)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith only [Real.log_two_lt_d9,hl]

def primitive (u : ℝ) := 6932/10000 * Real.log u + 2850529/280000 * Real.log (1-u) + 20997/2240*u^1 + 18477/4480*u^2 + 5319/2240*u^3 + 6561/4480*u^4 + 243/280*u^5 + 729/1792*u^6

set_option maxHeartbeats 1000000 in
lemma primitive_deriv (u : ℝ) (hu : u ∈ Set.Icc αg (1/3)) :
    HasDerivAt primitive (1/u*(approx u/(1-u))) u := by
  unfold αg at hu
  have hp : 0 < u := by linarith [hu.1]
  have hq : 0 < 1-u := by linarith [hu.2]
  have h := ((Real.hasDerivAt_log hp.ne').const_mul (6932/10000)).add
    ((((hasDerivAt_id' u).const_sub 1).log hq.ne').const_mul (2850529/280000))
  have h := h.add (((hasDerivAt_id' u).pow 1).const_mul (20997/2240))
  have h := h.add (((hasDerivAt_id' u).pow 2).const_mul (18477/4480))
  have h := h.add (((hasDerivAt_id' u).pow 3).const_mul (5319/2240))
  have h := h.add (((hasDerivAt_id' u).pow 4).const_mul (6561/4480))
  have h := h.add (((hasDerivAt_id' u).pow 5).const_mul (243/280))
  have h := h.add (((hasDerivAt_id' u).pow 6).const_mul (729/1792))

  unfold primitive approx
  convert! h using 1
  norm_num
  field_simp
  ring

lemma end_bound : primitive (1/3) - primitive αg ≤ 5296/10000 := by
  have h := Real.log_div_le_sum_range_add (x := 23/41) (by norm_num) (by norm_num) 13
  have k := Real.sum_range_le_log_div (x := 23/151) (by norm_num) (by norm_num) 6
  norm_num [sum_range_succ] at h k
  rw [show (32/9 : ℝ) = (1/3)/(3/32) by norm_num, Real.log_div (by norm_num) (by norm_num)] at h
  rw [show (87/64 : ℝ) = (1-3/32)/(1-1/3) by norm_num, Real.log_div (by norm_num) (by norm_num)] at k
  unfold primitive αg
  linarith only [h,k]

end
end OriginSieve
