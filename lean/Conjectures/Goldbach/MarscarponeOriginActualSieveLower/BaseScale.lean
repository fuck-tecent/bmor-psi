import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseMargin
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseMinor

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

lemma mass_lb {T : ℕ} (ht : 20 ≤ T) (hl : 10000 ≤ Real.log T) :
    (9999/10000 : ℝ) * ((5*T/4-T : ℕ) : ℝ) / Real.log T ≤ mass T := by
  have h : (20 : ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : 0 < (T : ℝ) := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have hT : (T : ℝ) ≤ 5*T/4 := by linarith
  have hm : IntervalIntegrable (fun t => 1 / Real.log t) volume T (5*T/4) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    intro t hmem
    have ht0' : 0 < t := ht0.trans_le hmem.1
    exact (continuousAt_const.div (Real.continuousAt_log ht0'.ne')
      (Real.log_pos (by linarith [hmem.1] : 1 < t)).ne').continuousWithinAt
  have hi := intervalIntegral.integral_mono_on hT
    (intervalIntegrable_const (c := (9999/10000 : ℝ) / Real.log T)) hm (by
      intro t hx
      have hh : 1 < t := by linarith [hx.1]
      have hg := Real.log_le_log (by linarith : 0 < t) hx.2
      rw [show 5*(T : ℝ)/4 = 5/4*T by ring, Real.log_mul (by norm_num) ht0.ne'] at hg
      rw [div_le_div_iff₀ hl0 (Real.log_pos hh)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5/4)])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  refine le_trans ?_ hi
  have hd : (((5*T/4-T : ℕ)) : ℝ) ≤ 5*T/4 - (T : ℝ) := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
    exact_mod_cast (show (5*T/4-T+T)*4 ≤ 5*T by omega)
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hl0]
  linarith

lemma main_lb {N T : ℕ} (ht : 20 ≤ T) (hl : 10000 ≤ Real.log T) :
    12543/10000 * U N T ≤ margin δ₀ * scale N (mass T) := by
  have hf := singularFactor_pos N 1
  have hlN := Real.log_natCast_nonneg N
  have hs : 0 ≤ scale N (mass T) := div_nonneg
    (mul_nonneg hf.le (mass_nn (by omega))) hlN
  refine le_trans ?_ (mul_le_mul_of_nonneg_right margin_lower hs)
  have hb := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass_lb ht hl) hf.le) hlN
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2509/1000))
  have h0 : 0 ≤ U N T := by
    unfold U
    have : 0 ≤ Real.log T := by linarith
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (12543/10000 : ℝ) ≤ (2509/1000)*(9999/10000)/2 by norm_num) h0) ?_
  unfold U
  exact le_of_eq (by ring)

lemma U_lb {N T : ℕ} (ht : 20 ≤ T) (hn : 2*T ≤ N) :
    (T : ℝ) / (5 * Real.log N ^ 2) ≤ U N T := by
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hle := Real.log_le_log (by exact_mod_cast (show 0 < T by omega) : (0 : ℝ) < T)
    (by exact_mod_cast (show T ≤ N by omega) : (T : ℝ) ≤ N)
  have hlg : 0 < Real.log N := hlog.trans_le hle
  have h1 : (T : ℝ) ≤ 5*((5*T/4-T : ℕ) : ℝ) := by
    exact_mod_cast (show T ≤ 5*(5*T/4-T) by omega)
  unfold U
  rw [show (T : ℝ)/(5*Real.log N ^ 2) = ((T : ℝ)/5)/(Real.log N * Real.log N) by ring]
  have hf := singularFactor_pos N 1
  apply div_le_div₀ (by positivity) _ (by positivity)
    (mul_le_mul_of_nonneg_right hle hlg.le)
  nlinarith only [h1, mul_le_mul_of_nonneg_right (singularFactor_ge_half N 1)
    (Nat.cast_nonneg (5*T/4-T) (α := ℝ))]

def eligible (N T : ℕ) : Prop := 2*T ≤ N ∧ (N : ℝ)^(697/800 : ℝ) ≤ 2*(T : ℝ)

lemma growth (B : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ T, eligible N T → B ≤ T := by
  have h := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ)<697/800)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2*(B : ℝ))
  filter_upwards [h] with N hN T hT
  have hr := le_trans hN hT.2
  exact_mod_cast (show (B : ℝ) ≤ T by linarith)

end
end OriginSieve
