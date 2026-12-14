import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Filter Asymptotics
open scoped Topology
namespace SignedArcs

theorem eventual_power_le_stretched_exp (k u c C : ℝ)
    (hu : 0 < u) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, C * L^k < Real.exp (c * L^u) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (k/u) hc).comp_tendsto (tendsto_rpow_atTop hu)
  filter_upwards [h.def (div_pos (by norm_num : (0:ℝ)<1) (show 0<2*C by positivity)),
    eventually_gt_atTop (0:ℝ)] with L hL hL0
  have hEq : (L^u)^(k/u) = L^k := by
    have he : u*(k/u) = k := by field_simp
    rw [← Real.rpow_mul hL0.le, he]
  have hp : 0 < Real.exp (c*L^u) := Real.exp_pos _
  have hh : L^k ≤ (1/(2*C))*Real.exp (c*L^u) := by
    simpa only [Function.comp_apply, hEq, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hL0 k).le] using hL
  have h1 := (le_div_iff₀ (show 0 < 2*C by positivity)).1
    (by simpa only [one_div_mul_eq_div] using hh :
    L^k ≤ Real.exp (c*L^u)/(2*C))
  nlinarith only [h1,hp]

theorem eventually_stretched_exp_lt_power (u c p C : ℝ)
    (hu : u < 1) (hp : 0 < p) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, C * Real.exp (c*(Real.log X)^u) < X^p := by
  let A := |c|+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hh' := ((tendsto_rpow_atTop (sub_pos.mpr hu)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop (2*A/p)
  filter_upwards [hh',
    Real.tendsto_log_atTop.eventually_gt_atTop (2*|Real.log C|/p + 1),
    eventually_gt_atTop (0:ℝ)] with X hX hL hX0
  have hL0 : 0 < Real.log X := by
    exact (show 0 ≤ 2*|Real.log C|/p+1 by positivity).trans_lt hL
  have hh : 2*A*(Real.log X)^u ≤ p*Real.log X := by
    have hX' : 2*A/p ≤ (Real.log X)^(1-u) := hX
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hX')
      (Real.rpow_nonneg hL0.le u)
    rw [mul_comm (Real.log X ^ (1-u)) p, mul_assoc p, ← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one] at h
    simpa only [mul_assoc] using h
  have ha : c*(Real.log X)^u ≤ A*(Real.log X)^u := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [A]
    linarith [le_abs_self c]
  have hb : A*(Real.log X)^u ≤ p*Real.log X/2 := by linarith only [hh]
  have hlarge : Real.log C < p*Real.log X/2 := by
    have hl' : 2*|Real.log C|/p < Real.log X := by linarith only [hL]
    have h' := (div_lt_iff₀ hp).1 hl'
    linarith only [h', le_abs_self (Real.log C)]
  rw [← Real.exp_log hC, ← Real.exp_add, Real.rpow_def_of_pos hX0]
  apply Real.exp_lt_exp.mpr
  linarith only [ha,hb,hlarge]

end SignedArcs
