import Conjectures.TriangleLogSaving.Am114.Expense
namespace MEdge
open Finset Real MeasureTheory
noncomputable section

def osc (d a b u : ℝ) := (Real.sin (d*(b+u)) - Real.sin (d*(a+u)))/d

theorem osc_eq {d : ℝ} (hd : 0 < d) (a b u : ℝ) :
    (∫ t in a+u..b+u, cos (d*t)) = osc d a b u := by
  have hh (t : ℝ) : HasDerivAt (fun y => sin (d*y)/d) (cos (d*t)) t := by
    convert (((hasDerivAt_id' t).const_mul d).sin.div_const d) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), osc, sub_div]

theorem osc_int {d : ℝ} (hd : 0 < d) (a b R : ℝ) :
    (∫ u in (0:ℝ)..R, osc d a b u) =
      ((cos (d*(a+R)) - cos (d*(b+R))) - (cos (d*a) - cos (d*b)))/d^2 := by
  have hh (t : ℝ) : HasDerivAt (fun y => (cos (d*(a+y)) - cos (d*(b+y)))/d^2)
      (osc d a b t) t := by
    have hy (c : ℝ) := (((hasDerivAt_id' t).const_add c).const_mul d).cos
    convert ((hy a).sub (hy b)).div_const (d^2) using 1
    unfold osc
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (Continuous.intervalIntegrable (by unfold osc; fun_prop) _ _), add_zero, add_zero,
    ←sub_div]

theorem osc_bound {d T r a b : ℝ} (hd : 0 < d) (ht : 0 < T) (hr : 0 < r)
    (hr1 : r < 1) (hab : a ≤ b) (hlen : b-a ≤ 2*T) :
    |∫ u in (0:ℝ)..r*T, osc d a b u| ≤ 4*T*bump T d := by
  rw [bump,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4*T)]
  apply le_min
  · rw [←Real.norm_eq_abs]
    have hv (u : ℝ) (_ : u ∈ Set.uIoc 0 (r*T)) : ‖osc d a b u‖ ≤ 2*T := by
      rw [Real.norm_eq_abs,osc,abs_div,abs_of_pos hd,div_le_iff₀ hd]
      apply (Real.abs_sin_sub_sin_le _ _).trans
      rw [show d*(b+u)-d*(a+u) = (b-a)*d by ring,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab) hd.le)]
      exact mul_le_mul_of_nonneg_right hlen hd.le
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hv).trans
    rw [sub_zero,abs_of_pos (by positivity : 0 < r*T)]
    nlinarith [mul_lt_mul_of_pos_right hr1 (by positivity : 0 < T^2)]
  · rw [osc_int hd, abs_div,abs_of_pos (by positivity : 0 < d^2),
      show 4*T*(1/(T*d^2)) = 4/d^2 by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh (s t : ℝ) : |cos s - cos t| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one s, Real.abs_cos_le_one t])
    apply (abs_sub _ _).trans
    exact (add_le_add (hh _ _) (hh _ _)).trans_eq (by norm_num)

end
end MEdge
