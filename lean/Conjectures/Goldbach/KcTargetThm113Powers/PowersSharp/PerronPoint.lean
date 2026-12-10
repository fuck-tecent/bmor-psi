import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.PerronBoundary

open Finset Complex KcCor28 MeasureTheory
open scoped Interval
noncomputable section
namespace GoldbachPowers113.PerronBoundary

theorem point_error {α β y T S W : ℝ} (hα : 0 < α) (hab : α ≤ β) (hy : 0 < y)
    (hyα : y ≠ α) (hyβ : y ≠ β) (hT : 1 ≤ T) (hS : 0 < S) (hW : 0 < W)
    (hβS : β ≤ S) (hyS : y ≤ S) :
    ‖(∫ t in (-T)..T, perronKernel α β t*(y:ℂ)^(I*(t:ℂ))) -
      (if α < y ∧ y < β then (1:ℂ) else 0)‖ ≤
      if |y-α| < W ∨ |y-β| < W then Real.log (β/α)+2*Real.log T+3 else 2*S/(T*W) := by
  have hβ := hα.trans_le hab
  have hT0 := zero_lt_one.trans_le hT
  by_cases hnear : |y-α| < W ∨ |y-β| < W
  · rw [if_pos hnear]
    have hk := integral_norm_perronKernel_le hα hab hT
    have hnorm (t : ℝ) : ‖(y:ℂ)^(I*(t:ℂ))‖ = 1 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),← Complex.ofReal_log hy.le,
        show ((Real.log y:ℝ):ℂ)*(I*(t:ℂ))=(((Real.log y*t:ℝ):ℂ)*I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hbound : ‖∫ t in (-T)..T, perronKernel α β t*(y:ℂ)^(I*(t:ℂ))‖ ≤
        ∫ t in (-T)..T, ‖perronKernel α β t‖ := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      · exact Filter.Eventually.of_forall (fun t _ => by rw [norm_mul,hnorm, mul_one])
      · exact (continuous_perronKernel hα hab).norm.intervalIntegrable _ _
    have hi : ‖(if α<y ∧ y<β then (1:ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (norm_sub_le ..).trans ((add_le_add (hbound.trans hk) hi).trans_eq (by ring))
  · rw [if_neg hnear]
    push Not at hnear
    have hsav (x : ℝ) (hx : 0 < x) (hxS : x ≤ S) (hgap : W ≤ |y-x|) :
        1/(Real.pi*T*|Real.log (y/x)|) ≤ S/(T*W) := by
      have hl := hgap.trans (log_distance hx hy hxS hyS)
      have hlpos : 0 < |Real.log (y/x)| := by
        by_contra! h; have := abs_nonneg (Real.log (y/x)); have h0 : |Real.log (y/x)|=0 := le_antisymm h this
        rw [h0,mul_zero] at hl; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      have hr := mul_le_mul_of_nonneg_left hl hT0.le
      have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith only [hr,mul_le_mul_of_nonneg_right hp (mul_nonneg (mul_nonneg hS.le hT0.le) hlpos.le)]
    exact (perron_truncated_indicator hα hab hy hyα hyβ hT0).trans
      ((add_le_add (hsav α hα (hab.trans hβS) hnear.1) (hsav β hβ hβS hnear.2)).trans_eq (by ring))

end GoldbachPowers113.PerronBoundary
