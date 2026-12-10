import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs

open Set MeasureTheory Complex
open scoped Interval
namespace GouFixed

theorem Wfun_translate {a b u : ℝ} {z : ℂ} (hz : 0 ≤ z.re)
    (ha : 2*Real.pi ≤ a) (hb : 2*Real.pi ≤ b)
    (hau : 2*Real.pi ≤ a+u) (hbu : 2*Real.pi ≤ b+u) :
    ‖GouLegendre.Wfun (a+u) (b+u) z - GouLegendre.Wfun a b z‖ ≤ 2*|u| := by
  let f (t : ℝ) : ℂ := ((t/(2*Real.pi):ℝ):ℂ)^(-z)
  have hint (p q : ℝ) (hp : 2*Real.pi ≤ p) (hq : 2*Real.pi ≤ q) :
      IntervalIntegrable f volume p q := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 : 0<t := lt_of_lt_of_le (by positivity : 0<2*Real.pi) ((le_min hp hq).trans ht.1)
    apply ContinuousAt.continuousWithinAt
    have hpos : 0 < t/(2*Real.pi) := div_pos ht0 (by positivity)
    have hc : ContinuousAt (fun x : ℝ => x/(2*Real.pi)) t := continuousAt_id.div_const _
    exact (Complex.continuousAt_ofReal_cpow_const (t/(2*Real.pi)) (-z)
      (.inr hpos.ne')).comp (f := fun x : ℝ => x/(2*Real.pi)) hc
  have hbd (p q : ℝ) (hp : 2*Real.pi ≤ p) (hq : 2*Real.pi ≤ q) :
      ‖∫ t in p..q, f t‖ ≤ |q-p| := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) _) (one_mul _).le
    intro t ht
    have ht1 : 2*Real.pi ≤ t := ((le_min hp hq).trans ht.1.le)
    have ht2 : 1 ≤ t/(2*Real.pi) := (one_le_div (by positivity)).mpr ht1
    unfold f
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht2 (neg_nonpos.mpr hz)
  change ‖(∫ t in (a+u)..(b+u), f t) - ∫ t in a..b, f t‖ ≤ _
  rw [intervalIntegral.integral_interval_sub_interval_comm
    (hint _ _ hau hbu) (hint _ _ ha hb) (hint _ _ hau ha)]
  refine (norm_sub_le ..).trans ((add_le_add (hbd _ _ hau ha) (hbd _ _ hbu hb)).trans ?_)
  simp only [sub_add_cancel_left, abs_neg]
  linarith

end GouFixed
