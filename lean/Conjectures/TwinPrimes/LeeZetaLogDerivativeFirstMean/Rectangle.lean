import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Complex MeasureTheory Set
open scoped Interval

namespace LeeFirstMean

private noncomputable abbrev F := logDeriv riemannZeta

private lemma regular (rh : RiemannHypothesis) {s : ℂ}
    (hr : 1/2 < s.re) (hn : s ≠ 1) : DifferentiableAt ℂ F s := by
  have hz : riemannZeta s ≠ 0 := by
    intro h
    have he := rh s h (by
      rintro ⟨n, rfl⟩
      norm_num at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]) hn
    linarith
  have ha := differentiableOn_riemannZeta.analyticOnNhd isOpen_ne s hn
  exact ha.deriv.differentiableAt.div ha.differentiableAt hz

set_option maxHeartbeats 1000000 in
private lemma right_edge (right : ∀ t : ℝ, (1/4 : ℝ) ≤ (riemannZeta (2 + I*t)).re ∧
    ‖riemannZeta (2 + I*t) - 1‖ ≤ 3/4) (rh : RiemannHypothesis) :
    ∃ B : ℝ, ∀ U : ℝ, ‖∫ t : ℝ in 1..U, F (2 + t*I)‖ ≤ B := by
  have hpos (z : ℂ) (hz : z ∈ Metric.closedBall (1 : ℂ) (3/4)) : 0 < z.re := by
    have h := Complex.abs_re_le_norm (z-1)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    simp only [sub_re, one_re] at h
    linarith [neg_abs_le (z.re - 1)]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) (3/4)).exists_bound_of_continuousOn
    (f := Complex.log) (fun z hz => (continuousAt_clog (Or.inl (hpos z hz))).continuousWithinAt)
  let g (t : ℝ) := Complex.log (riemannZeta (2 + (t:ℂ)*I))
  have bg (t : ℝ) : ‖g t‖ ≤ B := hB _ (by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa only [mul_comm I] using (right t).2)
  refine ⟨B+B, fun U => ?_⟩
  have hd (t : ℝ) : HasDerivAt g (I * F (2 + t*I)) t := by
    have hl : HasDerivAt (fun z : ℂ => 2 + z*I) I (t:ℂ) := by
      simpa using ((hasDerivAt_id (t:ℂ)).mul_const I).const_add 2
    have hn : (2:ℂ) + t*I ≠ 1 := by intro e; have := congrArg Complex.re e; norm_num at this
    have hs : riemannZeta (2 + (t:ℂ)*I) ∈ slitPlane := Or.inl (by
      have hh := (right t).1; rw [mul_comm I] at hh; linarith)
    have hder : HasDerivAt g
        ((deriv riemannZeta (2+(t:ℂ)*I) * I) / riemannZeta (2+(t:ℂ)*I)) t :=
      (((differentiableAt_riemannZeta hn).hasDerivAt.comp (t:ℂ) hl).clog hs).comp_ofReal
    apply hder.congr_deriv
    rw [F, logDeriv_apply]
    ring
  have hc : Continuous (fun t : ℝ => F (2 + t*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hpath : ContinuousAt (fun y : ℝ => (2:ℂ)+(y:ℂ)*I) t := by fun_prop
    exact (regular rh (s := 2+(t:ℂ)*I) (by norm_num) (by intro e; have := congrArg Complex.re e; norm_num at this)).continuousAt.comp (f := fun y : ℝ => (2:ℂ)+(y:ℂ)*I) hpath
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := U)
    (fun t _ => hd t) ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at eq
  calc
    _ = ‖g U - g 1‖ := by simpa only [norm_mul, norm_I, one_mul] using congrArg norm eq
    _ ≤ ‖g U‖ + ‖g 1‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (bg U) (bg 1)

set_option maxHeartbeats 1000000 in
theorem estimate (rh : RiemannHypothesis)
    (right : ∀ t : ℝ, (1/4 : ℝ) ≤ (riemannZeta (2 + I*t)).re ∧
      ‖riemannZeta (2 + I*t) - 1‖ ≤ 3/4)
    (K : ℝ) (hK : 0 ≤ K)
    (strip : ∀ x t : ℝ, 9/16 ≤ x → x ≤ 2 → 1 ≤ t →
      ‖F ((x:ℂ) + t*I)‖ ≤ K * Real.log (2+t) + 1)
    (e : ℝ) (he : 1/2 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
      ‖∫ t : ℝ in 0..U, F (9/16 + t*I)‖ ≤ C*U^e := by
  let a : ℝ := 9/16
  let H (t : ℝ) := ∫ x : ℝ in a..2, F (x+t*I)
  let V (b u v : ℝ) := ∫ t : ℝ in u..v, F (b+t*I)
  obtain ⟨B,hB⟩ := right_edge right rh
  let D := ‖V a 0 1‖ + ‖H 1‖ + |B| + 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D + 8*K, by positivity, fun U hU => ?_⟩
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,1⟩ ⟨2,U⟩ (by
    intro z hz
    change z.re ∈ Set.uIcc a 2 ∧ z.im ∈ Set.uIcc 1 U at hz
    rw [Set.uIcc_of_le (by norm_num [a]), Set.uIcc_of_le (by linarith)] at hz
    have hn : z ≠ 1 := by intro h; have hh := hz.2.1; norm_num [h] at hh
    exact (regular rh (by have := hz.1.1; dsimp [a] at this; linarith) hn).differentiableWithinAt)
  change H 1 - H U + I • V 2 1 U - I • V a 1 U = 0 at hrect
  have hv : ‖V a 1 U‖ ≤ ‖H 1‖ + ‖H U‖ + B := by
    have eq := sub_eq_zero.mp hrect
    have hh := norm_add_le (H 1 - H U) (I • V 2 1 U)
    rw [eq] at hh
    simp only [norm_smul, norm_I, one_mul] at hh
    exact hh.trans (add_le_add (norm_sub_le (H 1) (H U)) (show ‖V 2 1 U‖ ≤ B from by simpa [V] using hB U))
  have hh : ‖H U‖ ≤ 2 * (K * Real.log (2+U) + 1) := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=2)
      (f:=fun x : ℝ => F (x + U*I)) (C:=K*Real.log (2+U)+1) (fun x hx => by
        rw [Set.uIoc_of_le (by norm_num [a])] at hx
        exact strip x U hx.1.le hx.2 (by linarith))
    rw [abs_of_nonneg (by norm_num [a] : 0 ≤ 2-a)] at hi
    have hlog := Real.log_nonneg (by linarith : 1 ≤ 2+U)
    change ‖H U‖ ≤ _ at hi
    dsimp [a] at hi
    linarith only [hi,mul_nonneg hK hlog]
  have hc : Continuous (fun t : ℝ => F ((a:ℂ)+t*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hpath : ContinuousAt (fun y : ℝ => (a:ℂ)+(y:ℂ)*I) t := by fun_prop
    refine (regular rh (s := (a:ℂ)+(t:ℂ)*I) ?_ ?_).continuousAt.comp (f := fun y : ℝ => (a:ℂ)+(y:ℂ)*I) hpath
    · norm_num [a]
    · intro h; have := congrArg Complex.re h; norm_num [a] at this
  have add : V a 0 1 + V a 1 U = V a 0 U :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have hsum := norm_add_le (V a 0 1) (V a 1 U)
  rw [add] at hsum
  have hlog : Real.log (2+U) ≤ 4*Real.sqrt U := by
    have hl := Real.log_le_rpow_div (by linarith : 0 ≤ 2+U) (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow] at hl
    have hu := Real.sq_sqrt (by linarith : 0 ≤ U)
    have hu' := Real.sq_sqrt (by linarith : 0 ≤ 2+U)
    have hle := Real.sqrt_le_sqrt (show 2+U ≤ (2*Real.sqrt U)^2 by nlinarith only [hu,hU])
    rw [Real.sqrt_sq (by positivity)] at hle
    linarith only [hl,hle]
  have hpow : Real.sqrt U ≤ U^e := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) he
  have hone : 1 ≤ U^e := Real.one_le_rpow (by linarith) (by linarith)
  rw [show (9/16 : ℂ) = (a:ℂ) by norm_num [a] ]
  change ‖V a 0 U‖ ≤ _
  calc
    _ ≤ D + 8*K*Real.sqrt U := by
      dsimp only [D]; linarith only [hsum, hv, hh, le_abs_self B, mul_le_mul_of_nonneg_left hlog hK]
    _ ≤ D * U^e + 8*K*U^e := by
      exact add_le_add (le_mul_of_one_le_right hD.le hone) (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = _ := by ring

end LeeFirstMean
