import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

open Real

theorem Conjectures.Goldbach.Gs02CubicMinorant : (by
  classical
  exact
    ∀ x : ℝ, 0 ≤ x → x-x^3/3 ≤ Real.tanh x) := by
  intro x hx
  have dt (t : ℝ) : HasDerivAt tanh (1 - tanh t ^ 2) t := by
    have hc := (cosh_pos t).ne'
    have h := (hasDerivAt_sinh t).fun_div (hasDerivAt_cosh t) hc
    rw [← sq, ← sq, sub_div, div_self (pow_ne_zero 2 hc), ← div_pow] at h
    simpa only [show tanh = fun y => sinh y / cosh y from
      funext tanh_eq_sinh_div_cosh] using h
  have lin : Monotone (fun t : ℝ => t - tanh t) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun t => tanh t ^ 2) ?_ (fun t => sq_nonneg _)
    intro t
    simpa only [sub_sub_cancel] using! (hasDerivAt_id' t).sub (dt t)
  have dg (t : ℝ) : HasDerivAt (fun y => tanh y - (y - y ^ 3 / 3))
      (t ^ 2 - tanh t ^ 2) t := by
    have dc : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1
      ring
    rw [show t ^ 2 - tanh t ^ 2 = (1 - tanh t ^ 2) - (1 - t ^ 2) by ring]
    exact (dt t).sub ((hasDerivAt_id' t).sub dc)
  have mono : MonotoneOn (fun y : ℝ => tanh y - (y - y ^ 3 / 3)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun t => t ^ 2 - tanh t ^ 2)
      (fun t _ => (dg t).continuousAt.continuousWithinAt)
      (fun t _ => (dg t).hasDerivWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hl : tanh t ≤ t := by simpa [sub_nonneg] using lin ht0
    have hp : 0 ≤ tanh t := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr ht0) (cosh_pos t).le
    exact sub_nonneg.mpr (pow_le_pow_left₀ hp hl 2)
  simpa [sub_nonneg] using mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
