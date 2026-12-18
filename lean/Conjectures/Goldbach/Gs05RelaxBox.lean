import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05RelaxBox : (by
  classical
  exact
    let T := fun h x y z : ℝ => (y+z+(h+3)*x-x^2)/6; ∀ h x y z : ℝ, h ∈ Set.Icc (0:ℝ) 2 → x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 → T h x y z ∈ Set.Icc (0:ℝ) 1) := by
  intro T h x y z hh hx hy hz
  change (0 : ℝ) ≤ (y+z+(h+3)*x-x^2)/6 ∧ (y+z+(h+3)*x-x^2)/6 ≤ 1
  constructor
  · linarith only [hy.1, hz.1, mul_nonneg hx.1 (show 0 ≤ h+3-x by linarith [hh.1, hx.2])]
  · linarith only [hy.2, hz.2, mul_nonneg (sub_nonneg.mpr hh.2) hx.1,
      mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 4-x by linarith [hx.2])]
