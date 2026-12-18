import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05RelaxOrder : (by
  classical
  exact
    let T := fun h x y z : ℝ => (y+z+(h+3)*x-x^2)/6; ∀ h x y z : ℝ, h ∈ Set.Icc (0:ℝ) 2 → x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 → ∀ w ∈ Set.Icc x 1, T h x y z ≤ T h w y z) := by
  intro T h x y z hh hx _ _ w hw
  have hfac : 1 ≤ h + 3 - w - x := by
    linarith only [hh.1, hx.2, hw.2]
  have hp := mul_nonneg (sub_nonneg.mpr hw.1) (le_trans zero_le_one hfac)
  dsimp [T]
  linarith only [hp]
