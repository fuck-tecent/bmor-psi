import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05Subscale : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ h x y z r : ℝ, 0 ≤ D h x y z → r ∈ Set.Icc (0:ℝ) 1 → 0 ≤ D h (r*x) (r*y) (r*z)) := by
  dsimp only
  intro h x y z r hD hr
  linarith only [mul_nonneg hr.1 hD,
    mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) (sq_nonneg x)]
