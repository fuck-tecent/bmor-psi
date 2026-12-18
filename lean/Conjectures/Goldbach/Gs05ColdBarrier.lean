import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05ColdBarrier : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ h x y z : ℝ, h ≤ 1 → 0 ≤ x → D h x y z = 0 → 2*x+x^2 ≤ y+z) := by
  intro D h x y z hh hx heq
  change y + z + (h - 3) * x - x ^ 2 = 0 at heq
  linarith only [heq, mul_nonneg (sub_nonneg.mpr hh) hx]
