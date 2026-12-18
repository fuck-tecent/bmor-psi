import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05PeakConstraint : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ h x y z : ℝ, 0 < x → y ≤ x → z ≤ x → 0 ≤ D h x y z → 1+x ≤ h) := by
  exact fun h x y z hx hy hz hd => by
    change 0 ≤ y + z + (h - 3) * x - x ^ 2 at hd
    apply (mul_le_mul_iff_left₀ hx).mp
    linarith only [hd, hy, hz]
