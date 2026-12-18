import Mathlib.Basic.Real.Basic

theorem Conjectures.Goldbach.Gs05FieldOrder : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ h g x y z : ℝ, h ≤ g → 0 ≤ x → D h x y z ≤ D g x y z) := by
  intro D h g x y z hh hx
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub hh (le_refl (3 : ℝ))) hx
  exact sub_le_sub (add_le_add (le_refl (y + z)) hm) (le_refl (x ^ 2))
