import Mathlib

theorem Conjectures.Goldbach.Gs02TanhDerivative : (by
  classical
  exact
    ∀ x : ℝ, HasDerivAt Real.tanh (1-(Real.tanh x)^2) x) := by
  intro x
  have h := (Real.cosh_pos x).ne'
  rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from
    funext fun y => Real.tanh_eq_sinh_div_cosh y]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) h using 1
  field_simp
  <;> ring
