import Mathlib

theorem Conjectures.Goldbach.BealCube : (by
  classical
  exact
    ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x^3+y^3 ≠ z^3) := by
  intro x y z hx hy hz
  exact fermatLastTheoremThree x y z (by omega) (by omega) (by omega)
