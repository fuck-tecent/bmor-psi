import Mathlib

theorem Conjectures.TwinPrimes.Edge168Support : (by
  classical
  exact
    ∀ x y : ℝ, 0.250218 ≤ x → 0.271538 ≤ y → 0.51700 < x+y) := by
  intro x y hx hy
  linarith
