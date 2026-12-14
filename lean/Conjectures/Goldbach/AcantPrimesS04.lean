import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS04 : (by
  classical
  exact ∀ p q : ℕ, Odd p → Odd q → Even (p+q)) := by
  intro p q hp hq
  exact hp.add_odd hq
