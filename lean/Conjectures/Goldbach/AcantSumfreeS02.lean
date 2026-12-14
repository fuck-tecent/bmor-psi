import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeS02 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) ↔ ¬ ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x+y=z) := by
  classical
  intro A
  constructor
  · intro h ⟨x, hx, y, hy, z, hz, hxyz⟩
    exact h x hx y hy (hxyz ▸ hz)
  · intro h x hx y hy hxy
    exact h ⟨x, hx, y, hy, x + y, hxy, rfl⟩
