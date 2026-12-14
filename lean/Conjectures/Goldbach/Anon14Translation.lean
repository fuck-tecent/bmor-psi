import Mathlib

theorem Conjectures.Goldbach.Anon14Translation : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (D : Submodule (ZMod p) (Fin 2 → ZMod p)) (g : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)), (∀ x, g x - x ∈ D) → ∀ v x, (v + (g x - x) ∈ D ↔ v ∈ D)) := by
  intro p _ D g hg v x
  constructor
  · intro h
    have h2 := D.sub_mem h (hg x)
    simpa using h2
  · intro h
    exact D.add_mem h (hg x)
