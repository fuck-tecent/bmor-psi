import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Filter

theorem Conjectures.Goldbach.Gs10InteriorNoParallelShield : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ x ∈ F T, ∀ y ∈ T, x ≠ y →
        ∃ z ∈ T, ((y : ℤ)-x)*((u z : ℤ)-u x) > ((u y : ℤ)-u x)*((z : ℤ)-x)) := by
  classical
  intro u H F T x hx y _ hxy
  obtain ⟨z, hz, h⟩ := (Finset.mem_filter.mp hx).2
    ((u x : ℤ) - u y) ((y : ℤ) - x) (Or.inr (by omega))
  refine ⟨z, hz, ?_⟩
  unfold H at h
  linarith only [h]
