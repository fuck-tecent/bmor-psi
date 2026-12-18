import Mathlib.Data.Finset.Filter
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.Gs10InteriorCollinearCollapse : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ a b c : ℤ, a ≠ 0 ∨ b ≠ 0 → (∀ x ∈ T, H a b x=c) → F T=∅) := by
  intro u H F T a b c hab h
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxT, hi⟩ := Finset.mem_filter.mp hx
  obtain ⟨y, hy, hlt⟩ := hi a b hab
  rw [h x hxT, h y hy] at hlt
  exact lt_irrefl c hlt
