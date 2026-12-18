import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter

theorem Conjectures.Goldbach.Gs10InteriorOneDeletion : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ x ∈ T, F T ⊆ T.erase x ∨ x ∈ F T) := by
  classical
  intro u H F T x _
  by_cases h : x ∈ F T
  · exact Or.inr h
  left
  intro y hy
  exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ hy), (Finset.mem_filter.mp hy).1⟩
