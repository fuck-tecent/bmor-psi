import Mathlib.Data.Finset.Filter

theorem Conjectures.Goldbach.Gs10InteriorMonotone : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ S T : Finset ℕ, S ⊆ T → F S ⊆ F T) := by
  classical
  intro u H F S T h x hx
  obtain ⟨xs, w⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨h xs, ?_⟩
  intro a b hab
  obtain ⟨y, ys, hy⟩ := w a b hab
  exact ⟨y, h ys, hy⟩
