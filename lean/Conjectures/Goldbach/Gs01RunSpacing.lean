import Mathlib

theorem Conjectures.Goldbach.Gs01RunSpacing : (by
  classical
  exact
    ∀ A : Finset ℕ,
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      ∀ x ∈ R A, ∀ y ∈ R A, x < y → x+2 ≤ y) := by
  intro A R x hx y hy hxy
  have hxA := (Finset.mem_filter.mp hx).1
  rcases (Finset.mem_filter.mp hy).2 with h | h
  · omega
  by_contra hgap
  have he : y - 1 = x := by omega
  exact h (he.symm ▸ hxA)
