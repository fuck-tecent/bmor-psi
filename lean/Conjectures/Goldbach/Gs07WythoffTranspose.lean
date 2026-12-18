import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Filter

theorem Conjectures.Goldbach.Gs07WythoffTranspose : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      (∀ z ∈ S, z.swap ∈ S) → ∀ z ∈ S, N z.swap = (N z).image Prod.swap) := by
  intro S N hS z _
  have flipMove (a b : ℕ × ℕ) (h : b ∈ N a) : b.swap ∈ N a.swap := by
    obtain ⟨hb, hm⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hS b hb, ?_⟩
    rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy, hd⟩
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr (Or.inr ⟨hy, hx, hd.symm⟩)
  apply Finset.ext
  intro w
  constructor
  · intro hw
    exact Finset.mem_image.mpr ⟨w.swap, flipMove z.swap w hw, rfl⟩
  · intro hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    exact flipMove z b hb
