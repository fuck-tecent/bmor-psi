import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs07WythoffRookProjection : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ j : ℕ, Set.InjOn (fun z : ℕ × ℕ => z.1) ↑(S.filter (fun z => g z=j))) := by
  intro S N H g hg j x hx y hy he
  obtain ⟨xs,xg⟩ := Finset.mem_filter.mp hx
  obtain ⟨ys,yg⟩ := Finset.mem_filter.mp hy
  apply Prod.ext he
  change x.1 = y.1 at he
  rcases lt_trichotomy x.2 y.2 with h|h|h
  · exact False.elim ((hg y ys).1 (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨xs,Or.inl ⟨he,h⟩⟩,xg.trans yg.symm⟩))
  · exact h
  · exact False.elim ((hg x xs).1 (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨ys,Or.inl ⟨he.symm,h⟩⟩,yg.trans xg.symm⟩))
