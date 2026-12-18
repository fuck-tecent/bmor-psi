import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffColumnMass : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ m : ℕ, (∀ z ∈ S, z.1 < m) → ∀ t : ℕ,
        (S.filter (fun z => g z<t)).card ≤ t*m) := by
  classical
  intro S N H g hg m hm t
  suffices (S.filter (fun z => g z < t)).card ≤
      ((Finset.range t).product (Finset.range m)).card by
    simpa using this
  apply Finset.card_le_card_of_injOn (fun z => (g z, z.1))
  · intro z hz
    obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Finset.mem_range.mpr (hm z hs)⟩
  · intro x hx y hy he
    have hs := (Finset.mem_filter.mp hx).1
    have hr := (Finset.mem_filter.mp hy).1
    obtain ⟨hv, hc⟩ := Prod.mk.inj he
    refine Prod.ext hc ?_
    rcases lt_trichotomy x.2 y.2 with h | h | h
    · exact ((hg y hr).1 (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hs, Or.inl ⟨hc, h⟩⟩, hv⟩)).elim
    · exact h
    · exact ((hg x hs).1 (Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hr, Or.inl ⟨hc.symm, h⟩⟩, hv.symm⟩)).elim
