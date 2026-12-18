import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffDegreeBound : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ z ∈ S, g z ≤ (N z).card) := by
  classical
  intro S N H g hg z hz
  have h : Finset.range (g z) ⊆ (N z).image g := by
    intro j hj
    exact (hg z hz).2 j (Finset.mem_range.mp hj)
  calc
    g z = (Finset.range (g z)).card := (Finset.card_range _).symm
    _ ≤ ((N z).image g).card := Finset.card_le_card h
    _ ≤ (N z).card := Finset.card_image_le
