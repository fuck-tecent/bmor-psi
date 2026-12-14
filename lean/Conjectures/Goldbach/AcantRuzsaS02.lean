import Mathlib

theorem Conjectures.Goldbach.AcantRuzsaS02 : (by
  classical
  exact ∀ A : Finset ℤ, (((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1-x.2))).card = 1) ↔ A.card = 1) := by
  intro A
  constructor
  · intro h
    have hne : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with rfl | h'
      · simp at h
      · exact h'
    obtain ⟨a, ha⟩ := hne
    have hsub : A.image (fun x => x - a) ⊆ (A ×ˢ A).image (fun x : ℤ × ℤ => x.1 - x.2) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨(x, a), Finset.mem_product.mpr ⟨hx, ha⟩, rfl⟩
    have hcard : (A.image (fun x => x - a)).card = A.card := by
      rw [Finset.card_image_of_injective]
      intro x y hxy
      have := congrArg (· + a) hxy
      simpa using this
    have hle : A.card ≤ 1 := by
      rw [← hcard, ← h]
      exact Finset.card_le_card hsub
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  · intro h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    simp
