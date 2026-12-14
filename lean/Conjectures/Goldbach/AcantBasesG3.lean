import Mathlib

theorem Conjectures.Goldbach.AcantBasesG3 : (by
  classical
  exact ∀ A B T : Finset ℤ, (T ⊆ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) ∧ (∀ a ∈ A, ¬ T ⊆ (((A.erase a) ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)))) ↔ (T ⊆ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) ∧ ∀ a ∈ A, ∃ t ∈ T, ¬ ∃ b ∈ B, ∃ x ∈ A.erase a, x+b=t)) := by
  intro A B T
  constructor
  · rintro ⟨hT, h⟩
    refine ⟨hT, fun a ha => ?_⟩
    obtain ⟨t, ht, hn⟩ := Finset.not_subset.mp (h a ha)
    refine ⟨t, ht, ?_⟩
    rintro ⟨b, hb, x, hx, rfl⟩
    exact hn (Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, hb⟩, rfl⟩)
  · rintro ⟨hT, h⟩
    refine ⟨hT, fun a ha hsub => ?_⟩
    obtain ⟨t, ht, hn⟩ := h a ha
    obtain ⟨⟨x, b⟩, hxb, rfl⟩ := Finset.mem_image.mp (hsub ht)
    obtain ⟨hx, hb⟩ := Finset.mem_product.mp hxb
    exact hn ⟨b, hb, x, hx, rfl⟩
