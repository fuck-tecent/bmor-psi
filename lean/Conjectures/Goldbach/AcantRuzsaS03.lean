import Mathlib
open scoped Pointwise

theorem Conjectures.Goldbach.AcantRuzsaS03 : (by
  classical
  exact ∀ A : Finset ℤ, (((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card = 1) ↔ A.card = 1) := by
  intro A
  constructor
  · intro h
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp at h
    · obtain ⟨a, ha⟩ := hA
      rw [Finset.card_eq_one]
      refine ⟨a, ?_⟩
      ext b
      constructor
      · intro hb
        by_contra hne
        rw [Finset.mem_singleton] at hne
        have h2 : 1 < ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2)).card := by
          refine Finset.one_lt_card.mpr ⟨a + a, ?_, a + b, ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩
          · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
          · intro hh
            exact hne (add_left_cancel hh).symm
        omega
      · intro hb
        rw [show b = a from by simpa using hb]
        exact ha
  · intro h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    simp
