import Mathlib

theorem Conjectures.Goldbach.AcantIntsumG4 : (
by
  classical
  exact ∀ a b c d : ℤ, a ≤ b → c ≤ d → (((Finset.Icc a b) ×ˢ (Finset.Icc c d)).image (fun x : ℤ × ℤ => x.1 + x.2)) = Finset.Icc (a+c) (b+d)
) := by
  intro a b c d hab hcd
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    by_cases h : z - c ≤ b
    · exact ⟨max a (z - d), z - max a (z - d), ⟨⟨le_max_left _ _, by omega⟩, by omega, by omega⟩, by ring⟩
    · exact ⟨b, z - b, ⟨⟨hab, le_refl _⟩, by omega, by omega⟩, by ring⟩
