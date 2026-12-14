import Mathlib

theorem Conjectures.Goldbach.AcantFreimanS08 : (by
  classical
  exact ∀ (A : Finset ℤ) (t : ℤ), t ≠ 0 → ((((((A.image (fun x => t*x)) ×ˢ (A.image (fun x => t*x))).image (fun x : ℤ × ℤ => x.1+x.2))).card : ℝ) / A.card) = ((((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card : ℝ) / A.card)) := by
  intro A t ht
  have key : ((A.image (fun x => t*x)) ×ˢ (A.image (fun x => t*x))).image
      (fun x : ℤ × ℤ => x.1+x.2) =
      ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)).image (fun x => t*x) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨a + b, ⟨a, b, ⟨ha, hb⟩, rfl⟩, by ring⟩
    · rintro ⟨w, ⟨a, b, ⟨ha, hb⟩, rfl⟩, rfl⟩
      exact ⟨t*a, t*b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by ring⟩
  rw [key, Finset.card_image_of_injective _ (mul_right_injective₀ ht)]
