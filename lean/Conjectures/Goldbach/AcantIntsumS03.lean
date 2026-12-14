import Mathlib

theorem Conjectures.Goldbach.AcantIntsumS03 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t : ℤ), t ≠ 0 → (((A.image (fun x => t*x)) ×ˢ (B.image (fun x => t*x))).image (fun x : ℤ × ℤ => x.1+x.2)) = ((((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2))).image (fun x => t*x)) := by
  intro A B t ht
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    exact ⟨a + b, ⟨a, b, ⟨ha, hb⟩, rfl⟩, by ring⟩
  · rintro ⟨w, ⟨a, b, ⟨ha, hb⟩, rfl⟩, rfl⟩
    exact ⟨t * a, t * b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by ring⟩
