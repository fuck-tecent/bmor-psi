import Mathlib

theorem Conjectures.Goldbach.AcantIntsumS04 : (by
  classical
  exact ∀ A B : Finset ℤ, (((A.image (fun x => -x)) ×ˢ (B.image (fun x => -x))).image (fun x : ℤ × ℤ => x.1+x.2)) = ((((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2))).image (fun x => -x)) := by
  intro A B
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    exact ⟨a + b, ⟨a, b, ⟨ha, hb⟩, rfl⟩, by ring⟩
  · rintro ⟨w, ⟨a, b, ⟨ha, hb⟩, rfl⟩, rfl⟩
    exact ⟨-a, -b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by ring⟩
