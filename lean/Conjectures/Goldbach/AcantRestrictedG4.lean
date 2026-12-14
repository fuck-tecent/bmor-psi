import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedG4 : (by
  classical
  exact ∀ A B : Finset ℤ, (((((A.image (fun x => -x)) ×ˢ (B.image (fun x => -x))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2))) = ((((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)).image (fun x => -x))) := by
  intro A B
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hne⟩, rfl⟩
    exact ⟨a + b, ⟨a, b, ⟨⟨ha, hb⟩, by omega⟩, rfl⟩, by omega⟩
  · rintro ⟨s, ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, rfl⟩, rfl⟩
    exact ⟨-a, -b, ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by omega⟩, by omega⟩
