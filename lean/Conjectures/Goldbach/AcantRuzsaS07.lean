import Mathlib

theorem Conjectures.Goldbach.AcantRuzsaS07 : (by
  classical
  exact ∀ A B : Finset ℤ, (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1-x.2)) = ((((B) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1-x.2))).image (fun x => -x)) := by
  classical
  intro A B
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨b-a, ⟨b, a, ⟨hab.2, hab.1⟩, rfl⟩, by omega⟩
  · rintro ⟨_, ⟨b, a, hba, rfl⟩, rfl⟩
    exact ⟨a, b, ⟨hba.2, hba.1⟩, by omega⟩
