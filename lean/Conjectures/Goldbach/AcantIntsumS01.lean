import Mathlib

theorem Conjectures.Goldbach.AcantIntsumS01 : (by
  classical
  exact ∀ A B : Finset ℤ,
    (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1 + x.2)) =
    (((B) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1 + x.2))) := by
  classical
  intro A B
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    refine Finset.mem_image.mpr ⟨(b, a), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨hab.2, hab.1⟩
    · exact add_comm b a
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨⟨b, a⟩, hba, rfl⟩
    rw [Finset.mem_product] at hba
    refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨hba.2, hba.1⟩
    · exact add_comm a b
