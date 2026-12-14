import Mathlib

theorem Conjectures.Goldbach.AcantIntsumG3 : (
by
  classical
  exact ∀ (A B : Finset ℤ) (t : ℤ), (((A.image (fun x => x + t)) ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2)) = (((A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2)).image (fun x => x + t))
) := by
  intro A B t
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨x, hx, rfl⟩, hv⟩, rfl⟩
    exact ⟨x + v, ⟨x, v, ⟨hx, hv⟩, rfl⟩, by ring⟩
  · rintro ⟨w, ⟨x, v, ⟨hx, hv⟩, rfl⟩, rfl⟩
    exact ⟨x + t, v, ⟨⟨x, hx, rfl⟩, hv⟩, by ring⟩
