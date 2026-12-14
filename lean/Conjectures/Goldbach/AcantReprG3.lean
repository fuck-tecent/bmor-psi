import Mathlib

theorem Conjectures.Goldbach.AcantReprG3 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t n : ℤ), (((A.image (fun x => x+t)) ×ˢ (B.image (fun x => x+t))).filter (fun x : ℤ × ℤ => x.1+x.2=n+2*t)).card = ((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card) := by
  intro A B t n
  rw [← Finset.card_image_of_injective ((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n))
    (f := fun x : ℤ × ℤ => (x.1 + t, x.2 + t))
    (by
      intro x y h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact Prod.ext (by linarith) (by linarith))]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, h⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, by linarith⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl, rfl⟩
    exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by linarith⟩
