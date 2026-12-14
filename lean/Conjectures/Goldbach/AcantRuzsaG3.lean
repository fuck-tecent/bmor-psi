import Mathlib



theorem Conjectures.Goldbach.AcantRuzsaG3 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t : ℤ), (((A.image (fun x => x+t)) ×ˢ (B.image (fun x => x+t))).image (fun x : ℤ × ℤ => x.1-x.2)) = ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1-x.2))) := by
  classical
  intro A B t
  ext n
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, by ring⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a+t, b+t, ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩, by ring⟩
