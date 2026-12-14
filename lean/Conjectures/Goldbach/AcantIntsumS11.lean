import Mathlib



theorem Conjectures.Goldbach.AcantIntsumS11 : (by
  classical
  exact ∀ a b c d : ℤ, a ≤ b → c ≤ d → (((((Finset.Icc a b) ×ˢ (Finset.Icc c d)).image (fun x : ℤ × ℤ => x.1+x.2))).card : ℤ) = b+d-(a+c)+1) := by
  classical
  intro a b c d hab hcd
  have he : ((Finset.Icc a b ×ˢ Finset.Icc c d).image (fun x : ℤ × ℤ => x.1+x.2)) =
      Finset.Icc (a+c) (b+d) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_Icc]
    constructor
    · rintro ⟨x,y,⟨⟨hax,hxb⟩,hcy,hyd⟩,rfl⟩
      omega
    · rintro ⟨hl,hu⟩
      exact ⟨max a (n-d), n-max a (n-d), by omega⟩
  rw [he, Int.card_Icc]
  omega
