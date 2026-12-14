import Mathlib

theorem Conjectures.Goldbach.AcantFreimanS03 : (by
  classical
  exact ∀ A : Finset ℤ, ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card = ((A.image (fun x => -x) ×ˢ A.image (fun x => -x)).image (fun x : ℤ × ℤ => x.1+x.2)).card) := by
  classical
  intro A
  let S := (A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)
  have he :
      ((A.image (fun x => -x) ×ˢ A.image (fun x => -x)).image
        (fun x : ℤ × ℤ => x.1+x.2)) = S.image (fun x => -x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a', b'⟩, hab', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      refine Finset.mem_image.mpr ⟨a+b, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
      · change -(a+b) = -a + -b
        omega
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      refine Finset.mem_image.mpr ⟨(-a,-b), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩, Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
      · change -a + -b = -(a+b)
        omega
  have hi : Function.Injective (fun x : ℤ => -x) := by
    intro a b h
    change -a = -b at h
    omega
  rw [he, Finset.card_image_of_injective _ hi]
