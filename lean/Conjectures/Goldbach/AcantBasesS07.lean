import Mathlib

theorem Conjectures.Goldbach.AcantBasesS07 : (by
  classical
  exact ∀ A B C D T U : Finset ℤ, T ⊆ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) → U ⊆ (((C) ×ˢ (D)).image (fun x : ℤ × ℤ => x.1+x.2)) → (((T) ×ˢ (U)).image (fun x : ℤ × ℤ => x.1+x.2)) ⊆ ((((((A) ×ˢ (C)).image (fun x : ℤ × ℤ => x.1+x.2))) ×ˢ ((((B) ×ˢ (D)).image (fun x : ℤ × ℤ => x.1+x.2)))).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  classical
  intro A B C D T U hT hU z hz
  obtain ⟨⟨t,u⟩,htu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨ht,hu⟩ := Finset.mem_product.mp htu
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp (hT ht)
  obtain ⟨⟨c,d⟩,hcd,rfl⟩ := Finset.mem_image.mp (hU hu)
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
  refine Finset.mem_image.mpr ⟨(a+c,b+d),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact Finset.mem_image.mpr ⟨(a,c),Finset.mem_product.mpr ⟨ha,hc⟩,rfl⟩
  · exact Finset.mem_image.mpr ⟨(b,d),Finset.mem_product.mpr ⟨hb,hd⟩,rfl⟩
  · dsimp
    ring
