import Mathlib

theorem Conjectures.Goldbach.AcantReprS09 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t n : ℤ), (((A.image (fun x => x+t)) ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n+t)).card = (((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card) := by
  classical
  intro A B t n
  apply Finset.card_nbij' (fun p : ℤ×ℤ => (p.1-t,p.2)) (fun p : ℤ×ℤ => (p.1+t,p.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
    change a+t=x at he
    change x+y=n+t at hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,hy⟩,?_⟩
    · change x-t∈A
      simpa [←he] using ha
    · change x-t+y=n
      omega
  · rintro ⟨x,y⟩ h
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    change x+y=n at hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,hy⟩,?_⟩
    change x+t+y=n+t
    omega
  · rintro ⟨x,y⟩ _
    simp
  · rintro ⟨x,y⟩ _
    simp
