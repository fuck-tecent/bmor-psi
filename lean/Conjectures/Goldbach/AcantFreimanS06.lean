import Mathlib

theorem Conjectures.Goldbach.AcantFreimanS06 : (by
  classical
  exact ∀ (A B C D : Finset ℤ), ((A ×ˢ B) ×ˢ (C ×ˢ D)).image (fun x : (ℤ × ℤ) × (ℤ × ℤ) => (x.1.1+x.2.1,x.1.2+x.2.2)) = (((((A) ×ˢ (C)).image (fun x : ℤ × ℤ => x.1+x.2))) ×ˢ ((((B) ×ˢ (D)).image (fun x : ℤ × ℤ => x.1+x.2))))) := by
  classical
  intro A B C D
  ext z
  constructor
  · intro hz
    obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩, h, rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_product.mp h with ⟨hab,hcd⟩
    rcases Finset.mem_product.mp hab with ⟨ha,hb⟩
    rcases Finset.mem_product.mp hcd with ⟨hc,hd⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨(a,c), Finset.mem_product.mpr ⟨ha,hc⟩, rfl⟩,
       Finset.mem_image.mpr ⟨(b,d), Finset.mem_product.mpr ⟨hb,hd⟩, rfl⟩⟩
  · intro hz
    rcases Finset.mem_product.mp hz with ⟨hx,hy⟩
    obtain ⟨⟨a,c⟩, hac, he⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨b,d⟩, hbd, hf⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_product.mp hac with ⟨ha,hc⟩
    rcases Finset.mem_product.mp hbd with ⟨hb,hd⟩
    exact Finset.mem_image.mpr ⟨((a,b),(c,d)), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩, Finset.mem_product.mpr ⟨hc,hd⟩⟩,
      Prod.ext he hf⟩
