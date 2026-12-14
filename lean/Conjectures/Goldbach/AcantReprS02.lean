import Mathlib

theorem Conjectures.Goldbach.AcantReprS02 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t : ℤ), t ≠ 0 → ∀ n : ℤ, (((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card = (((A.image (fun x => t*x)) ×ˢ (B.image (fun x => t*x))).filter (fun x : ℤ × ℤ => x.1+x.2=t*n)).card) := by
  classical
  intro A B t ht n
  let f : ℤ × ℤ → ℤ × ℤ := fun x => (t * x.1, t * x.2)
  refine Finset.card_nbij f ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨x.1, ha, rfl⟩
    · exact Finset.mem_image.mpr ⟨x.2, hb, rfl⟩
    · change t * x.1 + t * x.2 = t * n
      rw [← mul_add, hs]
  · intro x _ y _ h
    apply Prod.ext
    · exact mul_left_cancel₀ ht (congrArg Prod.fst h)
    · exact mul_left_cancel₀ ht (congrArg Prod.snd h)
  · intro x hx
    obtain ⟨hx, hs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hb
    refine ⟨(a,b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩), Prod.ext hax hbx⟩
    apply mul_left_cancel₀ ht
    change t * (a+b) = t * n
    rw [mul_add, hax, hbx]
    exact hs
