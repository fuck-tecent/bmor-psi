import Mathlib

theorem Conjectures.Goldbach.AcantSidonS08 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → (((A ×ˢ A).filter (fun x : ℤ × ℤ => x.2 < x.1)).image (fun x : ℤ × ℤ => x.1-x.2)).card = Nat.choose A.card 2) := by
  classical
  intro A hsidon
  have hcard : ((A ×ˢ A).filter (fun x : ℤ × ℤ => x.2 < x.1)).card = Nat.choose A.card 2 := by
    have hset : (A ×ˢ A).filter (fun x : ℤ × ℤ => x.2 < x.1)
        = ((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 < x.2)).image Prod.swap := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨(x.2, x.1), ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩, by simp⟩
      · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
        exact ⟨⟨hy.2, hy.1⟩, by simpa using hlt⟩
    rw [hset, Finset.card_image_of_injective _ Prod.swap_injective, Finset.card_product_filter_lt]
  have hinj : Set.InjOn (fun x : ℤ × ℤ => x.1 - x.2)
      (↑((A ×ˢ A).filter (fun x : ℤ × ℤ => x.2 < x.1))) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
    have hsum : x.1 + y.2 = y.1 + x.2 := by
      have h' : x.1 - x.2 = y.1 - y.2 := hxy
      linarith
    have hms := hsidon x.1 hx.1.1 y.2 hy.1.2 y.1 hy.1.1 x.2 hx.1.2 hsum
    have hm1 : x.1 = y.1 ∨ x.1 = x.2 := by
      have : x.1 ∈ Multiset.ofList [y.1, x.2] := by rw [← hms]; simp
      simpa using this
    rcases hm1 with h1 | h1
    · rw [h1] at hms
      have hm2 : x.2 = y.1 ∨ x.2 = y.2 := by
        have hmem : x.2 ∈ Multiset.ofList [y.1, x.2] := by simp
        rw [← hms] at hmem
        simpa using hmem
      rcases hm2 with h2 | h2
      · omega
      · exact Prod.ext h1 h2
    · omega
  rw [Finset.card_image_of_injOn hinj]
  exact hcard
