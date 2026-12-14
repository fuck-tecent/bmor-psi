import Mathlib

theorem Conjectures.Goldbach.AcantRuzsaS10 : (by
  classical
  exact ∀ A B : Finset ℤ, B.Nonempty → A.card ≤ ((((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1-x.2))).card) := by
  intro A B hB
  obtain ⟨b, hb⟩ := hB
  have hinj : Function.Injective (fun a : ℤ => a - b) := by
    intro a1 a2 h
    have h2 := congrArg (fun x : ℤ => x + b) h
    simpa using h2
  have hcard : (A.image (fun a : ℤ => a - b)).card = A.card :=
    Finset.card_image_of_injective A hinj
  have hsub : A.image (fun a : ℤ => a - b) ⊆
      (A ×ˢ B).image (fun x : ℤ × ℤ => x.1 - x.2) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  calc A.card = (A.image (fun a : ℤ => a - b)).card := hcard.symm
    _ ≤ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1 - x.2)).card := Finset.card_le_card hsub
