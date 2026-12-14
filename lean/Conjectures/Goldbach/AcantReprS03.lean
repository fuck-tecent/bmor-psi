import Mathlib

theorem Conjectures.Goldbach.AcantReprS03 :
    (by
      classical
      exact ∀ A B : Finset ℤ,
        ∑ n ∈ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1 + x.2)),
          (((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1 + x.2 = n)).card = A.card*B.card) := by
  classical
  intro A B
  have h := Finset.card_eq_sum_card_fiberwise
    (s := A ×ˢ B) (f := fun x : ℤ × ℤ => x.1 + x.2)
    (t := (A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2))
    (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [Finset.card_product] at h
  exact h.symm
