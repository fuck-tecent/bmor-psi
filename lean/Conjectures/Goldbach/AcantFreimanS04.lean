import Mathlib

theorem Conjectures.Goldbach.AcantFreimanS04 : (by
  classical
  exact ∀ (A : Finset ℤ) (t : ℤ), t ≠ 0 → ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card = ((((A.image (fun x => t*x)) ×ˢ (A.image (fun x => t*x))).image (fun x : ℤ × ℤ => x.1+x.2))).card) := by
  classical
  intro A t ht
  have hset : ((A.image (fun x => t * x)) ×ˢ (A.image (fun x => t * x))).image
        (fun x : ℤ × ℤ => x.1 + x.2)
      = ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2)).image (fun y => t * y) := by
    rw [← Finset.prodMap_image_product (fun x : ℤ => t * x) (fun x : ℤ => t * x) A A]
    rw [Finset.image_image]
    have hcomp : (fun x : ℤ × ℤ => x.1 + x.2) ∘
          (Prod.map (fun x : ℤ => t * x) (fun x : ℤ => t * x))
        = (fun x : ℤ × ℤ => t * (x.1 + x.2)) := by
      funext x
      simp [Prod.map]
      ring
    rw [hcomp]
    rw [Finset.image_image (f := fun x : ℤ × ℤ => x.1 + x.2) (g := fun y => t * y)]
    rfl
  rw [hset]
  rw [Finset.card_image_of_injective _ (fun x y h => (mul_right_inj' ht).mp h)]
