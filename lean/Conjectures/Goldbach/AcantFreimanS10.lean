import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic

theorem Conjectures.Goldbach.AcantFreimanS10 : (by
  classical
  exact ∀ A : Finset ℤ, A.Nonempty → (A.card : ℝ) ≤ (((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card : ℝ)) := by
  classical
  intro A hA
  obtain ⟨a, ha⟩ := hA
  have hcard : A.card ≤ ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2)).card := by
    calc
      A.card = (A.image (fun b => b + a)).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)).symm
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, rfl⟩)
  exact_mod_cast hcard
