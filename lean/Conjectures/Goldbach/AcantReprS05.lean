import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

theorem Conjectures.Goldbach.AcantReprS05 : (by
  classical
  exact ∀ (A B : Finset ℤ) (n : ℤ), 0 < (((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card → n ∈ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  intro A B n hcard
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  have hmem := Finset.mem_filter.mp hx
  exact Finset.mem_image.mpr ⟨x, hmem.1, hmem.2⟩
