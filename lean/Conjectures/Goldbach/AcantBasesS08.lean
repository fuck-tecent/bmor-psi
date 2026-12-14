import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.AcantBasesS08 : (by
  classical
  exact ∀ A B t : Finset ℤ, (t ⊆ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2))) ↔ ∀ n ∈ t, ∃ a ∈ A, ∃ b ∈ B, a+b=n) := by
  classical
  intro A B t
  constructor
  · intro h n hn
    obtain ⟨⟨a, b⟩, hab, hsum⟩ := Finset.mem_image.mp (h hn)
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, hsum⟩
  · intro h n hn
    obtain ⟨a, ha, b, hb, hsum⟩ := h n hn
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hsum⟩
