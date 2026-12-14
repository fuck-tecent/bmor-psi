import Mathlib

theorem Conjectures.TwinPrimes.Edge168Large : (by
  classical
  exact
    ∀ (S : Finset ℕ) (p : ℕ), S.card < p → ∃ r < p, ∀ h ∈ S, h % p ≠ r) := by
  intro S p hS
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.range p ⊆ S.image (fun h => h % p) := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨h, hh, he⟩ := hcon r hr
    exact Finset.mem_image.mpr ⟨h, hh, he⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  have h2 := Finset.card_image_le (s := S) (f := fun h => h % p)
  omega
