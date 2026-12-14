import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS10 : (by
  classical
  exact ∀ A : Finset ℤ, (((((A) ×ˢ (A)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) = ∅) → A.card ≤ 1) := by
  intro A h
  by_contra hlt
  have h1 : 1 < A.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
  have hne : a + b ∉ (∅ : Finset ℤ) := by simp
  rw [← h] at hne
  apply hne
  refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
