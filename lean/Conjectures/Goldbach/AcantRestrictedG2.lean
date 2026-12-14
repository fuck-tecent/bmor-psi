import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedG2 : (by
  classical
  exact ∀ A : Finset ℤ, ((((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)).card) ≤ Nat.choose A.card 2) := by
  intro A
  have hsub : (((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1 + x.2)) ⊆
      (A.powersetCard 2).image (fun s => ∑ x ∈ s, x) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, hb⟩, hne⟩
    refine Finset.mem_image.mpr ⟨{a, b}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact Finset.sum_pair hne
  calc
    (((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1 + x.2)).card
        ≤ ((A.powersetCard 2).image (fun s => ∑ x ∈ s, x)).card := Finset.card_le_card hsub
    _ ≤ (A.powersetCard 2).card := Finset.card_image_le
    _ = Nat.choose A.card 2 := Finset.card_powersetCard 2 A
