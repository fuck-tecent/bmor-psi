import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS11 : (by
  classical
  exact ∀ A : Finset ℤ, ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card ≤ (((((A) ×ˢ (A)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2))).card + A.card) := by
  classical
  intro A
  let S : Finset ℤ := (A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2)
  let R : Finset ℤ := ((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x : ℤ × ℤ => x.1 + x.2)
  let D : Finset ℤ := A.image (fun x : ℤ => x + x)
  have hsub : S ⊆ R ∪ D := by
    intro z hz
    dsimp [S] at hz
    rw [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rw [Finset.mem_product] at hp
    by_cases h : p.1 = p.2
    · rw [Finset.mem_union]
      right
      dsimp [D]
      rw [Finset.mem_image]
      exact ⟨p.1, hp.1, by rw [h]⟩
    · rw [Finset.mem_union]
      left
      dsimp [R]
      rw [Finset.mem_image]
      exact ⟨p, by rw [Finset.mem_filter, Finset.mem_product]; exact ⟨hp, h⟩, rfl⟩
  have hD : D.card = A.card := by
    dsimp [D]
    refine Finset.card_image_of_injective A ?_
    intro a b hab
    have h2 : a + a = b + b := by simpa using hab
    omega
  change S.card ≤ R.card + A.card
  calc
    S.card ≤ (R ∪ D).card := Finset.card_le_card hsub
    _ ≤ R.card + D.card := Finset.card_union_le R D
    _ = R.card + A.card := by rw [hD]
