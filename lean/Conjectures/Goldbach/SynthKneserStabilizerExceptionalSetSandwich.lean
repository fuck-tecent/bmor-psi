import Mathlib

theorem Conjectures.Goldbach.SynthKneserStabilizerExceptionalSetSandwich : (letI := Classical.propDecidable;
∀ {G : Type} [AddCommGroup G] [Fintype G] (A B : Finset G) (H : AddSubgroup G), let S : Finset G := A.biUnion (fun a => B.image (fun b => a + b)); (∀ h ∈ H, ∀ s ∈ S, h + s ∈ S) → A.card + B.card ≤ S.card + Fintype.card H → S = Finset.univ ∨ (Fintype.card H ≤ (Finset.univ \ S).card ∧ (Finset.univ \ S).card + (A.card + B.card) ≤ Fintype.card G + Fintype.card H ∧ A.card + B.card ≤ Fintype.card G)) := by
  classical
  intro G _ _ A B H S hStable hK
  by_cases hS : S = Finset.univ
  · exact Or.inl hS
  right
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ S := by
    simpa only [Finset.eq_univ_iff_forall, not_forall] using hS
  let T := (Finset.univ : Finset H).image (fun (h : H) => (h : G) + x)
  have hT : T ⊆ Finset.univ \ S := by
    intro y hy
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => hx ?_⟩
    have ht := hStable (-(h : G)) (H.neg_mem h.property) _ hs
    simpa only [← add_assoc, neg_add_cancel, zero_add] using ht
  have hCard : T.card = Fintype.card H := by
    unfold T
    rw [Finset.card_image_of_injective, Finset.card_univ]
    intro a b hab
    exact Subtype.ext (add_right_cancel hab)
  have hLower : Fintype.card H ≤ (Finset.univ \ S).card :=
    hCard.symm.trans_le (Finset.card_le_card hT)
  have hTotal : (Finset.univ \ S).card + S.card = Fintype.card G := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  exact ⟨hLower, by omega, by omega⟩
