import Mathlib

theorem Conjectures.Goldbach.Ogp11Goldbach : (by
  classical
  exact
    let N := fun (A : ℕ → Prop) (S : Finset ℕ) => ((S.filter A).card : ℝ)
    let p := fun A (S : Finset ℕ) => N A S / S.card
    let ok := fun A (P C D : Finset ℕ) =>
      Disjoint P C ∧ C.Nonempty ∧ D.Nonempty ∧ ∃ L U : ℝ, L ≤ N A (P ∪ C) ∧ N A D ≤ U ∧
        |p A C - p A D| < L/C.card - U/D.card
    ∀ (H : ℕ) (P C D : Finset ℕ), (∀ x ∈ P, Nat.Prime x ∧ x < H) →
    ok (fun x => x < H ∧ Nat.Prime (H-x)) P C D →
    ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a+b=H) := by
  classical
  dsimp only
  rintro H P C D hP ⟨_, _, _, L, U, hL, hU, hgap⟩
  let A : ℕ → Prop := fun x => x < H ∧ Nat.Prime (H - x)
  let _ : DecidablePred A := fun x => Classical.propDecidable (A x)
  by_contra hno
  -- Without a prime pair, every hit in the union already belongs to C.
  have hsub : (P ∪ C).filter A ⊆ C.filter A := by
    intro x hx
    obtain ⟨hmem, hhit⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_, hhit⟩
    rcases Finset.mem_union.mp hmem with hxP | hxC
    · exact (hno ⟨x, H - x, (hP x hxP).1, hhit.2, Nat.add_sub_of_le hhit.1.le⟩).elim
    · exact hxC
  have hC : L ≤ ((C.filter A).card : ℝ) :=
    hL.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  exact hgap.not_ge ((sub_le_sub
    (div_le_div_of_nonneg_right hC (Nat.cast_nonneg C.card))
    (div_le_div_of_nonneg_right hU (Nat.cast_nonneg D.card))).trans (le_abs_self _))
