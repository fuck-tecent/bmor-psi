import Mathlib

theorem Conjectures.Goldbach.Gs01BudgetSplitting : (by
  classical
  exact
    ∀ A : Finset ℕ, ∀ m k : ℕ,
      let U := fun T : Finset (ℕ × ℕ) => T.biUnion (fun z => Finset.Ico z.1 z.2)
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      ∀ T : Finset (ℕ × ℕ), T.card ≤ k →
      ∃ L H : Finset (ℕ × ℕ), L.card+H.card ≤ k+1 ∧
        (∀ z ∈ L, z.2 ≤ m) ∧ (∀ z ∈ H, m ≤ z.1) ∧
        E A (U T) = E (A.filter (· < m)) (U L) + E (A.filter (fun x => m ≤ x)) (U H)) := by
  classical
  intro A m k U E T hk
  let S := T.filter (fun z => z.1 < m)
  let R := T.filter (fun z => ¬ z.1 < m)
  let L := S.image (fun z => (z.1, min z.2 m))
  let H := insert (m, S.sup Prod.snd) R
  refine ⟨L, H, ?_, ?_, ?_, ?_⟩
  · have h₁ : L.card ≤ S.card := Finset.card_image_le
    have h₂ : H.card ≤ R.card + 1 := Finset.card_insert_le _ _
    have h₃ : S.card + R.card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (fun z => z.1 < m)
    omega
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact min_le_right _ _
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact le_rfl
    · exact le_of_not_gt (Finset.mem_filter.mp h).2
  · have hl : U L = (U T).filter (· < m) := by
      ext x
      simp only [U, L, S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_Ico]
      constructor
      · rintro ⟨_, ⟨z, ⟨hz, _⟩, rfl⟩, ha, hb⟩
        exact ⟨⟨z, hz, ha, (lt_min_iff.mp hb).1⟩, (lt_min_iff.mp hb).2⟩
      · rintro ⟨⟨z, hz, ha, hb⟩, hx⟩
        exact ⟨_, ⟨z, ⟨hz, ha.trans_lt hx⟩, rfl⟩, ha, lt_min hb hx⟩
    have hr : U H = (U T).filter (fun x => m ≤ x) := by
      ext x
      simp only [U, H, R, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_Ico]
      constructor
      · rintro ⟨z, h, ha, hb⟩
        rcases h with rfl | ⟨hz, hn⟩
        · obtain ⟨w, hw, hwx⟩ := Finset.lt_sup_iff.mp hb
          obtain ⟨ht, hlt⟩ := Finset.mem_filter.mp hw
          exact ⟨⟨w, ht, hlt.le.trans ha, hwx⟩, ha⟩
        · exact ⟨⟨z, hz, ha, hb⟩, (le_of_not_gt hn).trans ha⟩
      · rintro ⟨⟨z, hz, ha, hb⟩, hx⟩
        by_cases h : z.1 < m
        · exact ⟨_, Or.inl rfl, hx, Finset.lt_sup_iff.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩, hb⟩⟩
        · exact ⟨z, Or.inr ⟨hz, h⟩, ha, hb⟩
    have split (B C : Finset ℕ) : (B \ C).card =
        (B.filter (· < m) \ C.filter (· < m)).card +
        (B.filter (fun x => m ≤ x) \ C.filter (fun x => m ≤ x)).card := by
      have aux (p : ℕ → Prop) [DecidablePred p] :
          (B.filter p \ C.filter p) = (B \ C).filter p := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        tauto
      rw [aux, aux]
      simpa only [not_lt] using
        (Finset.card_filter_add_card_filter_not (s := B \ C) (fun x => x < m)).symm
    rw [hl, hr]
    dsimp only [E]
    rw [split A (U T), split (U T) A]
    ac_rfl
