import Mathlib

theorem Conjectures.Goldbach.Gs01AlternatingWitness : (by
  classical
  exact
    ∀ A X : Finset ℕ, X ⊆ A → (∀ x ∈ X, ∀ y ∈ X, x < y → ∃ z, x < z ∧ z < y ∧ z ∉ A) →
      let U := fun T : Finset (ℕ × ℕ) => T.biUnion (fun z => Finset.Ico z.1 z.2)
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      ∀ T : Finset (ℕ × ℕ), X.card ≤ T.card + E A (U T)) := by
  classical
  intro A X hA sep U E T
  let S := T.image Prod.fst ∪ ((A \ U T) ∪ (U T \ A))
  let B := fun x : ℕ => S.filter (fun n => n ≤ x)
  let f := fun x => (B x).sup id
  have upper (x : ℕ) : f x ≤ x :=
    Finset.sup_le fun n hn => (Finset.mem_filter.mp hn).2
  have cover (x : ℕ) (hx : x ∈ X) :
      ∃ a ∈ S, a ≤ x ∧ ∀ z, a ≤ z → z < x → z ∈ U T := by
    by_cases h : x ∈ U T
    · obtain ⟨t, ht, hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hm
      exact ⟨t.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst ht),
        hl, fun z hz hzx => Finset.mem_biUnion.mpr
          ⟨t, ht, Finset.mem_Ico.mpr ⟨hz, hzx.trans hr⟩⟩⟩
    · exact ⟨x, Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hA hx, h⟩)), le_rfl,
        fun _ h₁ h₂ => False.elim ((not_lt_of_ge h₁) h₂)⟩
  have strict : StrictMonoOn f (X : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨z, hxz, hzy, hz⟩ := sep x hx y hy hxy
    obtain ⟨a, ha, hay, hc⟩ := cover y hy
    apply lt_of_le_of_lt (upper x)
    by_cases haz : a ≤ z
    · have hs : z ∈ S := Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hc z haz hzy, hz⟩))
      exact hxz.trans_le (Finset.le_sup (f := id) (s := B y)
        (Finset.mem_filter.mpr ⟨hs, hzy.le⟩))
    · exact (hxz.trans (lt_of_not_ge haz)).trans_le
        (Finset.le_sup (f := id) (s := B y) (Finset.mem_filter.mpr ⟨ha, hay⟩))
  calc
    X.card ≤ S.card := by
      apply Finset.card_le_card_of_injOn f _ strict.injOn
      intro x hx
      obtain ⟨a, ha, hal, _⟩ := cover x hx
      have hb : (B x).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hal⟩⟩
      obtain ⟨b, h, he⟩ := Finset.exists_mem_eq_sup (B x) hb id
      change (B x).sup id ∈ S
      rw [he]
      exact (Finset.mem_filter.mp h).1
    _ ≤ _ := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le (Finset.card_union_le _ _))
