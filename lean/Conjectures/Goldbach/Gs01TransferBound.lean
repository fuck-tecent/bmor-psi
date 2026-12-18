import Mathlib

theorem Conjectures.Goldbach.Gs01TransferBound : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let r := fun x => (P.filter (fun p => p < x)).card
      let A := C.image r
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      let U := fun T : Finset (ℕ × ℕ) => T.biUnion (fun z => Finset.Ico z.1 z.2)
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      n + k^3 ≤ k^2*(R A).card →
      ∀ T : Finset (ℕ × ℕ), T.card ≤ k → n ≤ k^2*E C (P ∩ U T)) := by
  classical
  intro n _ _ P k C r A R U E h T ht
  let B := P ∩ U T
  have sub : R A ⊆ ((C \ B).image r ∪ (B \ C).image (fun q => r q + 1)) ∪
      T.image (fun z => r z.1) := by
    intro x hx
    obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    by_cases hb : p ∈ B
    · obtain ⟨z, hz, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hb).2
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
      let S := P.filter (fun y => y < p)
      by_cases hex : ∃ y ∈ S, z.1 ≤ y
      · obtain ⟨y, hy, hyz⟩ := hex
        have hn : S.Nonempty := ⟨y, hy⟩
        let q := S.max' hn
        have hq : q ∈ S := S.max'_mem hn
        obtain ⟨hqP, hqp⟩ := Finset.mem_filter.mp hq
        have hqB : q ∈ B := Finset.mem_inter.mpr ⟨hqP,
          Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_Ico.mpr
            ⟨hyz.trans (S.le_max' y hy), hqp.trans hu⟩⟩⟩
        have he : P.filter (fun a => a < q) = S.erase q := by
          ext a
          rw [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨ha, hal⟩
            exact ⟨hal.ne, Finset.mem_filter.mpr ⟨ha, hal.trans hqp⟩⟩
          · rintro ⟨hne, ha⟩
            exact ⟨(Finset.mem_filter.mp ha).1, lt_of_le_of_ne (S.le_max' a ha) hne⟩
        have hr : r q + 1 = r p := by
          change (P.filter (fun a => a < q)).card + 1 = S.card
          rw [he, Finset.card_erase_add_one hq]
        have hnc : q ∉ C := by
          intro hc
          rcases hs with hs | hs
          · omega
          · apply hs
            exact Finset.mem_image.mpr ⟨q, hc, by omega⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqB, hnc⟩, hr⟩))
      · have he : P.filter (fun a => a < z.1) = S := by
          ext a
          constructor
          · intro ha
            obtain ⟨hm, hl'⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨hm, lt_of_lt_of_le hl' hl⟩
          · intro ha
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
              lt_of_not_ge (fun hge => hex ⟨a, ha, hge⟩)⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, congrArg Finset.card he⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hp, hb⟩, rfl⟩))
  have bound : (R A).card ≤ E C B + k :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
        (Finset.card_image_le.trans ht)))
  have hh := h.trans (Nat.mul_le_mul_left (k^2) bound)
  rw [Nat.mul_add, ← pow_succ] at hh
  exact Nat.le_of_add_le_add_right hh
