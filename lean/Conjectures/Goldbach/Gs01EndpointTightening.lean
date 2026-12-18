import Mathlib

theorem Conjectures.Goldbach.Gs01EndpointTightening : (by
  classical
  exact
    ∀ A : Finset ℕ, ∀ k : ℕ,
      let U := fun T : Finset (ℕ × ℕ) => T.biUnion (fun z => Finset.Ico z.1 z.2)
      let E := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      ∃ T : Finset (ℕ × ℕ), T.card ≤ k ∧ (∀ z ∈ T, z.1 ∈ A ∧ z.2-1 ∈ A ∧ z.1 < z.2) ∧
        ∀ S : Finset (ℕ × ℕ), S.card ≤ k → E A (U T) ≤ E A (U S)) := by
  classical
  intro A k U E
  let P := fun n : ℕ => ∃ S : Finset (ℕ × ℕ), S.card ≤ k ∧ E A (U S) = n
  have hp : ∃ n, P n := ⟨_, ∅, by simp, rfl⟩
  obtain ⟨S, hs, he⟩ := Nat.find_spec hp
  let B := fun z : ℕ × ℕ => A ∩ Finset.Ico z.1 z.2
  let R := S.filter fun z => (B z).Nonempty
  let f := fun z => if h : (B z).Nonempty then
    ((B z).min' h, (B z).max' h + 1) else (0, 0)
  have hf (z) (hz : z ∈ R) :
      (f z).1 ∈ A ∧ (f z).2 - 1 ∈ A ∧ (f z).1 < (f z).2 ∧
      B z ⊆ Finset.Ico (f z).1 (f z).2 ∧
      Finset.Ico (f z).1 (f z).2 ⊆ Finset.Ico z.1 z.2 := by
    have h : (B z).Nonempty := (Finset.mem_filter.mp hz).2
    have hl := Finset.mem_inter.mp ((B z).min'_mem h)
    have hr := Finset.mem_inter.mp ((B z).max'_mem h)
    simp only [f, dif_pos h, Nat.add_sub_cancel]
    refine ⟨hl.1, hr.1, Nat.lt_succ_of_le ((B z).min'_le _ ((B z).max'_mem h)), ?_, ?_⟩
    · intro x hx
      exact Finset.mem_Ico.mpr ⟨(B z).min'_le _ hx, Nat.lt_succ_of_le ((B z).le_max' _ hx)⟩
    · intro x hx
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hx
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl.2).1.trans h₁,
        lt_of_le_of_lt (Nat.le_of_lt_succ h₂) (Finset.mem_Ico.mp hr.2).2⟩
  refine ⟨R.image f, Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hs), ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(hf z hz).1, (hf z hz).2.1, (hf z hz).2.2.1⟩
  · intro W hw
    have hm : E A (U S) ≤ E A (U W) := he.le.trans (Nat.find_min' hp ⟨W, hw, rfl⟩)
    refine le_trans ?_ hm
    apply Nat.add_le_add <;> apply Finset.card_le_card
    · intro x hx
      obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨ha, fun h => hn ?_⟩
      obtain ⟨z, hz, hi⟩ := Finset.mem_biUnion.mp h
      have hb : x ∈ B z := Finset.mem_inter.mpr ⟨ha, hi⟩
      have hr : z ∈ R := Finset.mem_filter.mpr ⟨hz, x, hb⟩
      exact Finset.mem_biUnion.mpr ⟨f z, Finset.mem_image_of_mem f hr, (hf z hr).2.2.2.1 hb⟩
    · intro x hx
      obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨w, hw', hi⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw'
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨z, (Finset.mem_filter.mp hz).1, (hf z hz).2.2.2.2 hi⟩, hn⟩
