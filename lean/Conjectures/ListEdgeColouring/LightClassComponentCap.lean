import Mathlib

theorem Conjectures.ListEdgeColouring.LightClassComponentCap : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    let Short : SetE → ℕ → SetE → Prop := fun S k D => D ⊆ S ∧ Match D ∧ Plain (S \ D) (k-1) ∧ ∀ F ⊆ S, Match F → Plain (S \ F) (k-1) → D.card ≤ F.card
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Light : SetE → ℕ → SetE → Prop := fun S k D => Short S k D ∧ 2 ≤ D.card ∧ ∀ c, Proper (S \ D) c → ((S \ D).image c).card ≤ k-1 → ∀ a ∈ (S \ D).image c, (∀ e ∈ D, ∃ f ∈ S \ D, c f = a ∧ Adj e f) ∧ ∀ T, Closed (D ∪ Class (S \ D) c a) T → (D ∩ T).card ≤ (Class (S \ D) c a ∩ T).card
    (∀ S k D, Short S k D → 2 ≤ D.card → 0 < k → Light S k D)) := by
  classical
  intro V E _ ends SetE Color Adj Proper Plain Class Match Short Closed Light S k D sh hs _
  refine ⟨sh, hs, ?_⟩
  intro c hc hk a ha
  let J := Class (S \ D) c a
  have hmD : Match D := sh.2.1
  have hmJ : Match J := by
    intro i hi j hj hij
    obtain ⟨hiS, hia⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjS, hja⟩ := Finset.mem_filter.mp hj
    exact hc i hiS j hjS hij (hia.trans hja.symm)
  have symm (i j : E) (h : Adj i j) : Adj j i := by
    obtain ⟨hn, v, hi, hj⟩ := h
    exact ⟨hn.symm, v, hj, hi⟩
  have cap (T : SetE) (closed : Closed (D ∪ J) T) : (D ∩ T).card ≤ (J ∩ T).card := by
    have swap (X Y : SetE) (hX : X ⊆ D ∪ J) (_hY : Y ⊆ D ∪ J)
        (mx : Match X) (my : Match Y) : Match ((X \ T) ∪ (Y ∩ T)) := by
      intro i hi j hj hij
      rcases Finset.mem_union.mp hi with hxi | hyi
      · obtain ⟨ix, it⟩ := Finset.mem_sdiff.mp hxi
        rcases Finset.mem_union.mp hj with hxj | hyj
        · exact mx i ix j (Finset.mem_sdiff.mp hxj).1 hij
        · exact it (closed.2 j (Finset.mem_inter.mp hyj).2 i (hX ix) (symm i j hij))
      · obtain ⟨iy, it⟩ := Finset.mem_inter.mp hyi
        rcases Finset.mem_union.mp hj with hxj | hyj
        · obtain ⟨jx, jt⟩ := Finset.mem_sdiff.mp hxj
          exact jt (closed.2 i it j (hX jx) hij)
        · exact my i iy j (Finset.mem_inter.mp hyj).1 hij
    let F : SetE := (D \ T) ∪ (J ∩ T)
    let G : SetE := (J \ T) ∪ (D ∩ T)
    have hf : Match F := swap D J Finset.subset_union_left Finset.subset_union_right hmD hmJ
    have hg : Match G := swap J D Finset.subset_union_right Finset.subset_union_left hmJ hmD
    have hfs : F ⊆ S := by
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact sh.1 (Finset.mem_sdiff.mp h).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1).1
    let z : Color := fun i => if i ∈ D then a else c i
    have memG (i : E) (hi : i ∈ S \ F) (hz : z i = a) : i ∈ G := by
      obtain ⟨hiS, hn⟩ := Finset.mem_sdiff.mp hi
      by_cases hid : i ∈ D
      · have hit : i ∈ T := by
          by_contra h
          exact hn (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hid, h⟩)))
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hid, hit⟩))
      · have hij : i ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hiS, hid⟩, by simpa [z, hid] using hz⟩
        have hit : i ∉ T := fun h =>
          hn (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hij, h⟩)))
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hij, hit⟩))
    have hplain : Plain (S \ F) (k-1) := by
      refine ⟨z, ?_, ?_⟩
      · intro i hi j hj hij heq
        by_cases hia : z i = a
        · exact hg i (memG i hi hia) j (memG j hj (heq.symm.trans hia)) hij
        · have hid : i ∉ D := fun h => hia (by simp [z, h])
          have hjd : j ∉ D := fun h => hia (heq.trans (by simp [z, h]))
          have hi' := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hid⟩
          have hj' := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1, hjd⟩
          exact hc i hi' j hj' hij (by simpa [z, hid, hjd] using heq)
      · refine le_trans (Finset.card_le_card ?_) hk
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        by_cases hid : i ∈ D
        · simpa [z, hid] using ha
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hi).1, hid⟩, by simp [z, hid]⟩
    have hmin := sh.2.2.2 F hfs hf hplain
    have hle := hmin.trans (Finset.card_union_le (D \ T) (J ∩ T))
    have hpart := Finset.card_sdiff_add_card_inter D T
    omega
  refine ⟨?_, cap⟩
  intro e he
  by_contra hn
  have hclosed : Closed (D ∪ J) {e} := by
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_union.mpr (Or.inl he)), ?_⟩
    intro i hi j hj hij
    have eq := Finset.mem_singleton.mp hi
    subst i
    rcases Finset.mem_union.mp hj with h | h
    · exact (hmD e he j h hij).elim
    · obtain ⟨hjS, hja⟩ := Finset.mem_filter.mp h
      exact (hn ⟨j, hjS, hja, hij⟩).elim
  have hne : e ∉ J := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 he
  have h := cap {e} hclosed
  have heq : D ∩ {e} = {e} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr he)
  have heq' : J ∩ {e} = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hiJ, hi'⟩ := Finset.mem_inter.mp hi
    exact hne (Finset.mem_singleton.mp hi' ▸ hiJ)
  rw [heq, heq', Finset.card_singleton, Finset.card_empty] at h
  omega
