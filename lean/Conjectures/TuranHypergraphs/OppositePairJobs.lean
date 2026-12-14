import Mathlib


theorem Conjectures.TuranHypergraphs.OppositePairJobs : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    (∀ A B H X, Legal A B H X → (Jobs A B H).card = H.card * n.choose 2 ∧ ∀ j ∈ Jobs A B H, (Inside X (j.1 ∪ j.2)).Nonempty ∧ (j.1 ∪ j.2).card = 5 ∧ Inside (Base A B) (j.1 ∪ j.2) = {j.1})
  ) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Side Jobs A B H X hl
  obtain ⟨⟨⟨hd, _, ha, hb⟩, hbase, _⟩, _, hcover⟩ := hl
  have h3 : ∀ h ∈ Base A B, h.card = 3 := by
    intro h hh
    rcases Finset.mem_union.mp hh with hm | hm
    · exact (Finset.mem_powersetCard.mp hm).2
    · exact (Finset.mem_powersetCard.mp hm).2
  constructor
  · have hs : Side A H ∪ Side B H = H := by
      ext h
      rw [Finset.mem_union]
      constructor
      · rintro (hA | hB)
        · exact (Finset.mem_filter.mp hA).1
        · exact (Finset.mem_filter.mp hB).1
      · intro hh
        rcases Finset.mem_union.mp (hbase hh) with hm | hm
        · exact Or.inl (Finset.mem_filter.mpr ⟨hh, (Finset.mem_powersetCard.mp hm).1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hh, (Finset.mem_powersetCard.mp hm).1⟩)
    have hsd : Disjoint (Side A H) (Side B H) := by
      apply Finset.disjoint_left.mpr
      intro h hA hB
      obtain ⟨hh, hhA⟩ := Finset.mem_filter.mp hA
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < h.card by rw [h3 h (hbase hh)]; decide)
      exact Finset.disjoint_left.mp hd (hhA hv) ((Finset.mem_filter.mp hB).2 hv)
    have hjd : Disjoint (Side A H ×ˢ B.powersetCard 2) (Side B H ×ˢ A.powersetCard 2) := by
      apply Finset.disjoint_left.mpr
      intro j hA hB
      exact Finset.disjoint_left.mp hsd (Finset.mem_product.mp hA).1 (Finset.mem_product.mp hB).1
    unfold Jobs
    rw [Finset.card_union_of_disjoint hjd, Finset.card_product, Finset.card_product,
      Finset.card_powersetCard, Finset.card_powersetCard, ha, hb, ← Nat.add_mul,
      ← Finset.card_union_of_disjoint hsd, hs]
  · have desc : ∀ (U T h q : Block), Disjoint U T → Base A B = Base U T →
        h ∈ Side U H → q ∈ T.powersetCard 2 →
        (Inside X (h ∪ q)).Nonempty ∧ (h ∪ q).card = 5 ∧ Inside (Base A B) (h ∪ q) = {h} := by
      intro U T h q hd' he hh hq
      obtain ⟨hhH, hhU⟩ := Finset.mem_filter.mp hh
      obtain ⟨hqT, hq2⟩ := Finset.mem_powersetCard.mp hq
      have hhB := hbase hhH
      have hh3 := h3 h hhB
      have hc : (h ∪ q).card = 5 := by
        rw [Finset.card_union_of_disjoint (hd'.mono hhU hqT), hh3, hq2]
      have huniq : Inside (Base A B) (h ∪ q) = {h} := by
        ext e
        rw [Finset.mem_singleton]
        constructor
        · intro hem
          obtain ⟨heB, hes⟩ := Finset.mem_filter.mp hem
          rw [he] at heB
          rcases Finset.mem_union.mp heB with heU | heT
          · obtain ⟨heU, he3⟩ := Finset.mem_powersetCard.mp heU
            have heh : e ⊆ h := by
              intro v hv
              rcases Finset.mem_union.mp (hes hv) with hvh | hvq
              · exact hvh
              · exact (Finset.disjoint_left.mp hd' (heU hv) (hqT hvq)).elim
            exact Finset.eq_of_subset_of_card_le heh (by rw [he3, hh3])
          · obtain ⟨heT, he3⟩ := Finset.mem_powersetCard.mp heT
            have heq : e ⊆ q := by
              intro v hv
              rcases Finset.mem_union.mp (hes hv) with hvh | hvq
              · exact (Finset.disjoint_left.mp hd' (hhU hvh) (heT hv)).elim
              · exact hvq
            have := Finset.card_le_card heq
            omega
        · rintro rfl
          exact Finset.mem_filter.mpr ⟨hhB, Finset.subset_union_left⟩
      refine ⟨?_, hc, huniq⟩
      obtain ⟨e, hem, hes⟩ := hcover (h ∪ q)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
      rcases Finset.mem_union.mp hem with hbaseM | heX
      · obtain ⟨heB, heH⟩ := Finset.mem_sdiff.mp hbaseM
        have hme : e ∈ Inside (Base A B) (h ∪ q) := Finset.mem_filter.mpr ⟨heB, hes⟩
        rw [huniq, Finset.mem_singleton] at hme
        exact (heH (hme.symm ▸ hhH)).elim
      · exact ⟨e, Finset.mem_filter.mpr ⟨heX, hes⟩⟩
    intro j hj
    rcases Finset.mem_union.mp hj with hjA | hjB
    · obtain ⟨hh, hq⟩ := Finset.mem_product.mp hjA
      exact desc A B j.1 j.2 hd rfl hh hq
    · obtain ⟨hh, hq⟩ := Finset.mem_product.mp hjB
      exact desc B A j.1 j.2 hd.symm (Finset.union_comm _ _) hh hq
