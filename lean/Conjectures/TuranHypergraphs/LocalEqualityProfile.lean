import Mathlib

theorem Conjectures.TuranHypergraphs.LocalEqualityProfile : (by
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
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    (∀ A B H X, Legal A B H X → ∀ h ∈ H, h ⊆ A → (Adj A B X h).card + 1 = n → let s := (B \ Marks B X h).card
      (s=1 ∨ s=2) ∧ (First B X h).card + s = n ∧ (Second B X h).card = s.choose 2)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Marks First Second Opp Adj
    A B H X ⟨⟨⟨hDisjAB, _, _, hBcard⟩, hHsub, hXsub⟩, _, hCover⟩ h hhH hhA hAdjEq s
  have hDisjHB : Disjoint h B := Disjoint.mono_left hhA hDisjAB
  have hhCard : h.card = 3 := by
    have hhBase := hHsub hhH
    rcases Finset.mem_union.mp hhBase with hA3 | hB3
    · exact (Finset.mem_powersetCard.mp hA3).2
    · exact (Finset.mem_powersetCard.mp hB3).2
  have hOpp : Opp A B h = B := if_pos hhA
  have hAdj_eq : Adj A B X h = First B X h ∪ Second B X h := by dsimp only [Adj]; rw [hOpp]
  have hFirst_inter : ∀ {x b p}, b ∈ B → p ∈ h.powersetCard 2 → x = insert b p → x ∩ B = {b} := by
    intro x b p hb hp rfl
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hvp, hvB⟩
      · rfl
      · exact (Finset.disjoint_left.mp hDisjHB ((Finset.mem_powersetCard.mp hp).1 hvp) hvB).elim
    · rintro rfl; exact ⟨Or.inl rfl, hb⟩
  have hSecond_inter : ∀ {x a q}, a ∈ h → q ∈ B.powersetCard 2 → x = insert a q → x ∩ B = q := by
    intro x a q ha hq rfl
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hvq, hvB⟩
      · exact (Finset.disjoint_left.mp hDisjHB ha hvB).elim
      · exact hvq
    · intro hvq; exact ⟨Or.inr hvq, (Finset.mem_powersetCard.mp hq).1 hvq⟩
  have hDisjFS : Disjoint (First B X h) (Second B X h) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, b, hb, p, hp, hxeq1⟩ := Finset.mem_filter.mp hx1
    obtain ⟨_, a, ha, q, hq, hxeq2⟩ := Finset.mem_filter.mp hx2
    have h1 := hFirst_inter hb hp hxeq1
    have h2 := hSecond_inter ha hq hxeq2
    have hc : ({b} : Finset V).card = q.card := by rw [← h1, h2]
    rw [Finset.card_singleton, (Finset.mem_powersetCard.mp hq).2] at hc
    omega
  have hAdj_card : (Adj A B X h).card = (First B X h).card + (Second B X h).card := by
    rw [hAdj_eq, Finset.card_union_of_disjoint hDisjFS]
  have hMarks_le : (Marks B X h).card ≤ (First B X h).card := by
    have hex : ∀ b ∈ Marks B X h, ∃ x ∈ First B X h, x ∩ B = {b} := by
      intro b hb
      obtain ⟨hbB, p, hp, hbpX⟩ := Finset.mem_filter.mp hb
      exact ⟨insert b p, Finset.mem_filter.mpr ⟨hbpX, b, hbB, p, hp, rfl⟩, hFirst_inter hbB hp rfl⟩
    choose f hfMem hfInter using hex
    refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ Marks B X h then f b hb else ∅) ?_ ?_
    · intro b hb
      have hb' : b ∈ Marks B X h := Finset.mem_coe.mp hb
      simpa only [dif_pos hb', Finset.mem_coe] using hfMem b hb'
    · intro b₁ hb₁ b₂ hb₂ heq
      have hb₁' : b₁ ∈ Marks B X h := Finset.mem_coe.mp hb₁
      have hb₂' : b₂ ∈ Marks B X h := Finset.mem_coe.mp hb₂
      simp only [dif_pos hb₁', dif_pos hb₂'] at heq
      have h1 : ({b₁} : Finset V) = {b₂} := by
        rw [← hfInter b₁ hb₁', heq, hfInter b₂ hb₂']
      exact Finset.singleton_injective h1
  have hUnmarked_le : s.choose 2 ≤ (Second B X h).card := by
    have hchoose : s.choose 2 = ((B \ Marks B X h).powersetCard 2).card :=
      (Finset.card_powersetCard 2 (B \ Marks B X h)).symm
    rw [hchoose]
    have hex : ∀ q ∈ (B \ Marks B X h).powersetCard 2, ∃ e ∈ Second B X h, e ∩ B = q := by
      intro q hq
      obtain ⟨hqSub, hqCard⟩ := Finset.mem_powersetCard.mp hq
      have hqB : q ⊆ B := hqSub.trans Finset.sdiff_subset
      have hDisjHQ : Disjoint h q := Disjoint.mono_right hqB hDisjHB
      have hS5 : h ∪ q ∈ Wins := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_union_of_disjoint hDisjHQ, hhCard, hqCard]
      obtain ⟨e, hePack, heSub⟩ := hCover (h ∪ q) hS5
      have heX : e ∈ X := by
        rcases Finset.mem_union.mp hePack with heBaseH | heX
        · obtain ⟨heBase, heNotH⟩ := Finset.mem_sdiff.mp heBaseH
          rcases Finset.mem_union.mp heBase with heA3 | heB3
          · obtain ⟨heA, heCard⟩ := Finset.mem_powersetCard.mp heA3
            have heSubH : e ⊆ h := by
              intro v hv
              rcases Finset.mem_union.mp (heSub hv) with hvh | hvq
              · exact hvh
              · exact (Finset.disjoint_left.mp hDisjAB (heA hv) (hqB hvq)).elim
            have heEqH : e = h := Finset.eq_of_subset_of_card_le heSubH (by omega)
            exact (heNotH (heEqH ▸ hhH)).elim
          · obtain ⟨heB, heCard⟩ := Finset.mem_powersetCard.mp heB3
            have heSubQ : e ⊆ q := by
              intro v hv
              rcases Finset.mem_union.mp (heSub hv) with hvh | hvq
              · exact (Finset.disjoint_left.mp hDisjHB hvh (heB hv)).elim
              · exact hvq
            have hle := Finset.card_le_card heSubQ
            omega
        · exact heX
      have heAll := Finset.mem_sdiff.mp (hXsub heX)
      have heCard : e.card = 3 := (Finset.mem_powersetCard.mp heAll.1).2
      have heInterUnion : (e ∩ h) ∪ (e ∩ q) = e := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr heSub]
      have heInterDisj : Disjoint (e ∩ h) (e ∩ q) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjHQ
      have hCardSum : (e ∩ h).card + (e ∩ q).card = 3 := by
        rw [← Finset.card_union_of_disjoint heInterDisj, heInterUnion, heCard]
      have hEqQ_le : (e ∩ q).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hqCard.le
      have hEqQ_ne0 : (e ∩ q).card ≠ 0 := by
        intro h0
        rw [Finset.card_eq_zero] at h0
        have heSubH : e ⊆ h := by
          intro v hv
          rcases Finset.mem_union.mp (heSub hv) with hvh | hvq
          · exact hvh
          · exact (Finset.notMem_empty v (h0 ▸ Finset.mem_inter.mpr ⟨hv, hvq⟩)).elim
        exact heAll.2 (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨heSubH.trans hhA, heCard⟩))
      have hEqQ_ne1 : (e ∩ q).card ≠ 1 := by
        intro h1
        obtain ⟨b, hbq⟩ := Finset.card_eq_one.mp h1
        have hbMem : b ∈ e ∩ q := by rw [hbq]; exact Finset.mem_singleton_self b
        obtain ⟨_, hbqM⟩ := Finset.mem_inter.mp hbMem
        have hbNotMark : b ∉ Marks B X h := (Finset.mem_sdiff.mp (hqSub hbqM)).2
        apply hbNotMark
        refine Finset.mem_filter.mpr ⟨hqB hbqM, e ∩ h, Finset.mem_powersetCard.mpr
          ⟨Finset.inter_subset_right, by omega⟩, ?_⟩
        have heEq : insert b (e ∩ h) = e := by
          rw [← Finset.union_singleton, Finset.union_comm, ← hbq, Finset.union_comm, heInterUnion]
        rw [heEq]
        exact heX
      have hEqQ_2 : (e ∩ q).card = 2 := by omega
      have hEqH_1 : (e ∩ h).card = 1 := by omega
      obtain ⟨a, hae⟩ := Finset.card_eq_one.mp hEqH_1
      have haMem : a ∈ e ∩ h := by rw [hae]; exact Finset.mem_singleton_self a
      have haH : a ∈ h := (Finset.mem_inter.mp haMem).2
      have heqQ : e ∩ q = q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have heEq : e = insert a q := by
        rw [← heInterUnion, hae, heqQ, Finset.singleton_union]
      have hqB2 : q ∈ B.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hqB, hqCard⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨heX, a, haH, q, hqB2, heEq⟩, hSecond_inter haH hqB2 heEq⟩
    choose g hgMem hgInter using hex
    refine Finset.card_le_card_of_injOn
      (fun q => if hq : q ∈ (B \ Marks B X h).powersetCard 2 then g q hq else ∅) ?_ ?_
    · intro q hq
      have hq' : q ∈ (B \ Marks B X h).powersetCard 2 := Finset.mem_coe.mp hq
      simpa only [dif_pos hq', Finset.mem_coe] using hgMem q hq'
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' : q₁ ∈ (B \ Marks B X h).powersetCard 2 := Finset.mem_coe.mp hq₁
      have hq₂' : q₂ ∈ (B \ Marks B X h).powersetCard 2 := Finset.mem_coe.mp hq₂
      simp only [dif_pos hq₁', dif_pos hq₂'] at heq
      rw [← hgInter q₁ hq₁', heq, hgInter q₂ hq₂']
  have hMarksSubB : Marks B X h ⊆ B := Finset.filter_subset _ _
  have hSumN : (Marks B X h).card + s = n := by
    dsimp only [s]
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hMarksSubB, hBcard]
  have hChooseLe : s.choose 2 + 1 ≤ s := by omega
  have hs12 : s = 1 ∨ s = 2 := by
    rcases s with _ | s'
    · omega
    · rcases s' with _ | s''
      · exact Or.inl rfl
      · rcases s'' with _ | s'''
        · exact Or.inr rfl
        · have h1 : (s''' + 3).choose 2 = (s''' + 3) * (s''' + 2) / 2 := Nat.choose_two_right (s''' + 3)
          have h2 : (s''' + 3) * 2 ≤ (s''' + 3) * (s''' + 2) :=
            Nat.mul_le_mul_left (s''' + 3) (by omega)
          have h3 : s''' + 3 ≤ (s''' + 3) * (s''' + 2) / 2 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2
          rw [h1] at hChooseLe
          omega
  have hChooseEq : s.choose 2 + 1 = s := by
    rcases hs12 with h | h <;> simp [h]
  exact ⟨hs12, by omega, by omega⟩
