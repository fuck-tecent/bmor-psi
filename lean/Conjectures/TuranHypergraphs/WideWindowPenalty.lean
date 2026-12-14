import Mathlib

theorem Conjectures.TuranHypergraphs.WideWindowPenalty : (by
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
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let Shared : Fam → Block → Block → V → V → Prop := fun X x D b c => (Inside X (insert c (insert b (D \ x)))).Nonempty
    let Miss : Block → Fam → Block → Block → V → Block := fun B X x D b => (B.erase b).filter (fun c => ¬ Shared X x D b c)
    (∀ A B H X x D b, Legal A B H X → Wide A B H X x D b → n + (Miss B X x D b).card ≤ X.card)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Wide Shared Miss
    A B H X x D b ⟨⟨⟨hDisj, _, _, hBcard⟩, _, hXsub⟩, ⟨_, hCov⟩⟩ ⟨hD, hbB, hD3, hInside⟩
  have hDA : D ⊆ A := (Finset.mem_powersetCard.mp hD).1
  have hDcard : D.card = 4 := (Finset.mem_powersetCard.mp hD).2
  have hbD : b ∉ D := fun hb => (Finset.disjoint_left.mp hDisj) (hDA hb) hbB
  have hxIn : x ∈ Inside X (insert b D) := by rw [hInside]; exact Finset.mem_singleton_self x
  have hxX : x ∈ X := (Finset.mem_filter.mp hxIn).1
  have hxSub : x ⊆ insert b D := (Finset.mem_filter.mp hxIn).2
  have hxSdiff := hXsub hxX
  have hxAll : x ∈ All := (Finset.mem_sdiff.mp hxSdiff).1
  have hxNotBase : x ∉ Base A B := (Finset.mem_sdiff.mp hxSdiff).2
  have hxCard : x.card = 3 := (Finset.mem_powersetCard.mp hxAll).2
  have hbx : b ∈ x := by
    by_contra hnb
    have hxD : x ⊆ D := fun z hz => by
      rcases Finset.mem_insert.mp (hxSub hz) with rfl | hzD
      · exact absurd hz hnb
      · exact hzD
    have hxA : x ∈ A.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hxD.trans hDA, hxCard⟩
    exact hxNotBase (Finset.mem_union_left _ hxA)
  have hxeSub : x.erase b ⊆ D := fun z hz => by
    have hne := (Finset.mem_erase.mp hz).1
    rcases Finset.mem_insert.mp (hxSub (Finset.mem_erase.mp hz).2) with rfl | hzD
    · exact absurd rfl hne
    · exact hzD
  have hxeCard : (x.erase b).card = 2 := by rw [Finset.card_erase_of_mem hbx, hxCard]
  let Bucket : V → Fam := fun c => (Inside X (insert c (insert b D))).erase x
  have hBsub : ∀ c : V, Bucket c ⊆ X.erase x := fun c =>
    Finset.erase_subset_erase x (Finset.filter_subset _ _)
  have hBdisj : ∀ c ∈ B.erase b, ∀ d ∈ B.erase b, c ≠ d → Disjoint (Bucket c) (Bucket d) := by
    intro c hc d _ hcd
    have hcB : c ∈ B := (Finset.mem_erase.mp hc).2
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    refine Finset.disjoint_left.mpr fun e hec hed => ?_
    have hex : e ≠ x := (Finset.mem_erase.mp hec).1
    have heInC := (Finset.mem_erase.mp hec).2
    have heInD := (Finset.mem_erase.mp hed).2
    have heX : e ∈ X := (Finset.mem_filter.mp heInC).1
    have heSubC : e ⊆ insert c (insert b D) := (Finset.mem_filter.mp heInC).2
    have heSubD : e ⊆ insert d (insert b D) := (Finset.mem_filter.mp heInD).2
    have heSub : e ⊆ insert b D := fun z hz => by
      rcases Finset.mem_insert.mp (heSubC hz) with rfl | hz'
      · rcases Finset.mem_insert.mp (heSubD hz) with h1 | h2
        · exact absurd h1 hcd
        · rcases Finset.mem_insert.mp h2 with h2' | h3
          · exact absurd h2' hcb
          · exact absurd hcB ((Finset.disjoint_left.mp hDisj) (hDA h3))
      · exact hz'
    have heIn : e ∈ Inside X (insert b D) := Finset.mem_filter.mpr ⟨heX, heSub⟩
    rw [hInside] at heIn
    exact hex (Finset.mem_singleton.mp heIn)
  have hex_rep : ∀ c ∈ B.erase b, ∀ a ∈ x.erase b,
      ∃ y ∈ Bucket c, y ⊆ insert c (insert b (D.erase a)) := by
    intro c hc a ha
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hcB : c ∈ B := (Finset.mem_erase.mp hc).2
    have hcD : c ∉ D := fun h => (Finset.disjoint_left.mp hDisj) (hDA h) hcB
    have haD : a ∈ D := hxeSub ha
    have hax : a ∈ x := (Finset.mem_erase.mp ha).2
    have hab : a ≠ b := (Finset.mem_erase.mp ha).1
    have hac : a ≠ c := fun h => (Finset.disjoint_left.mp hDisj) (hDA haD) (h ▸ hcB)
    let S : Block := insert c (insert b (D.erase a))
    have hDa_card : (D.erase a).card = 3 := by rw [Finset.card_erase_of_mem haD, hDcard]
    have hbDa : b ∉ D.erase a := fun h => hbD (Finset.erase_subset _ _ h)
    have hc_bDa : c ∉ insert b (D.erase a) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hcb, fun h => hcD (Finset.erase_subset _ _ h)⟩
    have hScard : S.card = 5 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hc_bDa, Finset.card_insert_of_notMem hbDa, hDa_card]
    have hSWins : S ∈ Wins := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    obtain ⟨y, hyPack, hyS⟩ := hCov S hSWins
    have hyX : y ∈ X := by
      rcases Finset.mem_union.mp hyPack with hyBase | hyX
      · have hyB : y ∈ Base A B := (Finset.mem_sdiff.mp hyBase).1
        have hyH : y ∉ H := (Finset.mem_sdiff.mp hyBase).2
        rcases Finset.mem_union.mp hyB with hyA | hyB'
        · have hyAsub : y ⊆ A := (Finset.mem_powersetCard.mp hyA).1
          have hyCard : y.card = 3 := (Finset.mem_powersetCard.mp hyA).2
          have hyD : y ⊆ D := fun z hz => by
            rcases Finset.mem_insert.mp (hyS hz) with rfl | hz2
            · exact absurd hcB ((Finset.disjoint_left.mp hDisj) (hyAsub hz))
            · rcases Finset.mem_insert.mp hz2 with rfl | hz3
              · exact absurd hbB ((Finset.disjoint_left.mp hDisj) (hyAsub hz))
              · exact Finset.erase_subset _ _ hz3
          exact absurd (hD3 (Finset.mem_powersetCard.mpr ⟨hyD, hyCard⟩)) hyH
        · have hyBsub : y ⊆ B := (Finset.mem_powersetCard.mp hyB').1
          have hyCard : y.card = 3 := (Finset.mem_powersetCard.mp hyB').2
          have hy_cb : y ⊆ {c, b} := fun z hz => by
            rcases Finset.mem_insert.mp (hyS hz) with rfl | hz2
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.mp hz2 with rfl | hz3
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · exact absurd (hyBsub hz) ((Finset.disjoint_left.mp hDisj) (hDA (Finset.erase_subset _ _ hz3)))
          have hle := (Finset.card_le_card hy_cb).trans Finset.card_le_two
          omega
      · exact hyX
    have hyx : y ≠ x := by
      rintro rfl
      have hm := hyS hax
      rcases Finset.mem_insert.mp hm with h1 | h1
      · exact hac h1
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact hab h2
        · exact (Finset.mem_erase.mp h2).1 rfl
    have hyBig : y ⊆ insert c (insert b D) := hyS.trans
      (Finset.insert_subset_insert c (Finset.insert_subset_insert b (Finset.erase_subset a D)))
    exact ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyX, hyBig⟩⟩, hyS⟩
  have hge1 : ∀ c ∈ B.erase b, 1 ≤ (Bucket c).card := by
    intro c hc
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (x.erase b).card)
    obtain ⟨y, hyB, _⟩ := hex_rep c hc a ha
    exact Finset.card_pos.mpr ⟨y, hyB⟩
  have hge2 : ∀ c ∈ Miss B X x D b, 2 ≤ (Bucket c).card := by
    intro c hcm
    have hc : c ∈ B.erase b := (Finset.mem_filter.mp hcm).1
    have hnShared : ¬ Shared X x D b c := (Finset.mem_filter.mp hcm).2
    have hcB : c ∈ B := (Finset.mem_erase.mp hc).2
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (x.erase b).card)
    have her_pos : 0 < ((x.erase b).erase a₁).card := by rw [Finset.card_erase_of_mem ha₁, hxeCard]; omega
    obtain ⟨a₂, ha₂er⟩ := Finset.card_pos.mp her_pos
    have ha₂₁ : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂er).1
    have ha₂ : a₂ ∈ x.erase b := (Finset.mem_erase.mp ha₂er).2
    have hpair : {a₁, a₂} = x.erase b := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair ha₂₁.symm, hxeCard])
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    obtain ⟨y₁, hy₁B, hy₁S⟩ := hex_rep c hc a₁ ha₁
    obtain ⟨y₂, hy₂B, hy₂S⟩ := hex_rep c hc a₂ ha₂
    have hyne : y₁ ≠ y₂ := by
      rintro rfl
      have hy₁X : y₁ ∈ X := (Finset.mem_filter.mp (Finset.mem_erase.mp hy₁B).2).1
      have hyShared : y₁ ∈ Inside X (insert c (insert b (D \ x))) := by
        refine Finset.mem_filter.mpr ⟨hy₁X, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp (hy₁S hz) with rfl | hz2
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hz2 with rfl | hz3
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.erase_subset _ _ hz3, ?_⟩))
            intro hzx
            have hzA : z ∈ A := hDA (Finset.erase_subset _ _ hz3)
            have hzb : z ≠ b := fun h => (Finset.disjoint_left.mp hDisj) hzA (h ▸ hbB)
            have hzc : z ≠ c := fun h => (Finset.disjoint_left.mp hDisj) hzA (h ▸ hcB)
            have hzin : z ∈ {a₁, a₂} := hpair ▸ Finset.mem_erase.mpr ⟨hzb, hzx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
            rcases hzin with rfl | rfl
            · exact (Finset.mem_erase.mp hz3).1 rfl
            · rcases Finset.mem_insert.mp (hy₂S hz) with h1 | h1
              · exact hzc h1
              · rcases Finset.mem_insert.mp h1 with h2 | h2
                · exact hzb h2
                · exact (Finset.mem_erase.mp h2).1 rfl
      exact hnShared ⟨y₁, hyShared⟩
    have hsub2 : ({y₁, y₂} : Fam) ⊆ Bucket c := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hy₁B
      · rw [Finset.mem_singleton.mp hy']
        exact hy₂B
    calc 2 = ({y₁, y₂} : Finset Block).card := (Finset.card_pair hyne).symm
      _ ≤ (Bucket c).card := Finset.card_le_card hsub2
  have hsum_le : ∑ c ∈ B.erase b, (Bucket c).card ≤ (X.erase x).card := by
    rw [← Finset.card_biUnion hBdisj]
    refine Finset.card_le_card ?_
    intro y hy
    obtain ⟨c, _, hyc⟩ := Finset.mem_biUnion.mp hy
    exact hBsub c hyc
  have hsum_lb : (n - 1) + (Miss B X x D b).card ≤ ∑ c ∈ B.erase b, (Bucket c).card := by
    have hpt : ∀ c ∈ B.erase b, 1 + (if c ∈ Miss B X x D b then 1 else 0) ≤ (Bucket c).card := by
      intro c hc
      split_ifs with hcm
      · exact hge2 c hcm
      · exact hge1 c hc
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hbB,
        hBcard] at hs
    have hind : ∑ c ∈ B.erase b, (if c ∈ Miss B X x D b then 1 else 0) = (Miss B X x D b).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      rw [Finset.filter_mem_eq_inter]
      exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    linarith
  have hn1 : 1 ≤ n := by
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hbB⟩
    omega
  have hx1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨x, hxX⟩
  have hXeq : (X.erase x).card = X.card - 1 := Finset.card_erase_of_mem hxX
  omega
