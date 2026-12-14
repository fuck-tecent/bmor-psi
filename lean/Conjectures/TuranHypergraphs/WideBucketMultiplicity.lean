import Mathlib

theorem Conjectures.TuranHypergraphs.WideBucketMultiplicity : (by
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
    let Bucket : Fam → Block → Block → V → V → Fam := fun X x D b c => (Inside X (insert c (insert b D))).erase x
    let Shared : Fam → Block → Block → V → V → Prop := fun X x D b c => (Inside X (insert c (insert b (D \ x)))).Nonempty
    let Miss : Block → Fam → Block → Block → V → Block := fun B X x D b => (B.erase b).filter (fun c => ¬ Shared X x D b c)
    (∀ A B H X x D b, Legal A B H X → Wide A B H X x D b → ∀ c ∈ B.erase b, 1 + (if c ∈ Miss B X x D b then 1 else 0) ≤ (Bucket X x D b c).card)) := by
  classical
  intro n
  dsimp only
  intro A B H X x D b hLeg hWide c hc
  rcases hLeg with ⟨⟨⟨hDisj, _, _, _⟩, _, hXsub⟩, _, hCov⟩
  rcases hWide with ⟨hD4, hbB, hD3H, hInsideX⟩
  rcases Finset.mem_powersetCard.mp hD4 with ⟨hDA, hDcard⟩
  rcases Finset.mem_erase.mp hc with ⟨hcb, hcB⟩
  have hxMem : x ∈ X.filter (fun y => y ⊆ insert b D) := hInsideX.symm ▸ Finset.mem_singleton_self x
  rcases Finset.mem_filter.mp hxMem with ⟨hxX, hxSub⟩
  have hxAll : x ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 := (Finset.mem_sdiff.mp (hXsub hxX)).1
  have hxNotBase : x ∉ A.powersetCard 3 ∪ B.powersetCard 3 := (Finset.mem_sdiff.mp (hXsub hxX)).2
  have hxCard : x.card = 3 := (Finset.mem_powersetCard.mp hxAll).2
  have hbNotD : b ∉ D := fun hbD => Finset.disjoint_left.mp hDisj (hDA hbD) hbB
  have hcNotD : c ∉ D := fun hcD => Finset.disjoint_left.mp hDisj (hDA hcD) hcB
  have hbx : b ∈ x := by
    by_contra hnb
    have hxSubD : x ⊆ D := by
      intro v hv
      rcases Finset.mem_insert.mp (hxSub hv) with rfl | hvD
      · exact (hnb hv).elim
      · exact hvD
    exact hxNotBase (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hxSubD.trans hDA, hxCard⟩))
  have hxD_eq : x ∩ D = x.erase b := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hvx, hvD⟩
      exact ⟨fun h => hbNotD (h ▸ hvD), hvx⟩
    · rintro ⟨hvb, hvx⟩
      rcases Finset.mem_insert.mp (hxSub hvx) with rfl | hvD
      · exact (hvb rfl).elim
      · exact ⟨hvx, hvD⟩
  have hxD_card : (x ∩ D).card = 2 := by
    rw [hxD_eq, Finset.card_erase_of_mem hbx, hxCard]
  obtain ⟨a₁, a₂, ha₁₂, hxD_pair⟩ := Finset.card_eq_two.mp hxD_card
  have ha₁_mem : a₁ ∈ x ∩ D := hxD_pair.symm ▸ Finset.mem_insert_self a₁ {a₂}
  have ha₂_mem : a₂ ∈ x ∩ D := hxD_pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  have hReplace : ∀ a ∈ x ∩ D, ∃ y ∈ X, y ≠ x ∧ y ⊆ insert c (insert b (D.erase a)) := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨hax, haD⟩
    have hDa_card : (D.erase a).card = 3 := by
      rw [Finset.card_erase_of_mem haD, hDcard]
    have hbNotDa : b ∉ D.erase a := fun h => hbNotD (Finset.mem_of_mem_erase h)
    have hcNotDa : c ∉ insert b (D.erase a) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hcb, fun h => hcNotD (Finset.mem_of_mem_erase h)⟩
    have hSWins : insert c (insert b (D.erase a)) ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hcNotDa, Finset.card_insert_of_notMem hbNotDa, hDa_card]
    obtain ⟨y, hyPack, hySub⟩ := hCov (insert c (insert b (D.erase a))) hSWins
    have hyX : y ∈ X := by
      rcases Finset.mem_union.mp hyPack with hyBH | hyX
      · exfalso
        rcases Finset.mem_sdiff.mp hyBH with ⟨hyBase, hyNotH⟩
        rcases Finset.mem_union.mp hyBase with hyA | hyB
        · rcases Finset.mem_powersetCard.mp hyA with ⟨hySubA, hyCard⟩
          have hySubDa : y ⊆ D.erase a := by
            intro v hv
            rcases Finset.mem_insert.mp (hySub hv) with rfl | hv1
            · exact (Finset.disjoint_left.mp hDisj (hySubA hv) hcB).elim
            · rcases Finset.mem_insert.mp hv1 with rfl | hvDa
              · exact (Finset.disjoint_left.mp hDisj (hySubA hv) hbB).elim
              · exact hvDa
          have hyeq : y = D.erase a := Finset.eq_of_subset_of_card_le hySubDa (by rw [hDa_card, hyCard])
          have hDaH : D.erase a ∈ H := hD3H (Finset.mem_powersetCard.mpr ⟨Finset.erase_subset a D, hDa_card⟩)
          exact hyNotH (hyeq ▸ hDaH)
        · rcases Finset.mem_powersetCard.mp hyB with ⟨hySubB, hyCard⟩
          have hySubBC : y ⊆ ({c, b} : Finset (Fin (2 * n))) := by
            intro v hv
            rcases Finset.mem_insert.mp (hySub hv) with rfl | hv1
            · exact Finset.mem_insert_self v {b}
            · rcases Finset.mem_insert.mp hv1 with rfl | hvDa
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
              · exact (Finset.disjoint_left.mp hDisj (hDA (Finset.mem_of_mem_erase hvDa)) (hySubB hv)).elim
          have hle := Finset.card_le_card hySubBC
          have hbc : ({c, b} : Finset (Fin (2 * n))).card ≤ 2 := Finset.card_le_two
          omega
      · exact hyX
    have hynex : y ≠ x := by
      intro hyeq
      have hay : a ∈ insert c (insert b (D.erase a)) := hySub (hyeq ▸ hax)
      rcases Finset.mem_insert.mp hay with hac | ha1
      · exact Finset.disjoint_left.mp hDisj (hDA haD) (hac ▸ hcB)
      · rcases Finset.mem_insert.mp ha1 with hab | haDa
        · exact Finset.disjoint_left.mp hDisj (hDA haD) (hab ▸ hbB)
        · exact (Finset.notMem_erase a D) haDa
    exact ⟨y, hyX, hynex, hySub⟩
  obtain ⟨y₁, hy₁X, hy₁ne, hy₁Sub⟩ := hReplace a₁ ha₁_mem
  obtain ⟨y₂, hy₂X, hy₂ne, hy₂Sub⟩ := hReplace a₂ ha₂_mem
  have hy₁B : y₁ ∈ (X.filter (fun y => y ⊆ insert c (insert b D))).erase x := by
    refine Finset.mem_erase.mpr ⟨hy₁ne, Finset.mem_filter.mpr ⟨hy₁X, ?_⟩⟩
    exact hy₁Sub.trans (Finset.insert_subset_insert c (Finset.insert_subset_insert b (Finset.erase_subset a₁ D)))
  have hy₂B : y₂ ∈ (X.filter (fun y => y ⊆ insert c (insert b D))).erase x := by
    refine Finset.mem_erase.mpr ⟨hy₂ne, Finset.mem_filter.mpr ⟨hy₂X, ?_⟩⟩
    exact hy₂Sub.trans (Finset.insert_subset_insert c (Finset.insert_subset_insert b (Finset.erase_subset a₂ D)))
  split_ifs with hMiss
  · have hNotShared : ¬ (X.filter (fun y => y ⊆ insert c (insert b (D \ x)))).Nonempty :=
      (Finset.mem_filter.mp hMiss).2
    have hy₁₂ : y₁ ≠ y₂ := by
      intro heq
      apply hNotShared
      refine ⟨y₁, Finset.mem_filter.mpr ⟨hy₁X, ?_⟩⟩
      intro v hv
      rcases Finset.mem_insert.mp (hy₁Sub hv) with rfl | hv1
      · exact Finset.mem_insert_self v _
      · rcases Finset.mem_insert.mp hv1 with rfl | hvDa₁
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
        · have hv2 : v ∈ insert c (insert b (D.erase a₂)) := hy₂Sub (heq ▸ hv)
          rcases Finset.mem_insert.mp hv2 with rfl | hv2'
          · exact Finset.mem_insert_self v _
          · rcases Finset.mem_insert.mp hv2' with rfl | hvDa₂
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
            · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hvDa₁, ?_⟩))
              intro hvx
              have hvIn : v ∈ x ∩ D := Finset.mem_inter.mpr ⟨hvx, Finset.mem_of_mem_erase hvDa₁⟩
              rw [hxD_pair] at hvIn
              rcases Finset.mem_insert.mp hvIn with rfl | hv2s
              · exact (Finset.mem_erase.mp hvDa₁).1 rfl
              · exact (Finset.mem_erase.mp hvDa₂).1 (Finset.mem_singleton.mp hv2s)
    have hPairSub : ({y₁, y₂} : Finset (Finset (Fin (2 * n)))) ⊆
        (X.filter (fun y => y ⊆ insert c (insert b D))).erase x := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy2
      · exact hy₁B
      · exact (Finset.mem_singleton.mp hy2) ▸ hy₂B
    have hPairCard : ({y₁, y₂} : Finset (Finset (Fin (2 * n)))).card = 2 :=
      Finset.card_pair hy₁₂
    have hle := Finset.card_le_card hPairSub
    omega
  · have hpos : 0 < ((X.filter (fun y => y ⊆ insert c (insert b D))).erase x).card :=
      Finset.card_pos.mpr ⟨y₁, hy₁B⟩
    omega
