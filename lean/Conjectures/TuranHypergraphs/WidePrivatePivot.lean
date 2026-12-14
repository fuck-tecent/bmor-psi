import Mathlib

theorem Conjectures.TuranHypergraphs.WidePrivatePivot : (by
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
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Private : Block → Block → Fam → Fam → Block → Fam := fun A B H X x => Risk A B H X {x}
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    (∀ A B H X x D b, Legal A B H X → Wide A B H X x D b → x ∈ X ∧ x.erase b ∈ D.powersetCard 2 ∧ x = insert b (x.erase b) ∧ (D \ x).card = 2 ∧ insert b D ∈ Private A B H X x)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Risk Private Wide
    A B H X x D b ⟨⟨⟨hDisj, _, _, _⟩, _, hXsub⟩, _⟩ ⟨hD, hbB, hD3, hInside⟩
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
  have hxeMem : x.erase b ∈ D.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hxeSub, hxeCard⟩
  have hDx_inter : D ∩ x = x.erase b := by
    refine Finset.ext fun z => ?_
    rw [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hzD, hzx⟩
      exact ⟨fun hzb => hbD (hzb ▸ hzD), hzx⟩
    · rintro ⟨hzb, hzx⟩
      exact ⟨hxeSub (Finset.mem_erase.mpr ⟨hzb, hzx⟩), hzx⟩
  have hDx_card : (D \ x).card = 2 := by
    have h1 : (D \ x).card + (D ∩ x).card = D.card := Finset.card_sdiff_add_card_inter D x
    rw [hDx_inter, hxeCard, hDcard] at h1
    omega
  have hWins : insert b D ∈ Wins :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hbD, hDcard]⟩
  have hPriv : insert b D ∈ Private A B H X x := by
    refine Finset.mem_filter.mpr ⟨hWins, ?_⟩
    rintro ⟨e, he⟩
    have hePack : e ∈ Pack A B H (X \ {x}) := (Finset.mem_filter.mp he).1
    have heSub : e ⊆ insert b D := (Finset.mem_filter.mp he).2
    rcases Finset.mem_union.mp hePack with heBase | heX
    · have heB : e ∈ Base A B := (Finset.mem_sdiff.mp heBase).1
      have heH : e ∉ H := (Finset.mem_sdiff.mp heBase).2
      rcases Finset.mem_union.mp heB with heA | heB'
      · have heAsub : e ⊆ A := (Finset.mem_powersetCard.mp heA).1
        have heCard : e.card = 3 := (Finset.mem_powersetCard.mp heA).2
        have heD : e ⊆ D := fun z hz => by
          rcases Finset.mem_insert.mp (heSub hz) with rfl | hzD
          · exact absurd hbB ((Finset.disjoint_left.mp hDisj) (heAsub hz))
          · exact hzD
        exact heH (hD3 (Finset.mem_powersetCard.mpr ⟨heD, heCard⟩))
      · have heBsub : e ⊆ B := (Finset.mem_powersetCard.mp heB').1
        have heCard : e.card = 3 := (Finset.mem_powersetCard.mp heB').2
        have he_sub_b : e ⊆ {b} := fun z hz => by
          rcases Finset.mem_insert.mp (heSub hz) with rfl | hzD
          · exact Finset.mem_singleton_self _
          · exact absurd (heBsub hz) ((Finset.disjoint_left.mp hDisj) (hDA hzD))
        have hle := (Finset.card_le_card he_sub_b).trans (Finset.card_singleton b).le
        omega
    · have heX' : e ∈ X := (Finset.mem_sdiff.mp heX).1
      have hene : e ≠ x := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp heX).2
      have heIn : e ∈ Inside X (insert b D) := Finset.mem_filter.mpr ⟨heX', heSub⟩
      rw [hInside] at heIn
      exact hene (Finset.mem_singleton.mp heIn)
  exact ⟨hxX, hxeMem, (Finset.insert_erase hbx).symm, hDx_card, hPriv⟩
