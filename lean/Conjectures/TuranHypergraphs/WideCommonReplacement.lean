import Mathlib

theorem Conjectures.TuranHypergraphs.WideCommonReplacement : (by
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
    (∀ A B H X x D b, Legal A B H X → Wide A B H X x D b → ∀ c ∈ B.erase b, (Shared X x D b c ↔ (∃ y ∈ Bucket X x D b c, ∀ a ∈ x.erase b, y ⊆ insert c (insert b (D.erase a)))))) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Wide Bucket Shared
    A B H X x D b ⟨⟨⟨hDisj, _, _, _⟩, _, hXsub⟩, _⟩ ⟨hD, hbB, _, hInside⟩ c hcB
  have hcB' : c ∈ B := (Finset.mem_erase.mp hcB).2
  have hDA : D ⊆ A := (Finset.mem_powersetCard.mp hD).1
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
  have hxeCard : (x.erase b).card = 2 := by rw [Finset.card_erase_of_mem hbx, hxCard]
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (x.erase b).card)
  have ha₀x : a₀ ∈ x := (Finset.mem_erase.mp ha₀).2
  have ha₀D : a₀ ∈ D := by
    rcases Finset.mem_insert.mp (hxSub ha₀x) with rfl | h
    · exact absurd rfl (Finset.mem_erase.mp ha₀).1
    · exact h
  have ha₀A : a₀ ∈ A := hDA ha₀D
  have ha₀ne_b : a₀ ≠ b := (Finset.mem_erase.mp ha₀).1
  have ha₀ne_c : a₀ ≠ c := fun h => (Finset.disjoint_left.mp hDisj) ha₀A (h ▸ hcB')
  constructor
  · rintro ⟨y, hy⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hySub : y ⊆ insert c (insert b (D \ x)) := (Finset.mem_filter.mp hy).2
    have hyx : y ≠ x := by
      rintro rfl
      have hmem := hySub ha₀x
      rcases Finset.mem_insert.mp hmem with h1 | h1
      · exact ha₀ne_c h1
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact ha₀ne_b h2
        · exact (Finset.mem_sdiff.mp h2).2 ha₀x
    have hyBig : y ⊆ insert c (insert b D) := hySub.trans
      (Finset.insert_subset_insert c (Finset.insert_subset_insert b Finset.sdiff_subset))
    refine ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyX, hyBig⟩⟩, fun a ha => ?_⟩
    exact hySub.trans (Finset.insert_subset_insert c (Finset.insert_subset_insert b (fun z hz =>
      Finset.mem_erase.mpr ⟨fun hza => (Finset.mem_sdiff.mp hz).2 (hza ▸ (Finset.mem_erase.mp ha).2),
        (Finset.mem_sdiff.mp hz).1⟩)))
  · rintro ⟨y, hyB, hyAll⟩
    have hyIn := (Finset.mem_erase.mp hyB).2
    have hyX : y ∈ X := (Finset.mem_filter.mp hyIn).1
    have hyBig : y ⊆ insert c (insert b D) := (Finset.mem_filter.mp hyIn).2
    refine ⟨y, Finset.mem_filter.mpr ⟨hyX, fun z hz => ?_⟩⟩
    rcases Finset.mem_insert.mp (hyBig hz) with rfl | hz2
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hz2 with rfl | hzD
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzD, ?_⟩))
        intro hzx
        have hzA : z ∈ A := hDA hzD
        have hzb : z ≠ b := fun h => (Finset.disjoint_left.mp hDisj) hzA (h ▸ hbB)
        have hzc : z ≠ c := fun h => (Finset.disjoint_left.mp hDisj) hzA (h ▸ hcB')
        have hzmem := hyAll z (Finset.mem_erase.mpr ⟨hzb, hzx⟩) hz
        rcases Finset.mem_insert.mp hzmem with h1 | h1
        · exact hzc h1
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact hzb h2
          · exact (Finset.mem_erase.mp h2).1 rfl
