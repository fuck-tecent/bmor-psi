import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

theorem Conjectures.TuranHypergraphs.FourPlusOneTest : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Four : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ∈ A.powersetCard 4, D.powersetCard 3 ⊆ H → ∀ b ∈ B, ∃ p ∈ D.powersetCard 2, insert b p ∈ X
    (∀ A B H X, Split A B H X → (Four A B H X ↔ ∀ D ∈ A.powersetCard 4, ∀ b ∈ B, (Inside (Pack A B H X) (insert b D)).Nonempty))) := by
  intro n V Block Fam All Part Base Pack Split Inside Four A B H X h
  have hd := Finset.disjoint_left.mp h.1.1
  constructor
  · intro test D hD b hb
    by_cases hole : D.powersetCard 3 ⊆ H
    · obtain ⟨p, hp, hm⟩ := test D hD hole b hb
      refine ⟨insert b p, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inr hm), ?_⟩⟩
      exact Finset.insert_subset_insert b (Finset.mem_powersetCard.mp hp).1
    · obtain ⟨e, he, hnot⟩ := Finset.not_subset.mp hole
      obtain ⟨heD, hec⟩ := Finset.mem_powersetCard.mp he
      have heA := Finset.mem_powersetCard.mpr
        ⟨Finset.Subset.trans heD (Finset.mem_powersetCard.mp hD).1, hec⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union.mpr (.inl heA), hnot⟩)), Finset.Subset.trans heD (Finset.subset_insert b D)⟩⟩
  · intro hc D hD hole b hb
    have hdA := (Finset.mem_powersetCard.mp hD).1
    obtain ⟨e, he⟩ := hc D hD b hb
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp he
    rcases Finset.mem_union.mp hp with hi | hm
    · obtain ⟨hbase, hn⟩ := Finset.mem_sdiff.mp hi
      rcases Finset.mem_union.mp hbase with ha | hB
      · obtain ⟨hea, hec⟩ := Finset.mem_powersetCard.mp ha
        have heD : e ⊆ D := by
          intro z hz
          exact (Finset.mem_insert.mp (hs hz)).resolve_left (fun hzb => hd (hzb ▸ hea hz) hb)
        exact (hn (hole (Finset.mem_powersetCard.mpr ⟨heD,hec⟩))).elim
      · obtain ⟨heb, hec⟩ := Finset.mem_powersetCard.mp hB
        have he1 : e ⊆ ({b} : Block) := by
          intro z hz
          exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (hs hz)).resolve_right
            (fun hdz => hd (hdA hdz) (heb hz)))
        have hle := Finset.card_le_card he1
        rw [hec, Finset.card_singleton] at hle
        exact ((by decide : ¬ (3:ℕ) ≤ 1) hle).elim
    · obtain ⟨hall, hnot⟩ := Finset.mem_sdiff.mp (h.2.2 hm)
      have hec := (Finset.mem_powersetCard.mp hall).2
      have hbe : b ∈ e := by
        by_contra hn
        have heA : e ⊆ A := by
          intro z hz
          exact hdA ((Finset.mem_insert.mp (hs hz)).resolve_left (fun eq => hn (eq ▸ hz)))
        exact hnot (Finset.mem_union.mpr (.inl (Finset.mem_powersetCard.mpr ⟨heA,hec⟩)))
      refine ⟨e.erase b, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hz
        exact (Finset.mem_insert.mp (hs hin)).resolve_left hne
      · rw [Finset.card_erase_of_mem hbe, hec]
      · rwa [Finset.insert_erase hbe]
