import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

theorem Conjectures.TuranHypergraphs.ThreePlusTwoTest : (by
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
    let Three : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, h ⊆ A → ∀ q ∈ B.powersetCard 2, (Inside X (h ∪ q)).Nonempty
    (∀ A B H X, Split A B H X → (Three A B H X ↔ ∀ h ∈ A.powersetCard 3, ∀ q ∈ B.powersetCard 2, (Inside (Pack A B H X) (h ∪ q)).Nonempty))) := by
  intro n V Block Fam All Part Base Pack Split Inside Three A B H X h
  have hd := Finset.disjoint_left.mp h.1.1
  constructor
  · intro ht u hu q hq
    by_cases hH : u ∈ H
    · obtain ⟨e, he⟩ := ht u hH (Finset.mem_powersetCard.mp hu).1 q hq
      obtain ⟨hx, hs⟩ := Finset.mem_filter.mp he
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inr hx), hs⟩⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union.mpr (.inl hu), hH⟩)), Finset.subset_union_left⟩⟩
  · intro hc u hh hu q hq
    obtain ⟨hqB, hqc⟩ := Finset.mem_powersetCard.mp hq
    have huc : u.card = 3 := by
      rcases Finset.mem_union.mp (h.2.1 hh) with ha | hb
      · exact (Finset.mem_powersetCard.mp ha).2
      · exact (Finset.mem_powersetCard.mp hb).2
    obtain ⟨e, he⟩ := hc u (Finset.mem_powersetCard.mpr ⟨hu,huc⟩) q hq
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp he
    rcases Finset.mem_union.mp hp with hi | hm
    · obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
      rcases Finset.mem_union.mp hb with ha | hb'
      · obtain ⟨hea,hec⟩ := Finset.mem_powersetCard.mp ha
        have heu : e ⊆ u := by
          intro z hz
          exact (Finset.mem_union.mp (hs hz)).resolve_right (fun hqz => hd (hea hz) (hqB hqz))
        have heq : e = u := Finset.eq_of_subset_of_card_le heu (le_of_eq (huc.trans hec.symm))
        exact (hn (heq.symm ▸ hh)).elim
      · obtain ⟨heb,hec⟩ := Finset.mem_powersetCard.mp hb'
        have heq : e ⊆ q := by
          intro z hz
          exact (Finset.mem_union.mp (hs hz)).resolve_left (fun huz => hd (hu huz) (heb hz))
        have hle := Finset.card_le_card heq
        rw [hec, hqc] at hle
        exact (by decide : ¬ (3:ℕ) ≤ 2) hle |>.elim
    · exact ⟨e, Finset.mem_filter.mpr ⟨hm, hs⟩⟩
