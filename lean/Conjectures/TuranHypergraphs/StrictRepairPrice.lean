import Mathlib

theorem Conjectures.TuranHypergraphs.StrictRepairPrice : (by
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
    let Fail : Block → Block → Fam → Fam → Prop := fun A B H X => Legal A B H X ∧ X.card < H.card
    let Core : Block → Block → Fam → Fam → Prop := fun A B H X => Fail A B H X ∧ ∀ D E J Y, Fail D E J Y → H.card ≤ J.card
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Repairs : Fam → Fam → Prop := fun R L => ∀ S ∈ L, (Inside R S).Nonempty
    let Resistance : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → ∀ R ⊆ H, Repairs R (Risk A B H X Y) → Y.card < R.card
    (∀ A B H X, Core A B H X → Resistance A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Fail Core Inside Risk Repairs
    Resistance A B H X core Y yx pos R rh repairs
  by_contra! cheap
  have small : X.card < H.card := core.1.2
  have sy := Finset.card_le_card yx
  have py := Finset.card_pos.mpr pos
  obtain ⟨J,rj,jh,eq⟩ := Finset.exists_subsuperset_card_eq rh cheap (sy.trans small.le)
  obtain ⟨⟨part,hb,xb⟩,_⟩ := core.1.1
  have legal : Legal A B (H \ J) (X \ Y) := by
    refine ⟨⟨part,Finset.sdiff_subset.trans hb,Finset.sdiff_subset.trans xb⟩,?_,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hi|hm
      · have hxB := (Finset.mem_sdiff.mp hi).1
        apply Finset.mem_powersetCard.mpr
        refine ⟨Finset.subset_univ _,?_⟩
        rcases Finset.mem_union.mp hxB with left|right
        · exact (Finset.mem_powersetCard.mp left).2
        · exact (Finset.mem_powersetCard.mp right).2
      · exact (Finset.mem_sdiff.mp (xb (Finset.mem_sdiff.mp hm).1)).1
    intro S hS
    by_cases ok : (Inside (Pack A B H (X \ Y)) S).Nonempty
    · obtain ⟨e,he⟩ := ok
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp he
      refine ⟨e,?_,sub⟩
      rcases Finset.mem_union.mp mem with hi|hm
      · obtain ⟨be,ne⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨be,fun h => ne (Finset.mem_sdiff.mp h).1⟩)
      · exact Finset.mem_union_right _ hm
    · obtain ⟨e,he⟩ := repairs S (Finset.mem_filter.mpr ⟨hS,ok⟩)
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp he
      exact ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨hb (rh mem),fun h => (Finset.mem_sdiff.mp h).2 (rj mem)⟩),sub⟩
  have low := core.2 A B (H \ J) (X \ Y) ⟨legal,by
    rw [Finset.card_sdiff_of_subset yx,Finset.card_sdiff_of_subset jh,eq]
    omega⟩
  rw [Finset.card_sdiff_of_subset jh,eq] at low
  omega
