import Mathlib

noncomputable section
namespace T349
open Finset
lemma restore {V : Type} [DecidableEq V] (D H R Z : Finset V)
    (sub : R ⊆ D) :
    D \ (H \ R) ∪ Z = (D \ H ∪ Z) ∪ R := by
  ext x
  have hs : x ∈ R → x ∈ D := fun h => sub h
  simp only [mem_union, mem_sdiff]
  tauto

lemma bound : (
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
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Repairs : Fam → Fam → Prop := fun R L => ∀ S ∈ L, (Inside R S).Nonempty
    (∀ A B H X, Legal A B H X → ∀ Y ⊆ X, ∀ R ⊆ H, (Legal A B (H \ R) (X \ Y) ↔ Repairs R (Risk A B H X Y)))
) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Risk Repairs
    A B H X leg Y hy R hr
  obtain ⟨part,hh,hx⟩ := leg.1
  let P := Pack A B H (X \ Y)
  have fix : Pack A B (H \ R) (X \ Y) = P ∪ R :=
    restore (Base A B) H R (X \ Y) (Subset.trans hr hh)
  have ok : Base A B ⊆ All := by
    intro e he
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rcases mem_union.mp he with h | h
    · exact (mem_powersetCard.mp h).2
    · exact (mem_powersetCard.mp h).2
  constructor
  · intro h S hS
    obtain ⟨hs,miss⟩ := mem_filter.mp hS
    obtain ⟨e,he,sub⟩ := h.2.2 S hs
    rw [fix] at he
    rcases mem_union.mp he with a | b
    · exact (miss ⟨e,mem_filter.mpr ⟨a,sub⟩⟩).elim
    · exact ⟨e,mem_filter.mpr ⟨b,sub⟩⟩
  · intro r
    refine ⟨⟨part,fun _ h => hh (mem_sdiff.mp h).1,fun _ h => hx (mem_sdiff.mp h).1⟩,?_,?_⟩
    · intro e he
      rcases mem_union.mp he with h | h
      · exact ok (mem_sdiff.mp h).1
      · exact (mem_sdiff.mp (hx (mem_sdiff.mp h).1)).1
    · intro S hs
      rw [fix]
      by_cases h : (Inside P S).Nonempty
      · obtain ⟨e,he⟩ := h
        obtain ⟨p,sub⟩ := mem_filter.mp he
        exact ⟨e,mem_union_left _ p,sub⟩
      · obtain ⟨e,he⟩ := r S (mem_filter.mpr ⟨hs,h⟩)
        obtain ⟨p,sub⟩ := mem_filter.mp he
        exact ⟨e,mem_union_right _ p,sub⟩

end T349
end

theorem Conjectures.TuranHypergraphs.ExposedWindowRepair : (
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
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Repairs : Fam → Fam → Prop := fun R L => ∀ S ∈ L, (Inside R S).Nonempty
    (∀ A B H X, Legal A B H X → ∀ Y ⊆ X, ∀ R ⊆ H, (Legal A B (H \ R) (X \ Y) ↔ Repairs R (Risk A B H X Y)))
) := by
  classical
  exact T349.bound
