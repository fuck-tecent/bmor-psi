import Mathlib
import Conjectures.TuranHypergraphs.BalancedBaseline

theorem Conjectures.TuranHypergraphs.ExposurePressure : (by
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
    let Resistance : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → ∀ R ⊆ H, Repairs R (Risk A B H X Y) → Y.card < R.card
    let Pressure : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Risk A B H X Y).card
    (∀ A B H X, Legal A B H X → Resistance A B H X → Pressure A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Risk Repairs
    Resistance Pressure A B H X legal resist Y yx pos
  let L := Risk A B H X Y
  have base : Cover (Base A B) :=
    ((Conjectures.TuranHypergraphs.BalancedBaseline n).2 A B legal.1.1).1
  have witness (S) (hs : S ∈ L) : ∃ e ∈ H, e ⊆ S := by
    obtain ⟨win,lost⟩ := Finset.mem_filter.mp hs
    obtain ⟨e,he,sub⟩ := base.2 S win
    refine ⟨e,?_,sub⟩
    by_contra ne
    exact lost ⟨e,Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,ne⟩),sub⟩⟩
  choose! f mem sub using witness
  have repair : Repairs (L.image f) L := by
    intro S hs
    exact ⟨f S,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs,sub S hs⟩⟩
  have inc : L.image f ⊆ H := by
    intro e he
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp he
    exact mem S hs
  exact (resist Y yx pos (L.image f) inc repair).trans_le Finset.card_image_le
