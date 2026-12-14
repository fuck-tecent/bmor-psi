import Mathlib


theorem Conjectures.TuranHypergraphs.PrivateNoCommonHole : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Repairs : Fam → Fam → Prop := fun R L => ∀ S ∈ L, (Inside R S).Nonempty
    let Resistance : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → ∀ R ⊆ H, Repairs R (Risk A B H X Y) → Y.card < R.card
    let Private : Block → Block → Fam → Fam → Block → Fam := fun A B H X x => Risk A B H X {x}
    let Excl : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ x ∈ X, ∀ h ∈ H, ∃ S ∈ Private A B H X x, ¬ h ⊆ S
    (∀ A B H X, Resistance A B H X → Excl A B H X)
  ) := by
  classical
  intro n V Block Fam Wins Base Pack Inside Risk Repairs Resistance Private Excl A B H X hr x hx h hh
  by_contra! hcommon
  have hc : Repairs {h} (Risk A B H X {x}) := by
    intro S hS
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self h, hcommon S hS⟩⟩
  have he := hr {x} (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)
    {h} (Finset.singleton_subset_iff.mpr hh) hc
  rw [Finset.card_singleton, Finset.card_singleton] at he
  exact lt_irrefl _ he
