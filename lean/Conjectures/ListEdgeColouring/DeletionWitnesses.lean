import Mathlib

theorem Conjectures.ListEdgeColouring.DeletionWitnesses : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    (∀ S k L, Core S k L → ∀ e ∈ S, ∃ c, Near S L e c)) := by
  classical
  intro V E _ ends
  dsimp only
  intro S k L hcore e he
  rcases hcore with ⟨⟨⟨c, hc, hcard⟩, hL, _⟩, first, _⟩
  have small := first (S.erase e) k L (Or.inr ⟨rfl, Finset.card_erase_lt_of_mem he⟩)
  by_contra h
  apply small
  have sub : S.erase e ⊆ S := Finset.erase_subset e S
  refine ⟨⟨c, ?_, ?_⟩, fun f hf => hL f (sub hf), ?_⟩
  · exact fun f hf g hg => hc f (sub hf) g (sub hg)
  · exact (Finset.card_le_card (Finset.image_mono c sub)).trans hcard
  · rintro ⟨d, hd⟩
    exact h ⟨d, he, hd⟩
