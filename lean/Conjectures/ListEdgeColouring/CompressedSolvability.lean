import Mathlib
import Conjectures.ListEdgeColouring.CompressionColumnLaw
import Conjectures.ListEdgeColouring.CompressionEnergyGap

theorem Conjectures.ListEdgeColouring.CompressedSolvability : (by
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
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    (∀ S k L, Core S k L → ∀ a b, Cmp S L a b → Sol S (Push L a b))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Cmp Push
  intro S k L core a b cmp
  have ne : a ≠ b := by
    intro eq
    subst b
    exact cmp.1 (Finset.Subset.refl _)
  have ex : Exact S k L := core.1.2.1
  have kept : Exact S k (Push L a b) :=
    (Conjectures.ListEdgeColouring.CompressionColumnLaw V E ends S k L ex a b ne).1
  have gap : Energy S (Push L a b) = Energy S L +
      2 * (Supp S L a \ Supp S L b).card * (Supp S L b \ Supp S L a).card :=
    Conjectures.ListEdgeColouring.CompressionEnergyGap V E ends S k L ex a b ne
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2)
    (Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr cmp.1)))
    (Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr cmp.2))
  by_contra fail
  have upper := core.2.2 (Push L a b) ⟨core.1.1, kept, fail⟩
  rw [gap] at upper
  exact (Nat.not_le_of_gt (Nat.lt_add_of_pos_right pos)) upper
