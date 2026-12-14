import Mathlib

theorem Conjectures.ListEdgeColouring.CompressionColumnLaw : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    (∀ S k L, Exact S k L → ∀ a b : ℕ, a ≠ b → Exact S k (Push L a b) ∧ Supp S (Push L a b) a = Supp S L a ∪ Supp S L b ∧ Supp S (Push L a b) b = Shared S L a b ∧ ∀ d, d ≠ a → d ≠ b → Supp S (Push L a b) d = Supp S L d)) := by
  classical
  intro V E _ ends
  dsimp only
  intro S k L hex a b hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    split
    · next h =>
        rw [Finset.card_insert_of_notMem (fun ha => h.2 (Finset.mem_of_mem_erase ha)),
          Finset.card_erase_add_one h.1, hex e he]
    · exact hex e he
  · ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    split
    · next h => simp [h.1, h.2]
    · tauto
  · ext e
    simp only [Finset.mem_filter, Finset.mem_inter]
    split
    · next h => simp [hab.symm, h.2]
    · tauto
  · intro d hda hdb
    ext e
    simp only [Finset.mem_filter]
    split <;> simp [hda, hdb]
