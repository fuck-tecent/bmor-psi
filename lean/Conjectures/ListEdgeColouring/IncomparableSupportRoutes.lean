import Mathlib
import Conjectures.ListEdgeColouring.ShortestForcedChain
import Conjectures.ListEdgeColouring.CompressedSolvability
import Conjectures.ListEdgeColouring.FrequencyOmissionBudget

theorem Conjectures.ListEdgeColouring.IncomparableSupportRoutes : (by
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
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    (∀ S k L, Core S k L → BridgeAll S L ∧ (∃ a b, Cmp S L a b) ∧ k < (Pot S L).card)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy First Best Core Cmp Shared Only Bridge BridgeAll S k L core
  have fail : ¬ Sol S L := core.1.2.2
  have sz : Exact S k L := core.1.2.1
  obtain ⟨c, hc, ck⟩ := core.1.1
  have hs : S.Nonempty := by
    by_contra h
    exact fail ⟨c,hc, fun e he => (h ⟨e, he⟩).elim⟩
  have hk := (Finset.card_pos.mpr (hs.image c)).trans_le ck
  have budget : S.card*k ≤ (Pot S L).card * (S.card-k) :=
    (Conjectures.ListEdgeColouring.FrequencyOmissionBudget V E ends S k L core).2
  have big : k < (Pot S L).card := by
    by_contra! h
    have lt : S.card-k < S.card := Nat.sub_lt (Finset.card_pos.mpr hs) hk
    have hlt := Nat.mul_lt_mul_of_pos_left lt hk
    rw [Nat.mul_comm S.card k] at budget
    exact (not_lt_of_ge (budget.trans (Nat.mul_le_mul_right _ h))) hlt
  refine ⟨?_, ?_, big⟩
  · intro a b cmp
    have ne : a ≠ b := by
      rintro rfl
      exact cmp.1 (Finset.Subset.refl _)
    obtain ⟨z, hz⟩ := Conjectures.ListEdgeColouring.CompressedSolvability V E ends S k L core a b cmp
    exact Conjectures.ListEdgeColouring.ShortestForcedChain V E ends S L a b z ne fail hz
  · obtain ⟨a, ha, minimal⟩ := Finset.exists_min_image (Pot S L)
      (fun i => (Supp S L i).card) (Finset.card_pos.mp (hk.trans big))
    obtain ⟨e, he, ea⟩ := Finset.mem_biUnion.mp ha
    have absent : ¬ Pot S L ⊆ L e :=
      fun h => (not_lt_of_ge ((Finset.card_le_card h).trans_eq (sz e he))) big
    obtain ⟨b, hb, eb⟩ := Finset.not_subset.mp absent
    have notSub : ¬ Supp S L a ⊆ Supp S L b :=
      fun sub => eb (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨he,ea⟩))).2
    refine ⟨a,b,notSub,fun sub => ?_⟩
    exact notSub (Finset.eq_of_subset_of_card_le sub (minimal b hb)).symm.subset
