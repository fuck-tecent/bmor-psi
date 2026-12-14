import Mathlib

theorem Conjectures.ListEdgeColouring.LongBridgeMultiplicity : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    (∀ S L, BridgeAll S L → ¬ ShortLink S L → ∀ a b, Cmp S L a b → 3 ≤ (Shared S L a b).card)) := by
  classical
  intro V E _ ends SetE Lists Adj Supp Cmp Shared Only Bridge BridgeAll ShortLink S L allBridges noShort a b cmp
  obtain ⟨m, lo, even, f, inj, first, last, inside, step, parity⟩ := allBridges a b cmp
  have ne : m ≠ 2 := by
    rintro rfl
    exact noShort ⟨a,b,f 0,f 1,f 2,first,last,inside 1 (by decide) (by decide),
      step 0 (by decide),step 1 (by decide),
      parity 0 (by decide) 2 (by decide) (by decide) (by decide)⟩
  obtain ⟨r, hr⟩ := even
  have sub : (Finset.Ioo 0 m).image f ⊆ Shared S L a b := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact inside i (Finset.mem_Ioo.mp hi).1 (Finset.mem_Ioo.mp hi).2
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (inj.mono (by
    intro i hi
    exact Set.mem_Iic.mpr (Finset.mem_Ioo.mp hi).2.le)), Nat.card_Ioo] at h
  omega
