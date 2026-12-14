import Mathlib

theorem Conjectures.ListEdgeColouring.OrdinaryOptimum : (by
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
    let Ord : SetE → ℕ → Color → Prop := fun S k c => Proper S c ∧ (S.image c).card = k
    (∀ S k L, Core S k L → S.Nonempty ∧ 0 < k ∧ (∃ c, Ord S k c) ∧ ∀ j, Plain S j → k ≤ j)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Ord S k L core
  obtain ⟨⟨⟨c, hproper, hcard⟩, hex, hno⟩, first, _⟩ := core
  have solve {T : SetE} {j : ℕ} {M : Lists} (lt : j < k) (plain : Plain T j)
      (bound : ∀ e ∈ T, j ≤ (M e).card) : Sol T M := by
    have shrink (e : E) : ∃ s ⊆ M e, e ∈ T → s.card = j := by
      by_cases h : e ∈ T
      · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (bound e h)
        exact ⟨s, hs, fun _ => hc⟩
      · exact ⟨M e, Finset.Subset.refl _, fun hm => (h hm).elim⟩
    choose L sub card using shrink
    have sl : Sol T L := by
      by_contra hn
      exact first T j L (.inl lt) ⟨plain, card, hn⟩
    obtain ⟨c, hp, hc⟩ := sl
    exact ⟨c, hp, fun e he => sub e (hc e he)⟩
  have hne : S.Nonempty := by
    by_contra hn
    apply hno
    exact ⟨c, hproper, fun e he => (hn ⟨e, he⟩).elim⟩
  have least (j : ℕ) (hj : Plain S j) : k ≤ j := by
    by_contra! lt
    exact hno (solve lt hj fun e he => (hex e he).symm ▸ lt.le)
  have keq := least (S.image c).card ⟨c, hproper, le_rfl⟩
  exact ⟨hne, lt_of_lt_of_le (Finset.card_pos.mpr (hne.image c)) hcard,
    ⟨c, hproper, le_antisymm hcard keq⟩, least⟩

