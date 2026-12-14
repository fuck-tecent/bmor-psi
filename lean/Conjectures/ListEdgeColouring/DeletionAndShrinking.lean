import Mathlib

theorem Conjectures.ListEdgeColouring.DeletionAndShrinking : (by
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
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    (∀ S k, First S k → ∀ (T : SetE) j (M : Lists), (j < k ∨ (j = k ∧ T.card < S.card)) → Plain T j → (∀ e ∈ T, j ≤ (M e).card) → Sol T M)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad First S k first T j M lt plain bound
  have shrink (e : E) : ∃ s ⊆ M e, e ∈ T → s.card = j := by
    by_cases h : e ∈ T
    · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (bound e h)
      exact ⟨s, hs, fun _ => hc⟩
    · exact ⟨M e, Finset.Subset.refl _, fun hm => (h hm).elim⟩
  choose L sub card using shrink
  have sl : Sol T L := by
    by_contra hn
    exact first T j L lt ⟨plain, card, hn⟩
  obtain ⟨c, hp, hc⟩ := sl
  exact ⟨c, hp, fun e he => sub e (hc e he)⟩

