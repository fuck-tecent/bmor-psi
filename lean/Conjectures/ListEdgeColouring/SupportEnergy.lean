import Mathlib

theorem Conjectures.ListEdgeColouring.SupportEnergy : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    (∀ S k L, Exact S k L → Energy S L = (∑ a ∈ Pot S L, (Supp S L a).card ^ 2) ∧ Energy S L ≤ S.card*k*S.card ∧ (∑ a ∈ Pot S L, (Supp S L a).card) = S.card*k)) := by
  classical
  intro V E _ ends SetE Lists Exact Pot Supp Energy S k L hex
  have swap (w : ℕ → ℕ) :
      (∑ e ∈ S, ∑ a ∈ L e, w a) = ∑ a ∈ Pot S L, (Supp S L a).card * w a := by
    calc
      _ = ∑ e ∈ S, ∑ a ∈ Pot S L, if a ∈ L e then w a else 0 := by
        refine Finset.sum_congr rfl ?_
        intro e he
        rw [← Finset.sum_filter]
        have eq : (Pot S L).filter (fun a => a ∈ L e) = L e := by
          ext a
          exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, h⟩, h⟩⟩
        rw [eq]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have total : (∑ a ∈ Pot S L, (Supp S L a).card) = S.card*k := by
    have h := swap (fun _ => 1)
    simp only [mul_one, Finset.sum_const, smul_eq_mul] at h
    rw [← h]
    calc
      _ = ∑ _e ∈ S, k := Finset.sum_congr rfl hex
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have en : Energy S L = ∑ a ∈ Pot S L, (Supp S L a).card ^ 2 := by
    simp only [sq]
    exact swap (fun a => (Supp S L a).card)
  refine ⟨en, ?_, total⟩
  rw [en, ← total, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro a _
  rw [sq]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))

