import Mathlib
import Conjectures.ListEdgeColouring.SupportEnergy

-- Local optimality lemma for the critical instance.
private theorem criticalOptimum : (by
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
  intro V E _ ends
  dsimp only
  intro S k L core
  rcases core with ⟨⟨⟨c, hc, hcsize⟩, exactL, fail⟩, first, _⟩
  have hS : S.Nonempty := by
    by_contra h
    exact fail ⟨c, hc, fun e he => (h ⟨e, he⟩).elim⟩
  have lower (j : ℕ) (hj : j < k) (d : E → ℕ)
      (hd : ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → d e ≠ d f)
      (size : (S.image d).card ≤ j) : False := by
    have shrink (e : E) : ∃ A : Finset ℕ, A ⊆ L e ∧ (e ∈ S → A.card = j) := by
      by_cases he : e ∈ S
      · obtain ⟨A, sub, eq⟩ := Finset.exists_subset_card_eq
          (show j ≤ (L e).card by rw [exactL e he]; exact hj.le)
        exact ⟨A, sub, fun _ => eq⟩
      · exact ⟨∅, Finset.empty_subset _, fun h => (he h).elim⟩
    choose M sub card using shrink
    apply first S j M (Or.inl hj)
    refine ⟨⟨d, hd, size⟩, card, ?_⟩
    rintro ⟨g, hg, fits⟩
    exact fail ⟨g, hg, fun e he => sub e (fits e he)⟩
  have eq := le_antisymm hcsize (le_of_not_gt fun h => lower _ h c hc le_rfl)
  refine ⟨hS, (Finset.card_pos.mpr (hS.image c)).trans_le hcsize, ⟨c,hc,eq⟩, ?_⟩
  rintro j ⟨d, hd, size⟩
  exact le_of_not_gt fun h => lower j h d hd size


theorem Conjectures.ListEdgeColouring.FrequencyOmissionBudget : (by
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
    (∀ S k L, Core S k L → (∀ a : ℕ, (Supp S L a).card + k ≤ S.card) ∧ S.card*k ≤ (Pot S L).card * (S.card-k))) := by
  classical
  intro V E _ ends
  dsimp only
  intro S k L core
  obtain ⟨_, hk, ⟨c, hc, size⟩, _⟩ :=
    criticalOptimum V E ends S k L core
  rcases core with ⟨⟨_, hL, fail⟩, first, _⟩
  have bound (a : ℕ) : (S.filter (fun e => a ∈ L e)).card + k ≤ S.card := by
    let U := S.filter (fun e => a ∉ L e)
    have cover : S.image c ⊆ U.image c := by
      intro i hi
      by_contra miss
      have inList (e) (he : e ∈ S) (eq : c e = i) : a ∈ L e := by
        by_contra no
        exact miss (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he,no⟩, eq⟩)
      let T := S.filter (fun e => c e ≠ i)
      have rem : T.image c ⊆ (S.image c).erase i := by
        intro j hj
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hs, ne⟩ := Finset.mem_filter.mp he
        exact Finset.mem_erase.mpr ⟨ne, Finset.mem_image_of_mem c hs⟩
      have chooseList (e : E) : ∃ D ⊆ (L e).erase a, e ∈ S → D.card = k-1 := by
        by_cases hs : e ∈ S
        · have le : k-1 ≤ ((L e).erase a).card := by
            rw [Finset.card_erase_eq_ite, hL e hs]
            split <;> omega
          obtain ⟨D, hs', hd⟩ := Finset.exists_subset_card_eq le
          exact ⟨D,hs',fun _ => hd⟩
        · exact ⟨∅,Finset.empty_subset _,fun h => (hs h).elim⟩
      choose M sub card using chooseList
      have sol : ∃ d : E → ℕ, (∀ e ∈ T, ∀ f ∈ T,
          (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → d e ≠ d f) ∧ ∀ e ∈ T, d e ∈ M e := by
        by_contra ns
        apply first T (k-1) M (Or.inl (by omega))
        have ts : T ⊆ S := Finset.filter_subset _ _
        refine ⟨⟨c, fun e he f hf => hc e (ts he) f (ts hf), ?_⟩, fun e he => card e (ts he), ns⟩
        exact (Finset.card_le_card rem).trans (by rw [Finset.card_erase_of_mem hi, size])
      obtain ⟨d, hd, fit⟩ := sol
      have diff (e) (he : e ∈ S) (hne : c e ≠ i) :=
        Finset.mem_erase.mp (sub e (fit e (Finset.mem_filter.mpr ⟨he,hne⟩)))
      apply fail
      refine ⟨fun e => if c e = i then a else d e, ?_, ?_⟩
      · intro e he f hf adj
        dsimp only
        split <;> rename_i p <;> split <;> rename_i q
        · exact (hc e he f hf adj (p.trans q.symm)).elim
        · exact (diff f hf q).1.symm
        · exact (diff e he p).1
        · exact hd e (Finset.mem_filter.mpr ⟨he,p⟩) f (Finset.mem_filter.mpr ⟨hf,q⟩) adj
      · intro e he
        dsimp only
        split
        · next h => exact inList e he h
        · next h => exact (diff e he h).2
    have le : k ≤ U.card := size ▸ (Finset.card_le_card cover).trans Finset.card_image_le
    exact (Nat.add_le_add_left le _).trans_eq (Finset.card_filter_add_card_filter_not (fun e => a ∈ L e))
  refine ⟨bound, ?_⟩
  have mass := (Conjectures.ListEdgeColouring.SupportEnergy V E ends S k L hL).2.2
  calc
    _ = ∑ a ∈ S.biUnion L, (S.filter fun e => a ∈ L e).card := mass.symm
    _ ≤ ∑ _a ∈ S.biUnion L, (S.card-k) := Finset.sum_le_sum fun a _ => by
      have := bound a
      omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]
