import Mathlib

theorem Conjectures.ListEdgeColouring.LeastFailureSelection : (by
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
    ((∃ S k L, Bad S k L) → ∃ S k L, Core S k L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core existsBad
  have hasK : ∃ k, ∃ S L, Bad S k L := by
    obtain ⟨S,k,L,h⟩ := existsBad
    exact ⟨k,S,L,h⟩
  let k := Nat.find hasK
  have hasSize : ∃ m, ∃ S L, Bad S k L ∧ S.card = m := by
    obtain ⟨S,L,h⟩ := Nat.find_spec hasK
    exact ⟨S.card,S,L,h,rfl⟩
  obtain ⟨S,L,hbad,heq⟩ := Nat.find_spec hasSize
  have hfirst : First S k := by
    intro T j M lt ht
    rcases lt with lt | ⟨rfl,hlt⟩
    · exact Nat.not_le_of_lt lt (Nat.find_min' hasK ⟨T,M,ht⟩)
    · exact Nat.not_le_of_lt hlt (heq.symm ▸ Nat.find_min' hasSize ⟨T,M,ht,rfl⟩)
  let B := S.card * (k * S.card)
  have bounded (M : Lists) (hb : Bad S k M) : Energy S M ≤ B := by
    calc
      _ ≤ ∑ e ∈ S, ∑ _a ∈ M e, S.card := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => ?_
        exact Finset.card_le_card (Finset.filter_subset _ _)
      _ = ∑ _e ∈ S, k * S.card := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.sum_const, smul_eq_mul, hb.2.1 e he]
      _ = B := by rw [Finset.sum_const, smul_eq_mul]
  have hasGap : ∃ n, ∃ M, Bad S k M ∧ B - Energy S M = n :=
    ⟨_, L, hbad, rfl⟩
  obtain ⟨M,hm,hgap⟩ := Nat.find_spec hasGap
  refine ⟨S,k,M,hm,hfirst,?_⟩
  intro N hn
  have hmin := Nat.find_min' hasGap (m := B - Energy S N) ⟨N,hn,rfl⟩
  have bm := bounded M hm
  have bn := bounded N hn
  omega

