import Mathlib
import Conjectures.ListEdgeColouring.SupportEnergy
import Conjectures.ListEdgeColouring.CompressionColumnLaw

theorem Conjectures.ListEdgeColouring.CompressionEnergyGap : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    (∀ S k L, Exact S k L → ∀ a b : ℕ, a ≠ b → Energy S (Push L a b) = Energy S L + 2*(Only S L a b).card*(Only S L b a).card)) := by
  classical
  intro V E _ ends SetE Lists Exact Supp Energy Only Push S k L he a b hab
  let M := Push L a b
  have cols := Conjectures.ListEdgeColouring.CompressionColumnLaw V E ends S k L he a b hab
  have hm : Exact S k M := cols.1
  let U : Finset ℕ := insert a (insert b (S.biUnion L ∪ S.biUnion M))
  let D := (U.erase a).erase b
  have ha : a ∈ U := by simp [U]
  have hb : b ∈ U.erase a := by simp [U, hab.symm]
  have splitSum (N : Lists) (hn : Exact S k N) (sub : S.biUnion N ⊆ U) :
      Energy S N = (∑ i ∈ D, (Supp S N i).card ^ 2) +
        (Supp S N b).card ^ 2 + (Supp S N a).card ^ 2 := by
    have h := (Conjectures.ListEdgeColouring.SupportEnergy V E ends S k N hn).1
    change Energy S N = ∑ i ∈ S.biUnion N, (Supp S N i).card ^ 2 at h
    rw [h, Finset.sum_subset sub (f := fun i => (Supp S N i).card ^ 2) (by
      intro i _ hi
      have hem : Supp S N i = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e hmem
        obtain ⟨he', hi'⟩ := Finset.mem_filter.mp hmem
        exact hi (Finset.mem_biUnion.mpr ⟨e, he', hi'⟩)
      simp [hem])]
    unfold D
    rw [Finset.sum_erase_add _ _ hb, Finset.sum_erase_add _ _ ha]
  have rest : (∑ i ∈ D, (Supp S M i).card ^ 2) = ∑ i ∈ D, (Supp S L i).card ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_erase.mp hi with ⟨ib, hi⟩
    exact congrArg (fun t : Finset E => t.card ^ 2) (cols.2.2.2 i (Finset.mem_erase.mp hi).1 ib)
  change Energy S M = _
  rw [splitSum M hm (by unfold U; exact (Finset.subset_union_right.trans
    (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _)),
    splitSum L he (by unfold U; exact (Finset.subset_union_left.trans
    (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _)), rest]
  let A : Finset E := Supp S L a
  let B : Finset E := Supp S L b
  have ua : Supp S M a = A ∪ B := cols.2.1
  have ib : Supp S M b = A ∩ B := cols.2.2.1
  rw [ua, ib]
  let p := (A \ B).card
  let q := (B \ A).card
  let c := (A ∩ B).card
  have hp : p + c = A.card := Finset.card_sdiff_add_card_inter A B
  have hq : q + c = B.card := by
    unfold c
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter B A
  have hu : (A ∪ B).card = p + q + c := by
    have hh : (A ∪ B).card + c = A.card + B.card := Finset.card_union_add_card_inter A B
    omega
  change _ + c ^ 2 + (A ∪ B).card ^ 2 = _ + B.card ^ 2 + A.card ^ 2 + 2*p*q
  rw [hu, ← hp, ← hq]
  ring
