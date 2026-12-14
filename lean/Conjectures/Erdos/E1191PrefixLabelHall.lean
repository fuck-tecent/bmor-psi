import Mathlib

open Finset

private theorem epMatch (S : Finset ℕ) (A : ℕ → Finset (ℕ ⊕ ℕ))
    (h : ∀ I : Finset ℕ, I ⊆ S → I.card ≤ (I.biUnion A).card) :
    ∃ g : ℕ → ℕ ⊕ ℕ, Set.InjOn g (S : Set ℕ) ∧ ∀ i ∈ S, g i ∈ A i := by
  have ht (T : Finset ↥S) : T.card ≤ (T.biUnion fun i => A i.val).card := by
    have hs : T.image Subtype.val ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact i.property
    have hc := h _ hs
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at hc
    exact hc
  obtain ⟨f, hf, hm⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥S => A i.val)).mp ht
  let g (i : ℕ) : ℕ ⊕ ℕ := if hi : i ∈ S then f ⟨i, hi⟩ else Sum.inr i
  have he (i : ℕ) (hi : i ∈ S) : g i = f ⟨i, hi⟩ := by simp [g, hi]
  refine ⟨g, ?_, ?_⟩
  · intro i hi j hj hij
    rw [he i hi, he j hj] at hij
    exact congrArg Subtype.val (hf hij)
  · intro i hi
    rw [he i hi]
    exact hm ⟨i, hi⟩

set_option maxHeartbeats 800000 in
theorem Conjectures.Erdos.E1191PrefixLabelHall : (by
  classical
  exact ∀ (n : ℕ) (L : ℕ → Finset ℕ) (q : ℕ → ℕ),
    ((∃ (J : Finset ℕ) (r : ℕ → ℕ),
        J ⊆ Finset.range n ∧ Set.InjOn r (J : Set ℕ) ∧
        (∀ i ∈ J, r i ∈ L i) ∧
        (∀ k : ℕ, k ≤ n → q k ≤ (J ∩ Finset.range k).card)) ↔
      (∀ k : ℕ, k ≤ n → ∀ I : Finset ℕ, I ⊆ Finset.range k →
        q k + I.card ≤ k + (I.biUnion L).card))) := by
  classical
  intro n L q
  constructor
  · rintro ⟨J, r, _, hr, hm, hq⟩ k hk I hI
    have hu : ((J ∩ range k) ∪ I).card ≤ k := by
      have hs : (J ∩ range k) ∪ I ⊆ range k := union_subset inter_subset_right hI
      exact (card_le_card hs).trans_eq (card_range k)
    have hi : ((J ∩ range k) ∩ I).card ≤ (I.biUnion L).card := by
      refine card_le_card_of_injOn r ?_ ?_
      · intro i h
        obtain ⟨h₁, h₂⟩ := mem_inter.mp h
        exact mem_biUnion.mpr ⟨i, h₂, hm i (mem_inter.mp h₁).1⟩
      · intro i h₁ j h₂ he
        exact hr (mem_inter.mp (mem_inter.mp h₁).1).1 (mem_inter.mp (mem_inter.mp h₂).1).1 he
    have he := card_union_add_card_inter (J ∩ range k) I
    have hb := hq k hk
    omega
  · intro h
    let D (i : ℕ) := (range n).filter fun d => ∀ k : ℕ, k ≤ n → i < k → d < k - q k
    let A (i : ℕ) := (L i).disjSum (D i)
    have hall (I : Finset ℕ) (hI : I ⊆ range n) : I.card ≤ (I.biUnion A).card := by
      rcases I.eq_empty_or_nonempty with rfl | hne
      · simp
      have hn := card_le_card hI
      rw [card_range] at hn
      have hs : (I.biUnion L).disjSum (range (I.card - (I.biUnion L).card)) ⊆
          I.biUnion A := by
        intro v hv
        rcases mem_disjSum.mp hv with ⟨a, ha, rfl⟩ | ⟨d, hd, rfl⟩
        · obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
          exact mem_biUnion.mpr ⟨i, hi, inl_mem_disjSum.mpr hai⟩
        · rw [mem_range] at hd
          refine mem_biUnion.mpr ⟨I.max' hne, I.max'_mem hne, inr_mem_disjSum.mpr ?_⟩
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
          intro k hk hik
          have hb := h k hk I (fun x hx => mem_range.mpr ((I.le_max' x hx).trans_lt hik))
          omega
      have hc := card_le_card hs
      rw [card_disjSum, card_range] at hc
      omega
    obtain ⟨g, hg, hm⟩ := epMatch (range n) A hall
    let r (i : ℕ) : ℕ := Sum.elim id id (g i)
    let J := (range n).filter fun i => g i = Sum.inl (r i)
    have hJ (i : ℕ) (hi : i ∈ J) : i ∈ range n ∧ g i = Sum.inl (r i) :=
      mem_filter.mp hi
    refine ⟨J, r, filter_subset _ _, ?_, ?_, ?_⟩
    · intro i hi j hj he
      apply hg (hJ i hi).1 (hJ j hj).1
      rw [(hJ i hi).2, (hJ j hj).2, he]
    · intro i hi
      have hv := hm i (hJ i hi).1
      rw [(hJ i hi).2] at hv
      exact inl_mem_disjSum.mp hv
    · intro k hk
      have hq : q k ≤ k := by
        simpa using h k hk ∅ (empty_subset _)
      have hs : range k ⊆ range n := range_mono hk
      have hc : (range k \ J).card ≤ ((∅ : Finset ℕ).disjSum (range (k - q k))).card := by
        refine card_le_card_of_injOn g ?_ ?_
        · intro i hi
          obtain ⟨hik, hij⟩ := mem_sdiff.mp hi
          rcases mem_disjSum.mp (hm i (hs hik)) with ⟨a, _, ha⟩ | ⟨d, hd, hdg⟩
          · exact (hij (mem_filter.mpr ⟨hs hik, by simp [r, ← ha]⟩)).elim
          · rw [← hdg]
            exact inr_mem_disjSum.mpr (mem_range.mpr ((mem_filter.mp hd).2 k hk (mem_range.mp hik)))
        · intro i hi j hj he
          exact hg (hs (mem_sdiff.mp hi).1) (hs (mem_sdiff.mp hj).1) he
      rw [card_disjSum, card_empty, card_range] at hc
      have ht := card_sdiff_add_card_inter (range k) J
      rw [card_range, inter_comm] at ht
      omega
