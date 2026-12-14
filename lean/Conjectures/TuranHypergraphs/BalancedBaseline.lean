import Mathlib

theorem Conjectures.TuranHypergraphs.BalancedBaseline : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Cost : ℕ := 2*n.choose 3
    ((∃ A B, Part A B) ∧ ∀ A B, Part A B → Cover (Base A B) ∧ (Base A B).card = Cost)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Cost
  have get : ∀ (S : Block) (k : ℕ), k ≤ S.card → ∃ e : Block, e ⊆ S ∧ e.card = k := by
    intro S k hk
    have hp : 0 < (S.powersetCard k).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos hk
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    exact ⟨e, Finset.mem_powersetCard.mp he⟩
  constructor
  · have hU : (Finset.univ : Block).card = 2*n := by simp [V]
    obtain ⟨A, hAs, hA⟩ := get Finset.univ n (by omega)
    refine ⟨A, Finset.univ \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAs, hA, ?_⟩
    rw [Finset.card_sdiff_of_subset hAs, hU, hA]
    omega
  intro A B hP
  obtain ⟨hd, hu, ha, hb⟩ := hP
  refine ⟨⟨Finset.union_subset (Finset.powersetCard_mono (Finset.subset_univ A))
      (Finset.powersetCard_mono (Finset.subset_univ B)), ?_⟩, ?_⟩
  · intro S hS
    have hs := (Finset.mem_powersetCard.mp hS).2
    have hle := Finset.card_union_le (S ∩ A) (S ∩ B)
    rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ, hs] at hle
    rcases show 3 ≤ (S ∩ A).card ∨ 3 ≤ (S ∩ B).card by omega with ha' | hb'
    · obtain ⟨e, he, hc⟩ := get _ _ ha'
      exact ⟨e, Finset.mem_union.mpr (.inl (Finset.mem_powersetCard.mpr
        ⟨he.trans Finset.inter_subset_right, hc⟩)), he.trans Finset.inter_subset_left⟩
    · obtain ⟨e, he, hc⟩ := get _ _ hb'
      exact ⟨e, Finset.mem_union.mpr (.inr (Finset.mem_powersetCard.mpr
        ⟨he.trans Finset.inter_subset_right, hc⟩)), he.trans Finset.inter_subset_left⟩
  · have hdis : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      obtain ⟨hA, hc⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      exact Finset.disjoint_left.mp hd (hA hv) ((Finset.mem_powersetCard.mp hf).1 hv)
    dsimp only [Base, Cost]
    rw [Finset.card_union_of_disjoint hdis, Finset.card_powersetCard, Finset.card_powersetCard,
      ha, hb, two_mul]
