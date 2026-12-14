import Mathlib

theorem Conjectures.TuranHypergraphs.MinimumHoleReduction : (by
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
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Fail : Block → Block → Fam → Fam → Prop := fun A B H X => Legal A B H X ∧ X.card < H.card
    let Core : Block → Block → Fam → Fam → Prop := fun A B H X => Fail A B H X ∧ ∀ D E J Y, Fail D E J Y → H.card ≤ J.card
    ((∃ C, Cover C ∧ C.card < Cost) → ∃ A B H X, Core A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Cost Pack Split Legal Fail Core h
  have get : ∀ (S : Block) (k : ℕ), k ≤ S.card → ∃ e : Block, e ⊆ S ∧ e.card = k := by
    intro S k hk
    have hp : 0 < (S.powersetCard k).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos hk
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    exact ⟨e, Finset.mem_powersetCard.mp he⟩
  have exPart : ∃ A B, Part A B := by
    have hU : (Finset.univ : Block).card = 2*n := by simp [V]
    obtain ⟨A, hAs, hA⟩ := get Finset.univ n (by omega)
    refine ⟨A, Finset.univ \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAs, hA, ?_⟩
    rw [Finset.card_sdiff_of_subset hAs, hU, hA]
    omega
  have defect : ∀ A B C, Part A B → Cover C → let H := Base A B \ C
      let X := C \ Base A B
      Legal A B H X ∧ Pack A B H X = C ∧ C.card + H.card = Cost + X.card := by
    intro A B C hp hc H X
    have he : Pack A B H X = C := by
      ext e
      dsimp only [Pack, H, X]
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
      tauto
    have hs : Split A B H X := by
      refine ⟨hp, Finset.sdiff_subset, ?_⟩
      intro e h
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨hc.1 h1, h2⟩
    refine ⟨⟨hs, by rw [he]; exact hc⟩, he, ?_⟩
    obtain ⟨hd, _, ha, hb⟩ := hp
    have hdis : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      obtain ⟨hA, hcard⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      exact Finset.disjoint_left.mp hd (hA hv) ((Finset.mem_powersetCard.mp hf).1 hv)
    have hcost : (Base A B).card = Cost := by
      dsimp only [Base, Cost]
      rw [Finset.card_union_of_disjoint hdis, Finset.card_powersetCard, Finset.card_powersetCard,
        ha, hb, two_mul]
    have h1 := Finset.card_sdiff_add_card_inter (Base A B) C
    have h2 := Finset.card_sdiff_add_card_inter C (Base A B)
    rw [Finset.inter_comm] at h2
    dsimp only [H, X]
    omega
  let P : ℕ → Prop := fun m => ∃ A B H X, Fail A B H X ∧ H.card = m
  have hex : ∃ m, P m := by
    obtain ⟨C, hc, hlt⟩ := h
    obtain ⟨A, B, hp⟩ := exPart
    obtain ⟨hl, -, heq⟩ := defect A B C hp hc
    exact ⟨(Base A B \ C).card, A, B, Base A B \ C, C \ Base A B,
      ⟨hl, by omega⟩, rfl⟩
  obtain ⟨A, B, H, X, hfail, hcard⟩ := Nat.find_spec hex
  refine ⟨A, B, H, X, hfail, ?_⟩
  intro D E J Y hf
  rw [hcard]
  exact Nat.find_min' hex ⟨D, E, J, Y, hf, rfl⟩
