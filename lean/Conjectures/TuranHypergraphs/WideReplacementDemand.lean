import Mathlib

theorem Conjectures.TuranHypergraphs.WideReplacementDemand : (by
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
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let Bucket : Fam → Block → Block → V → V → Fam := fun X x D b c => (Inside X (insert c (insert b D))).erase x
    (∀ A B H X x D b, Legal A B H X → Wide A B H X x D b → ∀ c ∈ B.erase b, ∀ a ∈ x.erase b, ∃ y ∈ Bucket X x D b c, y ⊆ insert c (insert b (D.erase a)) ∧ c ∈ y)) := by
  classical
  intro n
  dsimp only
  intro A B H X x D b hLegal hWide c hc a ha
  rcases hLegal with ⟨hSplit, ⟨_, hCov⟩⟩
  rcases hSplit with ⟨⟨hDisj, _⟩, hHBase, _⟩
  obtain ⟨hDmem, hbB, hD3, hIn⟩ := hWide
  have hdis := Finset.disjoint_left.mp hDisj
  have hDsub : D ⊆ A := (Finset.mem_powersetCard.mp hDmem).1
  have hDcard : D.card = 4 := (Finset.mem_powersetCard.mp hDmem).2
  have hbA : b ∉ A := fun h => hdis h hbB
  have hcB : c ∈ B := (Finset.mem_erase.mp hc).2
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hcA : c ∉ A := fun h => hdis h hcB
  have hax : a ∈ x := (Finset.mem_erase.mp ha).2
  have hab : a ≠ b := (Finset.mem_erase.mp ha).1
  have haD : a ∈ D := by
    have hxIn : x ∈ X.filter (fun y => y ⊆ insert b D) := by
      rw [hIn]; exact Finset.mem_singleton_self x
    obtain ⟨_, hxS⟩ := Finset.mem_filter.mp hxIn
    rcases Finset.mem_insert.mp (hxS hax) with h | h
    · exact absurd h hab
    · exact h
  have haA : a ∈ A := hDsub haD
  have hD'sub : D.erase a ⊆ A := (Finset.erase_subset a D).trans hDsub
  have hD'card : (D.erase a).card = 3 := by
    rw [Finset.card_erase_of_mem haD, hDcard]
  have hbD' : b ∉ D.erase a := fun h => hbA (hD'sub h)
  have hcD' : c ∉ insert b (D.erase a) := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hcb h'
    · exact hcA (hD'sub h')
  have hS'card : (insert c (insert b (D.erase a))).card = 5 := by
    rw [Finset.card_insert_of_notMem hcD', Finset.card_insert_of_notMem hbD', hD'card]
  have hS'wins : insert c (insert b (D.erase a)) ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5 :=
    Finset.mem_powersetCard.mpr ⟨fun v _ => Finset.mem_univ v, hS'card⟩
  have haS' : a ∉ insert c (insert b (D.erase a)) := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hcA (h' ▸ haA)
    · rcases Finset.mem_insert.mp h' with h'' | h''
      · exact hab h''
      · exact (Finset.mem_erase.mp h'').1 rfl
  -- Cover the modified five-set; the cover cannot use a surviving base triple.
  obtain ⟨e, heP, heS⟩ := hCov _ hS'wins
  have heX : e ∈ X := by
    rcases Finset.mem_union.mp heP with heBH | heX
    · exfalso
      obtain ⟨heBase, heH⟩ := Finset.mem_sdiff.mp heBH
      have he3 : e.card = 3 := by
        rcases Finset.mem_union.mp heBase with h | h
        · exact (Finset.mem_powersetCard.mp h).2
        · exact (Finset.mem_powersetCard.mp h).2
      rcases Finset.mem_union.mp heBase with heA | heB
      · have heAsub : e ⊆ A := (Finset.mem_powersetCard.mp heA).1
        have heD' : e ⊆ D.erase a := fun v hv => by
          rcases Finset.mem_insert.mp (heS hv) with h | h
          · exact absurd (h ▸ heAsub hv) hcA
          · rcases Finset.mem_insert.mp h with h' | h'
            · exact absurd (h' ▸ heAsub hv) hbA
            · exact h'
        exact heH (hD3 (Finset.mem_powersetCard.mpr ⟨heD'.trans (Finset.erase_subset a D), he3⟩))
      · have heBsub : e ⊆ B := (Finset.mem_powersetCard.mp heB).1
        have hebsub : e ⊆ insert c {b} := fun v hv => by
          rcases Finset.mem_insert.mp (heS hv) with h | h
          · exact Finset.mem_insert.mpr (Or.inl h)
          · rcases Finset.mem_insert.mp h with h' | h'
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h'))
            · exact absurd (hD'sub h') (fun hA => hdis hA (heBsub hv))
        have hle : e.card ≤ 2 := by
          have h := Finset.card_le_card hebsub
          rwa [Finset.card_insert_of_notMem (fun h => hcb (Finset.mem_singleton.mp h)),
            Finset.card_singleton] at h
        omega
    · exact heX
  -- The witness avoids a, hence differs from x, and it must contain c.
  have haE : a ∉ e := fun h => haS' (heS h)
  have hex : e ≠ x := fun h => haE (h ▸ hax)
  have hce : c ∈ e := by
    by_contra hnc
    have heD : e ⊆ insert b D := fun v hv => by
      rcases Finset.mem_insert.mp (heS hv) with h | h
      · exact absurd h (fun h' => hnc (h' ▸ hv))
      · rcases Finset.mem_insert.mp h with h' | h'
        · exact Finset.mem_insert.mpr (Or.inl h')
        · exact Finset.mem_insert.mpr (Or.inr (Finset.erase_subset a D h'))
    have heIn : e ∈ X.filter (fun y => y ⊆ insert b D) := Finset.mem_filter.mpr ⟨heX, heD⟩
    rw [hIn, Finset.mem_singleton] at heIn
    exact haE (heIn ▸ hax)
  refine ⟨e, Finset.mem_erase.mpr ⟨hex, Finset.mem_filter.mpr ⟨heX, fun v hv => ?_⟩⟩, heS, hce⟩
  rcases Finset.mem_insert.mp (heS hv) with h | h
  · exact Finset.mem_insert.mpr (Or.inl h)
  · rcases Finset.mem_insert.mp h with h' | h'
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h')))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.erase_subset a D h'))))
