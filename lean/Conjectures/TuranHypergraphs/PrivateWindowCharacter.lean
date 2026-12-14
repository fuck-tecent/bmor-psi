import Mathlib

theorem Conjectures.TuranHypergraphs.PrivateWindowCharacter : (by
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
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Private : Block → Block → Fam → Fam → Block → Fam := fun A B H X x => Risk A B H X {x}
    (∀ A B H X, Legal A B H X → ∀ x ∈ X, ∀ S : Block, (S ∈ Private A B H X x ↔ S ∈ Wins ∧ Inside (Base A B) S ⊆ H ∧ Inside X S = {x}))) := by
  classical
  intro n
  dsimp only
  intro A B H X hLegal x hxX S
  rcases hLegal with ⟨_, ⟨_, hCov⟩⟩
  constructor
  · -- A private window is a five-set all of whose base triples lie in H and whose
    -- only resource inside it is x.
    intro hS
    rw [Finset.mem_filter] at hS
    rcases hS with ⟨hSWins, hEmpty⟩
    refine ⟨hSWins, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heBase, heS⟩
      by_contra heH
      exact hEmpty ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heBase, heH⟩), heS⟩⟩
    · refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
      · obtain ⟨e, heP, heS⟩ := hCov S hSWins
        rw [Finset.mem_union] at heP
        rcases heP with heBH | heX
        · exact absurd ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heBH, heS⟩⟩ hEmpty
        · have hex : e = x := by
            by_contra hne
            exact hEmpty ⟨e, Finset.mem_filter.mpr
              ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨heX, fun h => hne (Finset.mem_singleton.mp h)⟩), heS⟩⟩
          rw [hex] at heS
          exact Finset.mem_filter.mpr ⟨hxX, heS⟩
      · intro y hy
        rw [Finset.mem_filter] at hy
        rcases hy with ⟨hyX, hyS⟩
        by_contra hyx
        exact hEmpty ⟨y, Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyX, fun h => hyx (Finset.mem_singleton.mp h)⟩), hyS⟩⟩
  · -- Conversely such a set loses its last cover when x is deleted.
    rintro ⟨hSWins, hBH, hXx⟩
    rw [Finset.mem_filter]
    refine ⟨hSWins, ?_⟩
    rintro ⟨e, he⟩
    rw [Finset.mem_filter] at he
    rcases he with ⟨heP, heS⟩
    rw [Finset.mem_union] at heP
    rcases heP with heBH | heX
    · exact (Finset.mem_sdiff.mp heBH).2
        (hBH (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp heBH).1, heS⟩))
    · have hex : e = x :=
        (Finset.eq_singleton_iff_unique_mem.mp hXx).2 e (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp heX).1, heS⟩)
      exact (Finset.mem_sdiff.mp heX).2 (Finset.mem_singleton.mpr hex)
