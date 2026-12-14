import Mathlib

theorem Conjectures.TuranHypergraphs.DisjointReplacementBuckets : (by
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
    (∀ A B H X x D b, Legal A B H X → Wide A B H X x D b → ∀ c ∈ B.erase b, ∀ d ∈ B.erase b, c ≠ d → Disjoint (Bucket X x D b c) (Bucket X x D b d))) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Wide Bucket
    A B H X x D b ⟨⟨⟨hDisj, _, _, _⟩, _, _⟩, _⟩ ⟨hD, _, _, hInside⟩ c hc d hd hcd
  have hDA : D ⊆ A := (Finset.mem_powersetCard.mp hD).1
  have hcB : c ∈ B := (Finset.mem_erase.mp hc).2
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  refine Finset.disjoint_left.mpr fun e hec hed => ?_
  have hex : e ≠ x := (Finset.mem_erase.mp hec).1
  have heInC := (Finset.mem_erase.mp hec).2
  have heInD := (Finset.mem_erase.mp hed).2
  have heX : e ∈ X := (Finset.mem_filter.mp heInC).1
  have heSubC : e ⊆ insert c (insert b D) := (Finset.mem_filter.mp heInC).2
  have heSubD : e ⊆ insert d (insert b D) := (Finset.mem_filter.mp heInD).2
  have heSub : e ⊆ insert b D := fun z hz => by
    rcases Finset.mem_insert.mp (heSubC hz) with rfl | hz'
    · rcases Finset.mem_insert.mp (heSubD hz) with h1 | h2
      · exact absurd h1 hcd
      · rcases Finset.mem_insert.mp h2 with h2' | h3
        · exact absurd h2' hcb
        · exact absurd hcB ((Finset.disjoint_left.mp hDisj) (hDA h3))
    · exact hz'
  have heIn : e ∈ Inside X (insert b D) := Finset.mem_filter.mpr ⟨heX, heSub⟩
  rw [hInside] at heIn
  exact hex (Finset.mem_singleton.mp heIn)
