import Mathlib

theorem Conjectures.TuranHypergraphs.ConnectedHoleIncidence : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Touch : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D.Nonempty → D ≠ H → (Neigh A B X D ∩ Neigh A B X (H \ D)).Nonempty
    (∀ A B H X, Exact A B H X → Touch A B H X)) := by
  classical
  intro n V Block Fam First Second Opp Adj Neigh Hall Exact Touch A B H X hex D sub pos proper
  have inside (J) : Neigh A B X J ⊆ X := by
    intro x hx
    obtain ⟨h,_,hadj⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hadj with hf|hs
    · exact (Finset.mem_filter.mp hf).1
    · exact (Finset.mem_filter.mp hs).1
  have comp : H \ D ≠ H := by
    intro eq
    obtain ⟨h,hh⟩ := pos
    exact (Finset.mem_sdiff.mp (show h ∈ H \ D by rw [eq]; exact sub hh)).2 hh
  have lo := hex.1 D sub proper
  have hi := hex.1 (H \ D) Finset.sdiff_subset comp
  rw [Finset.card_sdiff_of_subset sub,hex.2] at hi
  by_contra no
  have dis := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp no)
  have bound := Finset.card_le_card (Finset.union_subset (inside D) (inside (H \ D)))
  rw [Finset.card_union_of_disjoint dis] at bound
  omega
