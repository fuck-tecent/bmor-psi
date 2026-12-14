import Mathlib
import Conjectures.TuranHypergraphs.OppositePairJobs

theorem Conjectures.TuranHypergraphs.JobWindowUniqueness : (by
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
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    (∀ A B H X, Legal A B H X → Set.InjOn (fun j : Block × Block => j.1 ∪ j.2) (↑(Jobs A B H)))) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Side Jobs A B H X legal
  have dis (j : Block × Block) (hj : j ∈ Jobs A B H) : Disjoint j.1 j.2 := by
    rcases Finset.mem_union.mp hj with left|right
    · obtain ⟨hh,hp⟩ := Finset.mem_product.mp left
      exact Disjoint.mono (Finset.mem_filter.mp hh).2
        (Finset.mem_powersetCard.mp hp).1 legal.1.1.1
    · obtain ⟨hh,hp⟩ := Finset.mem_product.mp right
      exact Disjoint.mono (Finset.mem_filter.mp hh).2
        (Finset.mem_powersetCard.mp hp).1 legal.1.1.1.symm
  have jobs := (Conjectures.TuranHypergraphs.OppositePairJobs n A B H X legal).2
  intro j hj k hk eq
  change j.1 ∪ j.2 = k.1 ∪ k.2 at eq
  have first : j.1 = k.1 := by
    have h := (jobs j hj).2.2
    rw [eq,(jobs k hk).2.2] at h
    exact (Finset.singleton_inj.mp h).symm
  refine Prod.ext first ?_
  calc
    j.2 = (j.1 ∪ j.2) \ j.1 := (Finset.union_sdiff_cancel_left (dis j hj)).symm
    _ = (k.1 ∪ k.2) \ k.1 := by rw [eq,first]
    _ = k.2 := Finset.union_sdiff_cancel_left (dis k hk)
