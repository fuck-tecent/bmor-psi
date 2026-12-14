import Mathlib
import Conjectures.TuranHypergraphs.ResourceJobCapacity
import Conjectures.TuranHypergraphs.OppositePairJobs

theorem Conjectures.TuranHypergraphs.JobOverlapIdentity : (by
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
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let Load : Block → Fam → Block → ℕ := fun A H p => ((Side A H).filter (fun h => p ⊆ h)).card
    let Room : Block → Block → Fam → Block → ℕ := fun A B H x => if (x ∩ A).card = 2 then (n-1)*Load A H (x ∩ A)+Load B H (x ∩ B) else (n-1)*Load B H (x ∩ B)+Load A H (x ∩ A)
    let Overlap : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ j ∈ Jobs A B H, ((Inside X (j.1 ∪ j.2)).card - 1)
    (∀ A B H X, Legal A B H X → (∑ x ∈ X, Room A B H x) = H.card * n.choose 2 + Overlap A B H X)) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Inside Side Jobs Load Room
    Overlap A B H X legal
  obtain ⟨count,covered⟩ := Conjectures.TuranHypergraphs.OppositePairJobs n A B H X legal
  calc
    _ = ∑ x ∈ X, ((Jobs A B H).filter (fun j => x ⊆ j.1 ∪ j.2)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (Conjectures.TuranHypergraphs.ResourceJobCapacity n A B H X legal.1 x hx).symm
    _ = ∑ j ∈ Jobs A B H, (Inside X (j.1 ∪ j.2)).card := by
      simp only [Inside,Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ j ∈ Jobs A B H, (1 + ((Inside X (j.1 ∪ j.2)).card - 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have pos : 0 < (Inside X (j.1 ∪ j.2)).card := Finset.card_pos.mpr (covered j hj).1
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,show
        (Jobs A B H).card = H.card * n.choose 2 from count]
