import Mathlib
import Conjectures.TuranHypergraphs.SwitchIncidenceSums

theorem Conjectures.TuranHypergraphs.AggregateSwitchCap : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Degree : Fam → V → ℕ := fun H a => (H.filter (fun h => a ∈ h)).card
    let Enter : Block → Fam → V → V → Fam := fun A X a b => X.filter (fun x => b ∈ x ∧ x.erase b ⊆ A.erase a)
    let Exchange : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ a ∈ A, ∀ b ∈ B, Degree H a + Degree H b + (Enter A X a b).card + (Enter B X b a).card ≤ 2*(n-1).choose 2
    let Average : Fam → Fam → Prop := fun H X => 3*n*H.card + (n-2)*X.card ≤ 2*n^2*(n-1).choose 2
    (2 ≤ n → ∀ A B H X, Split A B H X → Exchange A B H X → Average H X)) := by
  classical
  intro n V Block Fam All Part Base Split Degree Enter Exchange Average hn A B H X split exch
  obtain ⟨hd,he⟩ := Conjectures.TuranHypergraphs.SwitchIncidenceSums n hn A B H X split
  unfold Average
  rw [← hd,← he,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ B, 2 * (n-1).choose 2 := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b hb
      rw [← add_assoc]
      exact exch a ha b hb
    _ = _ := by
      rw [Finset.sum_const,Finset.sum_const,split.1.2.2.1,split.1.2.2.2,smul_eq_mul,smul_eq_mul]
      ring
