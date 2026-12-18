import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

theorem Conjectures.Goldbach.Gs06DiagonalCorrection : (by
  classical
  exact
    ∀ F : Finset (Finset ℕ), let U := F.biUnion (fun S => S)
    let d := fun i : ℕ => (F.filter (fun S => i∈S)).card
    (∀ S∈F,S.card=5) → (∀ S∈F, ∀ T∈F, ¬ Disjoint S T) → F.card^2+4*F.card≤∑ i∈U,(d i)^2) := by
  classical
  intro F U d hsize hmeet
  have row (S : Finset ℕ) (hS : S ∈ F) :
      F.card + 4 ≤ ∑ i ∈ U, (if i ∈ S then d i else 0) := by
    calc
      F.card + 4 = ∑ T ∈ F, (1 + if T = S then 4 else 0 : ℕ) := by
        simp [Finset.sum_add_distrib, hS]
      _ ≤ ∑ T ∈ F, (U.filter fun i => i ∈ S ∧ i ∈ T).card := by
        apply Finset.sum_le_sum
        intro T hT
        by_cases e : T = S
        · subst T
          rw [ite_eq_left rfl]
          have sub : S ⊆ U.filter (fun i => i ∈ S ∧ i ∈ S) := by
            intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hS, hi⟩, hi, hi⟩
          exact (hsize S hS).symm.le.trans (Finset.card_le_card sub)
        · rw [ite_eq_right e, Nat.add_zero]
          obtain ⟨i, hi, hj⟩ := Finset.not_disjoint_iff.mp (hmeet S hS T hT)
          exact Finset.card_pos.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hS, hi⟩, hi, hj⟩⟩
      _ = _ := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [hi, d]
  calc
    F.card^2 + 4 * F.card = ∑ _S ∈ F, (F.card + 4) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_add, sq, Nat.mul_comm 4]
    _ ≤ ∑ S ∈ F, ∑ i ∈ U, (if i ∈ S then d i else 0) := Finset.sum_le_sum row
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, sq]
