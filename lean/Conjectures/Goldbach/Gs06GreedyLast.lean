import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem Conjectures.Goldbach.Gs06GreedyLast : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    ∀ (S : Finset ℕ) (j : ℕ), S ⊆ Finset.Icc 1 j → 1≤j → (j∈S ↔ A j≤V S)) := by
  intro A V S j hS hj
  have bound : ∀ n : ℕ, (∑ i ∈ Finset.Ico 1 (n+1), A i) < A (n+1) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Ico_self, Finset.sum_empty]
      exact Nat.zero_lt_one
    | succ n ih =>
      have step : A (n+2) = 2 * A (n+1) + A n := rfl
      have split : Finset.Ico 1 (n+2) = insert (n+1) (Finset.Ico 1 (n+1)) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [split, Finset.sum_insert (by simp), step]
      omega
  constructor
  · intro h
    exact Finset.single_le_sum (f := A) (fun i _ => Nat.zero_le _) h
  · intro h
    by_contra hn
    have sub : S ⊆ Finset.Ico 1 j := by
      intro i hi
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hS hi)
      exact Finset.mem_Ico.mpr ⟨hl, lt_of_le_of_ne hu (fun e => hn (e ▸ hi))⟩
    have lt : (∑ i ∈ Finset.Ico 1 j, A i) < A j := by
      cases j with
      | zero => omega
      | succ n => exact bound n
    exact (not_lt_of_ge h) (lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le _)) lt)
