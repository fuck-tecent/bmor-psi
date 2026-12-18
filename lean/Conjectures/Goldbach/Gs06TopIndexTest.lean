import Mathlib

theorem Conjectures.Goldbach.Gs06TopIndexTest : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    ∀ (S T : Finset ℕ) (j : ℕ), S ⊆ Finset.Ico 1 j → j∈T → V S<V T) := by
  intro a V
  have recA (n : ℕ) : a (n+2) = 2 * a (n+1) + a n := rfl
  have bound (n : ℕ) : (∑ i ∈ Finset.Ico 1 n, a i) < a n := by
    induction n with
    | zero =>
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      exact Nat.zero_lt_one
    | succ n ih =>
      cases n with
      | zero =>
        rw [Finset.Ico_self, Finset.sum_empty]
        exact Nat.zero_lt_one
      | succ k =>
        rw [Finset.sum_Ico_succ_top (by omega), recA k]
        omega
  intro S T j hS hT
  change (∑ i ∈ S, a i) < ∑ i ∈ T, a i
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hS)
    (lt_of_lt_of_le (bound j) (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hT))
