import Mathlib

theorem Conjectures.Goldbach.R32A3NuBound : (by
    classical
    exact ∀ (k n : ℕ), n < 3 ^ k → (Nat.digits 3 n).count 1 ≤ k) := by
  intro k n hn
  have hlen : ∀ (k n : ℕ), n < 3 ^ k → (Nat.digits 3 n).length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have : n = 0 := by omega
      subst this
      simp
    | succ k ih =>
      intro n hn
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · rw [Nat.digits_def' (by omega : 1 < 3) (Nat.pos_of_ne_zero hne), List.length_cons]
        have hdiv : n / 3 < 3 ^ k := by
          rw [pow_succ'] at hn
          omega
        have := ih (n / 3) hdiv
        omega
  exact le_trans List.count_le_length (hlen k n hn)
