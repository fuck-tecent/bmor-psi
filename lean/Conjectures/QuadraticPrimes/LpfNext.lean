import Conjectures.QuadraticPrimes.LpfNext.MassReduction

theorem Conjectures.QuadraticPrimes.LpfNext : (∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 331 < p ^ 250) := by
  exact Conjectures.QuadraticPrimes.LpfNext.unbounded_witnesses
