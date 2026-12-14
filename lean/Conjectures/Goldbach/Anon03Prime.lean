import Mathlib

theorem Conjectures.Goldbach.Anon03Prime : (by
  classical
  exact
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ p : ℕ, Nat.Prime p → l p = -1) := by
  intro l p hp
  simp only [l]
  rw [Nat.primeFactorsList_prime hp]
  simp
