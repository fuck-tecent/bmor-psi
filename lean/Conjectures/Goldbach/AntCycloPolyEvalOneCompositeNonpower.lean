import Mathlib

theorem Conjectures.Goldbach.AntCycloPolyEvalOneCompositeNonpower : (by
  classical
  exact ∀ (n : ℕ), 2 ≤ n →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → n ≠ p ^ k) →
    Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic n ℤ) = 1) := by
  intro n hn h
  apply Polynomial.eval_one_cyclotomic_not_prime_pow
  intro p hp k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at hk
    omega
  · exact h p k hp hk0 hk.symm
