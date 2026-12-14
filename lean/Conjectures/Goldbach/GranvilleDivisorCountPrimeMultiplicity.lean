import Mathlib

theorem Conjectures.Goldbach.GranvilleDivisorCountPrimeMultiplicity : (by
  classical
  exact ∀ u : ℕ, 0 < u → u.divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors u) := by
  intro u hu
  rw [Nat.card_divisors hu.ne', ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun p _ => (u.factorization p).lt_two_pow_self
