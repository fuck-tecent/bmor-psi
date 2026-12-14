import Mathlib

theorem Conjectures.Goldbach.BealRadPower : (by
  classical
  exact
    ∀ x a : ℕ, 0 < x → 0 < a → (∏ p ∈ (x^a).primeFactors, p) = ∏ p ∈ x.primeFactors, p) := by
  intro x a hx ha
  rw [Nat.primeFactors_pow x (by omega)]
