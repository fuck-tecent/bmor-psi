import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Assemble
import Conjectures.Goldbach.R32S0LeFour.Low
import Main

theorem Conjectures.Goldbach.R32S0LeFour : (by
    classical
    exact ∀ n : ℕ, 2 ≤ n →
      ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n) := by
  exact FourPrime.close_with_bounds riemannHypothesis FourPrime.lower_pairs
    (FourPrime.upper_triples riemannHypothesis LFunction_eq_zero_re_of_isPrimitive)
