import Mathlib
import Main
import Conjectures.Goldbach.Xylouris2011LinnikLeastPrimeExponent5.Bounds

theorem Conjectures.Goldbach.Xylouris2011LinnikLeastPrimeExponent5 : (letI := Classical.propDecidable;
∃ C_lin : ℝ, 0 < C_lin ∧
  ∀ (q a : ℕ),
    2 ≤ q → Nat.Coprime a q →
    ∃ p : ℕ,
      p.Prime ∧ p % q = a % q ∧ (p : ℝ) ≤ C_lin * ((q : ℝ) ^ 5)) := by
  exact LinnikLeastPrime.least_prime_bound LFunction_eq_zero_re
