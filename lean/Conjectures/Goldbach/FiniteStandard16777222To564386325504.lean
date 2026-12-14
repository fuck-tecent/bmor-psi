import Mathlib
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Finite

/- Corollary of the verified exact binary certificate ExactBinary.binary_all
   (FourPrime.BinaryThrough 625000000000) in the package
   Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes. -/

theorem Conjectures.Goldbach.FiniteStandard16777222To564386325504 : (∀ n : ℕ, 16777222 ≤ n → n ≤ 564386325504 → Even n →
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := by
  intro n h1 h2 he
  exact ExactBinary.binary_all n he (by omega) (by omega)
