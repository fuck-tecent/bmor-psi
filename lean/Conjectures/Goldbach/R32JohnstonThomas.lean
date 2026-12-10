import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.R32JohnstonThomas.Assembly

theorem Conjectures.Goldbach.R32JohnstonThomas : (by
    classical
    exact ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p m : ℕ, p.Prime ∧ (∑ q ∈ m.primeFactors, m.factorization q) ≤ 6 * k ∧
        n = p ^ k + m) := by
  classical
  exact R32JT.main_theorem (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
