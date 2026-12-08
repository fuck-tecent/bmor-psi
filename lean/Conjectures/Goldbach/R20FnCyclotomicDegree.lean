import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

theorem Conjectures.Goldbach.R20FnCyclotomicDegree : (by
    classical
    exact ∀ (N : ℕ), (Polynomial.cyclotomic N ℤ).natDegree = Nat.totient N) := by
  intro N
  exact Polynomial.natDegree_cyclotomic N ℤ
