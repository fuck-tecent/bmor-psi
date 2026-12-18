import Mathlib

theorem Conjectures.EhMomentFrontier.EhVonMangoldtResidueProduct : (by
  classical
  exact ∀ (x : ℝ) (q r a b : ℕ),
    (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
      if m % q = a % q then ArithmeticFunction.vonMangoldt m else 0) *
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      if n % r = b % r then ArithmeticFunction.vonMangoldt n else 0) =
    (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (if m % q = a % q then ArithmeticFunction.vonMangoldt m else 0) *
        (if n % r = b % r then ArithmeticFunction.vonMangoldt n else 0))) := by
  intro x q r a b
  rw [Finset.sum_mul_sum]
