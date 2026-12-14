import Mathlib

theorem Conjectures.Goldbach.AntOkNormTwoIdealPrimeMaximal : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)),
    P.absNorm = 2 → P.IsPrime ∧ P.IsMaximal) := by
  intro K _ _ P hP
  have hprime : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [hP]
    exact (Nat.irreducible_iff_nat_prime 2).2 Nat.prime_two)
  exact ⟨hprime, hprime.isMaximal (by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hP
    exact Nat.noConfusion hP)⟩
