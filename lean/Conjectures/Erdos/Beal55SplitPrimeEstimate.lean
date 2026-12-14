import Mathlib
import Conjectures.Erdos.Beal55SplitPrimeEstimate.SplitPrimes

theorem Conjectures.Erdos.Beal55SplitPrimeEstimate : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    let n := Module.finrank ℚ K
    let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
      Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
    ∀ X : ℕ, 100 ≤ X →
    |(((primes X).filter split).card : ℝ) - ((primes X).card : ℝ) / n| ≤
      C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / n)) := by
  classical
  obtain ⟨C, hC, hmain⟩ := Beal55Split.beal55_split_prime_estimate_main
  refine ⟨C, hC, fun K _ _ _ => ?_⟩
  intro n split X hX
  convert hmain K X hX <;> rfl
