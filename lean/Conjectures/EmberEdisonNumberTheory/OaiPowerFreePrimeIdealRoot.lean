import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPowerFreePrimeIdealRoot.IdealRoots

/-
Adapted from OpenAI/math under Apache License 2.0.
Revision 0a7d702ba75db81ba09de7600adeefcd637588c1
OpenAI/math power-free values migration.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPowerFreePrimeIdealRoot :
    (∀ (K : Type) [Field K] [NumberField K]
      (θ : NumberField.RingOfIntegers K) (a : ℤ) (p k : ℕ),
      p.Prime → 0 < k → (¬ p ∣ NumberField.RingOfIntegers.exponent θ) →
      (¬ (p : ℤ) ∣ (minpoly ℤ θ).derivative.eval a) →
      ((p : ℤ) ^ k ∣ (minpoly ℤ θ).eval a) →
      ∃ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm = p ∧
        (a : NumberField.RingOfIntegers K) - θ ∈ P ^ k) := by
  intro K instField instNumberField θ a p k hp hk hc hd hf
  exact OAI.QuarticPowerFree.root_prime_ideal θ a p k hp hk hc hd hf
