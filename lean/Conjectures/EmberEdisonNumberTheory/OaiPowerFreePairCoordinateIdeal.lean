import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPowerFreePairCoordinateIdeal.PairAlgebras

/-
Adapted from OpenAI/math under Apache License 2.0.
Revision 0a7d702ba75db81ba09de7600adeefcd637588c1
OpenAI/math power-free values migration.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPowerFreePairCoordinateIdeal :
    (∀ (n k : ℕ) (R : Type) [CommRing R] [IsDomain R] (q : Fin n → R),
      (∀ i, q i ≠ 0) →
      (Ideal.span (Set.range (fun i : Fin n =>
        (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) R) ^ k *
          MvPolynomial.X (Sum.inr i) - MvPolynomial.C (q i)))).IsPrime) := by
  intro n k R instCommRing instIsDomain q hq
  exact OAI.QuarticPowerFree.pair_ideal_isPrime k q hq
