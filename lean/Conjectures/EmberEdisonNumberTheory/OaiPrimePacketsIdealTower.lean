import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsIdealTower.SplitEuler

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsIdealTower :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (p : ℕ), p ≠ 0 →
      let above : (K : Type) → [Field K] → [NumberField K] → Finset (Ideal (NumberField.RingOfIntegers K)) :=
        fun K _ _ => @Multiset.toFinset _ (Classical.decEq _)
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({(p : NumberField.RingOfIntegers K)} :
            Set (NumberField.RingOfIntegers K))))
      Nonempty ((Σ P : above F, Ideal.primesOver P.val (NumberField.RingOfIntegers E)) ≃ above E)) := by
  intro F E _ _ _ _ _ p hp
  exact ⟨OAI.PrimeDegreePackets.primeIdealTowerEquiv F E p hp⟩
