import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsUnramifiedAwayDiscriminant.FrobeniusConductor

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsUnramifiedAwayDiscriminant :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (P : Ideal (NumberField.RingOfIntegers F)) (Q : Ideal (NumberField.RingOfIntegers E))
      [Q.IsPrime], Q.under (NumberField.RingOfIntegers F) = P →
      ((NumberField.discr E).natAbs : NumberField.RingOfIntegers F) ∉ P →
      Algebra.IsUnramifiedAt (NumberField.RingOfIntegers F) Q) := by
  intro F E _ _ _ _ _ P Q _ hQ hD
  exact OAI.PrimeDegreePackets.unramified_of_absDiscr_not_mem F E P Q hQ hD
