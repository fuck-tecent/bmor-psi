import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsUnramifiedAwayDiscriminant.FrobeniusConductor
import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsPrincipalCongruenceUnramified.FrobeniusConductor

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsPrincipalCongruenceUnramified :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (a : NumberField.RingOfIntegers F),
      a - 1 ∈ Ideal.span ({((NumberField.discr E).natAbs : NumberField.RingOfIntegers F)} :
        Set (NumberField.RingOfIntegers F)) →
      ∀ (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime], a ∈ P →
      ∀ (Q : Ideal (NumberField.RingOfIntegers E)) [Q.IsPrime],
      Q.under (NumberField.RingOfIntegers F) = P →
      Algebra.IsUnramifiedAt (NumberField.RingOfIntegers F) Q) := by
  intro F E _ _ _ _ _ a hc P _ ha Q _ hQ
  exact OAI.PrimeDegreePackets.unramified_of_principal_congruence F E a hc P ha Q hQ
