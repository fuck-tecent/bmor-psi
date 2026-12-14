import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsTrivialFrobeniusInertiaOne.FrobeniusSplitting

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsTrivialFrobeniusInertiaOne :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (P : Ideal (NumberField.RingOfIntegers F)) (Q : Ideal (NumberField.RingOfIntegers E))
      [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P],
      (1 : (NumberField.RingOfIntegers E) →ₐ[NumberField.RingOfIntegers F] (NumberField.RingOfIntegers E)).IsArithFrobAt Q →
      Q.inertiaDeg (NumberField.RingOfIntegers F) = 1) := by
  intro F E _ _ _ _ _ P Q _ _ _ h
  exact OAI.PrimeDegreePackets.GaloisIdealCharacter.inertiaDeg_eq_one_of_one_isArithFrobAt F E P Q h
