import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsFrobeniusOrder.FrobeniusOrder

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsFrobeniusOrder :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      [Algebra F E] [IsGalois F E] (P : Ideal (NumberField.RingOfIntegers F))
      (Q : Ideal (NumberField.RingOfIntegers E)) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P]
      [Algebra.IsUnramifiedAt (NumberField.RingOfIntegers F) Q] (σ : E ≃ₐ[F] E),
      IsArithFrobAt (NumberField.RingOfIntegers F) σ Q → orderOf σ = Q.inertiaDeg (NumberField.RingOfIntegers F)) := by
  intro F E _ _ _ _ _ _ P Q _ _ _ _ σ hσ
  have h := OAI.PrimeDegreePackets.GaloisIdealCharacter.orderOf_eq_inertiaDeg_of_isArithFrobAt
    F E P Q σ hσ
  exact h
