import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
open scoped NumberField Classical
namespace OAI.PrimeDegreePackets.GaloisIdealCharacter

variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
variable [Algebra F E]

lemma inertiaDeg_eq_one_of_one_isArithFrobAt
    (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 E))
    [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P]
    (h : (1 : (𝓞 E) →ₐ[𝓞 F] (𝓞 E)).IsArithFrobAt Q) :
    Q.inertiaDeg (𝓞 F) = 1 := by
  let : Field ((𝓞 F) ⧸ P) := Ideal.Quotient.field P
  let : Field ((𝓞 E) ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype ((𝓞 F) ⧸ P) := Fintype.ofFinite _
  let : Fintype ((𝓞 E) ⧸ Q) := Fintype.ofFinite _
  rw [Ideal.inertiaDeg_eq_of_isMaximal P Q]
  have he : FiniteField.frobeniusAlgHom ((𝓞 F) ⧸ P) ((𝓞 E) ⧸ Q) = 1 := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx := h.mk_apply x
    simpa only [AlgHom.one_apply, ← Q.over_def P, Nat.card_eq_fintype_card,
      FiniteField.coe_frobeniusAlgHom] using hx.symm
  rw [← FiniteField.orderOf_frobeniusAlgHom ((𝓞 F) ⧸ P) ((𝓞 E) ⧸ Q), he, orderOf_one]

end OAI.PrimeDegreePackets.GaloisIdealCharacter
