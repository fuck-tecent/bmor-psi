import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_Quotation
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

 
def test (M : ManySortedModel C) (Bad : C → I → O → Prop) (i : I) (o : O) : Prop :=
  M.fn (Fam.arr (.quote I) (Fam.arr (.quote O) (.prop))) (Tag.atom 47447483829904575266484193) Bad (M.quote i) (M.quote o)

 









structure Request (P : I → Prop) (Bad : C → I → O → Prop) where
  U : ManySortedModel C → Prop
  evt : Event U
  ready : ∀ i, P i → ∃ E : Set O,
    (∀ M, U M → ¬∀ o ∈ E, M.test Bad i o) ∧
    (∀ a ∈ E, ∀ b ∈ E, ∃ t ∈ E,
      ∀ M, U M → M.test Bad i t → M.test Bad i a ∧ M.test Bad i b)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
