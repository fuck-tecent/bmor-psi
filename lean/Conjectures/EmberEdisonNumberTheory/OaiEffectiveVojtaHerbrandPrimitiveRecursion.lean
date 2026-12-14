import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms
import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandPrimitiveRecursion.HerbrandSearch_Computability

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandPrimitiveRecursion :
    (∀ (c : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Clock) (φ ψ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm),
      Primrec₂ (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check c φ ψ)) := by
  exact OAI.NumberTheory.EffectiveVojta.HerbrandSearch.HerbrandPrimitiveRecursion.check_primrec
