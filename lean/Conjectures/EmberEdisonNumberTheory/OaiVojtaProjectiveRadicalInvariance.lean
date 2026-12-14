import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical
import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveRadicalInvariance.Unbounded_RadicalProperties

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveRadicalInvariance :
    (∀ {ι E : Type} [Finite ι] [Field E] [NumberField E] (a : ι → E) {t : E},
      t ≠ 0 → OAI.NumberTheory.Vojta.Unbounded.tupleHeight (t • a) = OAI.NumberTheory.Vojta.Unbounded.tupleHeight a ∧
        OAI.NumberTheory.Vojta.Unbounded.radical (t • a) = OAI.NumberTheory.Vojta.Unbounded.radical a) := by
  intro ι E _ _ _ a t ht
  exact ⟨OAI.NumberTheory.Vojta.Unbounded.tupleHeight_smul a ht, OAI.NumberTheory.Vojta.Unbounded.radical_smul a ht⟩
