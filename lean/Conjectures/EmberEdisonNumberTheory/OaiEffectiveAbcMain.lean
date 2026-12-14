import Mathlib
import Conjectures.JoshiAbc.OpenaiEffectiveAbc.Main

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcMain :
    (OAI.NumberTheory.ABC.Effective.LogRadicalBound ∧ OAI.NumberTheory.ABC.Effective.EffectiveBound) := by
  exact ⟨OAI.NumberTheory.ABC.Effective.log_radical_bound, OAI.NumberTheory.ABC.Effective.effective_abc⟩
