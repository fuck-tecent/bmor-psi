import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Criterion
import Conjectures.JoshiAbc.OpenaiAbcOneTarget.OneTarget

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/OneTarget.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.JoshiAbc.OpenaiAbcOneTarget : (by
  classical
  exact OAI.NumberTheory.ABC.Effective.Criterion) := by
  exact OAI.NumberTheory.ABC.Effective.one_target
