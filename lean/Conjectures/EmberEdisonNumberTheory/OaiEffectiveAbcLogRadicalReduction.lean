import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.Statement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Criterion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLogRadicalReduction.Rational.Deduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Rational/Deduction.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLogRadicalReduction : (by
  classical
  exact OAI.NumberTheory.ABC.Effective.Line.Nonvanishing → OAI.NumberTheory.ABC.Effective.Criterion → OAI.NumberTheory.ABC.Effective.LogRadicalBound) := by
  exact OAI.NumberTheory.ABC.Effective.Rational.log_radical_bound_of_nonvanishing
