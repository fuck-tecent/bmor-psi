import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldComposition.Fold.Encoding
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldBoxExpansion.Fold.ExpansionBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldElementaryMove.Fold.ElementaryMove

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/ElementaryMove.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldElementaryMove : (by
  classical
  exact ∀ {p : OAI.NumberTheory.ABC.Effective.Params} {P : OAI.NumberTheory.ABC.Decoder.PacketSys (OAI.NumberTheory.ABC.Decoder.G p.s ℤ)} {L : ℝ}
      (b : OAI.NumberTheory.ABC.Effective.Fold.Pad p P L), P.Strong p.σ.a p.q → OAI.NumberTheory.ABC.Effective.Fold.CanMove p b.routing) := by
  intro p P L b strong
  exact OAI.NumberTheory.ABC.Effective.Fold.Pad.canMove b strong
