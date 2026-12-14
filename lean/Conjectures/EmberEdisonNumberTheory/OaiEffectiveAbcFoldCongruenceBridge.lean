import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Params
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.Padding
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldCongruenceBridge.Fold.CongruenceBridge

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldCongruenceBridge : (by
  classical
  exact ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (P : OAI.NumberTheory.ABC.Decoder.PacketSys (OAI.NumberTheory.ABC.Decoder.G p.s ℤ)),
    P.Strong p.σ.a p.q → ∀ {L : ℝ}, p.X ^ 100 ≤ L → L ≤ p.X ^ 101 →
      Nonempty (OAI.NumberTheory.ABC.Effective.Fold.Pad p P L)) := by
  intro p P strong L hlo hhi
  exact OAI.NumberTheory.ABC.Effective.Fold.exists_pad p P strong hlo hhi
