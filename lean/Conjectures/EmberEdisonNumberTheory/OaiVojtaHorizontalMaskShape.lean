import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape.Unbounded_LinearForms_HorizontalPacket_Curves
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape.Unbounded_LinearForms_HorizontalPacket_Coordinates
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape.Unbounded_LinearForms_HorizontalPacket_Robustness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape :
    (∀ (d s : ℕ) [NeZero d] (f : Fin (d + 1) → Fin (s + 1)),
      Monotone f → Function.Surjective f →
      s ≤ d ∧ ((f (Fin.last d)).val - (f 0).val = s) ∧
        ∀ i : Fin d, (f i.succ).val - (f i.castSucc).val ≤ 1) := by
  intro d s _ f hf hs
  let B : OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Shape d s := ⟨f, hf, hs⟩
  refine ⟨B.le, ?_, B.jump_simple⟩
  simpa only [OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Shape.jump, OAI.NumberTheory.ABC.Decoder.Root.top_i, OAI.NumberTheory.ABC.Decoder.Root.top_j, B] using B.jump_top
