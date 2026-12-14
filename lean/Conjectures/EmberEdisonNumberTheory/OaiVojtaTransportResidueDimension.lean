import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportResidueDimension.Unbounded_LinearForms_TransportPrice_Endpoint

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportResidueDimension :
    (∀ {R I J : Type} [Field R] [Fintype I] [Fintype J] [DecidableEq I]
      (π : Matrix I J R) (F : Matrix J I R), π * F = 1 → Fintype.card I ≤ Fintype.card J) := by
  intro R I J _ _ _ _ π F h
  calc
    Fintype.card I = (π * F).rank := by rw [h, Matrix.rank_one]
    _ ≤ π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card J := Matrix.rank_le_card_width _
