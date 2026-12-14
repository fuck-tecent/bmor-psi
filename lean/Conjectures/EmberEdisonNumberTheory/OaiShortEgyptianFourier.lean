import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianLowerBound
import Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianFourier.ShortEgyptian.FiniteFourier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI math release and its contributors.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ShortEgyptian/FiniteFourier.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianFourier :
    (∀ (q : ℕ) [NeZero q] (c : (ZMod q)ˣ) (α β : ZMod q → ℂ),
      ‖∑ x : ZMod q, ∑ y : ZMod q, α x * β y * ZMod.stdAddChar ((c : ZMod q) * x * y)‖ ^ 2 ≤
        (q : ℝ) * (∑ x : ZMod q, ‖α x‖ ^ 2) * ∑ y : ZMod q, ‖β y‖ ^ 2) := by
  intro q _ c α β
  exact OAI.ShortEgyptian.bilinear_character_unit_sq_bound c α β
