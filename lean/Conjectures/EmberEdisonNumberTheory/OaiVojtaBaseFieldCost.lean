import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost.Unbounded_RamificationMean

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost :
    (∀ (F : Type) [Field F] [NumberField F] (u : ℝ), 0 ≤ u →
      1 ≤ (Module.finrank ℚ F : ℝ) ^ u *
        (1 + Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F)) := by
  intro F _ _ u hu
  exact OAI.NumberTheory.Vojta.Unbounded.one_le_cost F hu
