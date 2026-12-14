import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRamificationChargeNonnegative.Unbounded_FieldTerms

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaRamificationChargeNonnegative :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    0 ≤ (finsum fun w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E) =>
      ((w.asIdeal.ramificationIdx (NumberField.RingOfIntegers F) : ℝ) - 1) *
        Real.log w.asIdeal.absNorm) / Module.finrank ℚ E) := by
  intro F E _ _ _ _ _
  exact OAI.NumberTheory.Vojta.Unbounded.charge_nonneg F E
