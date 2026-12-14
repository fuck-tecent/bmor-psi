import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitIdealCount
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveClassNumber.Minkowski

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/ClassNumber/Basic.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveClassNumber : (∀ (K : Type) [Field K] [NumberField K],
      (NumberField.classNumber K : ℝ) ≤
        |(NumberField.discr K : ℝ)| * 4 ^ Module.finrank ℚ K) := by
  intro K _ _
  exact NumberField.classNumber_le_bound K
