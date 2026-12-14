import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiClassNumberTimesUnitSquareIndex.UnitIndex

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/ClassNumber/Basic.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiClassNumberTimesUnitSquareIndex : (∀ (K : Type) [Field K] [NumberField K],
    NumberField.classNumber K * (Subgroup.square (NumberField.RingOfIntegers K)ˣ).index ≤
      (NumberField.discr K).natAbs * 8 ^ Module.finrank ℚ K) := by
  intro K _ _
  exact NumberField.classNumber_mul_units_sq_index_le K
