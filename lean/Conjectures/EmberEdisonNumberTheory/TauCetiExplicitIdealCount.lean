import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitIdealCount.IdealCount

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/IdealCount/Basic.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiExplicitIdealCount : (∀ (K : Type) [Field K] [NumberField K] (N : ℕ),
      {I : Ideal (NumberField.RingOfIntegers K) | I ≠ ⊥ ∧ Ideal.absNorm I ≤ N}.ncard ≤
        N ^ 2 * 2 ^ Module.finrank ℚ K) := by
  intro K _ _ N
  exact NumberField.ncard_ideal_absNorm_le_nat K N
