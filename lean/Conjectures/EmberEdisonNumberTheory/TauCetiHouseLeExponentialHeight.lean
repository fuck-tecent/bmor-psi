import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiHouseLeExponentialHeight.House

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Height/House.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiHouseLeExponentialHeight : (∀ (K : Type) [Field K] [NumberField K] (x : K),
      NumberField.house x ≤ Real.exp (Height.logHeight₁ x)) := by
  intro K _ _ x
  exact Goldbach.TauCeti.house_le_exp_logHeight₁ x
