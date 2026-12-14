import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds.NumberTheory_EffectiveBounds_Discriminant_Basic

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/Discriminant/Basic.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiEffectiveDiscriminantBounds : ((∀ (K : Type) [Field K] [NumberField K]
        (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K),
        (∀ i, IsIntegral ℤ (b i)) →
        |(NumberField.discr K : ℚ)| ≤ |Algebra.discr ℚ (b : ι → K)|) ∧
      (∀ (K : Type) [Field K] [NumberField K] (x : K) (a : ℤ),
        Module.finrank ℚ K = 2 → x ^ 2 = algebraMap ℤ K a →
        x ∉ Set.range (algebraMap ℚ K) → |NumberField.discr K| ≤ 4 * |a|)) := by
  constructor
  · intro K _ _ ι _ _ b h
    exact NumberField.abs_discr_le_of_basis_isIntegral b h
  · intro K _ _ x a hd ha hx
    exact NumberField.abs_discr_le_int_of_sq_intCast hd ha hx
