import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitHermiteCount.Hermite

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/HermiteCount/Basic.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiExplicitHermiteCount : (by
  exact ∀ (A : Type) [Field A] [CharZero A] (N : ℕ),
    let D := NumberField.hermiteTheorem.rankOfDiscrBdd N
    let M := max (Real.sqrt (1 + (NumberField.hermiteTheorem.boundOfDiscBdd N : ℝ) ^ 2)) 1
    let C := ⌈M ^ D * (D.choose (D / 2) : ℝ)⌉₊
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
      haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
      |NumberField.discr K| ≤ (N : ℤ)}.ncard ≤ (2 * C + 1) ^ (D + 1) * D) := by
  intro A _ _ N
  exact NumberField.ncard_setOf_finiteDimensional_abs_discr_le_le (A := A) N
