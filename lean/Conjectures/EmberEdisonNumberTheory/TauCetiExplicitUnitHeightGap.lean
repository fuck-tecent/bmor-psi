import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiExplicitUnitHeightGap.UnitHeight

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/EffectiveBounds/UnitHeight.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiExplicitUnitHeightGap : (by
  exact
    let C := fun d : ℕ => ∑ k ∈ Finset.range (d + 1), k * (2 * 4 ^ k + 1) ^ k
    ∀ (K : Type) [Field K] [NumberField K] (x : K), IsIntegral ℤ x → x ≠ 0 →
      ¬ IsOfFinOrder x → Real.log 2 / ((C (Module.finrank ℚ K) : ℝ) + 1) ≤ Height.logHeight₁ x) := by
  intro C K _ _ x hx hx₀ hxord
  exact Goldbach.TauCeti.explicit_logHeight₁_gap hx hx₀ hxord
