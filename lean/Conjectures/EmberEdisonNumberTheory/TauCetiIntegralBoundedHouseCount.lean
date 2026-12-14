import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiIntegralBoundedHouseCount.Counting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Height/Counting.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiIntegralBoundedHouseCount : (by
  exact
    ∀ (K : Type) [Field K] [NumberField K] (d : ℕ),
      let S := {x : K | IsIntegral ℤ x ∧ (minpoly ℚ x).natDegree ≤ d ∧ NumberField.house x ≤ 2}
      S.Finite ∧ S.ncard ≤ ∑ k ∈ Finset.range (d + 1), k * (2 * 4 ^ k + 1) ^ k) := by
  intro K _ _ d
  exact Goldbach.TauCeti.bounded_house_count K d
