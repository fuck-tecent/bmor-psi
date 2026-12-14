import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanFiniteTransferCombinatorics.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauDivisorTupleCoefficients : (∀ (m k : ℕ)
      (R : Finset (Fin k → {d : ℕ // d ∈ m.divisors}))
      (w : (Fin k → {d : ℕ // d ∈ m.divisors}) → ℤ),
      (∀ r ∈ R, |w r| ≤ 1) → |∑ r ∈ R, w r| ≤ (m.divisors.card : ℤ) ^ k) := by
  intro m k R w hw
  have hcard : R.card ≤ m.divisors.card ^ k := by
    calc
      R.card ≤ Fintype.card (Fin k → {d : ℕ // d ∈ m.divisors}) := Finset.card_le_univ _
      _ = m.divisors.card ^ k := by simp
  calc
    |∑ r ∈ R, w r| ≤ ∑ r ∈ R, |w r| := Finset.abs_sum_le_sum_abs w R
    _ ≤ ∑ _r ∈ R, (1 : ℤ) := Finset.sum_le_sum hw
    _ = (R.card : ℤ) := by simp
    _ ≤ (m.divisors.card : ℤ) ^ k := by exact_mod_cast hcard
