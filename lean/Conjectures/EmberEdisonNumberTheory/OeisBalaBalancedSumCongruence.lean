import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisBalaBalancedSumCongruence.BalancedSum

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_p3r3_supercongruences.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaBalancedSumCongruence : ((∀ (ι : Type) (s : Finset ι) (m n t : ℤ) (e w x₀ x₁ x₂ : ι → ℤ),
  m ∣ t → (∑ i ∈ s, e i * w i * x₀ i) = 0 →
  (∀ i ∈ s, Int.ModEq n (x₁ i) (x₀ i)) →
  (∀ i ∈ s, Int.ModEq (m * n) (x₂ i - x₁ i) (t * w i * x₁ i)) →
  Int.ModEq (m * n) (∑ i ∈ s, e i * x₂ i) (∑ i ∈ s, e i * x₁ i)) ∧
(∀ m k : ℕ, k ≤ m →
  (m + 2).choose (k + 1) * (k + 1) * (m - k + 1) =
    (m + 2) * (m + 1) * m.choose k)) := by
  constructor
  · intro ι s m n t e w x₀ x₁ x₂ ht hb h₁ h₂
    exact BalancedSum.balanced_sum_congr s m n t e w x₀ x₁ x₂ ht hb h₁ h₂
  · exact BalancedSum.choose_balance
