import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisLandauFactorialRatio.FactorialRatio

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_fractional_factorials.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisLandauFactorialRatio : (∀ (A B : List ℕ), A.sum = B.sum →
  (∀ (q m : ℕ), 0 < q → m < q →
    (B.map (fun c => c * m / q)).sum ≤ (A.map (fun c => c * m / q)).sum) →
  ∀ n : ℕ, (B.map (fun c => (c * n).factorial)).prod ∣ (A.map (fun c => (c * n).factorial)).prod) := by
  intro A B hbal h n
  exact FactorialRatio.dvd_list_prod_factorial_of_balanced A B hbal h n
