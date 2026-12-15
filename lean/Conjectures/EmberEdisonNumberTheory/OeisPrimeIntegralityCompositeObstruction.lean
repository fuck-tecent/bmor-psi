import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCompositeObstruction.PrimeIntegralityObstruction

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityCompositeObstruction : (∀ p : ℕ, 2 ≤ p → ¬ p.Prime →
  (¬ p.minFac.factorial ∣ Finset.prod (Finset.range p.minFac) (fun i => 1 + i * p)) ∧
  p.minFac - 1 ≤ p - 2) := by
  intro p hp hnp
  exact PrimeIntegralityObstruction.composite_obstruction hp hnp
