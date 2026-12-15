import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisGaussPrimePowerCongruences.Congruences

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_p3r3_supercongruences.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisGaussPrimePowerCongruences : (∀ (p : ℕ), p.Prime → ∀ (a : ℤ) (m r : ℕ),
  a ^ (m * p ^ (r + 1)) ≡ a ^ (m * p ^ r) [ZMOD (p : ℤ) ^ (r + 1)]) := by
  intro p hp a m r
  exact Conjectures.EmberEdisonNumberTheory.OeisGaussPrimePowerCongruences.gauss_congruence hp a m r
