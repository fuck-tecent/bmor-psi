import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_fractional_factorials.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaCosetLatticeCount : (∀ α β : ℝ,
  (Finset.Icc (Int.ceil (-α)) (Int.floor (β - α))).card =
    (Int.floor (β - α) + Int.floor α + 1).toNat) := by
  intro α β
  rw [Int.card_Icc, Int.ceil_neg]
  congr 1
  ring
