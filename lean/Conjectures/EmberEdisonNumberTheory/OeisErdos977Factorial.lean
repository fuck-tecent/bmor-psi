import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants
import Conjectures.EmberEdisonNumberTheory.OeisErdos977Factorial.Erdos977

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Erdos977.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos977Factorial : (Filter.Tendsto (fun n : ℕ =>
      (((n.factorial + 1).primeFactorsList.getLastI : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop Filter.atTop) := by
  have h := Erdos977FromAlpoge.erdos_977_factorial_of_weak OpenAIAbcBridge.platformWeakStatement
  refine h.congr fun n => ?_
  simp [Nat.maxPrimeFacFC, Nat.factorial_ne_zero]
