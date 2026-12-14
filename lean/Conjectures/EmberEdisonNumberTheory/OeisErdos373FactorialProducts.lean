import Mathlib
import Conjectures.Goldbach.OaiDec12B02Abc
import Conjectures.EmberEdisonNumberTheory.OeisErdos373FactorialProducts.Main

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Unconditional373.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos373FactorialProducts : ({p : ℕ × List ℕ | p.1.factorial = (p.2.map Nat.factorial).prod ∧
      p.2.Pairwise (fun a b => b ≤ a) ∧ p.2.headI < p.1 - 1 ∧
      ∀ a ∈ p.2, 1 < a}.Finite) := by
  exact Erdos373Abc.finite_of_abc Conjectures.Goldbach.OaiDec12B02Abc
