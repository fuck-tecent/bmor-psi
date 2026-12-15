import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.Arithmetic
import Conjectures.EmberEdisonNumberTheory.OeisXorProducts.Automaton

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026b/carryless_automata.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisXorProducts : (∀ a b c : ℕ,
    ∃ M : DFA Bool (Option (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))),
      ∀ word : List Bool, word ∈ M.accepts ↔
        Nat.xor (a * Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.bitsValue word) (b * Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.bitsValue word) =
          c * Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.bitsValue word) := by
  intro a b c
  exact ⟨Conjectures.EmberEdisonNumberTheory.OeisXorProducts.xorAutomaton a b c, Conjectures.EmberEdisonNumberTheory.OeisXorProducts.xorAutomaton_accepts a b c⟩
