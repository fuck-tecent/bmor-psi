import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026b/carryless_automata.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic : (∀ (k m w : ℕ), m < 2 ^ w →
    ∃ M : DFA Bool (Option (Fin (k + 1) × Fin (2 ^ w))),
      ∀ word : List Bool, word ∈ M.accepts ↔
        k * (word.foldr (fun b n => (if b then 1 else 0) + 2 * n) 0) =
          word.foldr (fun b n => Nat.xor (if b then m else 0) (Nat.shiftLeft n 1)) 0) := by
  intro k m w hm
  refine ⟨Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.sAutomaton k m w hm, ?_⟩
  intro word
  rw [Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.sAutomaton_accepts]
  have hvalue : Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.bitsValue word =
      word.foldr (fun b n => (if b then 1 else 0) + 2 * n) 0 := by
    induction word with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.bitsValue, Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.bitNat, ih]
  have hcarry : Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.carrylessBits m word =
      word.foldr (fun b n => Nat.xor (if b then m else 0) (Nat.shiftLeft n 1)) 0 := by
    clear hvalue
    induction word with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.carrylessBits, Conjectures.EmberEdisonNumberTheory.OeisCarrylessArithmetic.bitMask, ih]
  rw [hvalue, hcarry]
