import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisDfaInclusion.Inclusion

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026b/carryless_automata.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisDfaInclusion : (∀ {α σ τ : Type} [Fintype σ] [Fintype τ] (M : DFA α σ) (N : DFA α τ),
    (∀ x : List α, x ∈ M.accepts → x ∈ N.accepts) ↔
      ∃ S : Finset (σ × τ), (M.start, N.start) ∈ S ∧
        (∀ p ∈ S, ∀ a : α, (M.step p.1 a, N.step p.2 a) ∈ S) ∧
        (∀ p ∈ S, p.1 ∈ M.accept → p.2 ∈ N.accept)) := by
  intro α σ τ _ _ M N
  exact Conjectures.EmberEdisonNumberTheory.OeisDfaInclusion.accepts_subset_iff_exists_finset M N
