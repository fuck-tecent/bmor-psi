import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.Complete

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAIOstmann.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Complete.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach : (∀ A B : Set ℕ, A.Nontrivial → B.Nontrivial →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬ ((∃ a ∈ A, ∃ b ∈ B, a + b = n) ↔ Nat.Prime n)) := by
  classical
  intro A B hA hB N
  by_contra h
  have eventuallyCorrect : OAI.Ostmann.EventuallyPrimeSumset A B := by
    refine ⟨N, fun n hn => ?_⟩
    rw [OAI.Ostmann.mem_sumset]
    exact Classical.byContradiction (fun bad => h ⟨n, hn, bad⟩)
  exact OAI.Ostmann.inverseGoldbach A B hA hB
    ((OAI.Ostmann.finite_symmDiff_iff A B).mpr eventuallyCorrect)
