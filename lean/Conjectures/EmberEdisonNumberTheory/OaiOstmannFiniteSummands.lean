import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteSummands.Ostmann.FiniteSummands

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/FiniteSummands.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteSummands :
    (∀ A B : Set ℕ, A.Nontrivial → B.Nontrivial →
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((∃ a ∈ A, ∃ b ∈ B, a + b = n) ↔ Nat.Prime n)) →
      A.Infinite ∧ B.Infinite) := by
  intro A B hA hB h
  apply OAI.Ostmann.infinite_summands hA hB
  simpa only [OAI.Ostmann.EventuallyPrimeSumset, OAI.Ostmann.mem_sumset] using h
