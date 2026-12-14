import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInitialQuadraticSieve.Ostmann.QuadraticSieveInitial

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieveInitial.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiOstmannInitialQuadraticSieve :
    (by
  classical
  exact ∀ (U N : ℕ) (a : ℕ → ℂ), 0 < U →
    (((Finset.Icc 1 U).filter (fun q => Odd q ∧ Squarefree q)).sum
      (fun q => ‖(Finset.range N).sum (fun n => a n * (jacobiSym (n : ℤ) q : ℂ))‖ ^ 2)) ≤
      32 * ((N : ℝ) + (U : ℝ) ^ 2) * (Finset.range N).sum (fun n => ‖a n‖ ^ 2)) := by
  classical
  intro U N a hU
  simpa only [OAI.Ostmann.QuadraticSieve.oddSquarefreeUpTo] using
    OAI.Ostmann.QuadraticSieve.initial_character_sieve U N a hU
