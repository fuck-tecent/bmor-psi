import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch.EffectiveBound
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch.OptimalSearch

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/OptimalSearch.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch : (by
  classical
  exact
    OAI.NumberTheory.ABC.Effective.LogRadicalBound →
      OAI.NumberTheory.ABC.Effective.EffectiveBound ∧
      ∃ pairs : ℕ × ℕ → List (ℕ × ℕ), Primrec pairs ∧
        ∀ p q : ℕ, 0 < p → 0 < q →
          let δ : ℝ := (p : ℝ) / q
          pairs (p, q) ≠ [] ∧
          (∀ t, t ∈ pairs (p, q) ↔
            OAI.NumberTheory.ABC.Effective.AllowedPair t ∧
              ∀ u, OAI.NumberTheory.ABC.Effective.AllowedPair u → OAI.NumberTheory.ABC.Effective.pairRatio δ u ≤ OAI.NumberTheory.ABC.Effective.pairRatio δ t) ∧
          (∀ t ∈ pairs (p, q), t.1 + t.2 < OAI.NumberTheory.ABC.Effective.cutoff δ)) := by
  intro h
  exact ⟨OAI.NumberTheory.ABC.Effective.effective_abc_of_log_radical_bound h,
    OAI.NumberTheory.ABC.Effective.optimal_primitive_search_of_log_radical_bound h⟩
