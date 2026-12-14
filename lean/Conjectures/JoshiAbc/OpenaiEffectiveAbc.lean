import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Conjectures.JoshiAbc.OpenaiEffectiveAbc.Main
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.JoshiAbc.OpenaiEffectiveAbc : (by
  classical
  exact OAI.NumberTheory.ABC.Effective.LogRadicalBound ∧ OAI.NumberTheory.ABC.Effective.EffectiveBound ∧
    ∃ pairs : ℕ × ℕ → List (ℕ × ℕ), Primrec pairs ∧
      ∀ p q : ℕ, 0 < p → 0 < q →
        let δ : ℝ := (p : ℝ) / q
        pairs (p, q) ≠ [] ∧
        (∀ t, t ∈ pairs (p, q) ↔
          OAI.NumberTheory.ABC.Effective.AllowedPair t ∧
            ∀ u, OAI.NumberTheory.ABC.Effective.AllowedPair u → OAI.NumberTheory.ABC.Effective.pairRatio δ u ≤ OAI.NumberTheory.ABC.Effective.pairRatio δ t) ∧
        (∀ t ∈ pairs (p, q), t.1 + t.2 < OAI.NumberTheory.ABC.Effective.cutoff δ)) := by
  have hB : OAI.NumberTheory.ABC.Effective.LogRadicalBound := OAI.NumberTheory.ABC.Effective.log_radical_bound
  exact ⟨hB, OAI.NumberTheory.ABC.Effective.effective_abc, (Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch hB).2⟩
