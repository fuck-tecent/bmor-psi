import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part075Target
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.Nonvanishing

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/Nonvanishing.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing : (by
  classical
  exact
    ∀ {ε : ℝ} {s T : ℕ} [NeZero s], 0 < ε → ε ≤ 1 / 100 →
      40 ≤ ε * Real.log s → 2 ≤ s → s ^ 6 + 2 ≤ T →
      Filter.Eventually (fun p : ℕ =>
        ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
          (c : Fin 3 → Matrix (Fin 2) (Fin 2) (OAI.NumberTheory.ABC.Witt.W p s K)),
          (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (OAI.NumberTheory.ABC.Witt.W p s K), c i * d = 1) →
          ∀ x y : OAI.NumberTheory.ABC.Witt.W p s K, OAI.NumberTheory.ABC.Witt.W.base y ≠ 0 →
          (∀ i, OAI.NumberTheory.ABC.Witt.W.base (c i 0 1) - OAI.NumberTheory.ABC.Witt.W.base x / OAI.NumberTheory.ABC.Witt.W.base y * OAI.NumberTheory.ABC.Witt.W.base (c i 1 1) ≠ 0) →
          ∃ f, OAI.NumberTheory.ABC.Vanishing.TargetGood ε (T * (p : ℝ) ^ (s - 1)) c f ∧ OAI.NumberTheory.ABC.Witt.waeval ![x, y] f ≠ 0)
        Filter.atTop) := by
  exact OAI.NumberTheory.ABC.Effective.Line.nonvanishing
