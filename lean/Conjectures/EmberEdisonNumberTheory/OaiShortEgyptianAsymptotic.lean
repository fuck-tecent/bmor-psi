import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianFourier
import Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianAsymptotic.ShortEgyptian.Main

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI math release and its contributors.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ShortEgyptian/Main.lean
-/

open scoped BigOperators

theorem Conjectures.EmberEdisonNumberTheory.OaiShortEgyptianAsymptotic :
    ((∀ a b : ℕ, 1 ≤ a → a < b → ∃ ns : List ℕ, OAI.ShortEgyptian.IsExpansion a b ns) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        c₁ * Real.log (Real.log (b : ℝ)) ≤ (OAI.ShortEgyptian.maxMinLength b : ℝ) ∧
        (OAI.ShortEgyptian.maxMinLength b : ℝ) ≤ c₂ * Real.log (Real.log (b : ℝ))) := by
  exact OAI.ShortEgyptian.main
