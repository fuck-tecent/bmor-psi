import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Rational.ParameterChoice
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Criterion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Rational/ParameterChoice.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters : (by
  classical
  exact ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ s k : ℕ, 10 ^ 10 ≤ s ∧ 40 ≤ η / 100 * Real.log s ∧
      s ^ 7 ≤ OAI.NumberTheory.ABC.Effective.wittLength η ∧ (∃ l : ℕ, k = 2 ^ l) ∧
      Real.exp ((s : ℝ) ^ 300) ≤ k ∧ k ^ 10001 ≤ OAI.NumberTheory.ABC.Effective.digitCount η) := by
  intro η hpos hle
  obtain ⟨s, hs, hlog, hlength⟩ := OAI.NumberTheory.ABC.Effective.Rational.cutoff_witt_length_exists hpos hle
  obtain ⟨k, hk, hexp, hdigit⟩ := OAI.NumberTheory.ABC.Effective.Rational.cutoff_digit_scale_exists hs hlength
  exact ⟨s, k, hs, hlog, hlength, hk, hexp, hdigit⟩
