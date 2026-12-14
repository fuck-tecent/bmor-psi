import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPattersonGammaStripEstimates.Estimates_GammaInverseGrowth
import Conjectures.EmberEdisonNumberTheory.OaiPattersonGammaStripEstimates.Estimates_GammaQuotientGrowth

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonGammaStripEstimates :
    ((∀ a b : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp (B * (1 + |s.im|) ^ 2)) ∧
    (∀ k a : ℝ, -(1 / 2 : ℝ) < k →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ σ ∈ Set.Icc a (1 / 2 : ℝ), ∀ u : ℝ,
        let s := (σ : ℂ) + (u : ℂ) * Complex.I
        ‖Complex.Gamma (1 - s + (k : ℂ)) / Complex.Gamma (s + (k : ℂ))‖ ≤ C * (1 + |u|) ^ N)) := by
  constructor
  · exact OAI.CubicFirstMoment.gammaInverseFiniteOrder
  · exact OAI.CubicFirstMoment.angularGammaQuotientStripBound_proved
