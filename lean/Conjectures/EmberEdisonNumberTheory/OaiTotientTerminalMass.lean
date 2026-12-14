import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiTotientTerminalMass.TotientAsymptotic.TerminalMassSeries

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiTotientTerminalMass :
    (by
  classical
  exact
    ∀ c : ℝ, 0 < c →
      let w : ℕ → ℝ := fun k => Real.exp (10 * (Real.log ((k : ℝ) + 5)) ^ 2 - c * k)
      Summable w ∧ ∀ I : Finset ℕ, Finset.sum I w ≤ tsum w) := by
  intro c hc w
  exact ⟨OAI.TotientAsymptotic.summable_terminalMassWeight hc,
    OAI.TotientAsymptotic.finite_terminal_mass_bound hc⟩
