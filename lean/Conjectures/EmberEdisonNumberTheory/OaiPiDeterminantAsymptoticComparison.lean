import Conjectures.EmberEdisonNumberTheory.OaiPiApproximationFlintHills.Statement
import Conjectures.EmberEdisonNumberTheory.OaiPiDeterminantAsymptoticComparison.Approximation_InterpolationConsequence

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiDeterminantAsymptoticComparison :
    (∀ (ν θ x E₁ E₂ C : ℝ) (b d e c : ℕ → ℝ),
      1 < ν → E₁ + E₂ < ν * (x - θ) - (1 - θ) → 1 + E₁ + E₂ < C →
      Filter.Tendsto e Filter.atTop (nhds 0) →
      Filter.Tendsto c Filter.atTop (nhds C) →
      Filter.Eventually (fun n => 0 ≤ b n) Filter.atTop →
      Filter.Eventually (fun n => b n ≤ θ) Filter.atTop →
      Filter.Eventually (fun n => -(1 - b n) - E₁ ≤ d n) Filter.atTop →
      Filter.Eventually (fun n => d n ≤ E₂ + e n + max (-c n) (-ν * (x - b n)))
        Filter.atTop → False) := by
  intro ν θ x E₁ E₂ C b d e c hν hgap hC he hc hb₀ hb hl hu
  exact OAI.PiExponent.asymptotic_determinant_bounds_inconsistent
    ν θ x E₁ E₂ C b d e c hν hgap hC he hc hb₀ hb hl hu
