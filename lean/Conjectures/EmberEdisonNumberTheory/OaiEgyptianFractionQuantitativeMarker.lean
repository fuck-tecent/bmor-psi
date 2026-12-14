import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.Defs
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker.CompositeSupplyFinal

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker :
    (∀ ε : ℝ, 0 < ε → ∃ mε : ℕ, 2 ≤ mε ∧
      ∀ m : ℕ, mε ≤ m → ∃ k : ℕ, ∃ n : Fin k → ℕ,
        OAI.Problem337.IsOneExpansion n ∧
        (∃ i : Fin k, n i = m) ∧
        (k : ℝ) ≤ (257 / Real.log 2 + ε) * Real.log (Real.log (m : ℝ))) := by
  exact OAI.Problem337.CompositeSupply.quantitative_marked_length
