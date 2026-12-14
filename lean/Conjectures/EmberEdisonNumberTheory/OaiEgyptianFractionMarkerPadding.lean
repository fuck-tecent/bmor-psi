import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.Defs
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMarkerPadding.MarkerOccurrence
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMarkerPadding.ExactPadding

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMarkerPadding :
    ((∀ m : ℕ, 2 ≤ m → ∃ k : ℕ, k ≤ m + 1 ∧ m ∈ OAI.Problem337.D k) ∧
      (∀ r : ℕ, 3 ≤ r → ∀ n : Fin r → ℕ, OAI.Problem337.IsOneExpansion n →
        ∀ m : ℕ, (∃ i : Fin r, n i = m) → ∃ n' : Fin (r + 1) → ℕ,
          OAI.Problem337.IsOneExpansion n' ∧ ∃ i : Fin (r + 1), n' i = m)) := by
  exact ⟨OAI.Problem337.every_exact_marker_occurs_bounded, OAI.Problem337.exact_marker_padding_proof⟩
