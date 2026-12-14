import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.EgyptianExistence
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.LengthBasic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength :
    (∀ a b : ℕ, 1 ≤ a → a < b →
      ∃ k : ℕ,
        (∃ n : Fin k → ℕ, (∀ i, 2 ≤ n i) ∧ StrictMono n ∧
          Finset.univ.sum (fun i => (1 : ℚ) / (n i : ℚ)) = (a : ℚ) / (b : ℚ)) ∧
        (∀ j : ℕ, (∃ n : Fin j → ℕ, (∀ i, 2 ≤ n i) ∧ StrictMono n ∧
          Finset.univ.sum (fun i => (1 : ℚ) / (n i : ℚ)) = (a : ℚ) / (b : ℚ)) → k ≤ j)) := by
  intro a b ha hab
  refine ⟨OAI.Problem337.egyptianLength a b, ?_, ?_⟩
  · exact OAI.Problem337.egyptianLength_attained_of_exists
      (OAI.Problem337.exists_strict_unit_fraction_sum a b ha hab)
  · intro j hj
    exact OAI.Problem337.egyptianLength_le_of_expansion hj
