import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionExpansionBox.DenominatorBound
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionExpansionBox.FiniteBox

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionExpansionBox :
    (∀ k : ℕ, let S := {n : Fin k → ℕ | (∀ i, 1 ≤ n i) ∧ StrictMono n ∧
      Finset.univ.sum (fun i => (1 : ℚ) / (n i : ℚ)) = 1}
      S.Finite ∧ S.ncard ≤ k ^ (2 ^ k - 1) ∧
      ∀ n ∈ S, ∀ i : Fin k, n i ≤ k ^ (2 ^ i.val)) := by
  intro k
  change (OAI.Problem337.OneExpansions k).Finite ∧
    OAI.Problem337.F k ≤ k ^ (2 ^ k - 1) ∧
    ∀ n, OAI.Problem337.IsOneExpansion n → ∀ i : Fin k, n i ≤ k ^ (2 ^ i.val)
  obtain ⟨hf, hn⟩ := OAI.Problem337.finite_ncard_le_egyptian_box k
    (OAI.Problem337.OneExpansions k) (fun n hn => hn.1)
    (fun n hn => OAI.Problem337.one_expansion_denominator_bound n hn)
  exact ⟨hf, hn, OAI.Problem337.one_expansion_denominator_bound⟩
