import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.Defs
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionExpansionBox.DenominatorBound
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionLeastMissingDenominator.MissingSemantics

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionLeastMissingDenominator :
    (∀ k : ℕ, (OAI.Problem337.D k).Finite ∧
      2 ≤ OAI.Problem337.v k ∧ OAI.Problem337.v k ∉ OAI.Problem337.D k ∧
      (∀ m : ℕ, 2 ≤ m → m < OAI.Problem337.v k → m ∈ OAI.Problem337.D k) ∧
      (1 ≤ k → OAI.Problem337.v k ≤ 1 + k ^ (2 ^ (k - 1)))) := by
  intro k
  obtain ⟨hf, _, hv, hnot, hmin, hmax⟩ :=
    OAI.Problem337.missing_denominator_semantics_of_bound
      (fun _ n hn => OAI.Problem337.one_expansion_denominator_bound n hn) k
  exact ⟨hf, hv, hnot, hmin, hmax⟩
