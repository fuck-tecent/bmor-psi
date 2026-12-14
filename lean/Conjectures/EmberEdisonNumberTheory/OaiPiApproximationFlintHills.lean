import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiApproximationFlintHills.Approximation_Exponent
import Conjectures.EmberEdisonNumberTheory.OaiPiApproximationFlintHills.Analysis_FlintConsequence

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiApproximationFlintHills :
    ((∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
        ∀ (p : ℤ) (q : ℕ), Q ≤ q →
          (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) →
      sSup {ν : ℝ | 0 < ν ∧
        Set.Infinite {r : ℚ | 2 ≤ r.den ∧ 0 < |Real.pi - (r : ℝ)| ∧
          |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2 ∧
      Summable (fun n : ℕ =>
        1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2))) := by
  intro h
  exact ⟨OAI.PiExponent.pi_irrationalityExponent_eq_two_of_eventualLowerBound h,
    OAI.PiExponent.flintHills_positive_summable_of_eventual_lower_bound h⟩
