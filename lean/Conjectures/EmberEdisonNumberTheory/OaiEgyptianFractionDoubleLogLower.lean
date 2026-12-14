import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.Defs
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogLower.MainLowerVerified

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogLower :
    (∀ b : ℕ, 2 ≤ b →
      (1 / 2 : ℝ) * Real.log (Real.log (b : ℝ)) ≤ (OAI.Problem337.maxEgyptianLength b : ℝ)) := by
  exact OAI.Problem337.main_double_log_lower_bound
