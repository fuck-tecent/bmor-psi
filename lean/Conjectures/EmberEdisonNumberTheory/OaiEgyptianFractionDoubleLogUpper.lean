import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.Defs
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.RawDensityExistence
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.RawDensityUpper

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper :
    (∃ c : ℝ, 0 < c ∧ ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
      (OAI.Problem337.maxEgyptianLength b : ℝ) ≤ c * Real.log (Real.log (b : ℝ))) := by
  obtain ⟨DM, L, a, K, r, hDM, hL, ha, hK, hr, hKr, hsupply⟩ :=
    OAI.Problem337.exists_raw_density_supply
  exact OAI.Problem337.main_upper_of_raw_density_supply DM L a K r hDM hL ha hK hr hKr hsupply
