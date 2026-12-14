import Conjectures.EmberEdisonNumberTheory.OaiPiDeterminantAsymptoticComparison.Approximation_InterpolationConsequence

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiInterpolationConsequence :
    (OAI.PiExponent.DeterminantContradiction.GlobalInterpolationStatement →
      ((∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
        ∀ p q : ℤ, Q ≤ q →
          (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) ∧
      sSup {ν : ℝ | 0 < ν ∧
        Set.Infinite {r : ℚ | 2 ≤ r.den ∧
          0 < |Real.pi - (r : ℝ)| ∧
          |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2 ∧
      Summable (fun n : ℕ =>
        1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2)))) := by
  intro h
  have hlower := OAI.PiExponent.piEventualLowerBound_of_globalInterpolation h
  exact ⟨(OAI.PiExponent.eventualLowerBound_iff_integer Real.pi).mp hlower,
    OAI.PiExponent.pi_irrationalityExponent_of_globalInterpolation h,
    OAI.PiExponent.flintHills_of_globalInterpolation h⟩
