import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPattersonHeckeLogSavings.Estimates_FixedAngularHecke

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonHeckeLogSavings :
    ((∀ c K A D : ℝ, 0 < c → 0 < K → Filter.Eventually
        (fun x : ℝ => ∀ Q : ℝ, 1 ≤ Q → Q ≤ K * (Real.log x) ^ A →
          x * (Real.log (x * Q)) ^ 4 *
            Real.exp (-c * Real.log x / (Real.log Q + Real.sqrt (Real.log x))) ≤
          16 * x / (Real.log x) ^ D) Filter.atTop) ∧
      (∀ D : ℝ, Filter.Eventually
        (fun x : ℝ => Real.sqrt x * (Real.log x) ^ 2 ≤ x / (Real.log x) ^ D) Filter.atTop)) := by
  refine ⟨?_, OAI.CubicFirstMoment.sqrt_logSq_logSaving⟩
  intro c K A D hc hK
  exact OAI.CubicFirstMoment.heckeExponentialError_logSaving hc hK
