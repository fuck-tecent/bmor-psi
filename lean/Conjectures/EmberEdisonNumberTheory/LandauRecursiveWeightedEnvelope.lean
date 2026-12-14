import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedEnvelope.WeightedEnvelope

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedEnvelope : (by
  exact ∀ (xs : List Landau.WeightedInterval) (envelope : ℝ → ℝ)
    (den current : ℕ) (ends : List ℕ),
    0 < den → 0 < current → List.Pairwise (fun left right : ℕ => left ≤ right) (current :: ends) →
    IntervalIntegrable envelope MeasureTheory.volume
      ((current : ℝ) / den) ((ends.getLastD current : ℝ) / den) →
    (∀ point ∈ Set.Icc ((current : ℝ) / den) ((ends.getLastD current : ℝ) / den),
      0 ≤ envelope point) →
    (∀ weighted ∈ xs, ∀ point ∈
      Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
      ((weighted.weight : ℝ) / Landau.scale) * (point ^ 2)⁻¹ ≤ envelope point) →
    ((Landau.weightedSegmentsLower xs den current ends : ℕ) : ℝ) / Landau.scale ≤
      ∫ point in ((current : ℝ) / den)..((ends.getLastD current : ℝ) / den), envelope point) := by
  simpa only [Landau.Port.lastEndpoint_eq_getLastD, Landau.Port.weightedIntervalDensity]
    using Landau.Port.weightedSegmentsLower_le_integral
