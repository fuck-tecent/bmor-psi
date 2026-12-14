import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveReciprocalDomain.WeightedReciprocalDomain

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveReciprocalDomain : (∀ (xs : List Landau.WeightedInterval) (envelope : ℝ → ℝ)
    (den domainLo domainHi : ℕ),
    0 < den → 0 < domainLo → domainLo ≤ domainHi →
    (∀ weighted ∈ xs, domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
      weighted.hi ≤ domainHi) →
    IntervalIntegrable envelope MeasureTheory.volume
      ((domainLo : ℝ) / den) ((domainHi : ℝ) / den) →
    (∀ point ∈ Set.Icc ((domainLo : ℝ) / den) ((domainHi : ℝ) / den),
      0 ≤ envelope point) →
    (∀ weighted ∈ xs, ∀ point ∈
      Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
      ((weighted.weight : ℝ) / Landau.scale) * (point ^ 2)⁻¹ ≤ envelope point) →
    ((Landau.weightedReciprocalLower xs den : ℕ) : ℝ) / Landau.scale ≤
      ∫ point in ((domainLo : ℝ) / den)..((domainHi : ℝ) / den), envelope point) := by
  simpa only [Landau.Port.weightedIntervalDensity] using
    Landau.Port.weightedReciprocalLower_le_integral
