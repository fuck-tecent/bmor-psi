import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateIntegralLowerBound.CertificateIntegral

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateIntegralLowerBound : (∀ (n b steps : ℕ) (H : ℝ → ℝ), 0 < n →
    let a : ℝ := 7 / 6
    let h : ℝ := 1 / (12 * (n : ℝ))
    IntervalIntegrable (fun α : ℝ => max 0 (4 * α - H α))
      MeasureTheory.volume a (a + (n : ℝ) * h) →
    (∀ i : ℕ, i < n → 25 * i < 16 * n →
      ∀ α ∈ Set.Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
        ((Landau.recursiveCellData n b steps i).saving : ℝ) / 10^12 ≤
          max 0 (4 * α - H α)) →
    (Landau.recursiveCertificateSaving n b steps : ℝ) / 10^12 ≤
      ∫ α in a..(a + (n : ℝ) * h), max 0 (4 * α - H α)) := by
  exact Landau.recursiveCertificateSaving_le_integral
