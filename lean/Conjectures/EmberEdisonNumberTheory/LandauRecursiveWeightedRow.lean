import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedRow.WeightedThirdPrimeRow

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveWeightedRow : (∀ (n b i den i1 : Nat) (envelope : Nat → ℝ → ℝ)
    (hden : 0 < den)
    (hdomainLo : ∀ j ∈ List.range (i1 - 1),
      0 < Landau.commonBetaNum n b i 0)
    (hdomain : ∀ j ∈ List.range (i1 - 1),
      Landau.commonBetaNum n b i 0 ≤ Landau.commonBetaNum n b i (j + 1))
    (hprod : ∀ j ∈ List.range (i1 - 1),
      0 < Landau.commonBetaNum n b i (i1 + 1) *
        Landau.commonBetaNum n b i ((j + 1) + 1))
    (hint : ∀ j ∈ List.range (i1 - 1),
      IntervalIntegrable (envelope j) MeasureTheory.volume
        (((Landau.commonBetaNum n b i 0 : Nat) : ℝ) / den)
        (((Landau.commonBetaNum n b i (j + 1) : Nat) : ℝ) / den))
    (hnonneg : ∀ j ∈ List.range (i1 - 1), ∀ point ∈
      Set.Icc
        (((Landau.commonBetaNum n b i 0 : Nat) : ℝ) / den)
        (((Landau.commonBetaNum n b i (j + 1) : Nat) : ℝ) / den),
      0 ≤ envelope j point)
    (hdensity : ∀ j ∈ List.range (i1 - 1),
      ∀ weighted ∈ Landau.thirdPrimeLowerIntervals
        { lo := Landau.commonBetaNum n b i i1
          hi := Landau.commonBetaNum n b i (i1 + 1) }
        { lo := Landau.commonBetaNum n b i (j + 1)
          hi := Landau.commonBetaNum n b i ((j + 1) + 1) }
        (Landau.commonBetaNum n b i 0)
        (Landau.commonBetaNum n b i (j + 1))
        ((2 * n + i + 1) * 6 * b)
        ((10 * n - i - 1) * 2 * b)
        (den / 2), ∀ point ∈
        Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
        ((weighted.weight : ℝ) / Landau.scale) * (point ^ 2)⁻¹ ≤ envelope j point),
    (((Landau.weightedRowBoxSum n b i den i1 : Nat) : ℝ) / Landau.scale) ≤
      ((List.range (i1 - 1)).map (fun j =>
        let b1 : Landau.ExponentCell :=
          { lo := Landau.commonBetaNum n b i i1
            hi := Landau.commonBetaNum n b i (i1 + 1) }
        let b2 : Landau.ExponentCell :=
          { lo := Landau.commonBetaNum n b i (j + 1)
            hi := Landau.commonBetaNum n b i ((j + 1) + 1) }
        (((den * den : Nat) : ℝ) / ((b1.hi * b2.hi : Nat) : ℝ)) *
          intervalIntegral (envelope j)
            (((Landau.commonBetaNum n b i 0 : Nat) : ℝ) / den)
            (((Landau.commonBetaNum n b i (j + 1) : Nat) : ℝ) / den) MeasureTheory.volume)).sum) := by
  simpa only [Landau.Port.weightedIntervalDensity] using
    Landau.Port.weightedRowBoxSum_le_sum_integrals
