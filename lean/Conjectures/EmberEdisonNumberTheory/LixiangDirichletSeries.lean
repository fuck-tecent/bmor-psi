import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.AbscissaExamples
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.BoundaryAbel
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.CriticalMeanValues
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.DivisorConvolutionMeans
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.EulerLogMoment
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.EulerProduct
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.EulerProductConvergence
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.EventualLandau
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.FrequencyMeanValues
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.FrequencyVerticalOrder
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.HalfIntegerPerron
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogPerronFamilyBounds
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogPerronPolynomials
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogPerronTruncation
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogWeightedInversion
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.LogarithmicTaper
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.Operations
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.OrdinaryCahen
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.PerronRectangle
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.PositiveDirichletMass
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.PositiveLogMean
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.PositiveMajorant
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.RamachandraPolarDecay
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.RieszZeroShift
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.SpectrumEquivalence
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.SpectrumUniqueness
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.SquareSummableMean
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.SymmetricLogDifference
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.DirichletSeries.Uniqueness

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries :
    (∀ (a : ℕ → ℂ) (N : ℕ) (c T A : ℝ),
      2 ≤ N → 1 < c → c ≤ 2 → 2 ≤ T → LSeriesSummable a (c : ℂ) →
      0 ≤ A → (∀ n ∈ Finset.Icc 1 (2 * N + 1), ‖a n‖ ≤ A) →
      let x : ℝ := (N : ℝ) + 1 / 2
      let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * Complex.I
      let P : ℂ := (1 / (2 * Real.pi : ℂ)) *
        intervalIntegral (fun t : ℝ => LSeries a (s t) * (x : ℂ) ^ (s t) / s t) (-T) T MeasureTheory.volume
      let M : ℝ := tsum (fun n : ℕ => ‖LSeries.term a (c : ℂ) n‖)
      ‖P - (Finset.Icc 1 N).sum a‖ ≤ (x ^ c / (Real.pi * T * Real.log 2)) * M +
        (64 / Real.pi) * (x * A * Real.log (2 * x) / T)) := by
  intro a N c T A hN hc hc' hT ha hA hcoeff
  dsimp only
  have h := LixiangAnalyticNumberTheory.DirichletSeries.perron_halfInteger_error_le hN hc hc' hT ha hA hcoeff
  have hx : Nat.floor ((N : ℝ) + 1 / 2) = N := by
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> linarith
  simpa only [hx, LixiangAnalyticNumberTheory.DirichletSeries.dirichletContourIntegral] using h
