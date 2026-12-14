import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.LogarithmicBlocks
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.ExponentialSums.LogarithmicDerivativeBounds
import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.ExponentialSums.PrimeContourWeights
import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.ExponentialSums.PrimeDensityWeights
import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.ExponentialSums.ReciprocalExponentPairs
import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.ExponentialSums.SmallDenominatorWeights
import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.ExponentialSums.SmoothedPrimeTotientBound
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.StationaryFrequencyWindow
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogarithmicSums
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.ExponentialSums.VinogradovWeylMinorArcs

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums :
    (∀ (f : ℝ → ℝ) (M N H : ℕ), 1 ≤ H →
      let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I)
      let S : ℂ := (Finset.Ioc M (M + N)).sum (fun n => e (f (n : ℝ)))
      let C : ℕ → ℂ := fun r =>
        (Finset.Ioc M (M + N - r)).sum (fun n => e (f ((n + r : ℕ) : ℝ) - f (n : ℝ)))
      (H : ℝ) * ‖S‖ ^ 2 ≤ ((N : ℝ) + H) * (((N : ℝ) + H) +
        2 * (Finset.Ico 1 H).sum (fun r => (1 - (r : ℝ) / H) * ‖C r‖))) := by
  intro f M N H hH
  exact LixiangAnalyticNumberTheory.ExponentialSums.vanDerCorput_weyl_differencing f M N H hH
