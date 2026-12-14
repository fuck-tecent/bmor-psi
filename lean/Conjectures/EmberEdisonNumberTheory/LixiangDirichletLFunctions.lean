import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.AllHeightWeyl
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.CharacterFamilyUniformMoment
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.ConductorLeftEdge
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.DirichletLFunctions.CriticalConductorBound
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.CriticalLogPerron
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.CriticalPolynomialFourth
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.DerivativeStrips
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.EffectiveRealZero
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.ExplicitFormulaContours
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.ExplicitFormulaHorizontal
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.FactorPairEnergy
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.FamilyDensityCounts
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.FamilyZeroRepulsion
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.FullFamilyFourthSampling
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.PeriodicCriticalSecondMoment
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.PeriodicRiemannSiegel
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.PerronWeightedMoments
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.PoleClearedCharacter
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.RealZeroRepulsion
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.StripMeanSquare
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.TailPolynomialEnergy
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.DirichletLFunctions.TuranPrimeWindow

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions :
    (∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      (Finset.univ : Finset (DirichletCharacter ℂ q)).sum
        (fun χ => intervalIntegral
          (fun t : ℝ => ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4)
          (-T) T MeasureTheory.volume) ≤ C * (q : ℝ) * T * (1 + Real.log ((q : ℝ) * T)) ^ 4) := by
  obtain ⟨C, hC, h⟩ := LixiangAnalyticNumberTheory.DirichletLFunctions.full_character_critical_fourth_moments
  exact ⟨C, hC, fun q _ T hT => (h (q := q) hT).2⟩
