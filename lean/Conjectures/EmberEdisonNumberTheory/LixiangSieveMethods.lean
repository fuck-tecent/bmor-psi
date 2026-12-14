import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.BrunTitchmarshConstant
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.BrunTitchmarshRealZeros
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.BrunTitchmarshStrict
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.CharacterGaussLargeSieve
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.ConductorDivisorLargeSieve
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.ConductorMultipleSampling
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.SieveMethods.FixedModulusHybridMean
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.SieveMethods.HuxleyLargeValues
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.LegendrePrimeCounting
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.LinearSieveQuantitative
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.PrimePairEight
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.SieveMethods.ReciprocalConductorLargeSieve
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.ShiftedAlmostPrimes
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.SiftedCharacterLargeSieve
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.SieveMethods.SquarefreeDivisorMoments
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.SieveMethods.TuranPrimeMean

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods :
    (∀ (x y : ℝ) (q a : ℕ), 0 ≤ x → 1 ≤ q → (q : ℝ) < y →
      let count : ℝ → ℕ → ℕ → ℝ := fun y q a =>
        (((Finset.Icc 1 (Nat.floor y)).filter (fun p => p.Prime ∧ Nat.ModEq q p a)).card : ℝ)
      count (x + y) q a - count x q a < 2 * y / ((q.totient : ℝ) * Real.log (y / (q : ℝ)))) := by
  intro x y q a hx hq hy
  exact LixiangAnalyticNumberTheory.SieveMethods.brun_titchmarsh_strict (a := a) hx hq hy
