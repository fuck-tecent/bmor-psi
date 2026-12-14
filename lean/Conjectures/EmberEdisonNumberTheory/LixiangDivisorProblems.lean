import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangDivisorProblems.AnalyticNumberTheory.DivisorProblems.DivisorExponent
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DivisorProblems.DivisorPowerMeans
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.DivisorProblems.DivisorSquareAsymptotic
import Conjectures.EmberEdisonNumberTheory.LixiangDivisorProblems.AnalyticNumberTheory.DivisorProblems.GaussCircleCubeRoot
import Conjectures.EmberEdisonNumberTheory.LixiangDivisorProblems.AnalyticNumberTheory.DivisorProblems.TruncatedVoronoi

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangDivisorProblems :
    (∀ x : ℝ, 0 ≤ x →
      |(Finset.Icc 1 (Nat.floor x)).sum (fun n => (n.divisors.card : ℝ)) -
        x * Real.log x - (2 * Real.eulerMascheroniConstant - 1) * x| ≤ 4 * Real.sqrt x) := by
  intro x hx
  simpa only [LixiangAnalyticNumberTheory.DivisorProblems.divisorError,
    LixiangAnalyticNumberTheory.DivisorProblems.divisorSum_eq_sum_card_divisors] using
    LixiangAnalyticNumberTheory.DivisorProblems.abs_divisorError_le hx
