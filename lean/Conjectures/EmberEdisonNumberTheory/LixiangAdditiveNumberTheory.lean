import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.ExceptionalGaussWeights
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachExceptionalSet
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachPageRepresentations
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachPrimePairConstant
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachPrimeTripleAsymptotic
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.PageCharacterFourierFormula
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.RationalRefinement
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.ShiftedCharacterExpansion
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.WaringLogarithmicBasis

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory :
    (∀ k : ℕ, 0 < k →
      ((sInf {s : ℕ | Filter.Eventually
        (fun n : ℕ => ∃ x : Fin s → ℕ, (Finset.univ.sum fun i => x i ^ k) = n) Filter.atTop} : ℕ) : ℝ)
      ≤ 16 * (k : ℝ) * Real.log (k : ℝ) + 4 * (k : ℝ) + 2) := by
  intro k hk
  simpa only [LixiangAnalyticNumberTheory.AdditiveNumberTheory.waringAsymptoticOrder,
    LixiangAnalyticNumberTheory.AdditiveNumberTheory.waringCount_pos_iff hk] using
    LixiangAnalyticNumberTheory.AdditiveNumberTheory.waringAsymptoticOrder_le_logarithmic hk
