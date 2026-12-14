import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachExceptionalSet

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet :
    (∀ A : ℕ,
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ => ((@Finset.filter ℕ
          (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)
          (Classical.decPred _) (Finset.Ioc 0 N)).card : ℝ))
        (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ A)) := by
  intro A
  have h : (fun N : ℕ => ((LixiangAnalyticNumberTheory.AdditiveNumberTheory.goldbachExceptionalSet N).card : ℝ)) =
      (fun N : ℕ => ((@Finset.filter ℕ
        (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)
        (Classical.decPred _) (Finset.Ioc 0 N)).card : ℝ)) := by
    funext N
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
    ext n
    simp only [LixiangAnalyticNumberTheory.AdditiveNumberTheory.goldbachExceptionalSet, Finset.mem_filter]
  rw [← h]
  exact LixiangAnalyticNumberTheory.AdditiveNumberTheory.goldbachExceptionalSet_card_isBigO A
