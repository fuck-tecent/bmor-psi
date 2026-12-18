import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing
import Conjectures.EmberEdisonNumberTheory.FrontierDs6Certificate225
import Conjectures.EmberEdisonNumberTheory.FrontierTypeI2Circle
import Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer
import Conjectures.EmberEdisonNumberTheory.FrontierClassicalExceptionTransfer
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional225.Goldbach.DoubleSieve6Analytic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Compact225 and Goldbach.ClassicalForm225 (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

theorem Goldbach.DS6.exceptional225_of_dirichletGRH :
  (by
    classical
    exact DirichletLZerosOnLine →
      (∀ θ : ℝ, (29 / 225 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((Goldbach.sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) ∧
      (∀ θ : ℝ, (29 / 225 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
          ((((Finset.Icc 4 X).filter (fun n =>
            Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℕ) : ℝ) ≤
              C * (X : ℝ) ^ θ)) := by
  classical
  intro H
  have hTransfer : Goldbach.DS5Plan.gridTransfer := Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer.1
  have hGrid : Goldbach.DS5Plan.typeI2Grid := hTransfer Conjectures.EmberEdisonNumberTheory.FrontierTypeI2Circle
  have hAnalytic := Goldbach.DS6.analyticInputs_of_whole_and_grid hGrid Goldbach.DS6.Finite.compact225
  have hCutoff : (Goldbach.DS6.Finite.compact225.exponent : ℝ) = (29 / 225 : ℝ) := by
    norm_num [Goldbach.DS6.Finite.compact225]
  have hDyadic : ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((Goldbach.sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
    intro θ hθ
    exact Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.2
      Conjectures.EmberEdisonNumberTheory.FrontierDs6Certificate225 hAnalytic H θ (by simpa only [hCutoff] using hθ)
  exact ⟨hDyadic, Conjectures.EmberEdisonNumberTheory.FrontierClassicalExceptionTransfer (29 / 225) (by norm_num) hDyadic⟩

theorem Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional225 :
  (by
    classical
    exact (∀ θ : ℝ, (29 / 225 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((Goldbach.sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) ∧
      (∀ θ : ℝ, (29 / 225 : ℝ) < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
          ((((Finset.Icc 4 X).filter (fun n =>
            Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℕ) : ℝ) ≤
              C * (X : ℝ) ^ θ)) := by
  exact Goldbach.DS6.exceptional225_of_dirichletGRH LFunction_eq_zero_re
