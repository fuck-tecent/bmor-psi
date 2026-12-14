import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ClosingSupport
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.Goldbach.DoubleSieve6Closing
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.Goldbach.DoubleSieve6CompareBridge

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing :
    (Goldbach.DS5Plan.branch ∧ ∀ {w : Goldbach.DS6.Witness},
      Goldbach.DS6.Certificate w → Goldbach.DS6.analyticInputs w →
      DirichletLZerosOnLine → ∀ θ : ℝ, (w.exponent : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((Goldbach.sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) := by
  exact ⟨Goldbach.ds5_branch_of, fun hc ha h => Goldbach.ds6_target_of_certificate_of hc ha h⟩
