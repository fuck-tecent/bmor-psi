import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeProductVariance
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.Goldbach.DoubleSieve4Box
import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.Goldbach.DoubleSieve4Variance

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance :
    (Goldbach.ds4_box_window2 ∧ Goldbach.ds4_box_window5 ∧ Goldbach.ds4_step_window) := by
  exact ⟨Goldbach.ds4_box_window2_closed, Goldbach.ds4_box_window5_closed,
    Goldbach.ds4_step_window_of Goldbach.ds4_box_window5_closed Goldbach.ds4_box_window2_closed
      Goldbach.ds4_rho_regular5_of Goldbach.ds4_rho_regular2_of⟩
