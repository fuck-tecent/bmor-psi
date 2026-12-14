import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ClosingSupport
import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance
import Conjectures.EmberEdisonNumberTheory.FrontierDs4WholeFactor.Goldbach.DoubleSieve4Whole

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4WholeFactor :
    (Goldbach.ds4_prime_whole ∧ Goldbach.ds4_R_norm ∧ Goldbach.ds4_R_low ∧
      Goldbach.ds4_R_envelope ∧ Goldbach.ds4_R_window) := by
  have h := Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.2.2
  exact ⟨Goldbach.ds4_prime_whole_of,
    Goldbach.ds4_R_norm_of Goldbach.ds4_R_basic_of Goldbach.ds4_rho_regular_of,
    Goldbach.ds4_R_low_of h Goldbach.ds4_rho_regular_of,
    Goldbach.ds4_R_envelope_of Goldbach.ds4_rho_regular_of,
    Goldbach.ds4_R_window_of h⟩
