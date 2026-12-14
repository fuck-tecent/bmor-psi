import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity.Goldbach.DoubleSieve4ProfileReg

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity :
    (Goldbach.ds4_rho_regular2 ∧ Goldbach.ds4_rho_regular5 ∧ Goldbach.ds4_rho_regular) := by
  exact ⟨Goldbach.ds4_rho_regular2_of, Goldbach.ds4_rho_regular5_of, Goldbach.ds4_rho_regular_of⟩
