import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileRegularity
import Conjectures.EmberEdisonNumberTheory.FrontierDs4MassNonnegative
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileMass.Goldbach.DoubleSieve4ProfileMass

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4ProfileMass :
    (Goldbach.ds4_rho_mass2 ∧ Goldbach.ds4_rho_mass5) := by
  exact ⟨Goldbach.ds4_rho_mass2_of, Goldbach.ds4_rho_mass5_of⟩
