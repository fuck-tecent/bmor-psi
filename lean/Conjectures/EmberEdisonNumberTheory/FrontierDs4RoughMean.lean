import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeReciprocalWindow
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeProgressionWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticMean
import Conjectures.EmberEdisonNumberTheory.FrontierDs4MassNonnegative
import Conjectures.EmberEdisonNumberTheory.FrontierDs4RoughMean.Goldbach.DoubleSieve4Rough
import Conjectures.EmberEdisonNumberTheory.FrontierDs4RoughMean.Goldbach.DoubleSieve4Mean

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4RoughMean :
    (Goldbach.ds_delay ∧ Goldbach.ds4_rough_count ∧ Goldbach.ds4_marked_mean) := by
  exact ⟨Goldbach.ds_delay_of, Goldbach.ds4_rough_count_of,
    Goldbach.ds4_marked_mean_of Goldbach.ds4_rough_count_of Goldbach.ds_delay_of⟩
