import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierPrimeReciprocalWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns.Goldbach.DoubleSieve4Signs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns :
    (Goldbach.ds4_signs_minus ∧ Goldbach.ds4_signs_plus ∧ Goldbach.ds4_weight_norm) := by
  exact ⟨Goldbach.ds4_signs_minus_of, Goldbach.ds4_signs_plus_of, Goldbach.ds4_weight_norm_of⟩
