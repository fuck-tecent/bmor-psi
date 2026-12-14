import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticSigns
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierDs4Closing.Goldbach.DoubleSieve4Closing
import Conjectures.EmberEdisonNumberTheory.FrontierDs4Closing.Goldbach.DoubleSieve4Pieces
import Conjectures.EmberEdisonNumberTheory.FrontierDs4Closing.Goldbach.SieveRangePiecesModeHelpers

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4Closing :
    (Goldbach.ds4_branch ∧ Goldbach.ds4_no_subset ∧ Goldbach.ds4_rect_sizes ∧
      Goldbach.ds4_decomposition ∧ Goldbach.ds4_rect_modes ∧ Goldbach.ds4_typeI_mass) := by
  exact ⟨Goldbach.ds4_branch_of, Goldbach.ds4_no_subset_of, Goldbach.ds4_rect_sizes_of,
    Goldbach.ds4_decomposition_of, Goldbach.ds4_rect_modes_of, Goldbach.ds4_typeI_mass_of⟩
