import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ClosingSupport.Goldbach.DoubleSieveClosing
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ClosingSupport.Goldbach.SieveRange4Gap

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4ClosingSupport :
    (Goldbach.ds_branch ∧ Goldbach.ds_no_subset ∧
      Goldbach.sr4_mixed_test ∧ Goldbach.sr4_usable_mass) := by
  exact ⟨Goldbach.ds_branch_of, Goldbach.ds_no_subset_of,
    Goldbach.sr4_mixed_test_of, Goldbach.sr4_usable_mass_of⟩
