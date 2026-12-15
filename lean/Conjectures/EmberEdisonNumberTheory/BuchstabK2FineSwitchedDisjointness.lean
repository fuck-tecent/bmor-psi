import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1CheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDisjointness.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwGroupDisjointCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedDisjointness :
    ∀ {l : List BuchstabSwitchingK2.FiniteSlabs.FamilyWitness},
    l.length % 2 = 0 →
    ∀ f ∈ l, ∃ pr ∈ BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.pairsOfFW l, f = pr.1 ∨ f = pr.2 :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.mem_pairsOfFW_of_mem
