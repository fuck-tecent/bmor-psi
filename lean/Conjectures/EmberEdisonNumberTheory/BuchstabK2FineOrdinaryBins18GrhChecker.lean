import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker :
    (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 153).smallPrimes = [] ∧
      (0 : Int) ≤ (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 153).restMassHi ∧
      0 < (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 153).survLo18 := by
  exact ⟨rfl, by decide, by decide⟩
