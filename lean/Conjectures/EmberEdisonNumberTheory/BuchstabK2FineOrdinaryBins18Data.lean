import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/PrimeBins18Data.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data :
    ∃ bins : Nat → Nat → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18,
      (∀ stepInv : Nat, bins stepInv 0 = ⟨[], BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero, 0, BuchstabSwitchingK2.FiniteSlabs.S28⟩) ∧
      bins 1 2 = ⟨[3, 5, 7], BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero, 0, 3124999999999999999999999998⟩ := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.bins18For, ?_, rfl⟩
  intro stepInv
  unfold BuchstabSwitchingK2.FiniteSlabs.bins18For
  split_ifs <;> rfl
