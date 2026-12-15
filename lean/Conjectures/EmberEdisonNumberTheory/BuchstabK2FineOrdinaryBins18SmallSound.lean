import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundSmall

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean#L194-L406
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound :
    (∀ j : ℕ, 1 ≤ j → j ≤ 76 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 16 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 16 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 73 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 8 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 37 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 4 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 4 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 19 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 2 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 2 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 10 → BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 1 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 1 j)) := by
  exact BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.bins18_small_valid
