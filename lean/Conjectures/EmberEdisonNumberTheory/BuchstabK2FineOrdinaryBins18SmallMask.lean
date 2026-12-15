import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/PrimeBitmaskSieve.lean#L635
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallMask :
    ∀ k : ℕ, k < BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W →
      (BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.segPrimeMask 1 BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W).testBit k = decide (2 * (1 + k) + 1).Prime :=
  (BuchstabSwitchingK2.FiniteSlabs.segPrimeMask_spec (L0 := 1)
    (W := BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W) (by decide) (by norm_num [BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W])).2
