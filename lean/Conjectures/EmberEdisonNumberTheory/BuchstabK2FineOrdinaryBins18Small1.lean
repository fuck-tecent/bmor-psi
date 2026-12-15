import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallRangeJoin
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small1.BuchstabSwitchingK2.FiniteSlabs.Small1Bins1To8
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small1.BuchstabSwitchingK2.FiniteSlabs.Small1Bins9To10

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18SmallCheck.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_1_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 1 16 10 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 1 16
    (n := 8) (m := 2) (j := 1) check_small_1_from_1 check_small_1_from_9

theorem check_bins18_small_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 1 16 10 1 = true :=
  check_small_1_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small1 :
    (BuchstabSwitchingK2.FiniteSlabs.Bins18Small.checkSmallRange
  (BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.segPrimeMask 1 BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W)
  1 16 10 1 = true) := by
  exact BuchstabSwitchingK2.FiniteSlabs.Bins18Small.check_bins18_small_1
