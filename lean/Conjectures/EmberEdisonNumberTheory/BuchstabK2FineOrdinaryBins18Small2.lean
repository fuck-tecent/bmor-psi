import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallRangeJoin
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small2.BuchstabSwitchingK2.FiniteSlabs.Small2Bins1To8
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small2.BuchstabSwitchingK2.FiniteSlabs.Small2Bins9To16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small2.BuchstabSwitchingK2.FiniteSlabs.Small2Bins17To19

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18SmallCheck.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_2_tail_from_9 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 2 8 11 9 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 2 8
    (n := 8) (m := 3) (j := 9) check_small_2_from_9 check_small_2_from_17

private theorem check_small_2_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 2 8 19 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 2 8
    (n := 8) (m := 11) (j := 1) check_small_2_from_1 check_small_2_tail_from_9

theorem check_bins18_small_2 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 2 8 19 1 = true :=
  check_small_2_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small2 :
    (BuchstabSwitchingK2.FiniteSlabs.Bins18Small.checkSmallRange
  (BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.segPrimeMask 1 BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W)
  2 8 19 1 = true) := by
  exact BuchstabSwitchingK2.FiniteSlabs.Bins18Small.check_bins18_small_2
