import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallRangeJoin
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins1To8
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins9To16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins17To24
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins25To32
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins33To40
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins41To48
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins49To56
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins57To64
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins65To72
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16.BuchstabSwitchingK2.FiniteSlabs.Small16Bins73To76

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18SmallCheck.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_16_tail_from_65 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 12 65 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 4) (j := 65) check_small_16_from_65 check_small_16_from_73

private theorem check_small_16_tail_from_57 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 20 57 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 12) (j := 57) check_small_16_from_57 check_small_16_tail_from_65

private theorem check_small_16_tail_from_49 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 28 49 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 20) (j := 49) check_small_16_from_49 check_small_16_tail_from_57

private theorem check_small_16_tail_from_41 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 36 41 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 28) (j := 41) check_small_16_from_41 check_small_16_tail_from_49

private theorem check_small_16_tail_from_33 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 44 33 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 36) (j := 33) check_small_16_from_33 check_small_16_tail_from_41

private theorem check_small_16_tail_from_25 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 52 25 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 44) (j := 25) check_small_16_from_25 check_small_16_tail_from_33

private theorem check_small_16_tail_from_17 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 60 17 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 52) (j := 17) check_small_16_from_17 check_small_16_tail_from_25

private theorem check_small_16_tail_from_9 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 68 9 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 60) (j := 9) check_small_16_from_9 check_small_16_tail_from_17

private theorem check_small_16_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 76 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 68) (j := 1) check_small_16_from_1 check_small_16_tail_from_9

theorem check_bins18_small_16 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 76 1 = true :=
  check_small_16_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Small16 :
    (BuchstabSwitchingK2.FiniteSlabs.Bins18Small.checkSmallRange
  (BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.segPrimeMask 1 BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W)
  16 1 76 1 = true) := by
  exact BuchstabSwitchingK2.FiniteSlabs.Bins18Small.check_bins18_small_16
