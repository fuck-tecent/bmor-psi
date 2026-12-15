import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18SmallCheck.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem check_small_16_from_49 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 8 49 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small
