import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19.Checker

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwar_8_19 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar

theorem slice_8_19_s0_0_145 :
    checkSlice blk_8_19 denom19 0 0 145
      (headProf18 8 19 false).2.1 (headProf18 8 19 true).2.1 = true := by
  decide +kernel

theorem slice_8_19_s1_0_144 :
    checkSlice blk_8_19 denom19 1 0 144
      (headProf18 8 19 false).2.2 (headProf18 8 19 true).2.2 = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar
