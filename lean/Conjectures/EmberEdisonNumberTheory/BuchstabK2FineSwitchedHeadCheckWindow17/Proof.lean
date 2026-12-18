import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckWeights
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditData

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_47_S1_4#L1-L43 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_8_47_s1_250 : checkWinDual (step8Dual true false) 250 7
    hd_8_47_T_0_r1.toList hd_8_47_T_1_r1.toList hd_8_47_T_2_r1.toList hd_8_47_T_3_r1.toList hd_8_47_T_4_r1.toList
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_8_47_s1_257 : checkWinDual (step8Dual true false) 257 7
    hd_8_47_T_0_r1.toList hd_8_47_T_1_r1.toList hd_8_47_T_2_r1.toList hd_8_47_T_3_r1.toList hd_8_47_T_4_r1.toList
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_8_47_s1_264 : checkWinDual (step8Dual true false) 264 7
    hd_8_47_T_0_r1.toList hd_8_47_T_1_r1.toList hd_8_47_T_2_r1.toList hd_8_47_T_3_r1.toList hd_8_47_T_4_r1.toList
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_8_47_s1_271 : checkWin5 (step8F true false) 271 8
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList
    hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList hd_8_47_F_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_8_47_s1_279 : checkWin5 (step8F true false) 279 8
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList
    hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList hd_8_47_F_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
