import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckWeights
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditData

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S1_2#L1-L35 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_230 : checkWin5 (step16T true false) 230 15
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_245 : checkWin5 (step16T true false) 245 15
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_260 : checkWin5 (step16T true false) 260 15
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s1_275 : checkWin5 (step16T true false) 275 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
