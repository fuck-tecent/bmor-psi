import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckWeights
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditData

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_16_47_T_S0_0#L1-L40 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_0 : checkWin5 (step16T false true) 0 50
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_50 : checkWin5 (step16T false true) 50 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_75 : checkWin5 (step16T false true) 75 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_100 : checkWin5 (step16T false true) 100 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_16_47_T_s0_125 : checkWin5 (step16T false true) 125 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
