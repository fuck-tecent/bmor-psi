import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckWeights
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditData

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheck_8_19_F#L1-L34 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option maxRecDepth 32768 in
theorem check_8_19_F_s0_a : checkWin5 (step19F false true) 0 73
    hd_8_19_F_0_r0.toList hd_8_19_F_1_r0.toList hd_8_19_F_2_r0.toList
    hd_8_19_F_3_r0.toList hd_8_19_F_4_r0.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_8_19_F_s0_b : checkWin5 (step19F false true) 73 73
    hd_8_19_F_0_r0.toList hd_8_19_F_1_r0.toList hd_8_19_F_2_r0.toList
    hd_8_19_F_3_r0.toList hd_8_19_F_4_r0.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_8_19_F_s1_a : checkWin5 (step19F true false) 0 73
    hd_8_19_F_0_r1.toList hd_8_19_F_1_r1.toList hd_8_19_F_2_r1.toList
    hd_8_19_F_3_r1.toList hd_8_19_F_4_r1.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem check_8_19_F_s1_b : checkWin5 (step19F true false) 73 72
    hd_8_19_F_0_r1.toList hd_8_19_F_1_r1.toList hd_8_19_F_2_r1.toList
    hd_8_19_F_3_r1.toList hd_8_19_F_4_r1.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
