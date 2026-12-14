import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Tab

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Env0 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc4_eb_0_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eb_0 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc4_eb_1_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 48 cc4_eb_1 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc4_eb_2_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 96 cc4_eb_2 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc4_eb_3_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 144 cc4_eb_3 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem cc4_eb_4_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 192 cc4_eb_4 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
