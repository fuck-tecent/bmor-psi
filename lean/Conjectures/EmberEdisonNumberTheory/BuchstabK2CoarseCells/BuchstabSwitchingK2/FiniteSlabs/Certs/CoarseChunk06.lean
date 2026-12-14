import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc6_eb_0_len : cc6_eb_0.length = 48 := by decide

private theorem cc6_eb_1_len : cc6_eb_1.length = 48 := by decide

private theorem cc6_eb_2_len : cc6_eb_2.length = 48 := by decide

private theorem cc6_eb_3_len : cc6_eb_3.length = 48 := by decide

private theorem cc6_eb_4_len : cc6_eb_4.length = 48 := by decide

private theorem cc6_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eb_0_len]) cc6_eb_0_ok cc6_eb_1_ok

private theorem cc6_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eb_0_len, cc6_eb_1_len, List.length_append]) cc6_eall_1_ok cc6_eb_2_ok

private theorem cc6_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, List.length_append]) cc6_eall_2_ok cc6_eb_3_ok

private theorem cc6_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eall_3, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, cc6_eb_3_len, List.length_append]) cc6_eall_3_ok cc6_eb_4_ok

theorem cc6_envs_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_envs = true := cc6_eall_4_ok

private def cc6_join_1 : List CoarseCellCertDP := cc6_p00_cells ++ cc6_p01_cells

private theorem cc6_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 33472 cc6_join_1 = true := checkCoarseListDP_append cc6_p00_ok cc6_p01_ok

private def cc6_join_2 : List CoarseCellCertDP := cc6_join_1 ++ cc6_p02_cells

private theorem cc6_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 34112 cc6_join_2 = true := checkCoarseListDP_append cc6_join_1_ok cc6_p02_ok

private def cc6_join_3 : List CoarseCellCertDP := cc6_join_2 ++ cc6_p03_cells

private theorem cc6_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 34880 cc6_join_3 = true := checkCoarseListDP_append cc6_join_2_ok cc6_p03_ok

private def cc6_join_4 : List CoarseCellCertDP := cc6_join_3 ++ cc6_p04_cells

private theorem cc6_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 35648 cc6_join_4 = true := checkCoarseListDP_append cc6_join_3_ok cc6_p04_ok

private def cc6_join_5 : List CoarseCellCertDP := cc6_join_4 ++ cc6_p05_cells

private theorem cc6_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 36352 cc6_join_5 = true := checkCoarseListDP_append cc6_join_4_ok cc6_p05_ok

private def cc6_join_6 : List CoarseCellCertDP := cc6_join_5 ++ cc6_p06_cells

private theorem cc6_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 37312 cc6_join_6 = true := checkCoarseListDP_append cc6_join_5_ok cc6_p06_ok

private def cc6_join_7 : List CoarseCellCertDP := cc6_join_6 ++ cc6_p07_cells

private theorem cc6_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 38272 cc6_join_7 = true := checkCoarseListDP_append cc6_join_6_ok cc6_p07_ok

private def cc6_join_8 : List CoarseCellCertDP := cc6_join_7 ++ cc6_p08_cells

private theorem cc6_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 39424 cc6_join_8 = true := checkCoarseListDP_append cc6_join_7_ok cc6_p08_ok

private def cc6_join_9 : List CoarseCellCertDP := cc6_join_8 ++ cc6_p09_cells

private theorem cc6_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 32320 40624 cc6_join_9 = true := checkCoarseListDP_append cc6_join_8_ok cc6_p09_ok

def coarseChunk_06 : CoarseChunkBundleDP := ⟨32320, 40624, cc6_envTab, cc6_envs, cc6_join_9⟩

theorem coarseChunk_06_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_06 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_06, Bool.and_eq_true]
  exact ⟨⟨cc6_envTab_size, cc6_envs_ok⟩, cc6_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
