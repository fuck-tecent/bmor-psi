import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc2_eb_0_len : cc2_eb_0.length = 48 := by decide

private theorem cc2_eb_1_len : cc2_eb_1.length = 48 := by decide

private theorem cc2_eb_2_len : cc2_eb_2.length = 48 := by decide

private theorem cc2_eb_3_len : cc2_eb_3.length = 48 := by decide

private theorem cc2_eb_4_len : cc2_eb_4.length = 48 := by decide

private theorem cc2_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eb_0_len]) cc2_eb_0_ok cc2_eb_1_ok

private theorem cc2_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eb_0_len, cc2_eb_1_len, List.length_append]) cc2_eall_1_ok cc2_eb_2_ok

private theorem cc2_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, List.length_append]) cc2_eall_2_ok cc2_eb_3_ok

private theorem cc2_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eall_3, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, cc2_eb_3_len, List.length_append]) cc2_eall_3_ok cc2_eb_4_ok

theorem cc2_envs_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_envs = true := cc2_eall_4_ok

private def cc2_join_1 : List CoarseCellCertDP := cc2_p00_cells ++ cc2_p01_cells

private theorem cc2_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 8784 cc2_join_1 = true := checkCoarseListDP_append cc2_p00_ok cc2_p01_ok

private def cc2_join_2 : List CoarseCellCertDP := cc2_join_1 ++ cc2_p02_cells

private theorem cc2_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 9104 cc2_join_2 = true := checkCoarseListDP_append cc2_join_1_ok cc2_p02_ok

private def cc2_join_3 : List CoarseCellCertDP := cc2_join_2 ++ cc2_p03_cells

private theorem cc2_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 9440 cc2_join_3 = true := checkCoarseListDP_append cc2_join_2_ok cc2_p03_ok

private def cc2_join_4 : List CoarseCellCertDP := cc2_join_3 ++ cc2_p04_cells

private theorem cc2_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 9808 cc2_join_4 = true := checkCoarseListDP_append cc2_join_3_ok cc2_p04_ok

private def cc2_join_5 : List CoarseCellCertDP := cc2_join_4 ++ cc2_p05_cells

private theorem cc2_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 10208 cc2_join_5 = true := checkCoarseListDP_append cc2_join_4_ok cc2_p05_ok

private def cc2_join_6 : List CoarseCellCertDP := cc2_join_5 ++ cc2_p06_cells

private theorem cc2_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 10528 cc2_join_6 = true := checkCoarseListDP_append cc2_join_5_ok cc2_p06_ok

private def cc2_join_7 : List CoarseCellCertDP := cc2_join_6 ++ cc2_p07_cells

private theorem cc2_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 10976 cc2_join_7 = true := checkCoarseListDP_append cc2_join_6_ok cc2_p07_ok

private def cc2_join_8 : List CoarseCellCertDP := cc2_join_7 ++ cc2_p08_cells

private theorem cc2_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 11472 cc2_join_8 = true := checkCoarseListDP_append cc2_join_7_ok cc2_p08_ok

private def cc2_join_9 : List CoarseCellCertDP := cc2_join_8 ++ cc2_p09_cells

private theorem cc2_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 8224 11996 cc2_join_9 = true := checkCoarseListDP_append cc2_join_8_ok cc2_p09_ok

def coarseChunk_02 : CoarseChunkBundleDP := ⟨8224, 11996, cc2_envTab, cc2_envs, cc2_join_9⟩

theorem coarseChunk_02_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_02 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_02, Bool.and_eq_true]
  exact ⟨⟨cc2_envTab_size, cc2_envs_ok⟩, cc2_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
