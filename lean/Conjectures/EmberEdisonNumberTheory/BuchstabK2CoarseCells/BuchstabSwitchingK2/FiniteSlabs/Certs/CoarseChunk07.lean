import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc7_eb_0_len : cc7_eb_0.length = 48 := by decide

private theorem cc7_eb_1_len : cc7_eb_1.length = 48 := by decide

private theorem cc7_eb_2_len : cc7_eb_2.length = 48 := by decide

private theorem cc7_eb_3_len : cc7_eb_3.length = 48 := by decide

private theorem cc7_eb_4_len : cc7_eb_4.length = 48 := by decide

private theorem cc7_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eb_0_len]) cc7_eb_0_ok cc7_eb_1_ok

private theorem cc7_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eb_0_len, cc7_eb_1_len, List.length_append]) cc7_eall_1_ok cc7_eb_2_ok

private theorem cc7_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, List.length_append]) cc7_eall_2_ok cc7_eb_3_ok

private theorem cc7_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eall_3, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, cc7_eb_3_len, List.length_append]) cc7_eall_3_ok cc7_eb_4_ok

theorem cc7_envs_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_envs = true := cc7_eall_4_ok

private def cc7_join_1 : List CoarseCellCertDP := cc7_p00_cells ++ cc7_p01_cells

private theorem cc7_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 43248 cc7_join_1 = true := checkCoarseListDP_append cc7_p00_ok cc7_p01_ok

private def cc7_join_2 : List CoarseCellCertDP := cc7_join_1 ++ cc7_p02_cells

private theorem cc7_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 44800 cc7_join_2 = true := checkCoarseListDP_append cc7_join_1_ok cc7_p02_ok

private def cc7_join_3 : List CoarseCellCertDP := cc7_join_2 ++ cc7_p03_cells

private theorem cc7_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 46080 cc7_join_3 = true := checkCoarseListDP_append cc7_join_2_ok cc7_p03_ok

private def cc7_join_4 : List CoarseCellCertDP := cc7_join_3 ++ cc7_p04_cells

private theorem cc7_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 47856 cc7_join_4 = true := checkCoarseListDP_append cc7_join_3_ok cc7_p04_ok

private def cc7_join_5 : List CoarseCellCertDP := cc7_join_4 ++ cc7_p05_cells

private theorem cc7_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 49792 cc7_join_5 = true := checkCoarseListDP_append cc7_join_4_ok cc7_p05_ok

private def cc7_join_6 : List CoarseCellCertDP := cc7_join_5 ++ cc7_p06_cells

private theorem cc7_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 51840 cc7_join_6 = true := checkCoarseListDP_append cc7_join_5_ok cc7_p06_ok

private def cc7_join_7 : List CoarseCellCertDP := cc7_join_6 ++ cc7_p07_cells

private theorem cc7_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 53760 cc7_join_7 = true := checkCoarseListDP_append cc7_join_6_ok cc7_p07_ok

private def cc7_join_8 : List CoarseCellCertDP := cc7_join_7 ++ cc7_p08_cells

private theorem cc7_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 55808 cc7_join_8 = true := checkCoarseListDP_append cc7_join_7_ok cc7_p08_ok

private def cc7_join_9 : List CoarseCellCertDP := cc7_join_8 ++ cc7_p09_cells

private theorem cc7_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40624 57600 cc7_join_9 = true := checkCoarseListDP_append cc7_join_8_ok cc7_p09_ok

def coarseChunk_07 : CoarseChunkBundleDP := ⟨40624, 57600, cc7_envTab, cc7_envs, cc7_join_9⟩

theorem coarseChunk_07_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_07 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_07, Bool.and_eq_true]
  exact ⟨⟨cc7_envTab_size, cc7_envs_ok⟩, cc7_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
