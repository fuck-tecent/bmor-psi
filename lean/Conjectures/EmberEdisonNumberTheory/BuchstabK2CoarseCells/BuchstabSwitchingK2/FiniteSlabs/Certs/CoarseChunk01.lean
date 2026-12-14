import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc1_eb_0_len : cc1_eb_0.length = 48 := by decide

private theorem cc1_eb_1_len : cc1_eb_1.length = 48 := by decide

private theorem cc1_eb_2_len : cc1_eb_2.length = 48 := by decide

private theorem cc1_eb_3_len : cc1_eb_3.length = 48 := by decide

private theorem cc1_eb_4_len : cc1_eb_4.length = 48 := by decide

private theorem cc1_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eb_0_len]) cc1_eb_0_ok cc1_eb_1_ok

private theorem cc1_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eb_0_len, cc1_eb_1_len, List.length_append]) cc1_eall_1_ok cc1_eb_2_ok

private theorem cc1_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, List.length_append]) cc1_eall_2_ok cc1_eb_3_ok

private theorem cc1_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eall_3, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, cc1_eb_3_len, List.length_append]) cc1_eall_3_ok cc1_eb_4_ok

theorem cc1_envs_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_envs = true := cc1_eall_4_ok

private def cc1_join_1 : List CoarseCellCertDP := cc1_p00_cells ++ cc1_p01_cells

private theorem cc1_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 5902 cc1_join_1 = true := checkCoarseListDP_append cc1_p00_ok cc1_p01_ok

private def cc1_join_2 : List CoarseCellCertDP := cc1_join_1 ++ cc1_p02_cells

private theorem cc1_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 6206 cc1_join_2 = true := checkCoarseListDP_append cc1_join_1_ok cc1_p02_ok

private def cc1_join_3 : List CoarseCellCertDP := cc1_join_2 ++ cc1_p03_cells

private theorem cc1_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 6512 cc1_join_3 = true := checkCoarseListDP_append cc1_join_2_ok cc1_p03_ok

private def cc1_join_4 : List CoarseCellCertDP := cc1_join_3 ++ cc1_p04_cells

private theorem cc1_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 6816 cc1_join_4 = true := checkCoarseListDP_append cc1_join_3_ok cc1_p04_ok

private def cc1_join_5 : List CoarseCellCertDP := cc1_join_4 ++ cc1_p05_cells

private theorem cc1_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 7136 cc1_join_5 = true := checkCoarseListDP_append cc1_join_4_ok cc1_p05_ok

private def cc1_join_6 : List CoarseCellCertDP := cc1_join_5 ++ cc1_p06_cells

private theorem cc1_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 7484 cc1_join_6 = true := checkCoarseListDP_append cc1_join_5_ok cc1_p06_ok

private def cc1_join_7 : List CoarseCellCertDP := cc1_join_6 ++ cc1_p07_cells

private theorem cc1_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 7752 cc1_join_7 = true := checkCoarseListDP_append cc1_join_6_ok cc1_p07_ok

private def cc1_join_8 : List CoarseCellCertDP := cc1_join_7 ++ cc1_p08_cells

private theorem cc1_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 7984 cc1_join_8 = true := checkCoarseListDP_append cc1_join_7_ok cc1_p08_ok

private def cc1_join_9 : List CoarseCellCertDP := cc1_join_8 ++ cc1_p09_cells

private theorem cc1_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5366 8224 cc1_join_9 = true := checkCoarseListDP_append cc1_join_8_ok cc1_p09_ok

def coarseChunk_01 : CoarseChunkBundleDP := ⟨5366, 8224, cc1_envTab, cc1_envs, cc1_join_9⟩

theorem coarseChunk_01_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_01 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_01, Bool.and_eq_true]
  exact ⟨⟨cc1_envTab_size, cc1_envs_ok⟩, cc1_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
