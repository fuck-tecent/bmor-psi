import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc4_eb_0_len : cc4_eb_0.length = 48 := by decide

private theorem cc4_eb_1_len : cc4_eb_1.length = 48 := by decide

private theorem cc4_eb_2_len : cc4_eb_2.length = 48 := by decide

private theorem cc4_eb_3_len : cc4_eb_3.length = 48 := by decide

private theorem cc4_eb_4_len : cc4_eb_4.length = 48 := by decide

private theorem cc4_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eb_0_len]) cc4_eb_0_ok cc4_eb_1_ok

private theorem cc4_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eb_0_len, cc4_eb_1_len, List.length_append]) cc4_eall_1_ok cc4_eb_2_ok

private theorem cc4_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, List.length_append]) cc4_eall_2_ok cc4_eb_3_ok

private theorem cc4_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eall_3, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, cc4_eb_3_len, List.length_append]) cc4_eall_3_ok cc4_eb_4_ok

theorem cc4_envs_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_envs = true := cc4_eall_4_ok

private def cc4_join_1 : List CoarseCellCertDP := cc4_p00_cells ++ cc4_p01_cells

private theorem cc4_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 17880 cc4_join_1 = true := checkCoarseListDP_append cc4_p00_ok cc4_p01_ok

private def cc4_join_2 : List CoarseCellCertDP := cc4_join_1 ++ cc4_p02_cells

private theorem cc4_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 18304 cc4_join_2 = true := checkCoarseListDP_append cc4_join_1_ok cc4_p02_ok

private def cc4_join_3 : List CoarseCellCertDP := cc4_join_2 ++ cc4_p03_cells

private theorem cc4_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 18888 cc4_join_3 = true := checkCoarseListDP_append cc4_join_2_ok cc4_p03_ok

private def cc4_join_4 : List CoarseCellCertDP := cc4_join_3 ++ cc4_p04_cells

private theorem cc4_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 19552 cc4_join_4 = true := checkCoarseListDP_append cc4_join_3_ok cc4_p04_ok

private def cc4_join_5 : List CoarseCellCertDP := cc4_join_4 ++ cc4_p05_cells

private theorem cc4_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 20224 cc4_join_5 = true := checkCoarseListDP_append cc4_join_4_ok cc4_p05_ok

private def cc4_join_6 : List CoarseCellCertDP := cc4_join_5 ++ cc4_p06_cells

private theorem cc4_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 20992 cc4_join_6 = true := checkCoarseListDP_append cc4_join_5_ok cc4_p06_ok

private def cc4_join_7 : List CoarseCellCertDP := cc4_join_6 ++ cc4_p07_cells

private theorem cc4_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 21824 cc4_join_7 = true := checkCoarseListDP_append cc4_join_6_ok cc4_p07_ok

private def cc4_join_8 : List CoarseCellCertDP := cc4_join_7 ++ cc4_p08_cells

private theorem cc4_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 22688 cc4_join_8 = true := checkCoarseListDP_append cc4_join_7_ok cc4_p08_ok

private def cc4_join_9 : List CoarseCellCertDP := cc4_join_8 ++ cc4_p09_cells

private theorem cc4_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 16896 23360 cc4_join_9 = true := checkCoarseListDP_append cc4_join_8_ok cc4_p09_ok

def coarseChunk_04 : CoarseChunkBundleDP := ⟨16896, 23360, cc4_envTab, cc4_envs, cc4_join_9⟩

theorem coarseChunk_04_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_04 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_04, Bool.and_eq_true]
  exact ⟨⟨cc4_envTab_size, cc4_envs_ok⟩, cc4_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
