import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc3_eb_0_len : cc3_eb_0.length = 48 := by decide

private theorem cc3_eb_1_len : cc3_eb_1.length = 48 := by decide

private theorem cc3_eb_2_len : cc3_eb_2.length = 48 := by decide

private theorem cc3_eb_3_len : cc3_eb_3.length = 48 := by decide

private theorem cc3_eb_4_len : cc3_eb_4.length = 48 := by decide

private theorem cc3_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eb_0_len]) cc3_eb_0_ok cc3_eb_1_ok

private theorem cc3_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eb_0_len, cc3_eb_1_len, List.length_append]) cc3_eall_1_ok cc3_eb_2_ok

private theorem cc3_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, List.length_append]) cc3_eall_2_ok cc3_eb_3_ok

private theorem cc3_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eall_3, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, cc3_eb_3_len, List.length_append]) cc3_eall_3_ok cc3_eb_4_ok

theorem cc3_envs_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_envs = true := cc3_eall_4_ok

private def cc3_join_1 : List CoarseCellCertDP := cc3_p00_cells ++ cc3_p01_cells

private theorem cc3_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 12984 cc3_join_1 = true := checkCoarseListDP_append cc3_p00_ok cc3_p01_ok

private def cc3_join_2 : List CoarseCellCertDP := cc3_join_1 ++ cc3_p02_cells

private theorem cc3_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 13536 cc3_join_2 = true := checkCoarseListDP_append cc3_join_1_ok cc3_p02_ok

private def cc3_join_3 : List CoarseCellCertDP := cc3_join_2 ++ cc3_p03_cells

private theorem cc3_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 14112 cc3_join_3 = true := checkCoarseListDP_append cc3_join_2_ok cc3_p03_ok

private def cc3_join_4 : List CoarseCellCertDP := cc3_join_3 ++ cc3_p04_cells

private theorem cc3_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 14752 cc3_join_4 = true := checkCoarseListDP_append cc3_join_3_ok cc3_p04_ok

private def cc3_join_5 : List CoarseCellCertDP := cc3_join_4 ++ cc3_p05_cells

private theorem cc3_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 15360 cc3_join_5 = true := checkCoarseListDP_append cc3_join_4_ok cc3_p05_ok

private def cc3_join_6 : List CoarseCellCertDP := cc3_join_5 ++ cc3_p06_cells

private theorem cc3_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 15680 cc3_join_6 = true := checkCoarseListDP_append cc3_join_5_ok cc3_p06_ok

private def cc3_join_7 : List CoarseCellCertDP := cc3_join_6 ++ cc3_p07_cells

private theorem cc3_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 16064 cc3_join_7 = true := checkCoarseListDP_append cc3_join_6_ok cc3_p07_ok

private def cc3_join_8 : List CoarseCellCertDP := cc3_join_7 ++ cc3_p08_cells

private theorem cc3_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 16448 cc3_join_8 = true := checkCoarseListDP_append cc3_join_7_ok cc3_p08_ok

private def cc3_join_9 : List CoarseCellCertDP := cc3_join_8 ++ cc3_p09_cells

private theorem cc3_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 11996 16896 cc3_join_9 = true := checkCoarseListDP_append cc3_join_8_ok cc3_p09_ok

def coarseChunk_03 : CoarseChunkBundleDP := ⟨11996, 16896, cc3_envTab, cc3_envs, cc3_join_9⟩

theorem coarseChunk_03_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_03 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_03, Bool.and_eq_true]
  exact ⟨⟨cc3_envTab_size, cc3_envs_ok⟩, cc3_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
