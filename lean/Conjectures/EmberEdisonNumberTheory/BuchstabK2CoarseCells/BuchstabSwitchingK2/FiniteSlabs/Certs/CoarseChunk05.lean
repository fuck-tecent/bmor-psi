import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc5_eb_0_len : cc5_eb_0.length = 48 := by decide

private theorem cc5_eb_1_len : cc5_eb_1.length = 48 := by decide

private theorem cc5_eb_2_len : cc5_eb_2.length = 48 := by decide

private theorem cc5_eb_3_len : cc5_eb_3.length = 48 := by decide

private theorem cc5_eb_4_len : cc5_eb_4.length = 48 := by decide

private theorem cc5_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eb_0_len]) cc5_eb_0_ok cc5_eb_1_ok

private theorem cc5_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eb_0_len, cc5_eb_1_len, List.length_append]) cc5_eall_1_ok cc5_eb_2_ok

private theorem cc5_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, List.length_append]) cc5_eall_2_ok cc5_eb_3_ok

private theorem cc5_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eall_3, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, cc5_eb_3_len, List.length_append]) cc5_eall_3_ok cc5_eb_4_ok

theorem cc5_envs_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_envs = true := cc5_eall_4_ok

private def cc5_join_1 : List CoarseCellCertDP := cc5_p00_cells ++ cc5_p01_cells

private theorem cc5_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 25536 cc5_join_1 = true := checkCoarseListDP_append cc5_p00_ok cc5_p01_ok

private def cc5_join_2 : List CoarseCellCertDP := cc5_join_1 ++ cc5_p02_cells

private theorem cc5_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 26256 cc5_join_2 = true := checkCoarseListDP_append cc5_join_1_ok cc5_p02_ok

private def cc5_join_3 : List CoarseCellCertDP := cc5_join_2 ++ cc5_p03_cells

private theorem cc5_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 27392 cc5_join_3 = true := checkCoarseListDP_append cc5_join_2_ok cc5_p03_ok

private def cc5_join_4 : List CoarseCellCertDP := cc5_join_3 ++ cc5_p04_cells

private theorem cc5_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 28608 cc5_join_4 = true := checkCoarseListDP_append cc5_join_3_ok cc5_p04_ok

private def cc5_join_5 : List CoarseCellCertDP := cc5_join_4 ++ cc5_p05_cells

private theorem cc5_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 29952 cc5_join_5 = true := checkCoarseListDP_append cc5_join_4_ok cc5_p05_ok

private def cc5_join_6 : List CoarseCellCertDP := cc5_join_5 ++ cc5_p06_cells

private theorem cc5_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 30848 cc5_join_6 = true := checkCoarseListDP_append cc5_join_5_ok cc5_p06_ok

private def cc5_join_7 : List CoarseCellCertDP := cc5_join_6 ++ cc5_p07_cells

private theorem cc5_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 31248 cc5_join_7 = true := checkCoarseListDP_append cc5_join_6_ok cc5_p07_ok

private def cc5_join_8 : List CoarseCellCertDP := cc5_join_7 ++ cc5_p08_cells

private theorem cc5_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 31744 cc5_join_8 = true := checkCoarseListDP_append cc5_join_7_ok cc5_p08_ok

private def cc5_join_9 : List CoarseCellCertDP := cc5_join_8 ++ cc5_p09_cells

private theorem cc5_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 23360 32320 cc5_join_9 = true := checkCoarseListDP_append cc5_join_8_ok cc5_p09_ok

def coarseChunk_05 : CoarseChunkBundleDP := ⟨23360, 32320, cc5_envTab, cc5_envs, cc5_join_9⟩

theorem coarseChunk_05_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_05 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_05, Bool.and_eq_true]
  exact ⟨⟨cc5_envTab_size, cc5_envs_ok⟩, cc5_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
