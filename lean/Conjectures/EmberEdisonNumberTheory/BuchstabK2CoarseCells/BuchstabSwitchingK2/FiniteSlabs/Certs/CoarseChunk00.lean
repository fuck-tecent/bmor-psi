import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00Tab
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00Env0
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseCells.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00P09

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk00 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc0_eb_0_len : cc0_eb_0.length = 48 := by decide

private theorem cc0_eb_1_len : cc0_eb_1.length = 48 := by decide

private theorem cc0_eb_2_len : cc0_eb_2.length = 48 := by decide

private theorem cc0_eb_3_len : cc0_eb_3.length = 48 := by decide

private theorem cc0_eb_4_len : cc0_eb_4.length = 48 := by decide

private theorem cc0_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc0_envTab 0 cc0_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc0_eb_0_len]) cc0_eb_0_ok cc0_eb_1_ok

private theorem cc0_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc0_envTab 0 cc0_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc0_eall_1, cc0_eb_0_len, cc0_eb_1_len, List.length_append]) cc0_eall_1_ok cc0_eb_2_ok

private theorem cc0_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc0_envTab 0 cc0_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc0_eall_1, cc0_eall_2, cc0_eb_0_len, cc0_eb_1_len, cc0_eb_2_len, List.length_append]) cc0_eall_2_ok cc0_eb_3_ok

private theorem cc0_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc0_envTab 0 cc0_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc0_eall_1, cc0_eall_2, cc0_eall_3, cc0_eb_0_len, cc0_eb_1_len, cc0_eb_2_len, cc0_eb_3_len, List.length_append]) cc0_eall_3_ok cc0_eb_4_ok

theorem cc0_envs_ok : checkCoarseEnvList coarseSharedGrids cc0_envTab 0 cc0_envs = true := cc0_eall_4_ok

private def cc0_join_1 : List CoarseCellCertDP := cc0_p00_cells ++ cc0_p01_cells

private theorem cc0_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 3928 cc0_join_1 = true := checkCoarseListDP_append cc0_p00_ok cc0_p01_ok

private def cc0_join_2 : List CoarseCellCertDP := cc0_join_1 ++ cc0_p02_cells

private theorem cc0_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 4072 cc0_join_2 = true := checkCoarseListDP_append cc0_join_1_ok cc0_p02_ok

private def cc0_join_3 : List CoarseCellCertDP := cc0_join_2 ++ cc0_p03_cells

private theorem cc0_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 4216 cc0_join_3 = true := checkCoarseListDP_append cc0_join_2_ok cc0_p03_ok

private def cc0_join_4 : List CoarseCellCertDP := cc0_join_3 ++ cc0_p04_cells

private theorem cc0_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 4376 cc0_join_4 = true := checkCoarseListDP_append cc0_join_3_ok cc0_p04_ok

private def cc0_join_5 : List CoarseCellCertDP := cc0_join_4 ++ cc0_p05_cells

private theorem cc0_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 4552 cc0_join_5 = true := checkCoarseListDP_append cc0_join_4_ok cc0_p05_ok

private def cc0_join_6 : List CoarseCellCertDP := cc0_join_5 ++ cc0_p06_cells

private theorem cc0_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 4744 cc0_join_6 = true := checkCoarseListDP_append cc0_join_5_ok cc0_p06_ok

private def cc0_join_7 : List CoarseCellCertDP := cc0_join_6 ++ cc0_p07_cells

private theorem cc0_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 4950 cc0_join_7 = true := checkCoarseListDP_append cc0_join_6_ok cc0_p07_ok

private def cc0_join_8 : List CoarseCellCertDP := cc0_join_7 ++ cc0_p08_cells

private theorem cc0_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 5130 cc0_join_8 = true := checkCoarseListDP_append cc0_join_7_ok cc0_p08_ok

private def cc0_join_9 : List CoarseCellCertDP := cc0_join_8 ++ cc0_p09_cells

private theorem cc0_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc0_envTab 3684 5366 cc0_join_9 = true := checkCoarseListDP_append cc0_join_8_ok cc0_p09_ok

def coarseChunk_00 : CoarseChunkBundleDP := ⟨3684, 5366, cc0_envTab, cc0_envs, cc0_join_9⟩

theorem coarseChunk_00_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_00 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_00, Bool.and_eq_true]
  exact ⟨⟨cc0_envTab_size, cc0_envs_ok⟩, cc0_join_9_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
