import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells156Through163.Cells156To157
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells156Through163.Cells158To159
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells156Through163.Cells160To161
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells156Through163.Cells162To163
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells156Through163

theorem cells_156_to_157 : Landau.recursiveCertificateDataRange 1200 300 160 156 2 = ⟨1686779947230, 536374977552, 252713496204, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 156 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 156 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 157 1) = _
  rw [Landau.Cell156Replay.cell156_certificateDataRange, Landau.Cell157Replay.cell157_certificateDataRange] <;> rfl

theorem cells_158_to_159 : Landau.recursiveCertificateDataRange 1200 300 160 158 2 = ⟨1687658631251, 540889021084, 255570573278, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 158 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 158 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 159 1) = _
  rw [Landau.Cell158Replay.cell158_certificateDataRange, Landau.Cell159Replay.cell159_certificateDataRange] <;> rfl

theorem cells_160_to_161 : Landau.recursiveCertificateDataRange 1200 300 160 160 2 = ⟨1688194069752, 545068308873, 258454089442, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 160 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 160 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 161 1) = _
  rw [Landau.Cell160Replay.cell160_certificateDataRange, Landau.Cell161Replay.cell161_certificateDataRange] <;> rfl

theorem cells_162_to_163 : Landau.recursiveCertificateDataRange 1200 300 160 162 2 = ⟨1688659189113, 549182803965, 261367341461, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 162 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 162 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 163 1) = _
  rw [Landau.Cell162Replay.cell162_certificateDataRange, Landau.Cell163Replay.cell163_certificateDataRange] <;> rfl

theorem cells_156_to_159 : Landau.recursiveCertificateDataRange 1200 300 160 156 4 = ⟨3374438578481, 1077263998636, 508284069482, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 156 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 156 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 158 2) = _
  rw [cells_156_to_157, cells_158_to_159] <;> rfl

theorem cells_160_to_163 : Landau.recursiveCertificateDataRange 1200 300 160 160 4 = ⟨3376853258865, 1094251112838, 519821430903, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 160 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 160 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 162 2) = _
  rw [cells_160_to_161, cells_162_to_163] <;> rfl

theorem cells_156_to_163 : Landau.recursiveCertificateDataRange 1200 300 160 156 8 = ⟨6751291837346, 2171515111474, 1028105500385, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 156 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 156 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 160 4) = _
  rw [cells_156_to_159, cells_160_to_163] <;> rfl

end Landau.Cells156Through163
