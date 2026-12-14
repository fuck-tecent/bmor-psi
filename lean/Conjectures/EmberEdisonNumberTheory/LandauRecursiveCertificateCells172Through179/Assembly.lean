import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells172Through179.Cells172To173
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells172Through179.Cells174To175
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells172Through179.Cells176To177
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells172Through179.Cells178To179
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells172Through179

theorem cells_172_to_173 : Landau.recursiveCertificateDataRange 1200 300 160 172 2 = ⟨1690249373520, 569122465929, 276371876089, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 172 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 172 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 173 1) = _
  rw [Landau.Cell172Replay.cell172_certificateDataRange, Landau.Cell173Replay.cell173_certificateDataRange] <;> rfl

theorem cells_174_to_175 : Landau.recursiveCertificateDataRange 1200 300 160 174 2 = ⟨1690559239213, 573122179528, 279463448282, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 174 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 174 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 175 1) = _
  rw [Landau.Cell174Replay.cell174_certificateDataRange, Landau.Cell175Replay.cell175_certificateDataRange] <;> rfl

theorem cells_176_to_177 : Landau.recursiveCertificateDataRange 1200 300 160 176 2 = ⟨1690420854462, 576680267425, 282586101671, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 176 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 176 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 177 1) = _
  rw [Landau.Cell176Replay.cell176_certificateDataRange, Landau.Cell177Replay.cell177_certificateDataRange] <;> rfl

theorem cells_178_to_179 : Landau.recursiveCertificateDataRange 1200 300 160 178 2 = ⟨1690353426651, 580316623140, 285739515472, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 178 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 178 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 179 1) = _
  rw [Landau.Cell178Replay.cell178_certificateDataRange, Landau.Cell179Replay.cell179_certificateDataRange] <;> rfl

theorem cells_172_to_175 : Landau.recursiveCertificateDataRange 1200 300 160 172 4 = ⟨3380808612733, 1142244645457, 555835324371, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 172 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 172 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 174 2) = _
  rw [cells_172_to_173, cells_174_to_175] <;> rfl

theorem cells_176_to_179 : Landau.recursiveCertificateDataRange 1200 300 160 176 4 = ⟨3380774281113, 1156996890565, 568325617143, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 176 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 176 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 178 2) = _
  rw [cells_176_to_177, cells_178_to_179] <;> rfl

theorem cells_172_to_179 : Landau.recursiveCertificateDataRange 1200 300 160 172 8 = ⟨6761582893846, 2299241536022, 1124160941514, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 172 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 172 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 176 4) = _
  rw [cells_172_to_175, cells_176_to_179] <;> rfl

end Landau.Cells172Through179
