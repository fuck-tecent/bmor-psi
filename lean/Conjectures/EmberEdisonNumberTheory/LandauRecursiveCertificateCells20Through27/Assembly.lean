import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells20Through27.Cells20To21
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells20Through27.Cells22To23
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells20Through27.Cells24To25
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells20Through27.Cells26To27
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells20Through27

theorem cells_20_to_21 : Landau.recursiveCertificateDataRange 1200 300 160 20 2 = ⟨1476065787071, 92184546817, 111517619771, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 20 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 20 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 21 1) = _
  rw [Landau.Cell20Replay.cell20_certificateDataRange, Landau.Cell21Replay.cell21_certificateDataRange] <;> rfl

theorem cells_22_to_23 : Landau.recursiveCertificateDataRange 1200 300 160 22 2 = ⟨1481463680912, 100834172023, 112996042722, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 22 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 22 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 23 1) = _
  rw [Landau.Cell22Replay.cell22_certificateDataRange, Landau.Cell23Replay.cell23_certificateDataRange] <;> rfl

theorem cells_24_to_25 : Landau.recursiveCertificateDataRange 1200 300 160 24 2 = ⟨1486793795645, 109421776632, 114487777886, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 24 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 24 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 25 1) = _
  rw [Landau.Cell24Replay.cell24_certificateDataRange, Landau.Cell25Replay.cell25_certificateDataRange] <;> rfl

theorem cells_26_to_27 : Landau.recursiveCertificateDataRange 1200 300 160 26 2 = ⟨1492058447650, 117946704721, 115995957169, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 26 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 26 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 27 1) = _
  rw [Landau.Cell26Replay.cell26_certificateDataRange, Landau.Cell27Replay.cell27_certificateDataRange] <;> rfl

theorem cells_20_to_23 : Landau.recursiveCertificateDataRange 1200 300 160 20 4 = ⟨2957529467983, 193018718840, 224513662493, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 20 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 20 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 22 2) = _
  rw [cells_20_to_21, cells_22_to_23] <;> rfl

theorem cells_24_to_27 : Landau.recursiveCertificateDataRange 1200 300 160 24 4 = ⟨2978852243295, 227368481353, 230483735055, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 24 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 24 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 26 2) = _
  rw [cells_24_to_25, cells_26_to_27] <;> rfl

theorem cells_20_to_27 : Landau.recursiveCertificateDataRange 1200 300 160 20 8 = ⟨5936381711278, 420387200193, 454997397548, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 20 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 20 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 24 4) = _
  rw [cells_20_to_23, cells_24_to_27] <;> rfl

end Landau.Cells20Through27
