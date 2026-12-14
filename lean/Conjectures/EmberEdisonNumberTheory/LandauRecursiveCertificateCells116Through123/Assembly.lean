import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells116Through123.Cells116To117
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells116Through123.Cells118To119
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells116Through123.Cells120To121
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells116Through123.Cells122To123
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells116Through123

theorem cells_116_to_117 : Landau.recursiveCertificateDataRange 1200 300 160 116 2 = ⟨1658429489550, 436599798646, 201142906236, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 116 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 116 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 117 1) = _
  rw [Landau.Cell116Replay.cell116_certificateDataRange, Landau.Cell117Replay.cell117_certificateDataRange] <;> rfl

theorem cells_118_to_119 : Landau.recursiveCertificateDataRange 1200 300 160 118 2 = ⟨1660523630826, 442203855851, 203491397901, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 118 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 118 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 119 1) = _
  rw [Landau.Cell118Replay.cell118_certificateDataRange, Landau.Cell119Replay.cell119_certificateDataRange] <;> rfl

theorem cells_120_to_121 : Landau.recursiveCertificateDataRange 1200 300 160 120 2 = ⟨1662531447727, 447733918571, 205856551402, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 120 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 120 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 121 1) = _
  rw [Landau.Cell120Replay.cell120_certificateDataRange, Landau.Cell121Replay.cell121_certificateDataRange] <;> rfl

theorem cells_122_to_123 : Landau.recursiveCertificateDataRange 1200 300 160 122 2 = ⟨1664549563515, 453276265776, 208248977779, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 122 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 122 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 123 1) = _
  rw [Landau.Cell122Replay.cell122_certificateDataRange, Landau.Cell123Replay.cell123_certificateDataRange] <;> rfl

theorem cells_116_to_119 : Landau.recursiveCertificateDataRange 1200 300 160 116 4 = ⟨3318953120376, 878803654497, 404634304137, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 116 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 116 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 118 2) = _
  rw [cells_116_to_117, cells_118_to_119] <;> rfl

theorem cells_120_to_123 : Landau.recursiveCertificateDataRange 1200 300 160 120 4 = ⟨3327081011242, 901010184347, 414105529181, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 120 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 120 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 122 2) = _
  rw [cells_120_to_121, cells_122_to_123] <;> rfl

theorem cells_116_to_123 : Landau.recursiveCertificateDataRange 1200 300 160 116 8 = ⟨6646034131618, 1779813838844, 818739833318, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 116 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 116 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 120 4) = _
  rw [cells_116_to_119, cells_120_to_123] <;> rfl

end Landau.Cells116Through123
