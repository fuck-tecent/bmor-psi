import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19.Cells12To13
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19.Cells14To15
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19.Cells16To17
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells12Through19.Cells18To19
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells12Through19

theorem cells_12_to_13 : Landau.recursiveCertificateDataRange 1200 300 160 12 2 = ⟨1453798634302, 56961078598, 105740896182, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 12 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 12 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 13 1) = _
  rw [Landau.Cell12Replay.cell12_certificateDataRange, Landau.Cell13Replay.cell13_certificateDataRange] <;> rfl

theorem cells_14_to_15 : Landau.recursiveCertificateDataRange 1200 300 160 14 2 = ⟨1459466038232, 65859830380, 107164980521, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 14 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 14 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 15 1) = _
  rw [Landau.Cell14Replay.cell14_certificateDataRange, Landau.Cell15Replay.cell15_certificateDataRange] <;> rfl

theorem cells_16_to_17 : Landau.recursiveCertificateDataRange 1200 300 160 16 2 = ⟨1465066671112, 74696962878, 108602362575, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 16 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 16 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 17 1) = _
  rw [Landau.Cell16Replay.cell16_certificateDataRange, Landau.Cell17Replay.cell17_certificateDataRange] <;> rfl

theorem cells_18_to_19 : Landau.recursiveCertificateDataRange 1200 300 160 18 2 = ⟨1470598594060, 83471998869, 110051733686, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 18 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 18 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 19 1) = _
  rw [Landau.Cell18Replay.cell18_certificateDataRange, Landau.Cell19Replay.cell19_certificateDataRange] <;> rfl

theorem cells_12_to_15 : Landau.recursiveCertificateDataRange 1200 300 160 12 4 = ⟨2913264672534, 122820908978, 212905876703, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 12 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 12 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 14 2) = _
  rw [cells_12_to_13, cells_14_to_15] <;> rfl

theorem cells_16_to_19 : Landau.recursiveCertificateDataRange 1200 300 160 16 4 = ⟨2935665265172, 158168961747, 218654096261, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 16 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 16 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 18 2) = _
  rw [cells_16_to_17, cells_18_to_19] <;> rfl

theorem cells_12_to_19 : Landau.recursiveCertificateDataRange 1200 300 160 12 8 = ⟨5848929937706, 280989870725, 431559972964, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 12 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 12 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 16 4) = _
  rw [cells_12_to_15, cells_16_to_19] <;> rfl

end Landau.Cells12Through19
