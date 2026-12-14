import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells28Through35.Cells28To29
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells28Through35.Cells30To31
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells28Through35.Cells32To33
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells28Through35.Cells34To35
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells28Through35

theorem cells_28_to_29 : Landau.recursiveCertificateDataRange 1200 300 160 28 2 = ⟨1497254970483, 126409735023, 117517296468, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 28 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 28 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 29 1) = _
  rw [Landau.Cell28Replay.cell28_certificateDataRange, Landau.Cell29Replay.cell29_certificateDataRange] <;> rfl

theorem cells_30_to_31 : Landau.recursiveCertificateDataRange 1200 300 160 30 2 = ⟨1502389161248, 134816035161, 119052588009, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 30 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 30 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 31 1) = _
  rw [Landau.Cell30Replay.cell30_certificateDataRange, Landau.Cell31Replay.cell31_certificateDataRange] <;> rfl

theorem cells_32_to_33 : Landau.recursiveCertificateDataRange 1200 300 160 32 2 = ⟨1507453975942, 143158021560, 120602535742, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 32 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 32 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 33 1) = _
  rw [Landau.Cell32Replay.cell32_certificateDataRange, Landau.Cell33Replay.cell33_certificateDataRange] <;> rfl

theorem cells_34_to_35 : Landau.recursiveCertificateDataRange 1200 300 160 34 2 = ⟨1512455647494, 151440603141, 122168629954, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 34 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 34 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 35 1) = _
  rw [Landau.Cell34Replay.cell34_certificateDataRange, Landau.Cell35Replay.cell35_certificateDataRange] <;> rfl

theorem cells_28_to_31 : Landau.recursiveCertificateDataRange 1200 300 160 28 4 = ⟨2999644131731, 261225770184, 236569884477, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 28 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 28 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 30 2) = _
  rw [cells_28_to_29, cells_30_to_31] <;> rfl

theorem cells_32_to_35 : Landau.recursiveCertificateDataRange 1200 300 160 32 4 = ⟨3019909623436, 294598624701, 242771165696, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 32 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 32 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 34 2) = _
  rw [cells_32_to_33, cells_34_to_35] <;> rfl

theorem cells_28_to_35 : Landau.recursiveCertificateDataRange 1200 300 160 28 8 = ⟨6019553755167, 555824394885, 479341050173, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 28 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 28 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 32 4) = _
  rw [cells_28_to_31, cells_32_to_35] <;> rfl

end Landau.Cells28Through35
