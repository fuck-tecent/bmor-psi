import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells108Through115.Cells108To109
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells108Through115.Cells110To111
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells108Through115.Cells112To113
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells108Through115.Cells114To115
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells108Through115

theorem cells_108_to_109 : Landau.recursiveCertificateDataRange 1200 300 160 108 2 = ⟨1649307300569, 413482368329, 191989208756, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 108 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 108 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 109 1) = _
  rw [Landau.Cell108Replay.cell108_certificateDataRange, Landau.Cell109Replay.cell109_certificateDataRange] <;> rfl

theorem cells_110_to_111 : Landau.recursiveCertificateDataRange 1200 300 160 110 2 = ⟨1651701398332, 419367107127, 194243614323, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 110 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 110 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 111 1) = _
  rw [Landau.Cell110Replay.cell110_certificateDataRange, Landau.Cell111Replay.cell111_certificateDataRange] <;> rfl

theorem cells_112_to_113 : Landau.recursiveCertificateDataRange 1200 300 160 112 2 = ⟨1653979226019, 425137292978, 196524257604, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 112 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 112 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 113 1) = _
  rw [Landau.Cell112Replay.cell112_certificateDataRange, Landau.Cell113Replay.cell113_certificateDataRange] <;> rfl

theorem cells_114_to_115 : Landau.recursiveCertificateDataRange 1200 300 160 114 2 = ⟨1656253533174, 430916624787, 198820444427, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 114 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 114 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 115 1) = _
  rw [Landau.Cell114Replay.cell114_certificateDataRange, Landau.Cell115Replay.cell115_certificateDataRange] <;> rfl

theorem cells_108_to_111 : Landau.recursiveCertificateDataRange 1200 300 160 108 4 = ⟨3301008698901, 832849475456, 386232823079, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 108 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 108 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 110 2) = _
  rw [cells_108_to_109, cells_110_to_111] <;> rfl

theorem cells_112_to_115 : Landau.recursiveCertificateDataRange 1200 300 160 112 4 = ⟨3310232759193, 856053917765, 395344702031, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 112 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 112 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 114 2) = _
  rw [cells_112_to_113, cells_114_to_115] <;> rfl

theorem cells_108_to_115 : Landau.recursiveCertificateDataRange 1200 300 160 108 8 = ⟨6611241458094, 1688903393221, 781577525110, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 108 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 108 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 112 4) = _
  rw [cells_108_to_111, cells_112_to_115] <;> rfl

end Landau.Cells108Through115
