import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells92Through99.Cells92To93
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells92Through99.Cells94To95
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells92Through99.Cells96To97
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells92Through99.Cells98To99
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells92Through99

theorem cells_92_to_93 : Landau.recursiveCertificateDataRange 1200 300 160 92 2 = ⟨1627727072206, 364192761178, 174714904449, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 92 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 92 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 93 1) = _
  rw [Landau.Cell92Replay.cell92_certificateDataRange, Landau.Cell93Replay.cell93_certificateDataRange] <;> rfl

theorem cells_94_to_95 : Landau.recursiveCertificateDataRange 1200 300 160 94 2 = ⟨1630629718940, 370537796857, 176802773226, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 94 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 94 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 95 1) = _
  rw [Landau.Cell94Replay.cell94_certificateDataRange, Landau.Cell95Replay.cell95_certificateDataRange] <;> rfl

theorem cells_96_to_97 : Landau.recursiveCertificateDataRange 1200 300 160 96 2 = ⟨1633540809311, 376898132760, 178909798222, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 96 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 96 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 97 1) = _
  rw [Landau.Cell96Replay.cell96_certificateDataRange, Landau.Cell97Replay.cell97_certificateDataRange] <;> rfl

theorem cells_98_to_99 : Landau.recursiveCertificateDataRange 1200 300 160 98 2 = ⟨1636352460984, 383164178134, 181037921538, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 98 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 98 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 99 1) = _
  rw [Landau.Cell98Replay.cell98_certificateDataRange, Landau.Cell99Replay.cell99_certificateDataRange] <;> rfl

theorem cells_92_to_95 : Landau.recursiveCertificateDataRange 1200 300 160 92 4 = ⟨3258356791146, 734730558035, 351517677675, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 92 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 92 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 94 2) = _
  rw [cells_92_to_93, cells_94_to_95] <;> rfl

theorem cells_96_to_99 : Landau.recursiveCertificateDataRange 1200 300 160 96 4 = ⟨3269893270295, 760062310894, 359947719760, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 96 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 96 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 98 2) = _
  rw [cells_96_to_97, cells_98_to_99] <;> rfl

theorem cells_92_to_99 : Landau.recursiveCertificateDataRange 1200 300 160 92 8 = ⟨6528250061441, 1494792868929, 711465397435, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 92 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 92 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 96 4) = _
  rw [cells_92_to_95, cells_96_to_99] <;> rfl

end Landau.Cells92Through99
