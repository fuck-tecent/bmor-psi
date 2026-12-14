import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells148Through155.Cells148To149
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells148Through155.Cells150To151
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells148Through155.Cells152To153
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells148Through155.Cells154To155
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells148Through155

theorem cells_148_to_149 : Landau.recursiveCertificateDataRange 1200 300 160 148 2 = ⟨1683589489437, 518697487227, 241573533698, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 148 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 148 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 149 1) = _
  rw [Landau.Cell148Replay.cell148_certificateDataRange, Landau.Cell149Replay.cell149_certificateDataRange] <;> rfl

theorem cells_150_to_151 : Landau.recursiveCertificateDataRange 1200 300 160 150 2 = ⟨1684465158345, 523187264298, 244315406091, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 150 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 150 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 151 1) = _
  rw [Landau.Cell150Replay.cell150_certificateDataRange, Landau.Cell151Replay.cell151_certificateDataRange] <;> rfl

theorem cells_152_to_153 : Landau.recursiveCertificateDataRange 1200 300 160 152 2 = ⟨1685366249864, 527703218674, 247090156343, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 152 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 152 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 153 1) = _
  rw [Landau.Cell152Replay.cell152_certificateDataRange, Landau.Cell153Replay.cell153_certificateDataRange] <;> rfl

theorem cells_154_to_155 : Landau.recursiveCertificateDataRange 1200 300 160 154 2 = ⟨1686220370836, 532184523042, 249886537044, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 154 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 154 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 155 1) = _
  rw [Landau.Cell154Replay.cell154_certificateDataRange, Landau.Cell155Replay.cell155_certificateDataRange] <;> rfl

theorem cells_148_to_151 : Landau.recursiveCertificateDataRange 1200 300 160 148 4 = ⟨3368054647782, 1041884751525, 485888939789, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 148 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 148 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 150 2) = _
  rw [cells_148_to_149, cells_150_to_151] <;> rfl

theorem cells_152_to_155 : Landau.recursiveCertificateDataRange 1200 300 160 152 4 = ⟨3371586620700, 1059887741716, 496976693387, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 152 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 152 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 154 2) = _
  rw [cells_152_to_153, cells_154_to_155] <;> rfl

theorem cells_148_to_155 : Landau.recursiveCertificateDataRange 1200 300 160 148 8 = ⟨6739641268482, 2101772493241, 982865633176, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 148 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 148 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 152 4) = _
  rw [cells_148_to_151, cells_152_to_155] <;> rfl

end Landau.Cells148Through155
