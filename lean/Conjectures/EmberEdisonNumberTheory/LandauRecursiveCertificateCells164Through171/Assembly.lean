import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells164Through171.Cells164To165
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells164Through171.Cells166To167
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells164Through171.Cells168To169
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells164Through171.Cells170To171
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells164Through171

theorem cells_164_to_165 : Landau.recursiveCertificateDataRange 1200 300 160 164 2 = ⟨1689264175366, 553444608728, 264308750216, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 164 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 164 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 165 1) = _
  rw [Landau.Cell164Replay.cell164_certificateDataRange, Landau.Cell165Replay.cell165_certificateDataRange] <;> rfl

theorem cells_166_to_167 : Landau.recursiveCertificateDataRange 1200 300 160 166 2 = ⟨1689655554961, 557499299399, 267279606907, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 166 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 166 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 167 1) = _
  rw [Landau.Cell166Replay.cell166_certificateDataRange, Landau.Cell167Replay.cell167_certificateDataRange] <;> rfl

theorem cells_168_to_169 : Landau.recursiveCertificateDataRange 1200 300 160 168 2 = ⟨1689925945975, 561437351977, 270282398830, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 168 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 168 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 169 1) = _
  rw [Landau.Cell168Replay.cell168_certificateDataRange, Landau.Cell169Replay.cell169_certificateDataRange] <;> rfl

theorem cells_170_to_171 : Landau.recursiveCertificateDataRange 1200 300 160 170 2 = ⟨1690047029096, 565235199901, 273312722035, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 170 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 170 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 171 1) = _
  rw [Landau.Cell170Replay.cell170_certificateDataRange, Landau.Cell171Replay.cell171_certificateDataRange] <;> rfl

theorem cells_164_to_167 : Landau.recursiveCertificateDataRange 1200 300 160 164 4 = ⟨3378919730327, 1110943908127, 531588357123, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 164 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 164 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 166 2) = _
  rw [cells_164_to_165, cells_166_to_167] <;> rfl

theorem cells_168_to_171 : Landau.recursiveCertificateDataRange 1200 300 160 168 4 = ⟨3379972975071, 1126672551878, 543595120865, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 168 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 168 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 170 2) = _
  rw [cells_168_to_169, cells_170_to_171] <;> rfl

theorem cells_164_to_171 : Landau.recursiveCertificateDataRange 1200 300 160 164 8 = ⟨6758892705398, 2237616460005, 1075183477988, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 164 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 164 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 168 4) = _
  rw [cells_164_to_167, cells_168_to_171] <;> rfl

end Landau.Cells164Through171
