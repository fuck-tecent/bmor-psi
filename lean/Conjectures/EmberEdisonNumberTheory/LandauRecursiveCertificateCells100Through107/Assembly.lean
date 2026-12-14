import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells100Through107.Cells100To101
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells100Through107.Cells102To103
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells100Through107.Cells104To105
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells100Through107.Cells106To107
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells100Through107

theorem cells_100_to_101 : Landau.recursiveCertificateDataRange 1200 300 160 100 2 = ⟨1639074347122, 389349075148, 183183910106, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 100 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 100 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 101 1) = _
  rw [Landau.Cell100Replay.cell100_certificateDataRange, Landau.Cell101Replay.cell101_certificateDataRange] <;> rfl

theorem cells_102_to_103 : Landau.recursiveCertificateDataRange 1200 300 160 102 2 = ⟨1641769278975, 395510558344, 185353079768, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 102 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 102 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 103 1) = _
  rw [Landau.Cell102Replay.cell102_certificateDataRange, Landau.Cell103Replay.cell103_certificateDataRange] <;> rfl

theorem cells_104_to_105 : Landau.recursiveCertificateDataRange 1200 300 160 104 2 = ⟨1644313566927, 401527566216, 187543043384, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 104 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 104 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 105 1) = _
  rw [Landau.Cell104Replay.cell104_certificateDataRange, Landau.Cell105Replay.cell105_certificateDataRange] <;> rfl

theorem cells_106_to_107 : Landau.recursiveCertificateDataRange 1200 300 160 106 2 = ⟨1646872423000, 407562757811, 189756598120, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 106 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 106 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 107 1) = _
  rw [Landau.Cell106Replay.cell106_certificateDataRange, Landau.Cell107Replay.cell107_certificateDataRange] <;> rfl

theorem cells_100_to_103 : Landau.recursiveCertificateDataRange 1200 300 160 100 4 = ⟨3280843626097, 784859633492, 368536989874, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 100 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 100 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 102 2) = _
  rw [cells_100_to_101, cells_102_to_103] <;> rfl

theorem cells_104_to_107 : Landau.recursiveCertificateDataRange 1200 300 160 104 4 = ⟨3291185989927, 809090324027, 377299641504, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 104 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 104 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 106 2) = _
  rw [cells_104_to_105, cells_106_to_107] <;> rfl

theorem cells_100_to_107 : Landau.recursiveCertificateDataRange 1200 300 160 100 8 = ⟨6572029616024, 1593949957519, 745836631378, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 100 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 100 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 104 4) = _
  rw [cells_100_to_103, cells_104_to_107] <;> rfl

end Landau.Cells100Through107
