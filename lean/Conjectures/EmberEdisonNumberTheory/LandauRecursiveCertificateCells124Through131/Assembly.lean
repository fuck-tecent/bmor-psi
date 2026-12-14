import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells124Through131.Cells124To125
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells124Through131.Cells126To127
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells124Through131.Cells128To129
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells124Through131.Cells130To131
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells124Through131

theorem cells_124_to_125 : Landau.recursiveCertificateDataRange 1200 300 160 124 2 = ⟨1666414580492, 458671527447, 210664918643, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 124 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 124 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 125 1) = _
  rw [Landau.Cell124Replay.cell124_certificateDataRange, Landau.Cell125Replay.cell125_certificateDataRange] <;> rfl

theorem cells_126_to_127 : Landau.recursiveCertificateDataRange 1200 300 160 126 2 = ⟨1668217814483, 464013832666, 213101833007, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 126 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 126 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 127 1) = _
  rw [Landau.Cell126Replay.cell126_certificateDataRange, Landau.Cell127Replay.cell127_certificateDataRange] <;> rfl

theorem cells_128_to_129 : Landau.recursiveCertificateDataRange 1200 300 160 128 2 = ⟨1669955243300, 469293986033, 215565169661, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 128 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 128 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 129 1) = _
  rw [Landau.Cell128Replay.cell128_certificateDataRange, Landau.Cell129Replay.cell129_certificateDataRange] <;> rfl

theorem cells_130_to_131 : Landau.recursiveCertificateDataRange 1200 300 160 130 2 = ⟨1671692839714, 474580893864, 218052273689, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 130 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 130 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 131 1) = _
  rw [Landau.Cell130Replay.cell130_certificateDataRange, Landau.Cell131Replay.cell131_certificateDataRange] <;> rfl

theorem cells_124_to_127 : Landau.recursiveCertificateDataRange 1200 300 160 124 4 = ⟨3334632394975, 922685360113, 423766751650, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 124 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 124 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 126 2) = _
  rw [cells_124_to_125, cells_126_to_127] <;> rfl

theorem cells_128_to_131 : Landau.recursiveCertificateDataRange 1200 300 160 128 4 = ⟨3341648083014, 943874879897, 433617443350, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 128 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 128 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 130 2) = _
  rw [cells_128_to_129, cells_130_to_131] <;> rfl

theorem cells_124_to_131 : Landau.recursiveCertificateDataRange 1200 300 160 124 8 = ⟨6676280477989, 1866560240010, 857384195000, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 124 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 124 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 128 4) = _
  rw [cells_124_to_127, cells_128_to_131] <;> rfl

end Landau.Cells124Through131
