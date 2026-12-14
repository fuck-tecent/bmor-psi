import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells140Through147.Cells140To141
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells140Through147.Cells142To143
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells140Through147.Cells144To145
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells140Through147.Cells146To147
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells140Through147

theorem cells_140_to_141 : Landau.recursiveCertificateDataRange 1200 300 160 140 2 = ⟨1678989477226, 499715556679, 230861605626, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 140 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 140 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 141 1) = _
  rw [Landau.Cell140Replay.cell140_certificateDataRange, Landau.Cell141Replay.cell141_certificateDataRange] <;> rfl

theorem cells_142_to_143 : Landau.recursiveCertificateDataRange 1200 300 160 142 2 = ⟨1680174216128, 504489028915, 233497438523, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 142 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 142 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 143 1) = _
  rw [Landau.Cell142Replay.cell142_certificateDataRange, Landau.Cell143Replay.cell143_certificateDataRange] <;> rfl

theorem cells_144_to_145 : Landau.recursiveCertificateDataRange 1200 300 160 144 2 = ⟨1681447085868, 509352222840, 236164073883, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 144 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 144 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 145 1) = _
  rw [Landau.Cell144Replay.cell144_certificateDataRange, Landau.Cell145Replay.cell145_certificateDataRange] <;> rfl

theorem cells_146_to_147 : Landau.recursiveCertificateDataRange 1200 300 160 146 2 = ⟨1682444127026, 513948268493, 238854726635, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 146 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 146 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 147 1) = _
  rw [Landau.Cell146Replay.cell146_certificateDataRange, Landau.Cell147Replay.cell147_certificateDataRange] <;> rfl

theorem cells_140_to_143 : Landau.recursiveCertificateDataRange 1200 300 160 140 4 = ⟨3359163693354, 1004204585594, 464359044149, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 140 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 140 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 142 2) = _
  rw [cells_140_to_141, cells_142_to_143] <;> rfl

theorem cells_144_to_147 : Landau.recursiveCertificateDataRange 1200 300 160 144 4 = ⟨3363891212894, 1023300491333, 475018800518, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 144 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 144 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 146 2) = _
  rw [cells_144_to_145, cells_146_to_147] <;> rfl

theorem cells_140_to_147 : Landau.recursiveCertificateDataRange 1200 300 160 140 8 = ⟨6723054906248, 2027505076927, 939377844667, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 140 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 140 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 144 4) = _
  rw [cells_140_to_143, cells_144_to_147] <;> rfl

end Landau.Cells140Through147
