import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191.Cells180To181
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191.Cells182To183
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191.Cells184To185
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191.Cells186To187
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191.Cells188To189
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells180Through191.Cells190To191
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells180Through191

theorem cells_180_to_181 : Landau.recursiveCertificateDataRange 1200 300 160 180 2 = ⟨1690352608113, 584023118049, 288927839991, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 180 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 180 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 181 1) = _
  rw [Landau.Cell180Replay.cell180_certificateDataRange, Landau.Cell181Replay.cell181_certificateDataRange] <;> rfl

theorem cells_182_to_183 : Landau.recursiveCertificateDataRange 1200 300 160 182 2 = ⟨1690015935077, 587401987384, 292146750184, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 182 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 182 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 183 1) = _
  rw [Landau.Cell182Replay.cell182_certificateDataRange, Landau.Cell183Replay.cell183_certificateDataRange] <;> rfl

theorem cells_184_to_185 : Landau.recursiveCertificateDataRange 1200 300 160 184 2 = ⟨1689733709870, 590843350395, 295396807677, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 184 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 184 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 185 1) = _
  rw [Landau.Cell184Replay.cell184_certificateDataRange, Landau.Cell185Replay.cell185_certificateDataRange] <;> rfl

theorem cells_186_to_187 : Landau.recursiveCertificateDataRange 1200 300 160 186 2 = ⟨1689474773760, 594317802350, 298676640643, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 186 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 186 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 187 1) = _
  rw [Landau.Cell186Replay.cell186_certificateDataRange, Landau.Cell187Replay.cell187_certificateDataRange] <;> rfl

theorem cells_188_to_189 : Landau.recursiveCertificateDataRange 1200 300 160 188 2 = ⟨1688843213184, 597421086315, 301994979677, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 188 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 188 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 189 1) = _
  rw [Landau.Cell188Replay.cell188_certificateDataRange, Landau.Cell189Replay.cell189_certificateDataRange] <;> rfl

theorem cells_190_to_191 : Landau.recursiveCertificateDataRange 1200 300 160 190 2 = ⟨1688507762377, 600830028482, 305344124499, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 190 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 190 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 191 1) = _
  rw [Landau.Cell190Replay.cell190_certificateDataRange, Landau.Cell191Replay.cell191_certificateDataRange] <;> rfl

theorem cells_180_to_183 : Landau.recursiveCertificateDataRange 1200 300 160 180 4 = ⟨3380368543190, 1171425105433, 581074590175, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 180 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 180 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 182 2) = _
  rw [cells_180_to_181, cells_182_to_183] <;> rfl

theorem cells_184_to_187 : Landau.recursiveCertificateDataRange 1200 300 160 184 4 = ⟨3379208483630, 1185161152745, 594073448320, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 184 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 184 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 186 2) = _
  rw [cells_184_to_185, cells_186_to_187] <;> rfl

theorem cells_188_to_191 : Landau.recursiveCertificateDataRange 1200 300 160 188 4 = ⟨3377350975561, 1198251114797, 607339104176, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 188 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 188 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 190 2) = _
  rw [cells_188_to_189, cells_190_to_191] <;> rfl

theorem cells_180_to_187 : Landau.recursiveCertificateDataRange 1200 300 160 180 8 = ⟨6759577026820, 2356586258178, 1175148038495, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 180 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 180 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 184 4) = _
  rw [cells_180_to_183, cells_184_to_187] <;> rfl

theorem cells_180_to_191 : Landau.recursiveCertificateDataRange 1200 300 160 180 12 = ⟨10136928002381, 3554837372975, 1782487142671, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 180 8 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 180 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 188 4) = _
  rw [cells_180_to_187, cells_188_to_191] <;> rfl

end Landau.Cells180Through191
