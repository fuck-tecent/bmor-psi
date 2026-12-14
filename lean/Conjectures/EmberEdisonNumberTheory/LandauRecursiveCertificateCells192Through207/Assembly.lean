import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells192To193
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells194To195
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells196To197
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells198To199
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells200To201
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells202To203
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells204To205
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207.Cells206To207
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells192Through207

theorem cells_192_to_193 : Landau.recursiveCertificateDataRange 1200 300 160 192 2 = ⟨1687795017116, 603867222218, 308728473753, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 192 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 192 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 193 1) = _
  rw [Landau.Cell192Replay.cell192_certificateDataRange, Landau.Cell193Replay.cell193_certificateDataRange] <;> rfl

theorem cells_194_to_195 : Landau.recursiveCertificateDataRange 1200 300 160 194 2 = ⟨1687212870715, 607046323601, 312142665249, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 194 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 194 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 195 1) = _
  rw [Landau.Cell194Replay.cell194_certificateDataRange, Landau.Cell195Replay.cell195_certificateDataRange] <;> rfl

theorem cells_196_to_197 : Landau.recursiveCertificateDataRange 1200 300 160 196 2 = ⟨1686575112838, 610173559552, 315594667537, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 196 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 196 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 197 1) = _
  rw [Landau.Cell196Replay.cell196_certificateDataRange, Landau.Cell197Replay.cell197_certificateDataRange] <;> rfl

theorem cells_198_to_199 : Landau.recursiveCertificateDataRange 1200 300 160 198 2 = ⟨1685680398532, 613051816823, 319080658727, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 198 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 198 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 199 1) = _
  rw [Landau.Cell198Replay.cell198_certificateDataRange, Landau.Cell199Replay.cell199_certificateDataRange] <;> rfl

theorem cells_200_to_201 : Landau.recursiveCertificateDataRange 1200 300 160 200 2 = ⟨1684801128654, 615948487821, 322606063019, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 200 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 200 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 201 1) = _
  rw [Landau.Cell200Replay.cell200_certificateDataRange, Landau.Cell201Replay.cell201_certificateDataRange] <;> rfl

theorem cells_202_to_203 : Landau.recursiveCertificateDataRange 1200 300 160 202 2 = ⟨1683823463719, 618759327206, 326161705811, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 202 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 202 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 203 1) = _
  rw [Landau.Cell202Replay.cell202_certificateDataRange, Landau.Cell203Replay.cell203_certificateDataRange] <;> rfl

theorem cells_204_to_205 : Landau.recursiveCertificateDataRange 1200 300 160 204 2 = ⟨1682881201060, 621610483179, 329755661172, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 204 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 204 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 205 1) = _
  rw [Landau.Cell204Replay.cell204_certificateDataRange, Landau.Cell205Replay.cell205_certificateDataRange] <;> rfl

theorem cells_206_to_207 : Landau.recursiveCertificateDataRange 1200 300 160 206 2 = ⟨1681671161465, 624197572018, 333389563764, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 206 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 206 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 207 1) = _
  rw [Landau.Cell206Replay.cell206_certificateDataRange, Landau.Cell207Replay.cell207_certificateDataRange] <;> rfl

theorem cells_192_to_195 : Landau.recursiveCertificateDataRange 1200 300 160 192 4 = ⟨3375007887831, 1210913545819, 620871139002, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 192 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 192 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 194 2) = _
  rw [cells_192_to_193, cells_194_to_195] <;> rfl

theorem cells_196_to_199 : Landau.recursiveCertificateDataRange 1200 300 160 196 4 = ⟨3372255511370, 1223225376375, 634675326264, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 196 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 196 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 198 2) = _
  rw [cells_196_to_197, cells_198_to_199] <;> rfl

theorem cells_200_to_203 : Landau.recursiveCertificateDataRange 1200 300 160 200 4 = ⟨3368624592373, 1234707815027, 648767768830, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 200 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 200 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 202 2) = _
  rw [cells_200_to_201, cells_202_to_203] <;> rfl

theorem cells_204_to_207 : Landau.recursiveCertificateDataRange 1200 300 160 204 4 = ⟨3364552362525, 1245808055197, 663145224936, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 204 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 204 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 206 2) = _
  rw [cells_204_to_205, cells_206_to_207] <;> rfl

theorem cells_192_to_199 : Landau.recursiveCertificateDataRange 1200 300 160 192 8 = ⟨6747263399201, 2434138922194, 1255546465266, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 192 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 192 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 196 4) = _
  rw [cells_192_to_195, cells_196_to_199] <;> rfl

theorem cells_200_to_207 : Landau.recursiveCertificateDataRange 1200 300 160 200 8 = ⟨6733176954898, 2480515870224, 1311912993766, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 200 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 200 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 204 4) = _
  rw [cells_200_to_203, cells_204_to_207] <;> rfl

theorem cells_192_to_207 : Landau.recursiveCertificateDataRange 1200 300 160 192 16 = ⟨13480440354099, 4914654792418, 2567459459032, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 192 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 192 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 200 8) = _
  rw [cells_192_to_199, cells_200_to_207] <;> rfl

end Landau.Cells192Through207
