import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells224To225
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells226To227
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells228To229
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells230To231
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells232To233
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells234To235
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells236To237
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239.Cells238To239
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells224Through239

theorem cells_224_to_225 : Landau.recursiveCertificateDataRange 1200 300 160 224 2 = ⟨1668408487096, 645473138370, 367768679387, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 224 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 224 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 225 1) = _
  rw [Landau.Cell224Replay.cell224_certificateDataRange, Landau.Cell225Replay.cell225_certificateDataRange] <;> rfl

theorem cells_226_to_227 : Landau.recursiveCertificateDataRange 1200 300 160 226 2 = ⟨1666614410603, 647557567712, 371782575134, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 226 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 226 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 227 1) = _
  rw [Landau.Cell226Replay.cell226_certificateDataRange, Landau.Cell227Replay.cell227_certificateDataRange] <;> rfl

theorem cells_228_to_229 : Landau.recursiveCertificateDataRange 1200 300 160 228 2 = ⟨1664607888060, 649433136631, 375841622946, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 228 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 228 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 229 1) = _
  rw [Landau.Cell228Replay.cell228_certificateDataRange, Landau.Cell229Replay.cell229_certificateDataRange] <;> rfl

theorem cells_230_to_231 : Landau.recursiveCertificateDataRange 1200 300 160 230 2 = ⟨1662656614500, 651373048253, 379940810287, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 230 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 230 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 231 1) = _
  rw [Landau.Cell230Replay.cell230_certificateDataRange, Landau.Cell231Replay.cell231_certificateDataRange] <;> rfl

theorem cells_232_to_233 : Landau.recursiveCertificateDataRange 1200 300 160 232 2 = ⟨1660631961836, 653246751115, 384082562721, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 232 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 232 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 233 1) = _
  rw [Landau.Cell232Replay.cell232_certificateDataRange, Landau.Cell233Replay.cell233_certificateDataRange] <;> rfl

theorem cells_234_to_235 : Landau.recursiveCertificateDataRange 1200 300 160 234 2 = ⟨1658245833470, 654773417113, 388260119011, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 234 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 234 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 235 1) = _
  rw [Landau.Cell234Replay.cell234_certificateDataRange, Landau.Cell235Replay.cell235_certificateDataRange] <;> rfl

theorem cells_236_to_237 : Landau.recursiveCertificateDataRange 1200 300 160 236 2 = ⟨1656148463507, 656593969523, 392483304103, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 236 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 236 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 237 1) = _
  rw [Landau.Cell236Replay.cell236_certificateDataRange, Landau.Cell237Replay.cell237_certificateDataRange] <;> rfl

theorem cells_238_to_239 : Landau.recursiveCertificateDataRange 1200 300 160 238 2 = ⟨1653794896517, 658170769639, 396745321397, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 238 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 238 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 239 1) = _
  rw [Landau.Cell238Replay.cell238_certificateDataRange, Landau.Cell239Replay.cell239_certificateDataRange] <;> rfl

theorem cells_224_to_227 : Landau.recursiveCertificateDataRange 1200 300 160 224 4 = ⟨3335022897699, 1293030706082, 739551254521, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 224 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 224 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 226 2) = _
  rw [cells_224_to_225, cells_226_to_227] <;> rfl

theorem cells_228_to_231 : Landau.recursiveCertificateDataRange 1200 300 160 228 4 = ⟨3327264502560, 1300806184884, 755782433233, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 228 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 228 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 230 2) = _
  rw [cells_228_to_229, cells_230_to_231] <;> rfl

theorem cells_232_to_235 : Landau.recursiveCertificateDataRange 1200 300 160 232 4 = ⟨3318877795306, 1308020168228, 772342681732, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 232 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 232 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 234 2) = _
  rw [cells_232_to_233, cells_234_to_235] <;> rfl

theorem cells_236_to_239 : Landau.recursiveCertificateDataRange 1200 300 160 236 4 = ⟨3309943360024, 1314764739162, 789228625500, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 236 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 236 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 238 2) = _
  rw [cells_236_to_237, cells_238_to_239] <;> rfl

theorem cells_224_to_231 : Landau.recursiveCertificateDataRange 1200 300 160 224 8 = ⟨6662287400259, 2593836890966, 1495333687754, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 224 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 224 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 228 4) = _
  rw [cells_224_to_227, cells_228_to_231] <;> rfl

theorem cells_232_to_239 : Landau.recursiveCertificateDataRange 1200 300 160 232 8 = ⟨6628821155330, 2622784907390, 1561571307232, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 232 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 232 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 236 4) = _
  rw [cells_232_to_235, cells_236_to_239] <;> rfl

theorem cells_224_to_239 : Landau.recursiveCertificateDataRange 1200 300 160 224 16 = ⟨13291108555589, 5216621798356, 3056904994986, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 224 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 224 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 232 8) = _
  rw [cells_224_to_231, cells_232_to_239] <;> rfl

end Landau.Cells224Through239
