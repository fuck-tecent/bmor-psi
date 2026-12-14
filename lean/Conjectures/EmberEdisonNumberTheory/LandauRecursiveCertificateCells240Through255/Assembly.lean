import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells240To241
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells242To243
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells244To245
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells246To247
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells248To249
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells250To251
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells252To253
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255.Cells254To255
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells240Through255

theorem cells_240_to_241 : Landau.recursiveCertificateDataRange 1200 300 160 240 2 = ⟨1651416038106, 659722949685, 401058470731, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 240 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 240 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 241 1) = _
  rw [Landau.Cell240Replay.cell240_certificateDataRange, Landau.Cell241Replay.cell241_certificateDataRange] <;> rfl

theorem cells_242_to_243 : Landau.recursiveCertificateDataRange 1200 300 160 242 2 = ⟨1648905424728, 661157373153, 405409957801, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 242 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 242 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 243 1) = _
  rw [Landau.Cell242Replay.cell242_certificateDataRange, Landau.Cell243Replay.cell243_certificateDataRange] <;> rfl

theorem cells_244_to_245 : Landau.recursiveCertificateDataRange 1200 300 160 244 2 = ⟨1646214030749, 662419594518, 409805741930, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 244 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 244 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 245 1) = _
  rw [Landau.Cell244Replay.cell244_certificateDataRange, Landau.Cell245Replay.cell245_certificateDataRange] <;> rfl

theorem cells_246_to_247 : Landau.recursiveCertificateDataRange 1200 300 160 246 2 = ⟨1643719946913, 663885900101, 414248173483, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 246 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 246 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 247 1) = _
  rw [Landau.Cell246Replay.cell246_certificateDataRange, Landau.Cell247Replay.cell247_certificateDataRange] <;> rfl

theorem cells_248_to_249 : Landau.recursiveCertificateDataRange 1200 300 160 248 2 = ⟨1641019228356, 665156586191, 418733563745, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 248 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 248 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 249 1) = _
  rw [Landau.Cell248Replay.cell248_certificateDataRange, Landau.Cell249Replay.cell249_certificateDataRange] <;> rfl

theorem cells_250_to_251 : Landau.recursiveCertificateDataRange 1200 300 160 250 2 = ⟨1638256990909, 666391622331, 423247618454, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 250 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 250 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 251 1) = _
  rw [Landau.Cell250Replay.cell250_certificateDataRange, Landau.Cell251Replay.cell251_certificateDataRange] <;> rfl

theorem cells_252_to_253 : Landau.recursiveCertificateDataRange 1200 300 160 252 2 = ⟨1635541330436, 667669125992, 427820881990, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 252 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 252 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 253 1) = _
  rw [Landau.Cell252Replay.cell252_certificateDataRange, Landau.Cell253Replay.cell253_certificateDataRange] <;> rfl

theorem cells_254_to_255 : Landau.recursiveCertificateDataRange 1200 300 160 254 2 = ⟨1632820456982, 668945359372, 432445875473, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 254 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 254 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 255 1) = _
  rw [Landau.Cell254Replay.cell254_certificateDataRange, Landau.Cell255Replay.cell255_certificateDataRange] <;> rfl

theorem cells_240_to_243 : Landau.recursiveCertificateDataRange 1200 300 160 240 4 = ⟨3300321462834, 1320880322838, 806468428532, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 240 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 240 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 242 2) = _
  rw [cells_240_to_241, cells_242_to_243] <;> rfl

theorem cells_244_to_247 : Landau.recursiveCertificateDataRange 1200 300 160 244 4 = ⟨3289933977662, 1326305494619, 824053915413, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 244 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 244 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 246 2) = _
  rw [cells_244_to_245, cells_246_to_247] <;> rfl

theorem cells_248_to_251 : Landau.recursiveCertificateDataRange 1200 300 160 248 4 = ⟨3279276219265, 1331548208522, 841981182199, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 248 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 248 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 250 2) = _
  rw [cells_248_to_249, cells_250_to_251] <;> rfl

theorem cells_252_to_255 : Landau.recursiveCertificateDataRange 1200 300 160 252 4 = ⟨3268361787418, 1336614485364, 860266757463, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 252 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 252 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 254 2) = _
  rw [cells_252_to_253, cells_254_to_255] <;> rfl

theorem cells_240_to_247 : Landau.recursiveCertificateDataRange 1200 300 160 240 8 = ⟨6590255440496, 2647185817457, 1630522343945, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 240 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 240 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 244 4) = _
  rw [cells_240_to_243, cells_244_to_247] <;> rfl

theorem cells_248_to_255 : Landau.recursiveCertificateDataRange 1200 300 160 248 8 = ⟨6547638006683, 2668162693886, 1702247939662, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 248 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 248 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 252 4) = _
  rw [cells_248_to_251, cells_252_to_255] <;> rfl

theorem cells_240_to_255 : Landau.recursiveCertificateDataRange 1200 300 160 240 16 = ⟨13137893447179, 5315348511343, 3332770283607, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 240 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 240 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 248 8) = _
  rw [cells_240_to_247, cells_248_to_255] <;> rfl

end Landau.Cells240Through255
