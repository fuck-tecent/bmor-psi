import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells256To257
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells258To259
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells260To261
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells262To263
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells264To265
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells266To267
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells268To269
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271.Cells270To271
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells256Through271

theorem cells_256_to_257 : Landau.recursiveCertificateDataRange 1200 300 160 256 2 = ⟨1630139664711, 670278177035, 437110618836, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 256 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 256 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 257 1) = _
  rw [Landau.Cell256Replay.cell256_certificateDataRange, Landau.Cell257Replay.cell257_certificateDataRange] <;> rfl

theorem cells_258_to_259 : Landau.recursiveCertificateDataRange 1200 300 160 258 2 = ⟨1627220174856, 671379414056, 441825085030, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 258 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 258 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 259 1) = _
  rw [Landau.Cell258Replay.cell258_certificateDataRange, Landau.Cell259Replay.cell259_certificateDataRange] <;> rfl

theorem cells_260_to_261 : Landau.recursiveCertificateDataRange 1200 300 160 260 2 = ⟨1624584696237, 672769466334, 446592182022, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 260 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 260 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 261 1) = _
  rw [Landau.Cell260Replay.cell260_certificateDataRange, Landau.Cell261Replay.cell261_certificateDataRange] <;> rfl

theorem cells_262_to_263 : Landau.recursiveCertificateDataRange 1200 300 160 262 2 = ⟨1621816166471, 674047460007, 451396323098, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 262 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 262 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 263 1) = _
  rw [Landau.Cell262Replay.cell262_certificateDataRange, Landau.Cell263Replay.cell263_certificateDataRange] <;> rfl

theorem cells_264_to_265 : Landau.recursiveCertificateDataRange 1200 300 160 264 2 = ⟨1618910111238, 675191491164, 456255547054, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 264 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 264 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 265 1) = _
  rw [Landau.Cell264Replay.cell264_certificateDataRange, Landau.Cell265Replay.cell265_certificateDataRange] <;> rfl

theorem cells_266_to_267 : Landau.recursiveCertificateDataRange 1200 300 160 266 2 = ⟨1616279665719, 676616621745, 461168544080, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 266 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 266 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 267 1) = _
  rw [Landau.Cell266Replay.cell266_certificateDataRange, Landau.Cell267Replay.cell267_certificateDataRange] <;> rfl

theorem cells_268_to_269 : Landau.recursiveCertificateDataRange 1200 300 160 268 2 = ⟨1613211667199, 677625565036, 466120062788, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 268 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 268 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 269 1) = _
  rw [Landau.Cell268Replay.cell268_certificateDataRange, Landau.Cell269Replay.cell269_certificateDataRange] <;> rfl

theorem cells_270_to_271 : Landau.recursiveCertificateDataRange 1200 300 160 270 2 = ⟨1610644045087, 679138831943, 471128153945, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 270 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 270 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 271 1) = _
  rw [Landau.Cell270Replay.cell270_certificateDataRange, Landau.Cell271Replay.cell271_certificateDataRange] <;> rfl

theorem cells_256_to_259 : Landau.recursiveCertificateDataRange 1200 300 160 256 4 = ⟨3257359839567, 1341657591091, 878935703866, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 256 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 256 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 258 2) = _
  rw [cells_256_to_257, cells_258_to_259] <;> rfl

theorem cells_260_to_263 : Landau.recursiveCertificateDataRange 1200 300 160 260 4 = ⟨3246400862708, 1346816926341, 897988505120, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 260 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 260 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 262 2) = _
  rw [cells_260_to_261, cells_262_to_263] <;> rfl

theorem cells_264_to_267 : Landau.recursiveCertificateDataRange 1200 300 160 264 4 = ⟨3235189776957, 1351808112909, 917424091134, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 264 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 264 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 266 2) = _
  rw [cells_264_to_265, cells_266_to_267] <;> rfl

theorem cells_268_to_271 : Landau.recursiveCertificateDataRange 1200 300 160 268 4 = ⟨3223855712286, 1356764396979, 937248216733, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 268 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 268 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 270 2) = _
  rw [cells_268_to_269, cells_270_to_271] <;> rfl

theorem cells_256_to_263 : Landau.recursiveCertificateDataRange 1200 300 160 256 8 = ⟨6503760702275, 2688474517432, 1776924208986, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 256 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 256 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 260 4) = _
  rw [cells_256_to_259, cells_260_to_263] <;> rfl

theorem cells_264_to_271 : Landau.recursiveCertificateDataRange 1200 300 160 264 8 = ⟨6459045489243, 2708572509888, 1854672307867, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 264 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 264 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 268 4) = _
  rw [cells_264_to_267, cells_268_to_271] <;> rfl

theorem cells_256_to_271 : Landau.recursiveCertificateDataRange 1200 300 160 256 16 = ⟨12962806191518, 5397047027320, 3631596516853, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 256 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 256 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 264 8) = _
  rw [cells_256_to_263, cells_264_to_271] <;> rfl

end Landau.Cells256Through271
