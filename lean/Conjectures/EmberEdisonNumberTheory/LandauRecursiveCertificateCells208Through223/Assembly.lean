import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells208To209
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells210To211
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells212To213
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells214To215
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells216To217
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells218To219
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells220To221
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223.Cells222To223
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

/-
SPDX-License-Identifier: Apache-2.0
Summation of the checked per-cell certificate values.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Cells208Through223

theorem cells_208_to_209 : Landau.recursiveCertificateDataRange 1200 300 160 208 2 = ⟨1680714676674, 627053344781, 337052429256, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 208 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 208 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 209 1) = _
  rw [Landau.Cell208Replay.cell208_certificateDataRange, Landau.Cell209Replay.cell209_certificateDataRange] <;> rfl

theorem cells_210_to_211 : Landau.recursiveCertificateDataRange 1200 300 160 210 2 = ⟨1679330863403, 629484106824, 340757509028, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 210 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 210 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 211 1) = _
  rw [Landau.Cell210Replay.cell210_certificateDataRange, Landau.Cell211Replay.cell211_certificateDataRange] <;> rfl

theorem cells_212_to_213 : Landau.recursiveCertificateDataRange 1200 300 160 212 2 = ⟨1677948388425, 631923187251, 344500586399, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 212 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 212 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 213 1) = _
  rw [Landau.Cell212Replay.cell212_certificateDataRange, Landau.Cell213Replay.cell213_certificateDataRange] <;> rfl

theorem cells_214_to_215 : Landau.recursiveCertificateDataRange 1200 300 160 214 2 = ⟨1676564232369, 634368761956, 348280916689, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 214 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 214 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 215 1) = _
  rw [Landau.Cell214Replay.cell214_certificateDataRange, Landau.Cell215Replay.cell215_certificateDataRange] <;> rfl

theorem cells_216_to_217 : Landau.recursiveCertificateDataRange 1200 300 160 216 2 = ⟨1675057406709, 636698433344, 352100364808, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 216 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 216 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 217 1) = _
  rw [Landau.Cell216Replay.cell216_certificateDataRange, Landau.Cell217Replay.cell217_certificateDataRange] <;> rfl

theorem cells_218_to_219 : Landau.recursiveCertificateDataRange 1200 300 160 218 2 = ⟨1673563666824, 639047172400, 355960177287, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 218 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 218 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 219 1) = _
  rw [Landau.Cell218Replay.cell218_certificateDataRange, Landau.Cell219Replay.cell219_certificateDataRange] <;> rfl

theorem cells_220_to_221 : Landau.recursiveCertificateDataRange 1200 300 160 220 2 = ⟨1671793589567, 641131743906, 359854632884, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 220 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 220 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 221 1) = _
  rw [Landau.Cell220Replay.cell220_certificateDataRange, Landau.Cell221Replay.cell221_certificateDataRange] <;> rfl

theorem cells_222_to_223 : Landau.recursiveCertificateDataRange 1200 300 160 222 2 = ⟨1670281558474, 643478373269, 363792362257, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 222 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 222 1)
    (Landau.recursiveCertificateDataRange 1200 300 160 223 1) = _
  rw [Landau.Cell222Replay.cell222_certificateDataRange, Landau.Cell223Replay.cell223_certificateDataRange] <;> rfl

theorem cells_208_to_211 : Landau.recursiveCertificateDataRange 1200 300 160 208 4 = ⟨3360045540077, 1256537451605, 677809938284, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 208 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 208 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 210 2) = _
  rw [cells_208_to_209, cells_210_to_211] <;> rfl

theorem cells_212_to_215 : Landau.recursiveCertificateDataRange 1200 300 160 212 4 = ⟨3354512620794, 1266291949207, 692781503088, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 212 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 212 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 214 2) = _
  rw [cells_212_to_213, cells_214_to_215] <;> rfl

theorem cells_216_to_219 : Landau.recursiveCertificateDataRange 1200 300 160 216 4 = ⟨3348621073533, 1275745605744, 708060542095, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 216 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 216 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 218 2) = _
  rw [cells_216_to_217, cells_218_to_219] <;> rfl

theorem cells_220_to_223 : Landau.recursiveCertificateDataRange 1200 300 160 220 4 = ⟨3342075148041, 1284610117175, 723646995141, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 220 2 2).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 220 2)
    (Landau.recursiveCertificateDataRange 1200 300 160 222 2) = _
  rw [cells_220_to_221, cells_222_to_223] <;> rfl

theorem cells_208_to_215 : Landau.recursiveCertificateDataRange 1200 300 160 208 8 = ⟨6714558160871, 2522829400812, 1370591441372, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 208 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 208 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 212 4) = _
  rw [cells_208_to_211, cells_212_to_215] <;> rfl

theorem cells_216_to_223 : Landau.recursiveCertificateDataRange 1200 300 160 216 8 = ⟨6690696221574, 2560355722919, 1431707537236, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 216 4 4).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 216 4)
    (Landau.recursiveCertificateDataRange 1200 300 160 220 4) = _
  rw [cells_216_to_219, cells_220_to_223] <;> rfl

theorem cells_208_to_223 : Landau.recursiveCertificateDataRange 1200 300 160 208 16 = ⟨13405254382445, 5083185123731, 2802298978608, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 208 8 8).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 208 8)
    (Landau.recursiveCertificateDataRange 1200 300 160 216 8) = _
  rw [cells_208_to_215, cells_216_to_223] <;> rfl

end Landau.Cells208Through223
